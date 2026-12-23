/-
Crossing data along isomorphisms and embeddings.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.CrossingData
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

/-!
# Crossing data along isomorphisms and embeddings

* `KazhdanWenzl.SelfDual.CrossingData.exists_of_iso`: crossing data pass to isomorphic objects.
* `KazhdanWenzl.SelfDual.CrossingData.exists_of_map`: a full and faithful braided functor reflects
  crossing data.
* `KazhdanWenzl.SelfDual.CrossingData.skein`: the Kauffman skein relation.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open TubaWenzl (cupcap)

universe w v u v' u'

namespace KazhdanWenzl.SelfDual.CrossingData

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] {a b c d : k}

/-- Crossing data pass to isomorphic objects. -/
theorem exists_of_iso {X Y : C} (e : X ≅ Y) [ExactPairing Y Y] (h : CrossingData Y a b c d) :
    ∃ _ : ExactPairing X X, CrossingData X a b c d := by
  let p : ExactPairing X X := exactPairingCongr e e
  have hη : η_ X X = η_ Y Y ≫ (e.inv ⊗ₘ e.inv) := by
    change (η_ Y Y ≫ Y ◁ e.inv) ≫ e.inv ▷ X = _
    rw [Category.assoc, tensorHom_def']
  have hε : ε_ X X = (e.hom ⊗ₘ e.hom) ≫ ε_ Y Y := by
    change X ◁ e.hom ≫ e.hom ▷ Y ≫ ε_ Y Y = _
    rw [tensorHom_def', Category.assoc]
  have hβ : (β_ X X).hom = (e.hom ⊗ₘ e.hom) ≫ (β_ Y Y).hom ≫ (e.inv ⊗ₘ e.inv) := by
    rw [BraidedCategory.braiding_naturality_assoc]
    simp
  have hi : (e.inv ⊗ₘ e.inv) ≫ (e.hom ⊗ₘ e.hom) = 𝟙 (Y ⊗ Y) := by simp
  refine ⟨p, h.mu_ne_zero, h.mul_sq_eq_one, ?_, h.loop_relation, ?_, ?_, ?_⟩
  · rw [hη, hε, Category.assoc, reassoc_of% hi, h.loop]
  · rw [hη, hβ, Category.assoc, reassoc_of% hi, reassoc_of% h.coev_braiding, Linear.smul_comp]
  · rw [hβ, hε, Category.assoc, Category.assoc, reassoc_of% hi, h.braiding_ev, Linear.comp_smul]
  · have hq := congrArg (fun f => (e.hom ⊗ₘ e.hom) ≫ f ≫ (e.inv ⊗ₘ e.inv)) h.quadratic
    simp only [Preadditive.add_comp, Preadditive.sub_comp, Preadditive.comp_add,
      Preadditive.comp_sub, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      Category.assoc] at hq
    rw [cupcap, hη, hε, hβ]
    simp only [Category.assoc, reassoc_of% hi]
    rw [hq, cupcap]
    simp

/-- A full and faithful braided functor reflects crossing data. -/
theorem exists_of_map {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D]
    [MonoidalCategory D] [BraidedCategory D] (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k]
    [F.Full] [F.Faithful] {X : C} [ExactPairing (F.obj X) (F.obj X)]
    (h : CrossingData (F.obj X) a b c d) : ∃ _ : ExactPairing X X, CrossingData X a b c d := by
  let p : ExactPairing X X := ExactPairing.ofFullyFaithful F X X
  have hη : F.map (η_ X X) = η F ≫ η_ _ _ ≫ μ F _ _ := F.map_preimage _
  have hε : F.map (ε_ X X) = δ F _ _ ≫ ε_ _ _ ≫ ε F := F.map_preimage _
  refine ⟨p, h.mu_ne_zero, h.mul_sq_eq_one, F.map_injective ?_, h.loop_relation,
    F.map_injective ?_, F.map_injective ?_, F.map_injective ?_⟩
  · rw [F.map_comp, hη, hε, F.map_smul, F.map_id]
    simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, reassoc_of% h.loop, Linear.smul_comp,
      Linear.comp_smul, Category.id_comp, Functor.Monoidal.η_ε]
  · rw [F.map_comp, F.map_smul, hη, F.map_braiding]
    simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, reassoc_of% h.coev_braiding,
      Linear.smul_comp, Linear.comp_smul]
  · rw [F.map_comp, F.map_smul, hε, F.map_braiding]
    simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, reassoc_of% h.braiding_ev,
      Linear.smul_comp, Linear.comp_smul]
  · have hq := congrArg (fun f => δ F X X ≫ f ≫ μ F X X) h.quadratic
    simp only [Preadditive.add_comp, Preadditive.sub_comp, Preadditive.comp_add,
      Preadditive.comp_sub, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      Category.assoc, Functor.Monoidal.δ_μ] at hq
    simp only [F.map_comp, F.map_add, F.map_sub, F.map_smul, F.map_id, F.map_braiding, cupcap, hη,
      hε, Category.assoc, Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.ε_η_assoc]
    rw [hq, cupcap, Category.assoc]

/-- **The Kauffman skein relation.** -/
theorem skein {X : C} [ExactPairing X X] {q : k} (hq : q ≠ 0) (h : CrossingData X q (-q⁻¹) c d) :
    (β_ X X).hom - (β_ X X).inv = (q - q⁻¹) • (𝟙 (X ⊗ X) - cupcap X) := by
  have hc : cupcap X ≫ (β_ X X).inv = c⁻¹ • cupcap X := by
    rw [Iso.comp_inv_eq, Linear.smul_comp, h.cupcap_braiding, smul_smul, inv_mul_cancel₀
      h.mu_ne_zero, one_smul]
  have e := congrArg (· ≫ (β_ X X).inv) h.quadratic
  simp only [Preadditive.add_comp, Preadditive.sub_comp, Linear.smul_comp, Category.id_comp,
    Category.assoc, Iso.hom_inv_id, Category.comp_id, hc] at e
  rw [e, mul_neg, mul_inv_cancel₀ hq]
  match_scalars
  all_goals field_simp [h.mu_ne_zero]
  all_goals ring

end KazhdanWenzl.SelfDual.CrossingData
