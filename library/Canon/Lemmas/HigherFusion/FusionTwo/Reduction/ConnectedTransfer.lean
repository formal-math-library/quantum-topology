/-
Connectedness of monoidal 2-categories along monoidal equivalences; graded 2-vector spaces.
-/
import Canon.HigherFusion.FusionTwo.Equivalence
import Canon.HigherFusion.FusionTwo.GradedTwoVect.Monoidal
import Canon.Lemmas.Bicategory.LiftPseudofunctor
import Canon.Lemmas.HigherFusion.FusionTwo.Components
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.Degrees
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.Fusion

/-!
# Connectedness along monoidal equivalences

A monoidal 2-category is connected when every nonzero object receives a nonzero 1-morphism from
the unit.

* `HigherFusion.exists_hom_of_areMonoidallyEquivalent`: monoidal equivalence keeps connectedness.
* `HigherFusion.GradedTwoVect.exists_forall_isZero_hom`: graded 2-vector spaces over a group with
  more than one element are not connected.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂ u v

open CategoryTheory Bicategory Limits
open scoped Pseudofunctor.StrongTrans

namespace HigherFusion

/-- **Monoidal equivalence keeps connectedness.** -/
theorem exists_hom_of_areMonoidallyEquivalent {k : Type w} [Field k] {B : Type u₁}
    [Bicategory.{w₁, v₁} B] [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
    {B' : Type u₂} [Bicategory.{w₂, v₂} B'] [∀ a b : B', Preadditive (a ⟶ b)]
    [∀ a b : B', Linear k (a ⟶ b)] [LocallyLinear k B'] {MB : MonoidalBicategory B}
    {MB' : MonoidalBicategory B'} (h : AreMonoidallyEquivalent k MB MB')
    (hB : ∀ b : B, ¬ IsZero (𝟙 b) → ∃ f : MB.tensorUnit.unit ⟶ b, ¬ IsZero f)
    (b' : B') (hb' : ¬ IsZero (𝟙 b')) : ∃ f : MB'.tensorUnit.unit ⟶ b', ¬ IsZero f := by
  obtain ⟨H, hl, he⟩ := h
  obtain ⟨ho, hm⟩ := Pseudofunctor.IsEquivalence.isBiequivalence he
  obtain ⟨b, ⟨e⟩⟩ := ho b'
  have := hl.additive
  have hb : ¬ IsZero (𝟙 b) := fun hz ↦ hb' ((isZero_comp_right (k := k) e.inv
    ((isZero_comp_left (k := k) (((H.mapFunctor b b).map_isZero hz).of_iso (H.mapId b).symm)
      e.hom).of_iso (λ_ e.hom).symm)).of_iso e.counit.symm)
  obtain ⟨f, hf⟩ := hB b hb
  refine ⟨H.ι.hom ≫ H.map f ≫ e.hom, fun hz ↦ hf ?_⟩
  have h1 : IsZero (H.map f ≫ e.hom) :=
    (isZero_comp_right (k := k) H.ι.inv hz).of_iso ((λ_ _).symm ≪≫
      whiskerRightIso H.ι.counit.symm _ ≪≫ α_ _ _ _)
  have h2 : IsZero (H.map f) :=
    (isZero_comp_left (k := k) h1 e.inv).of_iso
      ((ρ_ _).symm ≪≫ whiskerLeftIso _ e.unit ≪≫ (α_ _ _ _).symm)
  have := (hm MB.tensorUnit.unit b).faithful
  exact (IsZero.iff_id_eq_zero _).2 ((H.mapFunctor _ b).map_injective
    ((((H.mapFunctor _ b).map_id f).trans ((IsZero.iff_id_eq_zero _).1 h2)).trans
      ((H.mapFunctor _ b).map_zero _ _).symm))

/-- **Graded 2-vector spaces over a group with more than one element are not connected.** -/
theorem GradedTwoVect.exists_forall_isZero_hom {k : Type u} [Field k] {G : Type v} [Group G]
    {g : G} (hg : g ≠ 1) (ω : (Fin 4 → G) → kˣ) (hω : IsNormalizedCocycle ω) :
    ∃ X : GradedTwoVect k G, ¬ IsZero (𝟙 X) ∧
      ∀ f : (monoidal ω hω).tensorUnit.unit ⟶ X, IsZero f :=
  ⟨⟨Unit, fun _ ↦ g⟩, @Simple.not_isZero _ _ _ _ (@simple_id_of_unique k _ G
      (⟨Unit, fun _ ↦ g⟩ : GradedTwoVect k G) (inferInstanceAs (Unique Unit))),
    fun f ↦ isZero_of_isPure hg.symm f (fun _ ↦ rfl) fun _ ↦ rfl⟩

end HigherFusion
