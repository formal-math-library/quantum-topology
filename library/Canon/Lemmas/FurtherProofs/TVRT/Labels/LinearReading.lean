import Canon.Lemmas.Bicategory.Presemisimple.EndSimple
import Canon.Lemmas.FSymbol.OfSimples
import Canon.Lemmas.Semisimple.FamilyEquivalence
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Preadditive.LeftExact
import Mathlib.CategoryTheory.Retract

/-!
# Linear equivalences with a semisimple category

A linear category equivalent to a semisimple one, by an equivalence not assumed linear, is linearly
equivalent to it, by an equivalence with the same values on objects, as soon as every object is a
retract of a value of a functor that factors linearly through finite-dimensional vector spaces.

* `FurtherProofs.TVRT.exists_linearReading`
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Semisimple TensorCat

noncomputable section

namespace FurtherProofs.TVRT

universe w v u₁ u₂

variable {k : Type w} [Field k] {A : Type u₁} [Category.{v} A] [Preadditive A]

/-- An additive functor carries a decomposition to one of every object isomorphic to the image. -/
def mapDecomposition {D : Type u₂} [Category.{v} D] [Preadditive D] (G : A ⥤ D) [G.Additive]
    {I : Type*} {X : I → A} {Z : A} (d : Decomposition X Z) {W : D} (e : G.obj Z ≅ W) :
    Decomposition (fun i => G.obj (X i)) W where
  n := d.n
  idx := d.idx
  ι j := G.map (d.ι j) ≫ e.hom
  π j := e.inv ≫ G.map (d.π j)
  ι_π j := by
    rw [Category.assoc, e.hom_inv_id_assoc, ← G.map_comp, d.ι_π, G.map_id]
  ι_π_ne i j h := by
    rw [Category.assoc, e.hom_inv_id_assoc, ← G.map_comp, d.ι_π_ne i j h, G.map_zero]
  total := by
    have : ∀ j, (e.inv ≫ G.map (d.π j)) ≫ G.map (d.ι j) ≫ e.hom =
        e.inv ≫ G.map (d.π j ≫ d.ι j) ≫ e.hom := fun j => by simp
    rw [Finset.sum_congr rfl fun j _ => this j, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
      ← G.map_sum, d.total, G.map_id, Category.id_comp, e.inv_hom_id]

variable [IsAlgClosed k] [Linear k A]

/-- The endomorphisms of an object all of whose nonzero endomorphisms are invertible are scalars,
if it is a retract of a value of a functor through finite-dimensional spaces. -/
theorem bijective_algebraMap_end_of_retract {S : A} (hS : ∀ f : S ⟶ S, f ≠ 0 → IsIso f)
    (h0 : 𝟙 S ≠ 0) (G : A ⥤ FGModuleCat.{w} k) [G.Additive] [G.Linear k]
    (F : FGModuleCat.{w} k ⥤ A) [F.Additive] (r : Retract S (F.obj (G.obj S))) :
    Function.Bijective (algebraMap k (End S)) := by
  have hG : 𝟙 (G.obj S) ≠ 0 := fun h => h0 (by
    rw [← r.retract, ← Category.id_comp r.r, ← F.map_id, h, F.map_zero, zero_comp, comp_zero])
  let φ : End S →ₗ[k] (G.obj S ⟶ G.obj S) := G.mapLinearMap k
  have hφ : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).2 fun f hf => ?_
    by_contra hne
    have := hS f hne
    refine hG ?_
    rw [← G.map_id, ← IsIso.hom_inv_id f, G.map_comp]
    change φ f ≫ _ = 0
    rw [hf, zero_comp]
  have : Module.Finite k (G.obj S ⟶ G.obj S) := inferInstance
  have : Module.Finite k (End S) := Module.Finite.of_injective φ hφ
  have : Nontrivial (End S) := ⟨⟨𝟙 S, 0, h0⟩⟩
  have : NoZeroDivisors (End S) := ⟨fun {f g} h => by
    by_contra hc
    push Not at hc
    have := hS f hc.1
    have := hS g hc.2
    have h1 : IsIso (g ≫ f) := inferInstance
    have h2 : g ≫ f = 0 := h
    rw [h2] at h1
    exact h0 (by rw [← IsIso.hom_inv_id (0 : S ⟶ S), zero_comp])⟩
  exact Algebra.bijective_algebraMap_of_noZeroDivisors k (End S)

/-- A linear category `A` equivalent to a semisimple category `B`, by an equivalence `e` not assumed
linear, is linearly equivalent to `B`, by an equivalence with the same values on objects, as soon as
every object of `A` is a retract of a value of a functor through finite-dimensional spaces. -/
theorem exists_linearReading [HasFiniteBiproducts A] {B : Type u₂} [Category.{v} B] [Preadditive B]
    [Linear k B] [IsLocallyFinite k B] [IsSemisimple B] [HasFiniteBiproducts B] (e : A ⥤ B)
    [e.IsEquivalence]
    (hr : ∀ a : A, ∃ (G : A ⥤ FGModuleCat.{w} k) (F : FGModuleCat.{w} k ⥤ A) (_ : G.Additive)
      (_ : G.Linear k) (_ : F.Additive), Nonempty (Retract a (F.obj (G.obj a)))) :
    ∃ E : A ⥤ B, E.IsEquivalence ∧ E.Additive ∧ E.Linear k ∧
      ∀ a, Nonempty (E.obj a ≅ e.obj a) := by
  classical
  have : e.Additive := Functor.additive_of_preserves_binary_products e
  have : e.inv.Additive := Functor.additive_of_preserves_binary_products e.inv
  let X : SimpleClass B → B := fun s => s.out
  let Y : SimpleClass B → A := fun s => e.inv.obj (X s)
  have hX : ∀ s, Simple (X s) := fun s => inferInstance
  have iX : ∀ s t, Nonempty (X s ≅ X t) → s = t := fun s t h =>
    (Quotient.out_eq s).symm.trans
      ((Quotient.sound (s := simpleSetoid B) (a := Quotient.out s) (b := Quotient.out t) h).trans
        (Quotient.out_eq t))
  have sX : ∀ Z : B, Simple Z → ∃ s, Nonempty (Z ≅ X s) := fun Z hZ => by
    obtain ⟨f⟩ : Nonempty (Z ≅ (SimpleClass.mk Z).out) :=
      (simpleSetoid B).iseqv.symm (Quotient.mk_out (s := simpleSetoid B) ⟨Z, hZ⟩)
    exact ⟨_, ⟨f⟩⟩
  have oX := FSymbol.homOrthogonal_of_simple (k := k) X hX iX
  have bX : ∀ s, Function.Bijective (algebraMap k (End (X s))) := fun s =>
    have := hX s
    IsLocallyFinite.bijective_algebraMap_end k (X s)
  have dX := FSymbol.nonempty_decomposition_of_simple (k := k) X sX
  have oY : HomOrthogonal Y := fun s t h => ⟨fun f g => by
    have := oX h
    obtain ⟨f, rfl⟩ := e.inv.map_surjective f
    obtain ⟨g, rfl⟩ := e.inv.map_surjective g
    exact congrArg _ (Subsingleton.elim f g)⟩
  have bY : ∀ s, Function.Bijective (algebraMap k (End (Y s))) := fun s => by
    obtain ⟨G, F, _, _, _, ⟨r⟩⟩ := hr (Y s)
    have := hX s
    refine bijective_algebraMap_end_of_retract (fun f hf => ?_) (fun h => id_nonzero (X s) ?_) G F r
    · obtain ⟨f, rfl⟩ := e.inv.map_surjective f
      have hf' : f ≠ 0 := fun h => hf (by rw [h, e.inv.map_zero])
      obtain ⟨c, rfl⟩ := (bX s).2 f
      have hc : c ≠ 0 := fun h => hf' (by rw [h, map_zero])
      have : IsIso (algebraMap k (End (X s)) c : X s ⟶ X s) :=
        ⟨algebraMap k (End (X s)) c⁻¹,
          (map_mul (algebraMap k (End (X s))) c⁻¹ c).symm.trans
            (by rw [inv_mul_cancel₀ hc, map_one]; rfl),
          (map_mul (algebraMap k (End (X s))) c c⁻¹).symm.trans
            (by rw [mul_inv_cancel₀ hc, map_one]; rfl)⟩
      infer_instance
    · exact e.inv.map_injective (by rw [e.inv.map_id, e.inv.map_zero]; exact h)
  have dY : ∀ Z : A, Nonempty (Decomposition Y Z) := fun Z => by
    obtain ⟨d⟩ := dX (e.obj Z)
    exact ⟨mapDecomposition e.inv d (e.asEquivalence.unitIso.app Z).symm⟩
  obtain ⟨E, _, _, hE⟩ := exists_equivalence_of_families oY bY X oX bX dY dX
  refine ⟨E.functor, inferInstance, inferInstance, inferInstance, fun a => ?_⟩
  obtain ⟨d⟩ := dY a
  let d₁ : Decomposition X (E.functor.obj a) :=
    (mapDecomposition E.functor d (Iso.refl _)).mapIso id fun i => (hE i).some
  let d₂ : Decomposition X (e.obj a) := (mapDecomposition e d (Iso.refl _)).mapIso id fun i =>
    e.asEquivalence.counitIso.app (X i)
  exact d₁.nonempty_iso_of_card_eq d₂ fun i => rfl

end FurtherProofs.TVRT
