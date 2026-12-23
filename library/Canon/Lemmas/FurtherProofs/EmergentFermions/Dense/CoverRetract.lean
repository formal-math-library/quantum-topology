/-
Covers and retracts of identities.
-/
import Canon.Lemmas.Bicategory.DirectSum.Family
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.Cover
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.CategoryTheory.Retract

/-!
# Covers and retracts of identities

If the identity of `X` is a retract of a composite through `Y`, then a cover of `Y` gives one of
`X`. Conversely, if given objects cover `X`, then the identity of `X` is a retract of a composite
through their direct sum.

## Main definitions and results

* `FurtherProofs.EmergentFermions.ObjectCover.ofRetract`,
  `FurtherProofs.EmergentFermions.ObjectCover.splits_ofRetract`: the cover of `X`.
* `FurtherProofs.EmergentFermions.ObjectCover.exists_retract_directSum`: the retract.
* `FurtherProofs.EmergentFermions.exists_section_of_retract`: counits of adjunctions with such
  1-morphisms have sections.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory Limits

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u₁} [Bicategory.{w₁, v₁} M]

/-- If the identity is a retract of a composite with a 1-morphism, then the counit of a right
adjoint has a section. -/
theorem exists_section_of_retract {a b : M} {x : a ⟶ b} {y y' : b ⟶ a}
    (adj : Bicategory.Adjunction x y) (r : Retract (𝟙 b) (y' ≫ x)) :
    ∃ s : 𝟙 b ⟶ y ≫ x, s ≫ adj.counit = 𝟙 _ := by
  have h : adj.homEquiv₂ r.r ▷ x ≫ (α_ _ _ _).hom ≫ 𝟙 b ◁ adj.counit ≫ (ρ_ _).hom = r.r :=
    adj.homEquiv₂.symm_apply_apply r.r
  refine ⟨r.i ≫ (adj.homEquiv₂ r.r ≫ (λ_ y).hom) ▷ x, Eq.trans ?_ r.retract⟩
  rw [Category.assoc, comp_whiskerRight, Category.assoc]
  refine congrArg _ (Eq.trans ?_ h)
  simp

namespace ObjectCover

variable {ι : Type*} {R : ι → M} {X : M}

section Retract

variable {Y : M} (c : ObjectCover R Y) {p : Y ⟶ X} {b : X ⟶ Y} (r : Retract (𝟙 X) (b ≫ p))

/-- A cover of an object covers the objects whose identity is a retract of a composite through
it. -/
@[simps]
def ofRetract : ObjectCover R X where
  index := c.index
  obj := c.obj
  point i := c.point i ≫ p
  back i := b ≫ c.back i
  sec i := r.i ≫ b ◁ ((λ_ p).inv ≫ c.sec i ▷ p ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv
  ret i := (α_ _ _ _).hom ≫ b ◁ ((α_ _ _ _).inv ≫ c.ret i ▷ p ≫ (λ_ p).hom) ≫ r.r

variable {N : Type u₂} [Bicategory.{w₂, v₂} N] (k : Type w) [Field k]
  [∀ a b : N, Preadditive (a ⟶ b)] [∀ a b : N, Linear k (a ⟶ b)] [LocallyLinear k N] {F : M ⥤ᵖ N}

include k in
theorem splits_ofRetract (hc : c.Splits F) : (c.ofRetract r).Splits F := by
  have h (i : c.index) : (c.ofRetract r).part i =
      r.i ≫ b ◁ ((λ_ p).inv ≫ c.part i ▷ p ≫ (λ_ p).hom) ≫ r.r := by
    change (r.i ≫ b ◁ ((λ_ p).inv ≫ c.sec i ▷ p ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv) ≫
      (α_ _ _ _).hom ≫ b ◁ ((α_ _ _ _).inv ≫ c.ret i ▷ p ≫ (λ_ p).hom) ≫ r.r = _
    simp
  have e (i : c.index) : F.map₂ ((c.ofRetract r).part i) = F.map₂ r.i ≫ (F.mapComp b p).hom ≫
      F.map b ◁ (F.map₂ (λ_ p).inv ≫ (F.mapComp _ _).hom ≫ F.map₂ (c.part i) ▷ F.map p ≫
        (F.mapComp _ _).inv ≫ F.map₂ (λ_ p).hom) ≫ (F.mapComp b p).inv ≫ F.map₂ r.r := by
    rw [h]
    simp
  have hs : ∑ i, F.map₂ (c.part i) = 𝟙 _ := hc
  change ∑ i : c.index, F.map₂ ((c.ofRetract r).part i) = _
  simp only [e, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
    ← EmergentFermions.whiskerLeft_sum (k := k), ← EmergentFermions.sum_whiskerRight (k := k), hs,
    id_whiskerRight, Category.id_comp, Iso.hom_inv_id_assoc, ← PrelaxFunctor.map₂_comp,
    Iso.inv_hom_id, PrelaxFunctor.map₂_id, Bicategory.whiskerLeft_id, r.retract]

end Retract

/-- The identity of an object that given objects cover is a retract of a composite through their
direct sum. -/
theorem exists_retract_directSum [∀ a b : M, Preadditive (a ⟶ b)] [IsLocallyAdditive M]
    (c : ObjectCover R X) (hc : ∑ i, c.part i = 𝟙 (𝟙 X))
    (S : FamilyDirectSum fun i => R (c.obj i)) :
    ∃ (x : S.pt ⟶ X) (y : X ⟶ S.pt), Nonempty (Retract (𝟙 X) (y ≫ x)) := by
  classical
  obtain ⟨y, hy⟩ := exists_comp_iso_of_orthogonal S.π S.incl (fun n => ⟨S.unit n⟩) S.orth c.back
  let F (n : c.index) := S.π n ≫ c.point n
  let e (n : c.index) : y ≫ F n ≅ c.back n ≫ c.point n :=
    (α_ _ _ _).symm ≪≫ whiskerRightIso (hy n).some _
  have h (n : c.index) : (∑ m, c.sec m ≫ (e m).inv ≫ y ◁ biproduct.ι F m) ≫ y ◁ biproduct.π F n =
      c.sec n ≫ (e n).inv := by
    rw [Preadditive.sum_comp, Finset.sum_eq_single n (fun m _ hm => ?_) (by simp)]
    · simp [← Bicategory.whiskerLeft_comp]
    · simp [← Bicategory.whiskerLeft_comp, biproduct.ι_π_ne _ hm, whiskerLeft_zero']
  refine ⟨⨁ F, y, ⟨⟨∑ n, c.sec n ≫ (e n).inv ≫ y ◁ biproduct.ι F n,
    ∑ n, y ◁ biproduct.π F n ≫ (e n).hom ≫ c.ret n, ?_⟩⟩⟩
  rw [Preadditive.comp_sum, ← hc]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [reassoc_of% (h n), Iso.inv_hom_id_assoc]

end ObjectCover

end FurtherProofs.EmergentFermions

end
