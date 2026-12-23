import Canon.Other.Proofs.Lemmas.Category.FusionBases.Symbols
import Canon.Published3.FusionCategory.SplittingBases

/-!
# Bases of the fusion spaces

`Canon.FusionBases` and the official `Published3.SplittingBases` both are dual bases of the fusion
spaces of simple objects, without multiplicities and normalised at the unit.  For a finite set of
labels the former are the official ones whose objects split the category, and the trees and the
inverse F-symbols of the two agree.  The official notion has finitely many labels and a bilinear
tensor product, as all fusion categories have, and its objects need not split the category.

## Main definitions and results

* `Published3.Links.FusionBases.equiv`: the bijection.
* `Published3.Links.FusionBases.leftSplittingTree_official`,
  `Published3.Links.FusionBases.rightSplittingTree_official`,
  `Published3.Links.FusionBases.leftFusionTree_official`,
  `Published3.Links.FusionBases.rightFusionTree_official`: the trees.
* `Published3.Links.FusionBases.fSymbol_official`,
  `Published3.Links.FusionBases.fSymbolInv_official`: the F-symbols and their inverses.
-/

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace Published3.Links.FusionBases

universe v u w

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {L : Type w} {fusion : L → L → Finset L} {unit : L}

section Unit

variable (B : Canon.FusionBases k C fusion unit)

/-- A projection to an object that is not a summand is zero. -/
theorem proj_eq_zero {x y z : L} (hz : z ∉ fusion x y) : B.proj x y z = 0 := by
  rw [← Category.id_comp (B.proj x y z), ← B.total x y, Preadditive.sum_comp]
  refine Finset.sum_eq_zero fun z' hz' => ?_
  rw [Category.assoc, B.incl_proj_of_ne x y (fun e => hz (by rwa [← e])), comp_zero]

/-- The inclusion of `x` into the product of the unit with `x` undoes the unit isomorphism. -/
theorem incl_unit_left_eq (x : L) :
    B.incl unit x x = (λ_ (B.obj x)).inv ≫ B.unitIso.inv ▷ B.obj x := by
  have h := B.incl_unit_left x
  rw [← cancel_mono (B.unitIso.hom ▷ B.obj x ≫ (λ_ (B.obj x)).hom), h]
  simp

/-- The inclusion of `x` into the product of `x` with the unit undoes the unit isomorphism. -/
theorem incl_unit_right_eq (x : L) :
    B.incl x unit x = (ρ_ (B.obj x)).inv ≫ B.obj x ◁ B.unitIso.inv := by
  have h := B.incl_unit_right x
  rw [← cancel_mono (B.obj x ◁ B.unitIso.hom ≫ (ρ_ (B.obj x)).hom), h]
  simp

include B in
/-- The product of the unit with `x` has the only summand `x`. -/
theorem mem_fusion_unit_left (x z : L) : z ∈ fusion unit x ↔ x = z := by
  constructor
  · intro hz
    by_contra hne
    refine B.isSplittingFamily.id_ne_zero z ?_
    have h0 : B.incl unit x z ≫ B.unitIso.hom ▷ B.obj x ≫ (λ_ (B.obj x)).hom = 0 :=
      B.isSplittingFamily.eq_zero z x (Ne.symm hne) _
    have h1 : B.incl unit x z = 0 := by
      rw [← cancel_mono (B.unitIso.hom ▷ B.obj x ≫ (λ_ (B.obj x)).hom), h0, zero_comp]
    rw [← B.incl_proj unit x z hz, h1, zero_comp]
  · rintro rfl
    by_contra hz
    refine B.isSplittingFamily.id_ne_zero x ?_
    rw [← B.incl_unit_left x, B.incl_eq_zero hz, zero_comp]

include B in
/-- The product of `x` with the unit has the only summand `x`. -/
theorem mem_fusion_unit_right (x z : L) : z ∈ fusion x unit ↔ x = z := by
  constructor
  · intro hz
    by_contra hne
    refine B.isSplittingFamily.id_ne_zero z ?_
    have h0 : B.incl x unit z ≫ B.obj x ◁ B.unitIso.hom ≫ (ρ_ (B.obj x)).hom = 0 :=
      B.isSplittingFamily.eq_zero z x (Ne.symm hne) _
    have h1 : B.incl x unit z = 0 := by
      rw [← cancel_mono (B.obj x ◁ B.unitIso.hom ≫ (ρ_ (B.obj x)).hom), h0, zero_comp]
    rw [← B.incl_proj x unit z hz, h1, zero_comp]
  · rintro rfl
    by_contra hz
    refine B.isSplittingFamily.id_ne_zero x ?_
    rw [← B.incl_unit_right x, B.incl_eq_zero hz, zero_comp]

end Unit

variable [MonoidalPreadditive C] [MonoidalLinear k C] [Fintype L]

/-- The official splitting bases with the same objects and the same basis vectors. -/
def official (B : Canon.FusionBases k C fusion unit) :
    SplittingBases k C (fun x y z => z ∈ fusion x y) unit where
  X := B.obj
  v := B.incl
  w := B.proj
  coeff _ f := B.isSplittingFamily.coeff f
  v_eq_zero _ _ _ h := B.incl_eq_zero h
  w_eq_zero _ _ _ h := proj_eq_zero B h
  v_w := B.incl_proj
  sum_w_v x y := by
    rw [← B.total x y]
    refine (Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_).symm
    rw [proj_eq_zero B hz, zero_comp]
  hom_eq_zero := B.isSplittingFamily.eq_zero
  eq_coeff_smul _ f := (B.isSplittingFamily.coeff_smul_id f).symm
  coeff_smul_id _ _ := B.isSplittingFamily.coeff_eq rfl
  unitIso := B.unitIso.symm
  isUnital :=
    { fusion_left := mem_fusion_unit_left B
      fusion_right := mem_fusion_unit_right B
      v_left := incl_unit_left_eq B
      v_right := incl_unit_right_eq B }

/-- Official splitting bases whose objects split the category, as bases of the fusion spaces in the
sense of the proofs. -/
def ofOfficial (B : SplittingBases k C (fun x y z => z ∈ fusion x y) unit)
    (h : Canon.IsSplittingFamily k B.X) : Canon.FusionBases k C fusion unit where
  obj := B.X
  incl := B.v
  proj := B.w
  isSplittingFamily := h
  incl_proj := B.v_w
  total x y := by
    rw [← B.sum_w_v x y]
    refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
    rw [B.w_eq_zero x y z hz, zero_comp]
  unitIso := B.unitIso.symm
  incl_unit_left x := by
    rw [B.isUnital.v_left]
    simp [← comp_whiskerRight_assoc]
  incl_unit_right x := by
    rw [B.isUnital.v_right]
    simp [← whiskerLeft_comp_assoc]

/-- **The bases.**  For finitely many labels, the bases of the fusion spaces in the sense of the
proofs are the official splitting bases whose objects split the category. -/
def equiv : Canon.FusionBases k C fusion unit ≃
    {B : SplittingBases k C (fun x y z => z ∈ fusion x y) unit //
      Canon.IsSplittingFamily k B.X} where
  toFun B := ⟨official B, B.isSplittingFamily⟩
  invFun B := ofOfficial B.1 B.2
  left_inv _ := rfl
  right_inv B := by
    obtain ⟨⟨⟨X, v, w, coeff, h1, h2, h3, h4, h5, h6, h7⟩, i, hi⟩, h⟩ := B
    have h' : Canon.IsSplittingFamily k X := h
    have hc : coeff = fun _ f => h'.coeff f := by
      funext s f
      exact (h'.coeff_eq (h6 s f)).symm
    subst hc
    rfl

variable (B : Canon.FusionBases k C fusion unit)

/-- **The left splitting trees** agree. -/
theorem leftSplittingTree_official (x y z w p : L) :
    (official B).leftSplittingTree x y z w p = B.inclLeft x y z w p := rfl

/-- **The right splitting trees** agree. -/
theorem rightSplittingTree_official (x y z w q : L) :
    (official B).rightSplittingTree x y z w q = B.inclRight x y z w q := rfl

/-- **The left fusion trees** agree. -/
theorem leftFusionTree_official (x y z w p : L) :
    (official B).leftFusionTree x y z w p = B.projLeft x y z w p := rfl

/-- **The right fusion trees** agree. -/
theorem rightFusionTree_official (x y z w q : L) :
    (official B).rightFusionTree x y z w q = B.projRight x y z w q := rfl

/-- **The F-symbols** agree. -/
theorem fSymbol_official (x y z w p q : L) :
    (official B).fSymbol x y z w p q = B.symbol x y z w p q := by
  rw [Canon.FusionBases.symbol]
  split_ifs with h
  · exact congrArg _ (Category.assoc _ _ _).symm
  · by_contra hne
    obtain ⟨-, -, hq, hw⟩ := (official B).toRealization.fSymbol_supported _ _ _ _ _ _ hne
    exact h ⟨hq, hw⟩

/-- **The inverse F-symbols** agree. -/
theorem fSymbolInv_official (x y z w q p : L) :
    (official B).fSymbolInv x y z w q p = B.symbolInv x y z w q p :=
  congrArg _ (Category.assoc _ _ _).symm

end Published3.Links.FusionBases
