import Canon.ClassicalLanglands.ConnectionLineBundle
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Duality.BoxExtend
import Mathlib.Algebra.Category.Ring.Constructions

/-!
# Slices of functions on a product of affine opens

For affine opens `V` of `X` and `R` of `T` the functions on `V × R` are those on `V` tensor those
on `R` over the field. So a linear functional on the functions on `R` gives a map to the functions
on `V`, linear over them, and these slices jointly determine a function on `V × R`.

## Main definitions

* `ClassicalLanglands.productBox`: the product of two opens.
* `ClassicalLanglands.sliceSections`: the slice.

## Main results

* `ClassicalLanglands.eq_of_forall_sliceSections_eq`: slices determine the function.
* `ClassicalLanglands.exists_finset_sliceSections_eq_zero`: along a basis almost all vanish.
* `ClassicalLanglands.restrictSections_sliceSections`: they commute with restriction.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry
open MonoidalCategory CartesianMonoidalCategory

namespace ClassicalLanglands

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X T : Over (Spec (CommRingCat.of k))}

/-- The product of an open of `X` and one of `T`. -/
abbrev productBox (V : X.left.Opens) (R : T.left.Opens) : (X ⊗ T).left.Opens :=
  (fst X T).left ⁻¹ᵁ V ⊓ (snd X T).left ⁻¹ᵁ R

/-- Functions of `X` on a product. -/
abbrev boxFst (V : X.left.Opens) (R : T.left.Opens) :
    Γ(X.left, V) →+* Γ((X ⊗ T).left, productBox V R) :=
  pullSection (fst X T) inf_le_left

/-- Functions of `T` on a product. -/
abbrev boxSnd (V : X.left.Opens) (R : T.left.Opens) :
    Γ(T.left, R) →+* Γ((X ⊗ T).left, productBox V R) :=
  pullSection (snd X T) inf_le_right

/-- The two restrictions to the product agree on constants. -/
theorem boxFst_algebraMap (V : X.left.Opens) (R : T.left.Opens) (c : k) :
    boxFst V R (algebraMap k Γ(X.left, V) c) = boxSnd V R (algebraMap k Γ(T.left, R) c) :=
  (pullSection_algebraMap (fst X T) inf_le_left c).trans
    (pullSection_algebraMap (snd X T) inf_le_right c).symm

variable {V : X.left.Opens} (hV : IsAffineOpen V) {R : T.left.Opens} (hR : IsAffineOpen R)

include hV hR in
/-- **The functions on a product of affine opens are a tensor product.** -/
theorem isBaseChange_boxSnd :
    letI := (boxFst (T := T) V R).toAlgebra
    letI := ((boxFst (T := T) V R).comp (algebraMap k Γ(X.left, V))).toAlgebra
    haveI : IsScalarTower k Γ(X.left, V) Γ((X ⊗ T).left, productBox V R) :=
      IsScalarTower.of_algebraMap_eq' rfl
    ∀ g : Γ(T.left, R) →ₗ[k] Γ((X ⊗ T).left, productBox V R), (∀ r, g r = boxSnd V R r) →
      IsBaseChange Γ(X.left, V) g := by
  let := (boxFst (T := T) V R).toAlgebra
  let := (boxSnd (X := X) V R).toAlgebra
  let := ((boxFst (T := T) V R).comp (algebraMap k Γ(X.left, V))).toAlgebra
  have : IsScalarTower k Γ(X.left, V) Γ((X ⊗ T).left, productBox V R) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower k Γ(T.left, R) Γ((X ⊗ T).left, productBox V R) :=
    IsScalarTower.of_algebraMap_eq fun c => boxFst_algebraMap V R c
  have h : Algebra.IsPushout k Γ(X.left, V) Γ(T.left, R) Γ((X ⊗ T).left, productBox V R) :=
    CommRingCat.isPushout_iff_isPushout.1
      (DetCohomology.isPushout_box_constants (f := X.hom) (S := T) hV hR)
  intro g hg
  rw [show g = (IsScalarTower.toAlgHom k Γ(T.left, R) _).toLinearMap from LinearMap.ext hg]
  exact h.out

/-- The slice of a function on a product by a linear functional. -/
def sliceSections (l : Γ(T.left, R) →ₗ[k] k) :
    Γ((X ⊗ T).left, productBox V R) →+ Γ(X.left, V) :=
  letI := (boxFst (T := T) V R).toAlgebra
  letI := ((boxFst (T := T) V R).comp (algebraMap k Γ(X.left, V))).toAlgebra
  haveI : IsScalarTower k Γ(X.left, V) Γ((X ⊗ T).left, productBox V R) :=
    IsScalarTower.of_algebraMap_eq' rfl
  ((isBaseChange_boxSnd hV hR
    { toFun := boxSnd V R
      map_add' := map_add _
      map_smul' := fun c r => by
        rw [Algebra.smul_def, map_mul, ← boxFst_algebraMap, RingHom.id_apply, Algebra.smul_def]
        rfl } fun _ => rfl).lift ((Algebra.linearMap k Γ(X.left, V)).comp l)).toAddMonoidHom

/-- The slice is linear over the functions of `X`. -/
theorem sliceSections_boxFst_mul (l : Γ(T.left, R) →ₗ[k] k) (a : Γ(X.left, V))
    (z : Γ((X ⊗ T).left, productBox V R)) :
    sliceSections hV hR l (boxFst V R a * z) = a * sliceSections hV hR l z := by
  let := (boxFst (T := T) V R).toAlgebra
  let := ((boxFst (T := T) V R).comp (algebraMap k Γ(X.left, V))).toAlgebra
  have : IsScalarTower k Γ(X.left, V) Γ((X ⊗ T).left, productBox V R) :=
    IsScalarTower.of_algebraMap_eq' rfl
  exact map_smul (IsBaseChange.lift _ ((Algebra.linearMap k Γ(X.left, V)).comp l)) a z

/-- The slice of a function of `T`. -/
theorem sliceSections_boxSnd (l : Γ(T.left, R) →ₗ[k] k) (r : Γ(T.left, R)) :
    sliceSections hV hR l (boxSnd V R r) = algebraMap k Γ(X.left, V) (l r) := by
  let := (boxFst (T := T) V R).toAlgebra
  let := ((boxFst (T := T) V R).comp (algebraMap k Γ(X.left, V))).toAlgebra
  have : IsScalarTower k Γ(X.left, V) Γ((X ⊗ T).left, productBox V R) :=
    IsScalarTower.of_algebraMap_eq' rfl
  exact IsBaseChange.lift_eq _ _ r

include hV hR in
/-- Functions on the product are sums of products of functions of the factors. -/
theorem productBox_induction {motive : Γ((X ⊗ T).left, productBox V R) → Prop} (zero : motive 0)
    (mul : ∀ a r, motive (boxFst V R a * boxSnd V R r))
    (add : ∀ z z', motive z → motive z' → motive (z + z'))
    (z : Γ((X ⊗ T).left, productBox V R)) : motive z := by
  let := (boxFst (T := T) V R).toAlgebra
  let := ((boxFst (T := T) V R).comp (algebraMap k Γ(X.left, V))).toAlgebra
  have : IsScalarTower k Γ(X.left, V) Γ((X ⊗ T).left, productBox V R) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have h := isBaseChange_boxSnd hV hR
    { toFun := boxSnd V R
      map_add' := map_add _
      map_smul' := fun c r => by
        rw [Algebra.smul_def, map_mul, ← boxFst_algebraMap, RingHom.id_apply, Algebra.smul_def]
        rfl } fun _ => rfl
  obtain ⟨w, rfl⟩ := h.equiv.surjective z
  induction w using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero
  | tmul a r => rw [h.equiv_tmul]; exact mul a r
  | add w w' hw hw' => rw [map_add]; exact add _ _ hw hw'

variable {ι : Type*} (e : Module.Basis ι k Γ(T.left, R))

/-- A function on the product has finitely many non-zero slices along a basis. -/
theorem exists_finset_sliceSections_eq_zero (z : Γ((X ⊗ T).left, productBox V R)) :
    ∃ s : Finset ι, ∀ i ∉ s, sliceSections hV hR (e.coord i) z = 0 := by
  classical
  induction z using productBox_induction hV hR with
  | zero => exact ⟨∅, fun i _ => map_zero _⟩
  | mul a r =>
    refine ⟨(e.repr r).support, fun i hi => ?_⟩
    rw [sliceSections_boxFst_mul, sliceSections_boxSnd, e.coord_apply,
      Finsupp.notMem_support_iff.1 hi, map_zero, mul_zero]
  | add z z' hz hz' =>
    obtain ⟨s, hs⟩ := hz
    obtain ⟨s', hs'⟩ := hz'
    refine ⟨s ∪ s', fun i hi => ?_⟩
    rw [Finset.mem_union, not_or] at hi
    rw [map_add, hs i hi.1, hs' i hi.2, add_zero]

/-- **The slices along a basis determine a function on the product.** -/
theorem eq_of_forall_sliceSections_eq {z z' : Γ((X ⊗ T).left, productBox V R)}
    (h : ∀ i, sliceSections hV hR (e.coord i) z = sliceSections hV hR (e.coord i) z') :
    z = z' := by
  classical
  have key : ∀ z : Γ((X ⊗ T).left, productBox V R), ∃ s : Finset ι, ∀ t, s ⊆ t →
      z = ∑ i ∈ t, boxFst V R (sliceSections hV hR (e.coord i) z) * boxSnd V R (e i) := by
    intro z
    induction z using productBox_induction hV hR with
    | zero => exact ⟨∅, fun t _ => by simp only [map_zero, zero_mul, Finset.sum_const_zero]⟩
    | mul a r =>
      refine ⟨(e.repr r).support, fun t ht => ?_⟩
      simp only [sliceSections_boxFst_mul, sliceSections_boxSnd, map_mul, boxFst_algebraMap,
        mul_assoc, ← Finset.mul_sum]
      congr 1
      simp only [← map_mul, ← map_sum, ← Algebra.smul_def]
      refine congrArg _ ?_
      refine (e.linearCombination_repr r).symm.trans ?_
      rw [Finsupp.linearCombination_apply]
      exact Finsupp.sum_of_support_subset _ ht _ fun i _ => zero_smul _ _
    | add z z' hz hz' =>
      obtain ⟨s, hs⟩ := hz
      obtain ⟨s', hs'⟩ := hz'
      refine ⟨s ∪ s', fun t ht => ?_⟩
      simp only [map_add, add_mul, Finset.sum_add_distrib]
      rw [← hs t (Finset.subset_union_left.trans ht), ← hs' t (Finset.subset_union_right.trans ht)]
  obtain ⟨s, hs⟩ := key z
  obtain ⟨s', hs'⟩ := key z'
  rw [hs (s ∪ s') Finset.subset_union_left, hs' (s ∪ s') Finset.subset_union_right]
  simp only [h]

/-- The slices commute with restriction in `X`. -/
theorem restrictSections_sliceSections {V' : X.left.Opens} (hV' : IsAffineOpen V') (h : V' ≤ V)
    (l : Γ(T.left, R) →ₗ[k] k) (z : Γ((X ⊗ T).left, productBox V R)) :
    restrictSections X h (sliceSections hV hR l z) =
      sliceSections hV' hR l (restrictSections (X ⊗ T)
        (show productBox V' R ≤ productBox V R from fun _ hz => ⟨h hz.1, hz.2⟩) z) := by
  induction z using productBox_induction hV hR with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | mul a r =>
    have e₁ : restrictSections (X ⊗ T)
        (show productBox V' R ≤ productBox V R from fun _ hz => ⟨h hz.1, hz.2⟩) (boxFst V R a) =
        boxFst V' R (restrictSections X h a) :=
      (ConcreteCategory.congr_hom (Scheme.Hom.appLE_map _ _ _) a).trans
        (ConcreteCategory.congr_hom (Scheme.Hom.map_appLE _ _ (homOfLE h).op) a).symm
    have e₂ : restrictSections (X ⊗ T)
        (show productBox V' R ≤ productBox V R from fun _ hz => ⟨h hz.1, hz.2⟩) (boxSnd V R r) =
        boxSnd V' R r :=
      ConcreteCategory.congr_hom (Scheme.Hom.appLE_map _ _ _) r
    simp only [map_mul, e₁, e₂, sliceSections_boxFst_mul, sliceSections_boxSnd,
      AlgHom.commutes]
  | add z z' hz hz' => simp only [map_add, hz, hz']

end ClassicalLanglands

end
