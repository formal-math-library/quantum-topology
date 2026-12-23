/-
The Drinfeld double of the algebra of a finite group: its Drinfeld element is a ribbon element,
and the monodromy does not commute with the R-matrix when the group is not commutative.
-/
import Canon.Lemmas.Hopf.AntipodeInvolutive
import Canon.Lemmas.Hopf.DoubleInduction
import Canon.Lemmas.Hopf.DoubleGroupLike
import Canon.Lemmas.Hopf.DoubleRMatrix
import Canon.Lemmas.Hopf.Drinfeld
import Canon.Lemmas.Hopf.Ribbon

/-!
# The double of a finite group is a ribbon Hopf algebra

Let `G` be a finite group and `k` a field. In the Drinfeld double of the group algebra `k[G]`,
with `δ_x` the linear form that reads the coefficient of `x`, the canonical R-matrix is
`R = ∑ (1 ⊗ g) ⊗ (δ_g ⊗ 1)` and its Drinfeld element is `u = ∑ (δ_{g⁻¹} ⊗ 1) (1 ⊗ g)`.

## Main results

* `Hopf.DrinfeldDouble.drinfeldElement_rMatrix_eq_sum`: the Drinfeld element of the double of
  any finite-dimensional Hopf algebra, in a basis.
* `Hopf.DrinfeldDouble.antipode_antipode_of_involutory`: if the square of the antipode of `H` is
  the identity, so is the square of the antipode of its double.
* `Hopf.DrinfeldDouble.inr_single_mul_inl_groupForm`: the commutation relation
  `(1 ⊗ x) (δ_y ⊗ 1) = (δ_{x y x⁻¹} ⊗ 1) (1 ⊗ x)` of the double of a group algebra.
* `Hopf.DrinfeldDouble.drinfeldElement_rMatrix_group_mul`,
  `Hopf.DrinfeldDouble.antipode_drinfeldElement_rMatrix_group`: `u` is central and fixed by the
  antipode.
* `Hopf.DrinfeldDouble.isRibbonElement_drinfeldElement_rMatrix_group`: `u` is a ribbon element.
* `Hopf.DrinfeldDouble.comm_rMatrix_mul_rMatrix_ne_group`: `R₂₁ R ≠ R R₂₁` when two elements of
  the group do not commute.
* `Hopf.DrinfeldDouble.comul_drinfeldElement_mul_ne_group`: then `Δ(u) (R R₂₁) ≠ u ⊗ u`, while
  `Δ(u) (R₂₁ R) = u ⊗ u`.
-/

open TensorProduct

namespace Hopf

namespace DrinfeldDouble

section General

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- The Drinfeld element of the canonical R-matrix of the Drinfeld double, in a basis `eᵢ` of `H`
with coordinate forms `eⁱ`: `u = ∑ (eⁱ ∘ S⁻¹ ⊗ 1) (1 ⊗ eᵢ)`. -/
theorem drinfeldElement_rMatrix_eq_sum {ι : Type*} [Fintype ι] (b : Module.Basis ι k H) :
    drinfeldElement k (rMatrix k H) =
      ∑ i, inl k H ((Dual.linearEquiv k H).symm (b.coord i ∘ₗ antipodeInv k H)) *
        inr k H (b i) := by
  rw [drinfeldElement, rMatrix_eq_sum k H b]
  simp only [map_sum, LinearMap.lTensor_tmul, TensorProduct.comm_tmul, LinearMap.mul'_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [antipode_def, antipode_inl]
  rfl

/-- If the square of the antipode of `H` is the identity, so is the square of the antipode of
the Drinfeld double. -/
theorem antipode_antipode_of_involutory
    (hS : ∀ h : H, HopfAlgebra.antipode k (HopfAlgebra.antipode k h) = h)
    (z : DrinfeldDouble k H) : HopfAlgebra.antipode k (HopfAlgebra.antipode k z) = z := by
  have hT : ∀ h : H, antipodeInv k H h = HopfAlgebra.antipode k h := fun h => by
    conv_lhs => rw [← hS h]
    exact antipodeInv_antipode k H _
  have hTT : ∀ f : Dual k H,
      dualPrecomp k (antipodeInv k H) (dualPrecomp k (antipodeInv k H) f) = f := fun f => by
    refine Dual.ext fun y => ?_
    rw [dualPrecomp_apply, dualPrecomp_apply, hT, hT, hS]
  refine induction_inl_mul_inr k H (p := fun z => HopfAlgebra.antipode k
    (HopfAlgebra.antipode k z) = z) ?_ ?_ ?_ z
  · rw [map_zero, map_zero]
  · intro x y hx hy
    rw [map_add, map_add, hx, hy]
  · intro f h
    rw [HopfAlgebra.antipode_mul_antidistrib, HopfAlgebra.antipode_mul_antidistrib, antipode_def,
      antipode_inl, antipode_inl, antipode_inr, antipode_inr, hTT, hS]

end General

section Group

variable (k G : Type*) [Field k] [Group G] [Fintype G] [DecidableEq G]

/-- The linear form on the algebra of the group `G` that reads the coefficient of `x`. -/
noncomputable def groupForm (x : G) : Dual k (MonoidAlgebra k G) :=
  (Dual.linearEquiv k (MonoidAlgebra k G)).symm ((MonoidAlgebra.basis G k).coord x)

omit [Group G] [Fintype G] in
/-- The value of the coefficient form of `x` on a group element. -/
theorem groupForm_single (x g : G) :
    groupForm k G x (MonoidAlgebra.single g 1) = if g = x then 1 else 0 := by
  rw [groupForm, Dual.linearEquiv_symm_apply, ← MonoidAlgebra.basis_apply, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply]

omit [Group G] [Fintype G] [DecidableEq G] in
variable {k G} in
/-- Two linear forms on a group algebra that agree on the group elements are equal. -/
theorem dual_ext_single {f f' : Dual k (MonoidAlgebra k G)}
    (h : ∀ x : G, f (MonoidAlgebra.single x 1) = f' (MonoidAlgebra.single x 1)) : f = f' :=
  (Dual.linearEquiv k (MonoidAlgebra k G)).injective ((MonoidAlgebra.basis G k).ext h)

/-- Composition with the inverse of the antipode sends the coefficient form of `x` to that of
`x⁻¹`. -/
theorem coord_comp_antipodeInv (x : G) :
    (Dual.linearEquiv k (MonoidAlgebra k G)).symm
        ((MonoidAlgebra.basis G k).coord x ∘ₗ antipodeInv k (MonoidAlgebra k G)) =
      groupForm k G x⁻¹ := by
  refine dual_ext_single fun g => ?_
  rw [groupForm_single, Dual.linearEquiv_symm_apply, LinearMap.comp_apply,
    antipodeInv_single_one (antipodeInv_antipode k (MonoidAlgebra k G)),
    ← MonoidAlgebra.basis_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply]
  simp only [inv_eq_iff_eq_inv]

/-- The Drinfeld element of the double of a group algebra: `u = ∑ (δ_{g⁻¹} ⊗ 1) (1 ⊗ g)`, the
sum over the group, where `δ_x` reads the coefficient of `x`. -/
theorem drinfeldElement_rMatrix_group :
    drinfeldElement k (rMatrix k (MonoidAlgebra k G)) =
      ∑ g : G, inl k (MonoidAlgebra k G) (groupForm k G g⁻¹) *
        inr k (MonoidAlgebra k G) (MonoidAlgebra.single g 1) := by
  rw [drinfeldElement_rMatrix_eq_sum k (MonoidAlgebra k G) (MonoidAlgebra.basis G k)]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [coord_comp_antipodeInv, MonoidAlgebra.basis_apply]

omit [Fintype G] in
/-- Conjugation by a group element sends the coefficient form of `y` to that of `x y x⁻¹`. -/
theorem translate_groupForm (x y : G) :
    Hopf.translate k (MonoidAlgebra.single x⁻¹ (1 : k)) (MonoidAlgebra.single x 1)
        (groupForm k G y) = groupForm k G (x * y * x⁻¹) := by
  refine dual_ext_single fun g => ?_
  rw [translate_single_apply_single, groupForm_single, groupForm_single]
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro rfl
    group
  · rintro rfl
    group

/-- The commutation relation of the double of a group algebra:
`(1 ⊗ x) (δ_y ⊗ 1) = (δ_{x y x⁻¹} ⊗ 1) (1 ⊗ x)`. -/
theorem inr_single_mul_inl_groupForm (x y : G) :
    inr k (MonoidAlgebra k G) (MonoidAlgebra.single x 1) *
        inl k (MonoidAlgebra k G) (groupForm k G y) =
      inl k (MonoidAlgebra k G) (groupForm k G (x * y * x⁻¹)) *
        inr k (MonoidAlgebra k G) (MonoidAlgebra.single x 1) := by
  rw [inr_mul_inl_of_isGroupLikeElem k (MonoidAlgebra k G)
    (MonoidAlgebra.isGroupLikeElem_single_one x), MonoidAlgebra.antipode_single,
    HopfAlgebra.antipode_one, translate_groupForm]

/-- Composition with the inverse of the antipode sends the coefficient form of `x` to that of
`x⁻¹`. -/
theorem dualPrecomp_antipodeInv_groupForm (x : G) :
    dualPrecomp k (antipodeInv k (MonoidAlgebra k G)) (groupForm k G x) = groupForm k G x⁻¹ := by
  refine dual_ext_single fun g => ?_
  rw [dualPrecomp_apply, antipodeInv_single_one (antipodeInv_antipode k (MonoidAlgebra k G)),
    groupForm_single, groupForm_single]
  simp only [inv_eq_iff_eq_inv]

omit [DecidableEq G] in
/-- The Drinfeld element of the double of a group algebra is central. -/
theorem drinfeldElement_rMatrix_group_mul (x : DrinfeldDouble k (MonoidAlgebra k G)) :
    drinfeldElement k (rMatrix k (MonoidAlgebra k G)) * x =
      x * drinfeldElement k (rMatrix k (MonoidAlgebra k G)) := by
  have h :=
    (isUniversalRMatrix_rMatrix k (MonoidAlgebra k G)).antipode_antipode_mul_drinfeldElement x
  rw [antipode_antipode_of_involutory k (MonoidAlgebra k G)
    (fun h => antipode_antipode_of_cocomm h) x] at h
  exact h.symm

/-- The Drinfeld element of the double of a group algebra is fixed by the antipode. -/
theorem antipode_drinfeldElement_rMatrix_group :
    HopfAlgebra.antipode k (drinfeldElement k (rMatrix k (MonoidAlgebra k G))) =
      drinfeldElement k (rMatrix k (MonoidAlgebra k G)) := by
  have h : ∀ g : G, HopfAlgebra.antipode k (inl k (MonoidAlgebra k G) (groupForm k G g⁻¹) *
      inr k (MonoidAlgebra k G) (MonoidAlgebra.single g 1)) =
      inl k (MonoidAlgebra k G) (groupForm k G g⁻¹⁻¹) *
        inr k (MonoidAlgebra k G) (MonoidAlgebra.single g⁻¹ 1) := fun g => by
    rw [HopfAlgebra.antipode_mul_antidistrib, antipode_def, antipode_inl, antipode_inr,
      dualPrecomp_antipodeInv_groupForm, MonoidAlgebra.antipode_single, HopfAlgebra.antipode_one,
      inr_single_mul_inl_groupForm]
    simp
  rw [drinfeldElement_rMatrix_group, map_sum]
  simp only [h]
  exact Equiv.sum_comp (Equiv.inv G) fun g => inl k (MonoidAlgebra k G) (groupForm k G g⁻¹) *
    inr k (MonoidAlgebra k G) (MonoidAlgebra.single g 1)

/-- The double of the algebra of a finite group is a ribbon Hopf algebra: the Drinfeld element
of its canonical R-matrix is a ribbon element. -/
theorem isRibbonElement_drinfeldElement_rMatrix_group :
    IsRibbonElement k (rMatrix k (MonoidAlgebra k G))
      (drinfeldElement k (rMatrix k (MonoidAlgebra k G))) :=
  (isUniversalRMatrix_rMatrix k (MonoidAlgebra k G)).isRibbonElement_drinfeldElement
    (drinfeldElement_rMatrix_group_mul k G) (antipode_drinfeldElement_rMatrix_group k G)

omit [DecidableEq G] in
/-- The canonical R-matrix of the double of a group algebra: `R = ∑ (1 ⊗ g) ⊗ (δ_g ⊗ 1)`. -/
theorem rMatrix_group :
    rMatrix k (MonoidAlgebra k G) =
      ∑ g : G, inr k (MonoidAlgebra k G) (MonoidAlgebra.single g 1) ⊗ₜ[k]
        inl k (MonoidAlgebra k G) (groupForm k G g) := by
  rw [rMatrix_eq_sum k (MonoidAlgebra k G) (MonoidAlgebra.basis G k)]
  rfl

/-- The monodromy `R₂₁ R` of the double of a group algebra:
`∑ (δ_g ⊗ h) ⊗ (δ_{g h g⁻¹} ⊗ g)`, the sum over all `g`, `h` in the group. -/
theorem comm_rMatrix_mul_rMatrix_group :
    TensorProduct.comm k _ _ (rMatrix k (MonoidAlgebra k G)) * rMatrix k (MonoidAlgebra k G) =
      ∑ g : G, ∑ h : G,
        (inl k (MonoidAlgebra k G) (groupForm k G g) *
          inr k (MonoidAlgebra k G) (MonoidAlgebra.single h 1)) ⊗ₜ[k]
        (inl k (MonoidAlgebra k G) (groupForm k G (g * h * g⁻¹)) *
          inr k (MonoidAlgebra k G) (MonoidAlgebra.single g 1)) := by
  rw [rMatrix_group, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [TensorProduct.comm_tmul, Algebra.TensorProduct.tmul_mul_tmul, inr_single_mul_inl_groupForm]

/-- The product `R R₂₁` in the double of a group algebra:
`∑ (δ_{g h g⁻¹} ⊗ g) ⊗ (δ_g ⊗ h)`, the sum over all `g`, `h` in the group. -/
theorem rMatrix_mul_comm_rMatrix_group :
    rMatrix k (MonoidAlgebra k G) * TensorProduct.comm k _ _ (rMatrix k (MonoidAlgebra k G)) =
      ∑ g : G, ∑ h : G,
        (inl k (MonoidAlgebra k G) (groupForm k G (g * h * g⁻¹)) *
          inr k (MonoidAlgebra k G) (MonoidAlgebra.single g 1)) ⊗ₜ[k]
        (inl k (MonoidAlgebra k G) (groupForm k G g) *
          inr k (MonoidAlgebra k G) (MonoidAlgebra.single h 1)) := by
  rw [rMatrix_group, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [TensorProduct.comm_tmul, Algebra.TensorProduct.tmul_mul_tmul, inr_single_mul_inl_groupForm]

/-- The linear form on the double of a group algebra that reads the coefficient of `δ_x ⊗ y`:
it sends `f ⊗ h` to `f x` times the coefficient of `y` in `h`. -/
noncomputable def groupCoeff (x y : G) : DrinfeldDouble.Carrier k (MonoidAlgebra k G) →ₗ[k] k :=
  LinearMap.mul' k k ∘ₗ
    TensorProduct.map
      (LinearMap.applyₗ (MonoidAlgebra.single x (1 : k)) ∘ₗ
        (Dual.linearEquiv k (MonoidAlgebra k G)).toLinearMap)
      ((MonoidAlgebra.basis G k).coord y)

/-- The coefficient of `δ_x ⊗ y` in `δ_g ⊗ h`. -/
theorem groupCoeff_inl_mul_inr (x y g h : G) :
    groupCoeff k G x y (inl k (MonoidAlgebra k G) (groupForm k G g) *
      inr k (MonoidAlgebra k G) (MonoidAlgebra.single h 1)) =
      (if x = g then 1 else 0) * (if h = y then 1 else 0) := by
  rw [inl_mul_inr]
  change (LinearMap.mul' k k) (TensorProduct.map _ _
    (groupForm k G g ⊗ₜ[k] MonoidAlgebra.single h (1 : k))) = _
  rw [TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.comp_apply,
    LinearMap.applyₗ_apply_apply, LinearEquiv.coe_coe, Dual.linearEquiv_apply, groupForm_single,
    ← MonoidAlgebra.basis_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply]

/-- In the double of the algebra of a group with two elements that do not commute, the
monodromy `R₂₁ R` differs from `R R₂₁`. -/
theorem comm_rMatrix_mul_rMatrix_ne_group {s t : G} (hst : s * t ≠ t * s) :
    TensorProduct.comm k _ _ (rMatrix k (MonoidAlgebra k G)) * rMatrix k (MonoidAlgebra k G) ≠
      rMatrix k (MonoidAlgebra k G) *
        TensorProduct.comm k _ _ (rMatrix k (MonoidAlgebra k G)) := by
  intro h
  have h' := congrArg (LinearMap.mul' k k ∘ₗ
    TensorProduct.map (groupCoeff k G s t) (groupCoeff k G (s * t * s⁻¹) s)) h
  rw [comm_rMatrix_mul_rMatrix_group, rMatrix_mul_comm_rMatrix_group] at h'
  simp only [map_sum, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
    groupCoeff_inl_mul_inr] at h'
  simp at h'
  rw [if_neg fun e => hst (mul_inv_eq_iff_eq_mul.mp e)] at h'
  exact one_ne_zero h'

/-- In the double of the algebra of a group with two elements that do not commute, the ribbon
element `u` does not satisfy `Δ(u) (R R₂₁) = u ⊗ u`: the order of the two factors in the
monodromy `R₂₁ R` of the ribbon condition matters. -/
theorem comul_drinfeldElement_mul_ne_group {s t : G} (hst : s * t ≠ t * s) :
    Coalgebra.comul (R := k) (drinfeldElement k (rMatrix k (MonoidAlgebra k G))) *
        (rMatrix k (MonoidAlgebra k G) *
          TensorProduct.comm k _ _ (rMatrix k (MonoidAlgebra k G))) ≠
      drinfeldElement k (rMatrix k (MonoidAlgebra k G)) ⊗ₜ[k]
        drinfeldElement k (rMatrix k (MonoidAlgebra k G)) := by
  intro h
  have hv := isRibbonElement_drinfeldElement_rMatrix_group k G
  have hu : IsUnit (Coalgebra.comul (R := k)
      (drinfeldElement k (rMatrix k (MonoidAlgebra k G)))) :=
    hv.isUnit_ribbon.map (Bialgebra.comulAlgHom k (DrinfeldDouble k (MonoidAlgebra k G)))
  exact comm_rMatrix_mul_rMatrix_ne_group k G hst (hu.mul_left_cancel (hv.comul_mul.trans h.symm))

end Group

end DrinfeldDouble

end Hopf
