/-
The elements of the spin group as products of reflections.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.SpinConjugation
import Canon.Lemmas.Manifold.StandardFrame
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation

/-!
# The spin group and reflections

The product `u w` of two unit vectors of a real inner product space `V` acts on `V` as the product
of the reflections in the hyperplanes orthogonal to `u` and to `w`.  So the elements of the spin
group act by isometries of determinant `1`, and by the Cartan–Dieudonné theorem every isometry of
determinant `1` arises.

## Main definitions

* `FurtherNotions.SpinReduction.unitProduct`: the product of two unit vectors, in the spin group.

## Main statements

* `FurtherNotions.SpinReduction.induction_spin`: the elements `-1` and `u w` generate the spin group.
* `FurtherNotions.SpinReduction.spinAd_unitProduct`: the product `u w` acts as two reflections.
* `FurtherNotions.SpinReduction.det_spinAd_eq_one`, `exists_spinAd_eq_isometry`: the elements of the
  spin group act as the linear isometries of determinant `1`.
* `FurtherNotions.SpinReduction.involute_coe_spin`, `reverse_mul_coe_spin`: the elements of the spin
  group are even, and their inverses are their reverses.
-/

open InnerProductSpace CliffordAlgebra Module

noncomputable section

namespace FurtherNotions.SpinReduction

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The square of a unit vector is `-1`. -/
theorem ι_mul_self_of_mem_sphere (u : Metric.sphere (0 : V) 1) :
    ι (negNormSq V) u * ι (negNormSq V) u = -1 := by
  rw [HigherFusion.ι_mul_self_spinForm, mem_sphere_zero_iff_norm.1 u.2, one_pow, map_neg, map_one]

/-- The product `u w` of two unit vectors, as an element of the spin group. -/
def unitProduct (p : Metric.sphere (0 : V) 1 × Metric.sphere (0 : V) 1) : spin V :=
  ⟨⟨ι _ p.1.1 * ι _ p.2.1, ι _ p.2.1 * ι _ p.1.1, by
      rw [mul_assoc, ← mul_assoc (ι _ p.2.1), ι_mul_self_of_mem_sphere, neg_one_mul, mul_neg,
        ι_mul_self_of_mem_sphere, neg_neg], by
      rw [mul_assoc, ← mul_assoc (ι _ p.1.1), ι_mul_self_of_mem_sphere, neg_one_mul, mul_neg,
        ι_mul_self_of_mem_sphere, neg_neg]⟩,
    Subgroup.subset_closure (Or.inr ⟨p.1, p.2, mem_sphere_zero_iff_norm.1 p.1.2,
      mem_sphere_zero_iff_norm.1 p.2.2, rfl⟩)⟩

/-- The product of two unit vectors in the Clifford algebra. -/
theorem coe_unitProduct (p : Metric.sphere (0 : V) 1 × Metric.sphere (0 : V) 1) :
    ((unitProduct p : (CliffordAlgebra (negNormSq V))ˣ) : CliffordAlgebra (negNormSq V)) =
      ι _ p.1.1 * ι _ p.2.1 := rfl

/-- Every element of the spin group is a finite product of elements `-1` and `u w`, with `u` and
`w` unit vectors. -/
theorem induction_spin {P : spin V → Prop} (neg_one : P (spinNegOne V))
    (pair : ∀ p, P (unitProduct p)) (one : P 1) (mul : ∀ g h, P g → P h → P (g * h))
    (g : spin V) : P g := by
  obtain ⟨g, hg⟩ := g
  have gen : ∀ (s : (CliffordAlgebra (negNormSq V))ˣ)
      (hs : (s : CliffordAlgebra (negNormSq V)) = -1 ∨ ∃ u v : V, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
        (s : CliffordAlgebra (negNormSq V)) = ι _ u * ι _ v),
      P ⟨s, Subgroup.subset_closure hs⟩ ∧ P ⟨s⁻¹, inv_mem (Subgroup.subset_closure hs)⟩ := by
    intro s hs
    rcases id hs with h | ⟨u, w, hu, hw, h⟩
    · obtain rfl : s = -1 := Units.ext h
      exact ⟨neg_one, by convert neg_one using 2; exact inv_neg_one⟩
    · have hp := pair (⟨u, mem_sphere_zero_iff_norm.2 hu⟩, ⟨w, mem_sphere_zero_iff_norm.2 hw⟩)
      have hq := pair (⟨w, mem_sphere_zero_iff_norm.2 hw⟩, ⟨u, mem_sphere_zero_iff_norm.2 hu⟩)
      obtain rfl : s = (unitProduct (⟨u, mem_sphere_zero_iff_norm.2 hu⟩,
        ⟨w, mem_sphere_zero_iff_norm.2 hw⟩)).1 := Units.ext h
      exact ⟨hp, hq⟩
  induction hg using Subgroup.closure_induction'' with
  | mem s hs => exact (gen s hs).1
  | inv_mem s hs => exact (gen s hs).2
  | one => exact one
  | mul a b ha hb iha ihb => exact mul ⟨a, ha⟩ ⟨b, hb⟩ iha ihb

/-- The elements of the spin group are even. -/
theorem involute_coe_spin (x : spin V) :
    involute ((x : (CliffordAlgebra (negNormSq V))ˣ) : CliffordAlgebra (negNormSq V)) =
      ((x : (CliffordAlgebra (negNormSq V))ˣ) : CliffordAlgebra (negNormSq V)) := by
  induction x using induction_spin with
  | neg_one => simp [spinNegOne]
  | pair p => simp [coe_unitProduct]
  | one => simp
  | mul g h hg hh => rw [Subgroup.coe_mul, Units.val_mul, map_mul, hg, hh]

/-- The reverse of an element of the spin group is its inverse. -/
theorem reverse_mul_coe_spin (x : spin V) :
    reverse ((x : (CliffordAlgebra (negNormSq V))ˣ) : CliffordAlgebra (negNormSq V)) *
      ((x : (CliffordAlgebra (negNormSq V))ˣ) : CliffordAlgebra (negNormSq V)) = 1 := by
  induction x using induction_spin with
  | neg_one => simp [spinNegOne]
  | pair p =>
    rw [coe_unitProduct, reverse.map_mul, reverse_ι, reverse_ι]
    exact (unitProduct p).1.inv_mul
  | one => simp
  | mul g h hg hh =>
    rw [Subgroup.coe_mul, Units.val_mul, reverse.map_mul, mul_assoc,
      ← mul_assoc (reverse (g.1 : CliffordAlgebra (negNormSq V))), hg, one_mul, hh]

/-- The identity of the spin group acts trivially. -/
theorem spinAd_one_eq_id : spinAd (1 : spin V) = LinearMap.id :=
  LinearMap.ext fun v => HigherFusion.spinAd_apply_of_commute _ v (Commute.one_left _)

/-- The element `-1` of the spin group acts trivially. -/
theorem spinAd_spinNegOne_eq_id : spinAd (spinNegOne V) = LinearMap.id :=
  LinearMap.ext fun v => HigherFusion.spinAd_apply_of_commute _ v (by simp [spinNegOne])

/-- The reflection in the hyperplane orthogonal to a unit vector. -/
theorem reflection_of_mem_sphere (u : Metric.sphere (0 : V) 1) (v : V) :
    (ℝ ∙ (u : V))ᗮ.reflection v = v - (2 * inner ℝ (u : V) v) • (u : V) := by
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
    mem_sphere_zero_iff_norm.1 u.2]
  simp only [RCLike.ofReal_real_eq_id, id_eq, one_pow, div_one]
  module

/-- The product `u w` of two unit vectors acts as the product of the reflections in the hyperplanes
orthogonal to `u` and to `w`. -/
theorem spinAd_unitProduct (p : Metric.sphere (0 : V) 1 × Metric.sphere (0 : V) 1) (v : V) :
    spinAd (unitProduct p) v =
      (ℝ ∙ (p.1 : V))ᗮ.reflection ((ℝ ∙ (p.2 : V))ᗮ.reflection v) := by
  have key : ∀ (a : Metric.sphere (0 : V) 1) (b : V), ι (negNormSq V) a * ι _ b * ι _ (a : V) =
      ι _ ((ℝ ∙ (a : V))ᗮ.reflection b) := fun a b => by
    have hpol : QuadraticMap.polar (negNormSq V) a b = -(2 * inner ℝ (a : V) b) := by
      simp only [negNormSq, QuadraticMap.polar, neg_apply, LinearMap.BilinMap.toQuadraticMap_apply,
        innerₗ_apply_apply, inner_add_left, inner_add_right, real_inner_comm b (a : V)]
      ring
    have hnorm : negNormSq V a = -1 := by simp [negNormSq]
    rw [ι_mul_ι_mul_ι, hpol, hnorm, reflection_of_mem_sphere]
    congr 1
    module
  refine HigherFusion.ι_spinForm_injective ?_
  rw [HigherFusion.ι_spinAd_eq_conj, ← key, ← key]
  change ι _ p.1.1 * ι _ p.2.1 * ι _ v * (ι _ p.2.1 * ι _ p.1.1) = _
  simp only [mul_assoc]

/-- A product of reflections in hyperplanes is the action of an element of the spin group, or such
an action followed by one more reflection. -/
theorem exists_spinAd_eq_prod (l : List V) :
    (∃ x : spin V, ∀ v, (l.map fun a => (ℝ ∙ a)ᗮ.reflection).prod v = spinAd x v) ∨
      ∃ (x : spin V) (u : Metric.sphere (0 : V) 1), ∀ v,
        (l.map fun a => (ℝ ∙ a)ᗮ.reflection).prod v =
          (ℝ ∙ (u : V))ᗮ.reflection (spinAd x v) := by
  induction l with
  | nil => exact Or.inl ⟨1, fun v => by rw [spinAd_one_eq_id]; rfl⟩
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons]
    simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply]
    rcases eq_or_ne a 0 with rfl | ha
    · have hid : ∀ v : V, (ℝ ∙ (0 : V))ᗮ.reflection v = v := fun v =>
        Submodule.reflection_mem_subspace_eq_self (by simp)
      simpa only [hid] using ih
    · have hspan : (ℝ ∙ a) = ℝ ∙ (‖a‖⁻¹ • a) := (Submodule.span_singleton_smul_eq
        (IsUnit.mk0 _ (inv_ne_zero (norm_ne_zero_iff.2 ha))) a).symm
      let b : Metric.sphere (0 : V) 1 := ⟨‖a‖⁻¹ • a, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 ha)]⟩
      rw [show (ℝ ∙ a)ᗮ.reflection = (ℝ ∙ (b : V))ᗮ.reflection by simp only [hspan, b]]
      rcases ih with ⟨x, hx⟩ | ⟨x, u, hx⟩
      · exact Or.inr ⟨x, b, fun v => by rw [hx]⟩
      · exact Or.inl ⟨unitProduct (b, u) * x, fun v => by
          rw [HigherFusion.spinAd_mul_apply, spinAd_unitProduct, hx]⟩

variable [FiniteDimensional ℝ V]

/-- The reflection in the hyperplane orthogonal to a unit vector has determinant `-1`. -/
theorem det_reflection_of_mem_sphere (u : Metric.sphere (0 : V) 1) :
    LinearMap.det ((ℝ ∙ (u : V))ᗮ.reflection.toLinearEquiv : V →ₗ[ℝ] V) = -1 := by
  have h := Submodule.det_reflection (𝕜 := ℝ) (ℝ ∙ (u : V))ᗮ
  rwa [Submodule.orthogonal_orthogonal, finrank_span_singleton (ne_zero_of_mem_unit_sphere u),
    pow_one] at h

/-- The elements of the spin group act with determinant `1`. -/
theorem det_spinAd_eq_one (x : spin V) : LinearMap.det (spinAd x) = 1 := by
  induction x using induction_spin with
  | neg_one => rw [spinAd_spinNegOne_eq_id, LinearMap.det_id]
  | pair p =>
    rw [show spinAd (unitProduct p) = ((ℝ ∙ (p.1 : V))ᗮ.reflection.toLinearEquiv : V →ₗ[ℝ] V) ∘ₗ
        ((ℝ ∙ (p.2 : V))ᗮ.reflection.toLinearEquiv : V →ₗ[ℝ] V) from
      LinearMap.ext (spinAd_unitProduct p), LinearMap.det_comp, det_reflection_of_mem_sphere,
      det_reflection_of_mem_sphere, neg_mul_neg, one_mul]
  | one => rw [spinAd_one_eq_id, LinearMap.det_id]
  | mul g h hg hh =>
    rw [show spinAd (g * h) = spinAd g ∘ₗ spinAd h from
      LinearMap.ext (HigherFusion.spinAd_mul_apply g h), LinearMap.det_comp, hg, hh, one_mul]

/-- Every linear isometry of determinant `1` is the action of an element of the spin group, by the
Cartan–Dieudonné theorem. -/
theorem exists_spinAd_eq_isometry (T : V ≃ₗᵢ[ℝ] V)
    (hT : LinearMap.det (T.toLinearEquiv : V →ₗ[ℝ] V) = 1) :
    ∃ x : spin V, ∀ v, spinAd x v = T v := by
  obtain ⟨l, -, hl⟩ := T.reflections_generate_dim
  rcases exists_spinAd_eq_prod l with ⟨x, hx⟩ | ⟨x, u, hx⟩
  · exact ⟨x, fun v => by rw [hl, hx]⟩
  · rw [show (T.toLinearEquiv : V →ₗ[ℝ] V) =
      ((ℝ ∙ (u : V))ᗮ.reflection.toLinearEquiv : V →ₗ[ℝ] V) ∘ₗ spinAd x from
        LinearMap.ext fun v => (congrArg (· v) hl).trans (hx v), LinearMap.det_comp,
      det_reflection_of_mem_sphere, det_spinAd_eq_one] at hT
    norm_num at hT

end FurtherNotions.SpinReduction
