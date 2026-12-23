/-
Vector fields without zeros on the 3-sphere that are tangent to a link, read through their
components in the left-invariant frame, and back.
-/
import Canon.InstantonFloer.TangentField
import Canon.Lemmas.InstantonFloer.SphereIntegral
import Canon.Lemmas.InstantonFloer.UnitQuaternion
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The components of a vector field tangent to a link of the 3-sphere

The components of a field in the left-invariant frame are smooth on the sphere, do not all vanish
at a point of the sphere, vanish off the sphere and give back the value of the field; along the
link that value is a multiple of the velocity.  Three functions with these properties are the
components of exactly one field.

## Main definitions

* `SingularInstanton.TangentField.ofComponents`: the field on the 3-sphere with three given
  components.
-/

open scoped Manifold Quaternion ContDiff RealInnerProductSpace
open Metric Bundle

noncomputable section

namespace SingularInstanton

/-- The inner product is kept by `toQuaternion`. -/
theorem inner_toQuaternion (y z : EuclideanSpace ℝ (Fin 4)) :
    ⟪toQuaternion y, toQuaternion z⟫ = ⟪y, z⟫ :=
  Quaternion.linearIsometryEquivTuple.symm.inner_map_map y z

/-- At a unit quaternion `q` the vectors `q i`, `q j`, `q k` span the vectors orthogonal to `q`:
such a vector `w` is the combination of the three with its inner products as coefficients. -/
theorem sum_inner_smul_mul_imUnit {q w : ℍ[ℝ]} (hq : ‖q‖ = 1) (hw : ⟪q, w⟫ = 0) :
    ∑ a, ⟪w, q * imUnit a⟫ • (q * imUnit a) = w := by
  have hn : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 := by
    rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, hq, one_mul]
  rw [inner_eq_components] at hw
  have e0 : (imUnit 0).re = 0 ∧ (imUnit 0).imI = 1 ∧ (imUnit 0).imJ = 0 ∧ (imUnit 0).imK = 0 :=
    ⟨rfl, rfl, rfl, rfl⟩
  have e1 : (imUnit 1).re = 0 ∧ (imUnit 1).imI = 0 ∧ (imUnit 1).imJ = 1 ∧ (imUnit 1).imK = 0 :=
    ⟨rfl, rfl, rfl, rfl⟩
  have e2 : (imUnit 2).re = 0 ∧ (imUnit 2).imI = 0 ∧ (imUnit 2).imJ = 0 ∧ (imUnit 2).imK = 1 :=
    ⟨rfl, rfl, rfl, rfl⟩
  rw [Fin.sum_univ_three]
  ext <;>
    simp only [inner_eq_components, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
      Quaternion.imK_add, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul,
      Quaternion.imK_smul, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, e0.1, e0.2.1, e0.2.2.1, e0.2.2.2, e1.1, e1.2.1, e1.2.2.1, e1.2.2.2,
      e2.1, e2.2.1, e2.2.2.1, e2.2.2.2, smul_eq_mul]
  · linear_combination w.re * hn - q.re * hw
  · linear_combination w.imI * hn - q.imI * hw
  · linear_combination w.imJ * hn - q.imJ * hw
  · linear_combination w.imK * hn - q.imK * hw

/-- The inner products of `∑ c_b (q u_b)` with the frame at a unit quaternion `q` are the numbers
`c_a`. -/
theorem inner_sum_smul_mul_imUnit {q : ℍ[ℝ]} (hq : ‖q‖ = 1) (c : Fin 3 → ℝ) (a : Fin 3) :
    ⟪∑ b, c b • (q * imUnit b), q * imUnit a⟫ = c a := by
  have hn : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 := by
    rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, hq, one_mul]
  have e0 : (imUnit 0).re = 0 ∧ (imUnit 0).imI = 1 ∧ (imUnit 0).imJ = 0 ∧ (imUnit 0).imK = 0 :=
    ⟨rfl, rfl, rfl, rfl⟩
  have e1 : (imUnit 1).re = 0 ∧ (imUnit 1).imI = 0 ∧ (imUnit 1).imJ = 1 ∧ (imUnit 1).imK = 0 :=
    ⟨rfl, rfl, rfl, rfl⟩
  have e2 : (imUnit 2).re = 0 ∧ (imUnit 2).imI = 0 ∧ (imUnit 2).imJ = 0 ∧ (imUnit 2).imK = 1 :=
    ⟨rfl, rfl, rfl, rfl⟩
  rw [Fin.sum_univ_three, inner_eq_components]
  simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
    Quaternion.imK_add, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul,
    Quaternion.imK_smul, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, e0.1, e0.2.1, e0.2.2.1, e0.2.2.2, e1.1, e1.2.1, e1.2.2.1, e1.2.2.2,
    e2.1, e2.2.1, e2.2.2.1, e2.2.2.2, smul_eq_mul]
  fin_cases a <;>
    simp only [e0.1, e0.2.1, e0.2.2.1, e0.2.2.2, e1.1, e1.2.1, e1.2.2.1, e1.2.2.2,
      e2.1, e2.2.1, e2.2.2.1, e2.2.2.2, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · linear_combination c 0 * hn
  · linear_combination c 1 * hn
  · linear_combination c 2 * hn

/-- The vector `∑ c_b (q u_b)` is orthogonal to the unit quaternion `q`. -/
theorem inner_self_sum_smul_mul_imUnit (q : ℍ[ℝ]) (c : Fin 3 → ℝ) :
    ⟪q, ∑ b, c b • (q * imUnit b)⟫ = 0 := by
  have h : ∀ b, ⟪q, q * imUnit b⟫ = 0 := fun b => by
    have e : ∀ d, (imUnit d).re = 0 := re_imUnit
    rw [inner_eq_components]
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, e]
    ring
  simp [inner_sum, inner_smul_right, h]

variable {n : ℕ}

/-- The space `ℝ⁴` has dimension `3 + 1`, as Mathlib's lemmas on its unit sphere ask. -/
theorem fact_finrank_four : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] fact_finrank_four

namespace TangentField

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (J : TangentField K)

/-- The value of a field on the sphere, in `ℝ⁴`, is orthogonal to its point. -/
theorem inner_ambient (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ⟪(x : EuclideanSpace ℝ (Fin 4)), J.ambient x⟫ = 0 := by
  refine Submodule.mem_orthogonal_singleton_iff_inner_right.1 ?_
  rw [← range_mvfderiv_subtypeVal (n := 3) x]
  exact ⟨J.toSection x, rfl⟩

/-- The value of a field on the sphere, in `ℝ⁴`, is not zero. -/
theorem ambient_ne_zero (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : J.ambient x ≠ 0 :=
  fun h => J.ne_zero x <| Manifold.injective_mfderiv_coe_sphere x (h.trans (map_zero _).symm)

/-- The value of a field on the sphere, in `ℝ⁴`, depends smoothly on the point. -/
theorem contMDiff_ambient :
    ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ J.ambient :=
  ((contMDiff_snd_tangentBundle_modelSpace (EuclideanSpace ℝ (Fin 4))
    𝓘(ℝ, EuclideanSpace ℝ (Fin 4))).comp
    (contMDiff_coe_sphere.contMDiff_tangentMap (m := ∞) le_rfl)).comp J.contMDiff

/-- The component `a` of a field at the unit quaternion of a point of the sphere is the inner
product of the value there with the vector `x uₐ` of the frame. -/
theorem toFun_toQuaternion (a : Fin 3) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    J.toFun a (toQuaternion x) = ⟪toQuaternion (J.ambient x), toQuaternion x * imUnit a⟫ := by
  have hx : ‖toQuaternion (x : EuclideanSpace ℝ (Fin 4))‖ = 1 :=
    (norm_toQuaternion _).trans (mem_sphere_zero_iff_norm.1 x.2)
  rw [toFun, dif_pos hx]
  congr 3
  exact Subtype.ext (Quaternion.linearIsometryEquivTuple.apply_symm_apply x)

/-- Off the sphere the components of a field are zero. -/
theorem eq_zero (a : Fin 3) (q : ℍ[ℝ]) (hq : ‖q‖ ≠ 1) : J.toFun a q = 0 :=
  dif_neg hq

/-- The value of a field at the unit quaternion of a point, written with its components, is its
value at the point. -/
theorem vector_toQuaternion (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    J.vector (toQuaternion x) = toQuaternion (J.ambient x) := by
  simp only [vector, toFun_toQuaternion]
  exact sum_inner_smul_mul_imUnit ((norm_toQuaternion _).trans (mem_sphere_zero_iff_norm.1 x.2))
    ((inner_toQuaternion _ _).trans (J.inner_ambient x))

/-- At each point of the sphere some component of a field is not zero. -/
theorem exists_ne_zero (q : ℍ[ℝ]) (hq : ‖q‖ = 1) : ∃ a, J.toFun a q ≠ 0 := by
  by_contra h
  push Not at h
  let x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨Quaternion.linearIsometryEquivTuple q,
    mem_sphere_zero_iff_norm.2 ((Quaternion.linearIsometryEquivTuple.norm_map q).trans hq)⟩
  have e : toQuaternion (x : EuclideanSpace ℝ (Fin 4)) = q :=
    Quaternion.linearIsometryEquivTuple.symm_apply_apply q
  refine J.ambient_ne_zero x (Quaternion.linearIsometryEquivTuple.symm.injective ?_)
  show toQuaternion (J.ambient x) = _
  rw [← J.vector_toQuaternion x, e, map_zero]
  simp [vector, h]

/-- The components of a field are smooth on the sphere. -/
theorem smoothOn (a : Fin 3) : SmoothOn (J.toFun a) (sphere 0 1) := by
  let U : TopologicalSpace.Opens ℍ[ℝ] := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  have hU : ∀ y : U, (y : ℍ[ℝ]) ≠ 0 := fun y => y.2
  have h1 : ContMDiff 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y : U => ‖(y : ℍ[ℝ])‖⁻¹ • (y : ℍ[ℝ]) :=
    fun y => contMDiffAt_subtype_iff.2
      (((contDiffAt_norm ℝ (hU y)).inv (norm_ne_zero_iff.2 (hU y))).smul contDiffAt_id).contMDiffAt
  have hn : ∀ y : U, ‖‖(y : ℍ[ℝ])‖⁻¹ • (y : ℍ[ℝ])‖ = 1 := fun y => norm_smul_inv_norm (hU y)
  have hg : ∀ y : U, Quaternion.linearIsometryEquivTuple (‖(y : ℍ[ℝ])‖⁻¹ • (y : ℍ[ℝ])) ∈
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun y =>
    mem_sphere_zero_iff_norm.2 ((LinearIsometryEquiv.norm_map _ _).trans (hn y))
  have h2 : ContMDiff 𝓘(ℝ, ℍ[ℝ]) (𝓡 3) ∞ (Set.codRestrict _ _ hg) :=
    ((Quaternion.linearIsometryEquivTuple.toContinuousLinearEquiv.contDiff.contMDiff).comp
      h1).codRestrict_sphere hg
  have h3 : ContMDiff 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun y : U => toQuaternion (J.ambient (Set.codRestrict _ _ hg y)) :=
    (Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv.contDiff.contMDiff).comp
      (J.contMDiff_ambient.comp h2)
  have h4 : ContMDiff 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℝ) ∞
      fun y : U => J.toFun a (‖(y : ℍ[ℝ])‖⁻¹ • (y : ℍ[ℝ])) := by
    have h : ContMDiff 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℍ[ℝ]) ∞
        fun y : U => ‖(y : ℍ[ℝ])‖⁻¹ • (y : ℍ[ℝ]) * imUnit a :=
      ((contDiff_id.mul (contDiff_const (c := imUnit a))).contMDiff).comp h1
    refine ((contDiff_inner (𝕜 := ℝ)).contMDiff.comp (h3.prodMk_space h)).congr fun y => ?_
    have e := J.toFun_toQuaternion a (Set.codRestrict _ _ hg y)
    simp only [Set.val_codRestrict_apply] at e
    rw [toQuaternion_eq_symm, LinearIsometryEquiv.symm_apply_apply] at e
    exact e
  intro y hy
  have hy' : y ≠ 0 := by
    rintro rfl
    simp at hy
  exact ((contMDiffAt_subtype_iff (x := (⟨y, hy'⟩ : U))).1 (h4 _)).contDiffAt.contDiffWithinAt

/-- Along the link the value of a field written with its components is a multiple of the velocity
of the link. -/
theorem exists_vector_eq (i : Fin n) (t : ℝ) : ∃ c : ℝ, J.vector (toQuaternion (K i t)) =
    c • toQuaternion (deriv (fun u => (K i u : EuclideanSpace ℝ (Fin 4))) t) := by
  obtain ⟨c, hc⟩ := J.tangent i t
  refine ⟨c, ?_⟩
  rw [J.vector_toQuaternion, toQuaternion_eq_symm, toQuaternion_eq_symm, ← map_smul,
    ← fderiv_apply_one_eq_deriv,
    Manifold.mfderiv_coe_sphere_comp ((K.contMDiff i).mdifferentiableAt (by simp))]
  congr 1
  rw [ambient, hc, map_smul]
  rfl

/-- A field on the sphere is its components: two fields with the same components on the sphere
are equal. -/
theorem ext_toFun {J J' : TangentField K}
    (h : ∀ a (q : ℍ[ℝ]), ‖q‖ = 1 → J.toFun a q = J'.toFun a q) : J = J' := by
  have e : J.toSection = J'.toSection := funext fun x => by
    have hq : ‖toQuaternion (x : EuclideanSpace ℝ (Fin 4))‖ = 1 :=
      (norm_toQuaternion _).trans (mem_sphere_zero_iff_norm.1 x.2)
    have hv : J.vector (toQuaternion x) = J'.vector (toQuaternion x) :=
      Finset.sum_congr rfl fun a _ => by rw [h a _ hq]
    rw [vector_toQuaternion, vector_toQuaternion] at hv
    exact Manifold.injective_mfderiv_coe_sphere x
      (Quaternion.linearIsometryEquivTuple.symm.injective hv)
  cases J
  cases J'
  cases e
  rfl

end TangentField

/-! ### The field with given components -/

variable (v : Fin 3 → ℍ[ℝ] → ℝ)

/-- The vector in `ℝ⁴` with the components `v` at a point of the sphere. -/
def componentVector (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4) :=
  Quaternion.linearIsometryEquivTuple
    (∑ a, v a (toQuaternion x) • (toQuaternion x * imUnit a))

/-- The vector with given components at a point is orthogonal to the point. -/
theorem inner_componentVector (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ⟪(x : EuclideanSpace ℝ (Fin 4)), componentVector v x⟫ = 0 := by
  rw [← inner_toQuaternion, componentVector, toQuaternion_eq_symm (Quaternion.linearIsometryEquivTuple _),
    LinearIsometryEquiv.symm_apply_apply]
  exact inner_self_sum_smul_mul_imUnit _ _

/-- The curve through a point `x` of the sphere with velocity `componentVector v x`: the point
`x + s W` divided by its length `√(1 + s² |W|²)`. -/
def componentCurve (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ) :
    EuclideanSpace ℝ (Fin 4) :=
  (Real.sqrt (1 + p.2 ^ 2 * ‖componentVector v p.1‖ ^ 2))⁻¹ •
    ((p.1 : EuclideanSpace ℝ (Fin 4)) + p.2 • componentVector v p.1)

/-- The curves through the points of the sphere lie on the sphere. -/
theorem componentCurve_mem (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ) :
    componentCurve v p ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  have h : ‖(p.1 : EuclideanSpace ℝ (Fin 4)) + p.2 • componentVector v p.1‖ =
      Real.sqrt (1 + p.2 ^ 2 * ‖componentVector v p.1‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (_ + _)), norm_add_sq_real, inner_smul_right,
      inner_componentVector, mem_sphere_zero_iff_norm.1 p.1.2, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
    simp
  rw [mem_sphere_zero_iff_norm, componentCurve, norm_smul, norm_inv, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), h, inv_mul_cancel₀]
  exact (Real.sqrt_pos.2 (by positivity)).ne'

/-- At the time zero the curve through a point is at the point, and its velocity in `ℝ⁴` is the
vector with the given components. -/
theorem hasDerivAt_componentCurve (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    HasDerivAt (fun s => componentCurve v (x, s)) (componentVector v x) 0 := by
  have h0 : HasDerivAt
      (fun s : ℝ => (Real.sqrt (1 + s ^ 2 * ‖componentVector v x‖ ^ 2))⁻¹) 0 0 := by
    have h := ((((hasDerivAt_id (0 : ℝ)).pow 2).mul_const
      (‖componentVector v x‖ ^ 2)).const_add 1).sqrt (by simp) |>.inv (by simp)
    simpa using! h
  have h1 : HasDerivAt (fun s : ℝ => (x : EuclideanSpace ℝ (Fin 4)) + s • componentVector v x)
      (componentVector v x) 0 := by
    simpa using! ((hasDerivAt_id (0 : ℝ)).smul_const (componentVector v x)).const_add
      (x : EuclideanSpace ℝ (Fin 4))
  have h := h0.smul h1
  simp only [zero_smul, zero_mul, add_zero, one_smul, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, Real.sqrt_one, inv_one] at h
  exact h

/-- The value at a point of the field on the sphere with given components: the velocity at the
time zero of the curve through the point. -/
def componentField (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : TangentSpace (𝓡 3) x :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => (Set.codRestrict _ _ (componentCurve_mem v) (x, s) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) 0 (1 : ℝ)

variable {v}

/-- The curves through the points of the sphere depend smoothly on the point and the time, if
the components are smooth. -/
theorem contMDiff_componentCurve (hv : ∀ a, SmoothOn (v a) (sphere 0 1)) :
    ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (Set.codRestrict _ _ (componentCurve_mem v)) := by
  refine ContMDiff.codRestrict_sphere ?_ _
  have hx : ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ => (p.1 : EuclideanSpace ℝ (Fin 4)) :=
    contMDiff_coe_sphere.comp contMDiff_fst
  have hs : ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ => p.2 := contMDiff_snd
  have hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => toQuaternion x :=
    Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv.contDiff.contMDiff.comp
      contMDiff_coe_sphere
  have hc : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞
      fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => v a (toQuaternion x) := fun a x => by
    have hn : ‖toQuaternion (x : EuclideanSpace ℝ (Fin 4))‖ = 1 :=
      (norm_toQuaternion _).trans (mem_sphere_zero_iff_norm.1 x.2)
    have ho : {q : ℍ[ℝ] | ‖q‖⁻¹ • q ∈ sphere (0 : ℍ[ℝ]) 1} ∈ nhds (toQuaternion x) := by
      refine Filter.mem_of_superset (isOpen_compl_singleton.mem_nhds (x := toQuaternion x)
        (s := {(0 : ℍ[ℝ])}ᶜ) fun h => ?_) fun q hq =>
          mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hq)
      rw [Set.mem_singleton_iff.1 h, norm_zero] at hn
      exact zero_ne_one hn
    refine (((hv a).contDiffAt ho).contMDiffAt.comp x (hq x)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => ?_)
    have hy : ‖toQuaternion (y : EuclideanSpace ℝ (Fin 4))‖ = 1 :=
      (norm_toQuaternion _).trans (mem_sphere_zero_iff_norm.1 y.2)
    simp [hy]
  have hW : ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ => componentVector v p.1 := by
    have hW' : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ (componentVector v) := ?_
    · exact hW'.comp contMDiff_fst
    refine Quaternion.linearIsometryEquivTuple.toContinuousLinearEquiv.contDiff.contMDiff.comp ?_
    refine contMDiff_finsetSum fun a _ => (hc a).smul ?_
    exact ((contDiff_id.mul (contDiff_const (c := imUnit a))).contMDiff).comp hq
  have hr : ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ =>
        (Real.sqrt (1 + p.2 ^ 2 * ‖componentVector v p.1‖ ^ 2))⁻¹ := fun p => ?_
  · exact hr.smul (hx.add (hs.smul hW))
  have hpos : (0 : ℝ) < 1 + p.2 ^ 2 * ‖componentVector v p.1‖ ^ 2 := by positivity
  have hin : ContMDiffAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ =>
        1 + p.2 ^ 2 * ‖componentVector v p.1‖ ^ 2) p :=
    contMDiffAt_const.add (((contDiff_id.pow 2).contMDiff.comp hs p).smul
      (((contDiff_norm_sq ℝ).contMDiff.comp hW) p))
  have ho : ContDiffAt ℝ ∞ (fun r : ℝ => (Real.sqrt r)⁻¹)
      (1 + p.2 ^ 2 * ‖componentVector v p.1‖ ^ 2) :=
    (Real.contDiffAt_sqrt hpos.ne').inv (Real.sqrt_pos.2 hpos).ne'
  exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ)) (g := fun r : ℝ => (Real.sqrt r)⁻¹) p ho.contMDiffAt hin

/-- The value of the field with given components, seen in `ℝ⁴`, is their vector. -/
theorem mfderiv_componentField (hv : ∀ a, SmoothOn (v a) (sphere 0 1))
    (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) x
      (componentField v x) = componentVector v x := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3)
      (fun s => (Set.codRestrict _ _ (componentCurve_mem v) (x, s) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) 0 :=
    (((contMDiff_componentCurve hv).comp (contMDiff_const.prodMk contMDiff_id)) 0
      ).mdifferentiableAt (by simp)
  have e := DFunLike.congr_fun (Manifold.mfderiv_coe_sphere_comp hd) (1 : ℝ)
  have e0 : Set.codRestrict _ _ (componentCurve_mem v) (x, (0 : ℝ)) = x :=
    Subtype.ext (by simp [componentCurve])
  simp only [Set.val_codRestrict_apply, fderiv_apply_one_eq_deriv,
    (hasDerivAt_componentCurve v x).deriv] at e
  rw [e0] at e
  exact e.symm

namespace TangentField

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The field on the 3-sphere with the components `v`: they are smooth on the sphere, at no point
of the sphere do all vanish, and along the link their vector is a multiple of the velocity. -/
def ofComponents (v : Fin 3 → ℍ[ℝ] → ℝ) (hv : ∀ a, SmoothOn (v a) (sphere 0 1))
    (hne : ∀ q : ℍ[ℝ], ‖q‖ = 1 → ∃ a, v a q ≠ 0)
    (htan : ∀ i t, ∃ c : ℝ, ∑ a, v a (toQuaternion (K i t)) • (toQuaternion (K i t) * imUnit a) =
      c • toQuaternion (deriv (fun u => (K i u : EuclideanSpace ℝ (Fin 4))) t)) :
    TangentField K where
  toSection := componentField v
  contMDiff := by
    let G := Set.codRestrict _ _ (componentCurve_mem v)
    have hG : ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ G := contMDiff_componentCurve hv
    have h1 : ContMDiff (𝓡 3) ((𝓡 3).tangent.prod 𝓘(ℝ, ℝ).tangent) ∞
        fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          ((⟨x, 0⟩ : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
            (Bundle.TotalSpace.mk' ℝ (0 : ℝ) (1 : ℝ) : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
      (Bundle.contMDiff_zeroSection ℝ _).prodMk contMDiff_const
    have h2 := ((hG.contMDiff_tangentMap (m := ∞) le_rfl).comp
      contMDiff_equivTangentBundleProd_symm).comp h1
    convert h2 using 1
    funext x
    have e0 : G (x, (0 : ℝ)) = x := Subtype.ext (by simp [G, componentCurve])
    refine Bundle.TotalSpace.ext e0.symm (heq_of_eq ?_)
    show componentField v x = mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 3) G (x, (0 : ℝ))
      ((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ))
    refine ((mfderiv_prod_eq_add_apply (hG.mdifferentiableAt (by simp))).trans ?_).symm
    exact (congrArg₂ (· + ·) (map_zero (mfderiv (𝓡 3) (𝓡 3) (fun z => G (z, (0 : ℝ))) x))
      rfl).trans (zero_add _)
  ne_zero x h := by
    have hq : ‖toQuaternion (x : EuclideanSpace ℝ (Fin 4))‖ = 1 :=
      (norm_toQuaternion _).trans (mem_sphere_zero_iff_norm.1 x.2)
    have e := mfderiv_componentField hv x
    rw [h, map_zero] at e
    have e1 : componentVector v x = 0 := e.symm
    have e' := congrArg Quaternion.linearIsometryEquivTuple.symm e1
    rw [componentVector, LinearIsometryEquiv.symm_apply_apply, map_zero] at e'
    obtain ⟨a, ha⟩ := hne _ hq
    refine ha ?_
    rw [← inner_sum_smul_mul_imUnit hq (fun b => v b (toQuaternion x)) a, e', inner_zero_left]
  tangent i t := by
    obtain ⟨c, hc⟩ := htan i t
    refine ⟨c, Manifold.injective_mfderiv_coe_sphere (K i t) ?_⟩
    rw [map_smul]
    have hd := DFunLike.congr_fun
      (Manifold.mfderiv_coe_sphere_comp ((K.contMDiff i).mdifferentiableAt (by simp) :
        MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (K i) t)) (1 : ℝ)
    rw [mfderiv_componentField hv, componentVector, hc, map_smul, toQuaternion_eq_symm,
      LinearIsometryEquiv.apply_symm_apply, ← fderiv_apply_one_eq_deriv]
    exact congrArg (c • ·) hd

/-- The components of the field with the components `v` are `v` on the sphere. -/
theorem toFun_ofComponents (v : Fin 3 → ℍ[ℝ] → ℝ) (hv : ∀ a, SmoothOn (v a) (sphere 0 1))
    (hne : ∀ q : ℍ[ℝ], ‖q‖ = 1 → ∃ a, v a q ≠ 0)
    (htan : ∀ i t, ∃ c : ℝ, ∑ a, v a (toQuaternion (K i t)) • (toQuaternion (K i t) * imUnit a) =
      c • toQuaternion (deriv (fun u => (K i u : EuclideanSpace ℝ (Fin 4))) t))
    (a : Fin 3) {q : ℍ[ℝ]} (hq : ‖q‖ = 1) :
    (ofComponents v hv hne htan).toFun a q = v a q := by
  obtain ⟨x, rfl⟩ := exists_toQuaternion_eq hq
  rw [toFun_toQuaternion, ambient]
  have e : (ofComponents v hv hne htan).toSection x = componentField v x := rfl
  rw [e, mfderiv_componentField hv, componentVector, toQuaternion_eq_symm (Quaternion.linearIsometryEquivTuple _),
    LinearIsometryEquiv.symm_apply_apply]
  exact inner_sum_smul_mul_imUnit hq (fun b => v b (toQuaternion x)) a

end TangentField

end SingularInstanton
