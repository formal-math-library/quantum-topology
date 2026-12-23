/-
Symmetries of the functions with given polar parts and of their polar maps.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.PolarMapRelabel
import Canon.Lemmas.GromovWitten.VirtualClass.PolarRelabel
import Canon.Lemmas.GromovWitten.VirtualClass.StableVertex

/-!
# Symmetries of stable vertices

The functions that belong to the vectors of the chart at a stable vertex do not change when the
marks get new labels, or when the tangent vectors are multiplied by roots of unity.  The polar maps
get new labels of the poles, and their root vectors are multiplied by the roots of unity.

## Main results

* `GromovWitten.IsVertexFunction.relabel`, `GromovWitten.IsVertexFunction.turn`
* `GromovWitten.IsPolarJoin.relabel`, `GromovWitten.IsPolarJoin.turn`
-/

open Function Set Filter Topology OnePoint StableMappingClass.Moduli StableMappingClass.Recon
  RiemannSurface
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

variable {g n : ℕ} {μ μ' : Fin n → ℕ} {σ : Equiv.Perm (Fin n)} {C : StableNodalCurve g n}
  {x : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)} {f : C.carrier → ℂ}

/-! ### New labels -/

/-- The polar parts with new labels, for coordinates at the marks that do not depend on the
labels. -/
theorem polarParts_relabelPolar (hμ : ∀ i, μ' (σ i) = μ i) {X : Type*} {z z' : Fin n → X → ℂ}
    (hz : ∀ i, z' (σ i) = z i) (i : Fin n) :
    polarParts (relabelPolar hμ x) z' (σ i) = polarParts x z i := by
  rw [polarParts, polarParts, (relabelPolar_apply hμ x i).1, (relabelPolar_apply hμ x i).2, hz]

/-- A function has the polar parts with the new labels. -/
theorem IsPolarFunction.relabel (hμ : ∀ i, μ' (σ i) = μ i) {z z' : Fin n → C.carrier → ℂ}
    (hz : ∀ i, z' (σ i) = z i) (h : IsPolarFunction C (polarParts x z) f) :
    IsPolarFunction (relabelMarks σ C) (polarParts (relabelPolar hμ x) z') f where
  mdifferentiableAt y hy := h.mdifferentiableAt y fun i hi => hy (σ i)
    ((congrArg C.mark (σ.symm_apply_apply i)).trans hi)
  node_eq := h.node_eq
  sub i := by
    obtain ⟨i, rfl⟩ := σ.surjective i
    rw [polarParts_relabelPolar hμ hz]
    exact (congrArg C.mark (σ.symm_apply_apply i)).symm ▸ h.sub i

/-- The branch divisor does not depend on the labels. -/
theorem polarBranch_relabelPolar (hμ : ∀ i, μ' (σ i) = μ i) :
    polarBranch (relabelMarks σ C) (relabelPolar hμ x) f = polarBranch C x f := by
  have h1 : finiteSpecial (relabelMarks σ C) (fun i => (relabelPolar hμ x i).1) =
      finiteSpecial C fun i => (x i).1 := by
    refine congrArg (C.branchSet ∪ ·) ((image_comp C.mark σ.symm _).trans (congrArg _ ?_))
    exact (σ.symm.image_eq_preimage_symm _).trans (Set.ext fun i =>
      iff_of_eq (congrArg (· = 0) (relabelPolar_apply hμ x i).1))
  have h2 : range (relabelMarks σ C).mark = range C.mark := σ.symm.surjective.range_comp C.mark
  have h3 (y : C.carrier) : branchWeight (relabelMarks σ C) (fun i => (relabelPolar hμ x i).1) f y =
      branchWeight C (fun i => (x i).1) f y := by
    classical
    exact congrArg (fun S : Set C.carrier => ramification f y + if y ∈ S then 1 else 0) h1
  rw [polarBranch, polarBranch, branchDivisor, branchDivisor]
  congr 1
  · refine finsum_congr fun K => ?_
    rw [componentBranch, componentBranch, h2]
    simp only [h3]
    rfl
  · rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(relabelPolar_apply hμ x i).1, (relabelPolar_apply hμ x i).2]
    exact if_congr Iff.rfl (by rw [show (relabelMarks σ C).mark (σ i) = C.mark i from
      congrArg C.mark (σ.symm_apply_apply i)]) rfl

/-- A function belongs to the vector with the new labels. -/
theorem IsVertexFunction.relabel (hμ : ∀ i, μ' (σ i) = μ i) {z z' : Fin n → C.carrier → ℂ}
    (hz : ∀ i, z' (σ i) = z i) {c : ℂ} (h : IsVertexFunction C z x c f) :
    IsVertexFunction (relabelMarks σ C) z' (relabelPolar hμ x) c f where
  isPolarFunction := h.isPolarFunction.relabel hμ hz
  sum_polarBranch := by
    rw [polarBranch_relabelPolar]
    exact h.sum_polarBranch

/-- **The polar map has the new labels**, too. -/
theorem IsPolarJoin.relabel (hμ : ∀ i, μ' (σ i) = μ i) {P : PolarMap μ} {t : Fin n → ℂ}
    {i : C.carrier → P.curve.carrier} {j : Fin n → OnePoint ℂ → P.curve.carrier}
    (h : IsPolarJoin C x f P t i j) : IsPolarJoin (relabelMarks σ C) (relabelPolar hμ x) f
      (P.relabel hμ) (fun k => t (σ.symm k)) i fun k => j (σ.symm k) where
  curve := h.curve
  sphere k hk := h.sphere _ hk
  bijective := by
    refine (congrArg Bijective (funext ?_)).mp (h.bijective.comp ((Equiv.refl C.carrier).sumCongr
      ((σ.symm.subtypeEquiv fun _ => Iff.rfl : {k // (relabelPolar hμ x k).1 = 0} ≃
        {k // (x k).1 = 0}).prodCongr (Equiv.refl (OnePoint ℂ)))).bijective)
    rintro (y | y) <;> rfl
  apply_curve y hy := h.apply_curve y fun k hk => by
    have h1 := hy (σ k)
    rw [(relabelPolar_apply hμ x k).1] at h1
    exact fun hk' => h1 hk ((congrArg C.mark (σ.symm_apply_apply k)).trans hk')
  apply_sphere k hk w := by
    have h1 := (relabelPolar_apply hμ x (σ.symm k)).2
    rw [σ.apply_symm_apply] at h1
    rw [h1]
    exact h.apply_sphere _ hk w
  mem_nodePairs z := (h.mem_nodePairs z).trans (or_congr Iff.rfl σ.symm.surjective.exists)
  mark_curve k hk := h.mark_curve _ hk
  mark_sphere k hk := h.mark_sphere _ hk
  vector_curve k hk := h.vector_curve _ hk
  vector_sphere k hk := h.vector_sphere _ hk

/-! ### Roots of unity -/

/-- A rotation of the sphere in the coordinate at infinity. -/
theorem turn_inv_sphereInv (c : Circle) (x : OnePoint ℂ) :
    FixedMaps.turn c⁻¹ (sphereInv x) = sphereInv (FixedMaps.turn c x) := by
  induction x using OnePoint.rec with
  | infty => simp
  | coe w =>
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    · rw [FixedMaps.turn_coe, sphereInv_coe_of_ne hw,
        sphereInv_coe_of_ne (mul_ne_zero c.coe_ne_zero hw), FixedMaps.turn_coe, mul_inv,
        Circle.coe_inv]

/-- The vector at infinity of a rotated sphere. -/
theorem curveDeriv_turn_inv_sphereInv {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {j : OnePoint ℂ → X} (hj : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) j) (c : Circle) :
    curveDeriv (fun w : ℂ => j (FixedMaps.turn c⁻¹ (sphereInv w))) 0 1 =
      c * curveDeriv (fun w : ℂ => j (sphereInv w)) 0 1 := by
  have h1 : (fun w : ℂ => j (FixedMaps.turn c⁻¹ (sphereInv w))) =
      (fun w : ℂ => j (sphereInv w)) ∘ fun w => (c : ℂ) * w := funext fun w =>
    congrArg j ((turn_inv_sphereInv c w).trans (congrArg sphereInv (FixedMaps.turn_coe c w)))
  have h2 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun w : ℂ => (c : ℂ) * w :=
    (differentiable_id.const_mul _).mdifferentiable
  have h3 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun w : ℂ => j (sphereInv w) :=
    hj.comp mdifferentiable_sphereInv_coe
  have h4 : curveDeriv (fun w : ℂ => (c : ℂ) * w) 0 1 = (c : ℂ) • (1 : ℂ) := by
    rw [curveDeriv_eq_deriv (h2 0), chartAt_self_eq, smul_eq_mul]
    exact ((hasDerivAt_id _).const_mul _).deriv
  rw [h1, curveDeriv_comp h3 h2, ContinuousLinearMap.comp_apply, h4, _root_.map_smul, mul_zero,
    smul_eq_mul]

variable {ζ : Fin n → Circle} (hζ : ∀ i, ζ i ^ μ i = 1)

include hζ

/-- The powers of the roots of unity, as numbers. -/
private theorem coe_pow_eq_one (i : Fin n) : (ζ i : ℂ) ^ μ i = 1 := by
  rw [← Circle.coe_pow, hζ, Circle.coe_one]

/-- The branch divisor does not change when the tangent vectors are multiplied by roots of unity. -/
theorem polarBranch_turnPolar :
    polarBranch C (turnPolar (fun i => (ζ i : ℂ)) x) f = polarBranch C x f := by
  have h := branchDivisor_affine (C := C) (Q := fun i => polarPolynomial (μ i) (x i).2)
    (u := fun i => (x i).1) (u' := fun i => (ζ i : ℂ) * (x i).1)
    (fun i => by simp) one_ne_zero (s := fun i => (ζ i : ℂ))
    (fun i => ⟨(ζ i).coe_ne_zero, by rw [natDegree_polarPolynomial, coe_pow_eq_one hζ]⟩) 0 f
  simp only [one_mul, add_zero, Multiset.map_id'] at h
  exact (congrArg (branchDivisor C · _ f) (funext fun i => polarPolynomial_turnPolar _ x i)).trans h

/-- A function belongs to the turned vector, too. -/
theorem IsVertexFunction.turn {z : Fin n → C.carrier → ℂ} {c : ℂ} (h : IsVertexFunction C z x c f) :
    IsVertexFunction C z (turnPolar (fun i => (ζ i : ℂ)) x) c f where
  isPolarFunction := by
    have h1 : polarParts (turnPolar (fun i => (ζ i : ℂ)) x) z = polarParts x z :=
      funext fun i => funext fun y => polarParts_turnPolar (coe_pow_eq_one hζ) x z i y
    rw [h1]
    exact h.isPolarFunction
  sum_polarBranch := by
    rw [polarBranch_turnPolar hζ]
    exact h.sum_polarBranch

/-- **The root vectors are multiplied** by the roots of unity. -/
theorem IsPolarJoin.turn {P : PolarMap μ} {t : Fin n → ℂ} {i : C.carrier → P.curve.carrier}
    {j : Fin n → OnePoint ℂ → P.curve.carrier} (h : IsPolarJoin C x f P t i j) :
    IsPolarJoin C (turnPolar (fun i => (ζ i : ℂ)) x) f P (fun k => ζ k * t k) i
      fun k => j k ∘ FixedMaps.turn (ζ k)⁻¹ := by
  have h0 (k : Fin n) : (turnPolar (fun i => (ζ i : ℂ)) x k).1 = 0 ↔ (x k).1 = 0 := by
    simp [turnPolar]
  have hm (k : Fin n) := FixedMaps.mdifferentiable_turn (ζ k)⁻¹
  have ho (k : Fin n) : IsOpenEmbedding (FixedMaps.turn (ζ k)⁻¹) :=
    (Homeomorph.onePointCongr (Homeomorph.mulLeft₀ (((ζ k)⁻¹ : Circle) : ℂ)
      (Circle.coe_ne_zero _))).isOpenEmbedding
  refine ⟨h.curve, fun k hk => ?_, ?_, fun y hy => h.apply_curve y fun k hk => hy k
    (mt (h0 k).1 hk), fun k hk w => ?_, fun z => ?_, fun k hk => h.mark_curve k (mt (h0 k).2 hk),
    fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · obtain ⟨h1, h2⟩ := h.sphere k ((h0 k).1 hk)
    exact ⟨h1.comp (hm k), h2.comp (ho k)⟩
  · refine (congrArg Bijective (funext ?_)).mp (h.bijective.comp ((Equiv.refl C.carrier).sumCongr
      (Equiv.prodShear (Equiv.subtypeEquivRight h0) fun k =>
        .ofBijective _ (FixedMaps.bijective_turn (ζ k)⁻¹))).bijective)
    rintro (y | y) <;> rfl
  · have h1 := h.apply_sphere k ((h0 k).1 hk) (((ζ k)⁻¹ : Circle) * w)
    have h2 := (polarPolynomial (μ k) (x k).2).scaleRoots_eval_mul (((ζ k)⁻¹ : Circle) * w) (ζ k)
    rw [natDegree_polarPolynomial, coe_pow_eq_one hζ, one_mul, Circle.coe_inv,
      mul_inv_cancel_left₀ (ζ k).coe_ne_zero] at h2
    rw [comp_apply, FixedMaps.turn_coe, h1, polarPolynomial_turnPolar, h2, Circle.coe_inv]
  · refine (h.mem_nodePairs z).trans (or_congr Iff.rfl (exists_congr fun k =>
      and_congr (h0 k).symm ?_))
    rw [comp_apply, FixedMaps.turn_coe, mul_zero]
  · rw [comp_apply, FixedMaps.turn_infty, h.mark_sphere k ((h0 k).1 hk)]
  · rw [h.vector_curve k (mt (h0 k).2 hk)]
    exact ((curveDeriv i (C.mark k)).map_smul (ζ k : ℂ) _).symm
  · exact (congrArg (_ * ·) (h.vector_sphere k ((h0 k).1 hk))).trans
      (curveDeriv_turn_inv_sphereInv (h.sphere k ((h0 k).1 hk)).1 _).symm

end GromovWitten
