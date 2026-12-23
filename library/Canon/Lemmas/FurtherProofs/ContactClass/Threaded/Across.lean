/-
Complex coordinates across the binding of an open book, and vectors along the binding.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.Box
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.State

/-!
# Coordinates across the binding

Two complex functions with regular zeros at a point of the binding and with the angle of the open
book have proportional differentials there.  So the vectors that are positive along the binding form
a ray.

## Main results

* `ContactClass.IsAcross.exists_mfderiv_eq`: the differentials are proportional.
* `ContactClass.IsBindingVector.exists_eq_smul`: positive vectors along the binding are
  proportional.
-/

open Set Function Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

/-- Two linear maps onto the plane that send every vector to the same ray are proportional. -/
theorem exists_pos_eq_smul_of_norm_smul_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : E →L[ℝ] ℂ} (hA : Surjective A) (hB : Surjective B) (h : ∀ y, ‖A y‖ * B y = ‖B y‖ * A y) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ y, B y = κ * A y := by
  obtain ⟨z, hz⟩ := hA 1
  obtain ⟨w, hw⟩ := hA Complex.I
  -- vectors in the kernel of the first map lie in that of the second one
  have hker : ∀ y, A y = 0 → B y = 0 := by
    intro y hy
    have h1 : ∀ t : ℝ, 0 < t → B y + t * B z = ‖B y + t * B z‖ := fun t ht => by
      have h2 := h (y + t • z)
      rw [map_add, map_smul, map_add, map_smul, hy, hz, zero_add, Complex.real_smul,
        Complex.real_smul, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.le] at h2
      have h3 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
      exact mul_left_cancel₀ h3 (h2.trans (mul_comm _ _))
    have h2 : ∀ t : ℝ, 0 < t → B y - t * B z = -‖B y - t * B z‖ := fun t ht => by
      have h2 := h (y - t • z)
      rw [map_sub, map_smul, map_sub, map_smul, hy, hz, zero_sub, Complex.real_smul,
        Complex.real_smul, mul_one, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.le] at h2
      have h3 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
      refine mul_left_cancel₀ h3 (h2.trans ?_)
      ring
    have c1 : Tendsto (fun t : ℝ => B y + t * B z) (𝓝[>] 0) (𝓝 (B y)) := by
      have : Continuous fun t : ℝ => B y + t * B z := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have c2 : Tendsto (fun t : ℝ => B y - t * B z) (𝓝[>] 0) (𝓝 (B y)) := by
      have : Continuous fun t : ℝ => B y - t * B z := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have e1 : B y = ‖B y‖ := tendsto_nhds_unique_of_eventuallyEq c1
      ((Complex.continuous_ofReal.tendsto _).comp c1.norm)
      (eventually_of_mem self_mem_nhdsWithin h1)
    have e2 : B y = -‖B y‖ := tendsto_nhds_unique_of_eventuallyEq c2
      ((Complex.continuous_ofReal.tendsto _).comp c2.norm).neg
      (eventually_of_mem self_mem_nhdsWithin h2)
    have e3 := e1.symm.trans e2
    have e4 : ‖B y‖ = 0 := by
      have := congrArg Complex.re e3
      simp only [Complex.ofReal_re, Complex.neg_re] at this
      exact self_eq_neg.1 this
    exact norm_eq_zero.1 e4
  have hz' := h z
  have hw' := h w
  have hzw := h (z + w)
  rw [hz, norm_one, Complex.ofReal_one, one_mul, mul_one] at hz'
  rw [hw, Complex.norm_I, Complex.ofReal_one, one_mul] at hw'
  have h1 : ‖B z‖ = ‖B w‖ := by
    rw [map_add, map_add, hz, hw, hz', hw'] at hzw
    have h2 := congrArg Complex.re hzw
    have h3 := congrArg Complex.im hzw
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.add_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im] at h2 h3
    have h4 : (0 : ℝ) < ‖(1 : ℂ) + Complex.I‖ := norm_pos_iff.2 fun h => by
      have := congrArg Complex.re h
      simp at this
    refine mul_left_cancel₀ h4.ne' ?_
    linarith
  have hall : ∀ y, B y = ‖B z‖ * A y := fun y => by
    have h2 := hker (y - (A y).re • z - (A y).im • w) (by
      rw [map_sub, map_sub, map_smul, map_smul, hz, hw]
      refine Complex.ext ?_ ?_ <;> simp)
    rw [map_sub, map_sub, map_smul, map_smul, hz', hw', ← h1, sub_sub, sub_eq_zero] at h2
    rw [h2]
    refine Complex.ext ?_ ?_ <;> simp [mul_comm]
  refine ⟨‖B z‖, norm_pos_iff.2 fun h0 => ?_, hall⟩
  obtain ⟨y, hy⟩ := hB 1
  rw [hall, h0] at hy
  simp at hy

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {π π' f g : M → ℂ} {x : M}

/-- Coordinates across the binding depend only on the angle near the point. -/
theorem IsAcross.congr (h : IsAcross π f x) (hπ : π' =ᶠ[𝓝 x] π) : IsAcross π' f x :=
  ⟨h.contMDiffAt, h.eq_zero, h.surjective, by
    filter_upwards [h.eventually_eq, hπ] with y h1 h2
    rwa [h2]⟩

/-- A book function is a coordinate across the binding. -/
theorem HalfTwist.IsBookFunction.isAcross [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}
    (h : HalfTwist.IsBookFunction L π f) (hx : x ∈ L.carrier) : IsAcross π f x :=
  ⟨h.contMDiff x, (h.eq_zero_iff x).2 hx, h.surjective x ((h.eq_zero_iff x).2 hx),
    Eventually.of_forall fun y => by
      by_cases hy : y ∈ ⋃ i, range (L i)
      · simp [(h.eq_zero_iff y).2 hy]
      · exact h.eq_mul y hy⟩

/-- **Coordinates across the binding** have proportional differentials. -/
theorem IsAcross.exists_mfderiv_eq (hf : IsAcross π f x) (hg : IsAcross π g x) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ y : TangentSpace (𝓡 3) x, (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) g x y) =
      κ * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f x y) := by
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f x
  let B : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) g x
  refine exists_pos_eq_smul_of_norm_smul_eq (A := A) (B := B) hf.surjective hg.surjective
    fun y => ?_
  -- in the chart at the point
  let e := extChartAt (𝓡 3) x
  have hder : ∀ {k : M → ℂ}, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ k x → k x = 0 →
      Tendsto (fun t : ℝ => (t : ℂ)⁻¹ * k (e.symm (e x + t • y))) (𝓝[>] 0)
        (𝓝 ((show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) k x) y)) := by
    intro k hk hk0
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) k x
    have h1 : HasFDerivWithinAt (fun p => k (e.symm p)) D (range (𝓡 3)) (e x) :=
      (hk.mdifferentiableAt (by simp)).hasMFDerivAt.2
    rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at h1
    have h2 : HasDerivAt (fun t : ℝ => e x + t • y) y 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add (e x)
    have h3 := h1.comp_hasDerivAt_of_eq (0 : ℝ) h2 (by simp)
    have h4 := h3.tendsto_slope_zero_right
    refine h4.congr fun t => ?_
    simp [e, hk0]
  have h1 := hder hf.contMDiffAt hf.eq_zero
  have h2 := hder hg.contMDiffAt hg.eq_zero
  have h3 : Tendsto (fun t : ℝ => e.symm (e x + t • y)) (𝓝[>] 0) (𝓝 x) := by
    have h4 : ContinuousAt (fun t : ℝ => e.symm (e x + t • y)) 0 := by
      refine ContinuousAt.comp_of_eq (continuousAt_extChartAt_symm x) (by fun_prop) (by simp [e])
    have h5 := h4.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [e] using h5
  refine tendsto_nhds_unique_of_eventuallyEq
    (((Complex.continuous_ofReal.tendsto _).comp h1.norm).mul h2)
    (((Complex.continuous_ofReal.tendsto _).comp h2.norm).mul h1) ?_
  filter_upwards [h3.eventually hf.eventually_eq, h3.eventually hg.eventually_eq,
    self_mem_nhdsWithin] with t h4 h5 ht
  simp only [comp_apply, norm_mul, Complex.ofReal_mul]
  generalize π (e.symm (e x + t • y)) = p at h4 h5
  rw [h4, h5]
  simp
  ring

/-- The determinant of three vectors in terms of their images under a map to the plane. -/
theorem det_pos_iff_of_apply_eq {V : Type*} [AddCommGroup V] [Module ℝ V] {b : Basis (Fin 3) ℝ V}
    {D : V →ₗ[ℝ] ℂ} {y z w y' z' w' : V} (h : 0 < b.det ![y, z, w]) (hy : D y = 0) (hz : D z = 1)
    (hw : D w = Complex.I) {κ : ℝ} (hκ : 0 < κ) (hy' : D y' = 0) (hz' : D z' = κ)
    (hw' : D w' = κ * Complex.I) :
    ∃ a : ℝ, y' = a • y ∧ (0 < b.det ![y', z', w'] ↔ 0 < a) := by
  obtain ⟨hli, hsp⟩ := b.is_basis_iff_det.2 (IsUnit.mk0 _ h.ne')
  let e : Basis (Fin 3) ℝ V := Basis.mk hli hsp.ge
  have he : ∀ u : V, u = e.repr u 0 • y + e.repr u 1 • z + e.repr u 2 • w := fun u => by
    conv_lhs => rw [← e.sum_repr u]
    rw [Fin.sum_univ_three]
    simp [e]
  have hD : ∀ u : V, D u = e.repr u 1 + e.repr u 2 * Complex.I := fun u => by
    conv_lhs => rw [he u]
    simp [hy, hz, hw]
  have h1 : ∀ {u : V} {p q : ℝ}, D u = p + q * Complex.I → e.repr u 1 = p ∧ e.repr u 2 = q :=
    fun {u p q} hu => by
      rw [hD u] at hu
      have hre := congrArg Complex.re hu
      have him := congrArg Complex.im hu
      simp at hre him
      exact ⟨hre, him⟩
  obtain ⟨a1, a2⟩ := h1 (u := y') (p := 0) (q := 0) (by simpa using hy')
  obtain ⟨b1, b2⟩ := h1 (u := z') (p := κ) (q := 0) (by simpa using hz')
  obtain ⟨c1, c2⟩ := h1 (u := w') (p := 0) (q := κ) (by simpa using hw')
  refine ⟨e.repr y' 0, by simpa [a1, a2] using he y', ?_⟩
  have h2 := DFunLike.congr_fun (AlternatingMap.eq_smul_basis_det e b.det) ![y', z', w']
  have h3 : b.det ![y', z', w'] = b.det e * e.det ![y', z', w'] := h2
  have h4 : b.det e = b.det ![y, z, w] := congrArg b.det (by simp [e])
  have h5 : e.det ![y', z', w'] = e.repr y' 0 * κ ^ 2 := by
    rw [Basis.det_apply, Matrix.det_fin_three]
    simp [Basis.toMatrix_apply, a1, a2, b1, b2, c1, c2]
    ring
  rw [h3, h4, h5, mul_pos_iff_of_pos_left h, mul_pos_iff_of_pos_right (by positivity)]

namespace IsBindingVector

variable [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {y y' : TangentSpace (𝓡 3) x}

/-- Positive vectors along the binding depend only on the angle near the point. -/
theorem congr (h : IsBindingVector o π x y) (hπ : π' =ᶠ[𝓝 x] π) : IsBindingVector o π' x y := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨f, hf.congr hπ, h⟩

/-- **Positive vectors along the binding** are proportional. -/
theorem exists_eq_smul (h : IsBindingVector o π x y) (h' : IsBindingVector o π x y') :
    ∃ a : ℝ, 0 < a ∧ y' = a • y := by
  obtain ⟨f, hf, hy, z, w, hz, hw, b, hb, hd⟩ := h
  obtain ⟨g, hg, hy', z', w', hz', hw', hp⟩ := h'
  obtain ⟨κ, hκ, h1⟩ := hg.exists_mfderiv_eq hf
  let D : TangentSpace (𝓡 3) x →ₗ[ℝ] ℂ := (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f x).toLinearMap
  obtain ⟨a, ha, h2⟩ := det_pos_iff_of_apply_eq (D := D) hd hy hz hw hκ
    ((h1 y').trans (by rw [hy', mul_zero])) ((h1 z').trans (by rw [hz', mul_one]))
    ((h1 w').trans (by rw [hw']))
  exact ⟨a, h2.1 ((isPositiveTriple_iff hb).1 hp), ha⟩

/-- Positive multiples are positive. -/
theorem smul (h : IsBindingVector o π x y) {a : ℝ} (ha : 0 < a) :
    IsBindingVector o π x (a • y) := by
  obtain ⟨f, hf, hy, z, w, hz, hw, b, hb, hd⟩ := h
  let D : TangentSpace (𝓡 3) x →ₗ[ℝ] ℂ := (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f x).toLinearMap
  have hy' : D (a • y) = 0 := by rw [map_smul, show D y = 0 from hy, smul_zero]
  obtain ⟨a', ha', h2⟩ := det_pos_iff_of_apply_eq (D := D) hd hy hz hw one_pos hy'
    (hz.trans (by simp)) (hw.trans (by simp))
  have hy0 : y ≠ 0 := fun h0 => hd.ne' (b.det.map_coord_zero 0 (by simpa using h0))
  refine ⟨f, hf, hy', z, w, hz, hw, b, hb, h2.2 ?_⟩
  rwa [← smul_left_injective ℝ hy0 ha']

end IsBindingVector

end FurtherProofs.ContactClass
