/-
The tangent vectors of a handle over the poles of its spheres.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.ArcPole
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.HandlePoints
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.LiftedVolume

/-!
# The poles of a handle

The spheres of a handle have poles that lie over a curve in the last plane, from the diagonal to one
of the axes.  The points there are known, and so are the tangent vectors: the lifts of those below,
vertical ones, and the direction of the curve.

## Main definitions

* `SymplecticKhovanov.Handle.poleTime H b s`, `SymplecticKhovanov.Handle.polePlane H b s`: the times
  and the curve in the plane.

## Main results

* `SymplecticKhovanov.IsHandle.snocPoint_mem_handleSet`: the points of the handle over the poles.
* `SymplecticKhovanov.IsHandle.exists_snocPoint_mem_tangent`: the vertical tangent vectors.
-/

open Set Metric EmbeddedKahler SeidelSmith Filter Topology Function Module
open FurtherTheory.SymplecticKhovanov FurtherProofs.SeidelSmith
open scoped ContDiff ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Frobenius

noncomputable section

namespace SymplecticKhovanov

/-- The time at which the sphere over the coordinate `s` of the plane has its pole. -/
def Handle.poleTime (H : Handle) (b : Bool) (s : ℝ) : ℝ :=
  (if b then -1 else 1) * √(H.cap 1 + H.rise s - 1)

/-- The curve in the plane over which the poles lie: from the diagonal to the real axis if `b` is
true, and to the imaginary axis if `b` is false. -/
def Handle.polePlane (H : Handle) (b : Bool) (s : ℝ) : ℂ :=
  (1 + Complex.I) * (s + (if b then -1 else 1) * H.spread s * Complex.I)

variable {η : ℝ} {H : Handle}

/-- The handle at the poles. -/
theorem IsHandle.poleTime_spec (h : IsHandle η H) (b : Bool) (s : ℝ) :
    H.poleTime b s ≠ 0 ∧ (1, s, H.poleTime b s) ∈ H.surface ∧
      H.plane s (H.poleTime b s) = H.polePlane b s ∧
      H.entry (1, H.poleTime b s) = (if b then -1 else 1) * η := by
  have h1 : 1 ≤ H.cap 1 + H.rise s - 1 := by linarith [h.two_le_cap_one, h.rise_nonneg s]
  have h2 : 1 ≤ √(H.cap 1 + H.rise s - 1) := Real.one_le_sqrt.2 h1
  have h3 : √(H.cap 1 + H.rise s - 1) ^ 2 + 1 = H.cap 1 + H.rise s := by
    rw [Real.sq_sqrt (by linarith), sub_add_cancel]
  obtain ⟨h4, h5⟩ := h.side_eq _ h2
  obtain ⟨h6, h7⟩ := h.entry_eq 1 _ h2
  have h8 : η / 2 * (1 + 1) = η := by ring
  have h9 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by simp
  cases b
  · simp only [Handle.poleTime, Handle.polePlane, Handle.plane, Bool.false_eq_true, if_false,
      one_mul]
    exact ⟨by linarith, ⟨h9, h3⟩, by rw [h4]; simp, by rw [h6, h8]⟩
  · simp only [Handle.poleTime, Handle.polePlane, Handle.plane, if_true, neg_one_mul]
    exact ⟨by linarith, ⟨h9, (congrArg (· + 1) (neg_sq _)).trans h3⟩, by rw [h5]; simp,
      by rw [h7, h8]; simp⟩

variable {E₀ E : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {N : ℕ} {ε : Bool} {P : E₀ → Matrix (Fin 2) (Fin 2) ℂ}
  {Ψ : E₀ × Matrix (Fin 2) (Fin 2) ℂ → E} {V : Set (PlaneSpace E₀ N)} {p : PlaneSpace E₀ N}

/-- The handle contains the image of its shape. -/
theorem handleMap_mem_handleSet (hP : ∀ p ∈ V, (P p.fst).trace = 1 ∧ (P p.fst).det = 0)
    {x : PlaneSpace E₀ N × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ}
    (hx : x ∈ crossSpace H.cap H.rise (handlePole P) V) :
    handleMap ε η H P Ψ x ∈ handleSet ε η H P Ψ V := by
  obtain ⟨h1, h2⟩ := hP x.1 hx.1
  refine ⟨x.1, hx.1, x.2.1, mem_sphere_zero_iff_norm.2 hx.2.1, x.2.2.1, x.2.2.2, ⟨?_, ?_⟩, rfl⟩
  · exact abs_le.1 (splitEntry_spec h1 h2 hx.2.1).2
  · dsimp only
    rw [splitEntry_eq_inner h1 h2]
    exact hx.2.2

variable (h : IsHandle η H)
include h

/-- The matrix of the handle at a pole. -/
theorem IsHandle.handleMatrix_pole {P : Matrix (Fin 2) (Fin 2) ℂ} (htr : P.trace = 1)
    (hdet : P.det = 0) (b : Bool) (s : ℝ) :
    handleMatrix ε η H P (poleVector 1 P) (H.poleTime b s) =
      (if b == ε then -η else η) • (1 - P) := by
  rw [handleMatrix, crossMatrix_poleVector htr hdet,
    splitEntry_pole htr hdet (splitPauli_poleVector htr hdet 1), (h.poleTime_spec b s).2.2.2]
  cases b <;> cases ε <;> simp

/-- **The points of the handle over the poles.** -/
theorem IsHandle.snocPoint_mem_handleSet
    (hP : ∀ p ∈ V, (P p.fst).trace = 1 ∧ (P p.fst).det = 0) (hp : p ∈ V) (b : Bool) (s : ℝ) :
    snocPoint (Ψ (p.fst, (if b == ε then -η else η) • (1 - P p.fst)), p.snd, H.polePlane b s) ∈
      handleSet ε η H P Ψ V := by
  obtain ⟨h1, h2⟩ := hP p hp
  obtain ⟨-, h3, h4, -⟩ := h.poleTime_spec b s
  refine ⟨p, hp, poleVector 1 (P p.fst), mem_sphere_zero_iff_norm.2 (norm_poleVector h1 h2
    (.inl rfl)), s, H.poleTime b s, ?_, ?_⟩
  · rwa [splitEntry_pole h1 h2 (splitPauli_poleVector h1 h2 1)]
  · rw [h.handleMatrix_pole h1 h2, h4]
    rfl

/-- The factor of the mixed blocks at the poles is real or imaginary. -/
theorem IsHandle.exists_block_pole (ε b : Bool) (s : ℝ) :
    (if ε then 1 else Complex.I) * H.block (1, H.poleTime b s) ≠ 0 ∧ ∃ r : ℝ, r ≠ 0 ∧
      r * conj ((if ε then 1 else Complex.I) * H.block (1, H.poleTime b s)) =
        (if ε then 1 else Complex.I) * H.block (1, H.poleTime b s) := by
  obtain ⟨-, ⟨h1, h2⟩, -⟩ := h.poleTime_spec b s
  dsimp only at h1 h2
  have hcap : MonotoneOn H.cap (Icc (-1) 1) := monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    h.contDiff_cap.continuous.continuousOn
    (h.contDiff_cap.differentiable (by simp)).differentiableOn
    fun u hu => (h.deriv_cap_pos u (interior_subset hu)).le
  have h3 : ∀ u ∈ Icc (-1 : ℝ) 1, H.cap u ≤ H.poleTime b s ^ 2 + 1 := fun u hu =>
    (hcap hu h1 hu.2).trans (h2 ▸ le_add_of_nonneg_right (h.rise_nonneg s))
  let q (u : ℝ) : ℂ := (if ε then 1 else Complex.I) * H.block (u, H.poleTime b s)
  have hq0 : q 1 ≠ 0 := mul_ne_zero (by cases ε <;> simp) (h.sq_block 1 h1 _ (h3 1 h1)).1
  have hqc : Continuous q := continuous_const.mul
    (h.contDiff_block.continuous.comp (by fun_prop))
  have hq2 : ∀ u ∈ Ioo (-1 : ℝ) 1, (q u ^ 2).im = 0 := fun u hu => by
    have h4 : ∃ y : ℝ, H.entry (u, H.poleTime b s) = y := by
      have h4 : 1 ≤ √(H.cap 1 + H.rise s - 1) :=
        Real.one_le_sqrt.2 (by linarith [h.two_le_cap_one, h.rise_nonneg s])
      obtain ⟨h5, h6⟩ := h.entry_eq u _ h4
      cases b
      · exact ⟨η / 2 * (1 + u), by simpa [Handle.poleTime] using h5⟩
      · exact ⟨-(η / 2 * (1 + u)), by simpa [Handle.poleTime] using h6⟩
    obtain ⟨y, hy⟩ := h4
    have h5 := (h.sq_block u (Ioo_subset_Icc_self hu) _ (h3 u (Ioo_subset_Icc_self hu))).2
    have h6 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have h7 : q u ^ 2 * (1 - u ^ 2 : ℝ) = ((if ε then 1 else -1) * (y * (y ^ 2 - η ^ 2)) : ℝ) := by
      simp only [q]
      rw [mul_pow, mul_assoc]
      push_cast
      rw [h5, hy]
      cases ε <;> simp
    have h8 := congrArg Complex.im h7
    rw [Complex.ofReal_im, Complex.im_mul_ofReal] at h8
    exact (mul_eq_zero.1 h8).resolve_right h6.ne'
  have h4 : (q 1 ^ 2).im = 0 := by
    have h4 : closure (Ioo (-1 : ℝ) 1) ⊆ {u | (q u ^ 2).im = 0} :=
      (isClosed_eq (by fun_prop) continuous_const).closure_subset_iff.2 hq2
    rw [closure_Ioo (by norm_num)] at h4
    exact h4 h1
  have h5 : ((q 1 ^ 2).re : ℂ) = q 1 ^ 2 := Complex.ext rfl (by rw [h4, Complex.ofReal_im])
  have h6 : q 1 * conj (q 1) = (Complex.normSq (q 1) : ℂ) := Complex.mul_conj _
  have h7 : Complex.normSq (q 1) ≠ 0 := (Complex.normSq_pos.2 hq0).ne'
  refine ⟨hq0, (q 1 ^ 2).re / Complex.normSq (q 1), div_ne_zero (fun h8 => ?_) h7, ?_⟩
  · rw [h8, Complex.ofReal_zero] at h5
    exact pow_ne_zero 2 hq0 h5.symm
  · change _ * conj (q 1) = q 1
    have h8 : (Complex.normSq (q 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h7
    rw [Complex.ofReal_div, h5, div_mul_eq_mul_div, div_eq_iff h8, ← h6]
    ring

omit h in
/-- The tangent vectors of the sphere at its pole by the mixed blocks. -/
theorem exists_poleVector_tangent {P B : Matrix (Fin 2) (Fin 2) ℂ} (htr : P.trace = 1)
    (hdet : P.det = 0) (hB : P * B * (1 - P) = B) {q : ℂ} {r : ℝ} (hq : q ≠ 0)
    (hr : r * conj q = q) : ∃ u, ⟪poleVector 1 P, u⟫_ℝ = 0 ∧
      q • (P * splitPauli P u * (1 - P) + (1 - P) * splitPauli P u * P) =
        B + r • blockAdjoint P B := by
  have hP := mul_self_of_trace_eq_one htr hdet
  have k1 := mul_one_sub_self hP
  have k2 := one_sub_mul_self hP
  have hb : P * (q⁻¹ • B) * (1 - P) = q⁻¹ • B := by rw [Matrix.mul_smul, Matrix.smul_mul, hB]
  have hc := blockAdjoint_upper hP hb
  have h1 : q • (q⁻¹ • B + blockAdjoint P (q⁻¹ • B)) = B + r • blockAdjoint P B := by
    have h1 : conj q ≠ 0 := (map_ne_zero _).2 hq
    rw [smul_add, smul_smul, mul_inv_cancel₀ hq, one_smul, blockAdjoint_complex_smul, smul_smul,
      map_inv₀, ← div_eq_mul_inv, ← Complex.coe_smul]
    congr 2
    rw [div_eq_iff h1, hr]
  have hM := isHermitian_add_blockAdjoint P (q⁻¹ • B)
  rw [← h1]
  generalize blockAdjoint P (q⁻¹ • B) = c at hc hM
  generalize q⁻¹ • B = b at hb hM
  have hb1 : (1 - P) * b = 0 := by
    rw [← hb, ← Matrix.mul_assoc, ← Matrix.mul_assoc, k2, Matrix.zero_mul, Matrix.zero_mul]
  have hb2 : b * P = 0 := by rw [← hb, Matrix.mul_assoc, k2, Matrix.mul_zero]
  have hc1 : P * c = 0 := by
    rw [← hc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, k1, Matrix.zero_mul, Matrix.zero_mul]
  have hc2 : c * (1 - P) = 0 := by rw [← hc, Matrix.mul_assoc, k1, Matrix.mul_zero]
  obtain ⟨u, hu⟩ := exists_metricPauli_eq (posDef_splitMetric one_pos P) hM (by
    have h2 : b.trace = ((1 - P) * b).trace := by
      rw [Matrix.trace_mul_comm, Matrix.mul_sub, Matrix.mul_one, hb2, sub_zero]
    have h3 : c.trace = (c * (1 - P)).trace := by
      rw [Matrix.trace_mul_comm, Matrix.sub_mul, Matrix.one_mul, hc1, sub_zero]
    rw [Matrix.trace_add, h2, h3, hb1, hc2, Matrix.trace_zero, add_zero])
  replace hu : splitPauli P u = b + c := hu
  refine ⟨u, ?_, ?_⟩
  · have h2 := trace_one_sub_mul_splitPauli htr hdet u
    rw [hu, Matrix.mul_add, hb1, zero_add, Matrix.trace_mul_comm, hc2, Matrix.trace_zero] at h2
    exact_mod_cast h2.symm
  · rw [hu, Matrix.mul_add, Matrix.mul_add, hc1, hb1, add_zero, zero_add, hb, hc]

/-- The matrices of the handle along a tangent line of the sphere at a pole. -/
theorem IsHandle.handleMatrix_add_smul {P : Matrix (Fin 2) (Fin 2) ℂ} (htr : P.trace = 1)
    (hdet : P.det = 0) (b : Bool) (s : ℝ) {u : EuclideanSpace ℝ (Fin 3)}
    (hu : ⟪poleVector 1 P, u⟫_ℝ = 0) (t : ℝ) :
    handleMatrix ε η H P (poleVector 1 P + t • u) (H.poleTime b s) =
      (if b == ε then -η else η) • (1 - P) +
        t • (((if ε then 1 else Complex.I) * H.block (1, H.poleTime b s)) •
          (P * splitPauli P u * (1 - P) + (1 - P) * splitPauli P u * P)) := by
  have h1 : splitEntry P (poleVector 1 P + t • u) = splitEntry P (poleVector 1 P) := by
    rw [splitEntry_eq_inner htr hdet, splitEntry_eq_inner htr hdet, inner_add_right,
      inner_smul_right, hu, mul_zero, add_zero]
  have h2 : splitPauli P (poleVector 1 P + t • u) =
      splitPauli P (poleVector 1 P) + t • splitPauli P u := by
    simp only [splitPauli, metricPauli, map_add, map_smul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  have h3 := h.handleMatrix_pole (ε := ε) htr hdet b s
  rw [handleMatrix] at h3 ⊢
  rw [h1, h2, ← h3, splitEntry_pole htr hdet (splitPauli_poleVector htr hdet 1)]
  simp only [crossMatrix, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_add, smul_comm t]
  abel

/-- **The vertical tangent vectors of the handle at the poles.** -/
theorem IsHandle.exists_snocPoint_mem_tangent [FiniteDimensional ℂ E₀] {m : ℕ}
    (hV : HigherBord.IsSubmanifold m V) (hP : ContDiff ℝ ∞ P)
    (hPV : ∀ p ∈ V, (P p.fst).trace = 1 ∧ (P p.fst).det = 0) (hΨ : ContDiff ℝ ∞ Ψ)
    (hΨ' : Differentiable ℂ Ψ) (hp : p ∈ V) (b : Bool) (s : ℝ) :
    ∃ r : ℝ, r ≠ 0 ∧ ∀ B, P p.fst * B * (1 - P p.fst) = B →
      snocPoint (fderiv ℂ Ψ (p.fst, (if b == ε then -η else η) • (1 - P p.fst))
        (0, B + r • blockAdjoint (P p.fst) B), 0, 0) ∈ tangent (handleSet ε η H P Ψ V)
          (snocPoint (Ψ (p.fst, (if b == ε then -η else η) • (1 - P p.fst)), p.snd,
            H.polePlane b s)) := by
  have : FiniteDimensional ℝ (PlaneSpace E₀ N) := FiniteDimensional.complexToReal _
  obtain ⟨hq, r, hr, hrq⟩ := h.exists_block_pole ε b s
  refine ⟨r, hr, fun B hB => ?_⟩
  obtain ⟨htr, hdet⟩ := hPV p hp
  obtain ⟨-, ⟨-, h2⟩, h3, -⟩ := h.poleTime_spec b s
  obtain ⟨u, hu, huB⟩ := exists_poleVector_tangent htr hdet hB hq hrq
  have hν : ‖poleVector 1 (P p.fst)‖ = 1 := norm_poleVector htr hdet (.inl rfl)
  let x : PlaneSpace E₀ N × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ :=
    (p, poleVector 1 (P p.fst), s, H.poleTime b s)
  let w : PlaneSpace E₀ N × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ := (0, u, 0, 0)
  have hx : x ∈ crossSpace H.cap H.rise (handlePole P) V := by
    refine ⟨hp, hν, ?_⟩
    change H.poleTime b s ^ 2 + 1 = H.cap ⟪poleVector 1 (P p.fst), poleVector 1 (P p.fst)⟫_ℝ +
      H.rise s
    rw [real_inner_self_eq_norm_sq, hν, one_pow]
    exact h2
  have hw : w ∈ Submodule.span ℝ
      (tangentConeAt ℝ (crossSpace H.cap H.rise (handlePole P) V) x) := by
    refine ((isSubmanifold_crossSpace h.toIsCross hV (contDiff_handlePole hP) fun p hp =>
      norm_poleVector (hPV p hp).1 (hPV p hp).2 (.inl rfl)).2 x hx w).2 ⟨zero_mem _, hu, ?_⟩
    change 2 * H.poleTime b s * 0 = deriv H.cap _ * (⟪fderiv ℝ (handlePole P) p 0, _⟫_ℝ +
      ⟪poleVector 1 (P p.fst), u⟫_ℝ) + deriv H.rise s * 0
    rw [hu, map_zero, inner_zero_left]
    ring
  have hd := (h.contDiff_handleMap (ε := ε) (N := N) hP hΨ).differentiable (by simp) x
  have hm : MapsTo (handleMap ε η H P Ψ) (crossSpace H.cap H.rise (handlePole P) V)
      (handleSet ε η H P Ψ V) := fun _ => handleMap_mem_handleSet hPV
  have h4 : Submodule.span ℝ (tangentConeAt ℝ (crossSpace H.cap H.rise (handlePole P) V) x) ≤
      (tangent (handleSet ε η H P Ψ V) (handleMap ε η H P Ψ x)).comap
        (fderiv ℝ (handleMap ε η H P Ψ) x).toLinearMap :=
    Submodule.span_le.2 fun w hw => Submodule.subset_span (tangentConeAt_mono hm.image_subset
      (hd.hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone hw))
  have h5 : fderiv ℝ (handleMap ε η H P Ψ) x w ∈
      tangent (handleSet ε η H P Ψ V) (handleMap ε η H P Ψ x) := h4 hw
  -- the matrices along the line in this direction
  have h6 (t : ℝ) : handlePoint ε η H P (x + t • w) =
      (p.fst, (if b == ε then -η else η) • (1 - P p.fst)) +
        t • ((0, B + r • blockAdjoint (P p.fst) B) : E₀ × Matrix (Fin 2) (Fin 2) ℂ) := by
    have h6 : x + t • w = (p, poleVector 1 (P p.fst) + t • u, s, H.poleTime b s) := by
      simp [x, w]
    rw [h6, ← huB, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero,
      ← h.handleMatrix_add_smul htr hdet b s hu t]
    rfl
  have h7 : fderiv ℝ (handlePoint ε η H P) x w = (0, B + r • blockAdjoint (P p.fst) B) := by
    have h7 : HasDerivAt (fun t : ℝ => x + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
    have h8 := ((h.contDiff_handlePoint (ε := ε) (N := N) hP).differentiable (by simp)
      (x + (0 : ℝ) • w)).hasFDerivAt.comp_hasDerivAt 0 h7
    have h9 := ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : E₀), B + r • blockAdjoint (P p.fst)
      B)).const_add (p.fst, (if b == ε then -η else η) • (1 - P p.fst))
    rw [zero_smul, add_zero] at h8
    rw [one_smul] at h9
    exact h8.unique (h9.congr_of_eventuallyEq (.of_forall h6))
  have h8 : handlePoint ε η H P x = (p.fst, (if b == ε then -η else η) • (1 - P p.fst)) :=
    Prod.ext rfl (h.handleMatrix_pole htr hdet b s)
  have h9 : fderiv ℝ (fun z : ℝ × ℝ => H.plane z.1 z.2) x.2.2 w.2.2 = 0 := map_zero _
  have h10 : handleMap ε η H P Ψ x = snocPoint (Ψ (handlePoint ε η H P x), p.snd,
    H.plane s (H.poleTime b s)) := rfl
  have h11 (z v) : fderiv ℝ Ψ z v = fderiv ℂ Ψ z v :=
    congrArg (fun L : _ →L[ℝ] _ => L v) ((hΨ' z).hasFDerivAt.restrictScalars ℝ).fderiv
  rw [h.fderiv_handleMap hP hΨ, h7, h9, h10, h8, h3, h11] at h5
  exact h5

end SymplecticKhovanov
