import Canon.Lemmas.LatticeDynamics.QuasiLocalAverage
import Canon.Lemmas.LatticeDynamics.GappedSmearing
import Canon.Lemmas.LatticeDynamics.GapProjectionEigen

/-!
# The terms of a gapped Hamiltonian carried back by its spectral flow

Along a gapped segment `H₀ + r V` the spectral flow carries the ground projection at `0` to the
projection below the gap.  The averaged evolution of a term of the last Hamiltonian, carried back
by the flow, then commutes with the ground projection at `0`, and it differs from the unperturbed
term by a quasi-local element whose profile is linear in the perturbation.

* `LatticeDynamics.exists_segmentFlow`: the flow of the segment.
* `LatticeDynamics.isQuasiLocal_flowedTerm_sub`: the distance to the unperturbed term.
-/

open MeasureTheory Set
open scoped NNReal

namespace LatticeDynamics

section Algebra

variable {A : Type*} [CStarAlgebra A]

/-- The averaged evolution is additive in the element. -/
theorem smearedEvolution_add {W : ℝ → ℝ} (hW : Integrable W) {H : A} (hH : IsSelfAdjoint H)
    (a b : A) :
    smearedEvolution W H (a + b) = smearedEvolution W H a + smearedEvolution W H b := by
  have h := smearedEvolution_sum (Finset.univ : Finset Bool) hW hH fun i => cond i a b
  simpa using h

/-- The averaged generator along a segment of Hamiltonians. -/
noncomputable def segmentGenerator (W : ℝ → ℝ) (H₀ V : A) (r : ℝ) : A :=
  smearedEvolution W (H₀ + (max 0 (min r 1)) • V) V

/-- A Hamiltonian of a segment between self-adjoint elements is self-adjoint. -/
theorem isSelfAdjoint_segment {H₀ V : A} (h₀ : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V) (r : ℝ) :
    IsSelfAdjoint (H₀ + r • V) :=
  h₀.add (IsSelfAdjoint.smul (IsSelfAdjoint.all r) hV)

/-- The generator along a segment is self-adjoint. -/
theorem isSelfAdjoint_segmentGenerator (W : ℝ → ℝ) {H₀ V : A} (h₀ : IsSelfAdjoint H₀)
    (hV : IsSelfAdjoint V) (r : ℝ) : IsSelfAdjoint (segmentGenerator W H₀ V r) :=
  isSelfAdjoint_smearedEvolution W (isSelfAdjoint_segment h₀ hV _) hV

end Algebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E] {H₀ V : E →L[ℂ] E} {W g : ℝ → ℝ} {γ : ℝ} {μ : ℝ → ℝ}

/-- An averaged evolution whose weight has no Fourier integral at the frequencies above a gap
commutes with the spectral projection below the gap. -/
theorem commute_smearedEvolution_gapProjection {H B : E →L[ℂ] E} (hg : Integrable g)
    (hF : ∀ c : ℝ, γ ≤ |c| → ∫ t, (g t : ℂ) * Complex.exp ((c * t : ℝ) * Complex.I) = 0)
    (hH : IsSelfAdjoint H) {μ₀ : ℝ} (hgap : spectrum ℝ H ∩ Ioo μ₀ (μ₀ + γ) = ∅)
    (hB : IsSelfAdjoint B) : Commute (smearedEvolution g H B) (gapProjection H μ₀) := by
  refine commute_smearedEvolution_of_gap hg hF hH
    (isStarProjection_gapProjection H (finite_spectrum_real H) μ₀)
    ((Commute.refl H).cfc_real _).symm (fun a b φ ψ hφ hψ hHφ hHψ hPφ hPψ => ?_) hB
  rw [gapProjection, cfc_apply_eigenvector hH _ hHφ, smul_eq_zero] at hPφ
  rw [gapProjection, cfc_apply_eigenvector hH _ hHψ] at hPψ
  have ha : μ₀ < a := not_le.1 fun h => by
    simpa [indicator_of_mem (mem_Iic.2 h)] using hPφ.resolve_right hφ
  have hb : b ≤ μ₀ := not_lt.1 fun h => hψ (by
    simpa [indicator_of_notMem (fun h' => not_le.2 h (mem_Iic.1 h'))] using hPψ.symm)
  have hmem : a ∈ spectrum ℝ H := by
    rw [← spectrum.preimage_algebraMap (R := ℝ) ℂ, mem_preimage]
    refine spectrum.mem_iff.2 fun hu => hφ ?_
    obtain ⟨w, hw⟩ := hu
    have h0 : (w : E →L[ℂ] E) φ = 0 := by
      rw [hw]
      simp [Algebra.algebraMap_eq_smul_one, hHφ]
    calc φ = ((↑w⁻¹ : E →L[ℂ] E) * (w : E →L[ℂ] E)) φ := by rw [Units.inv_mul]; simp
      _ = (↑w⁻¹ : E →L[ℂ] E) ((w : E →L[ℂ] E) φ) := rfl
      _ = 0 := by rw [h0, map_zero]
  have ha' : μ₀ + γ ≤ a :=
    not_lt.1 fun h => (eq_empty_iff_forall_notMem.1 hgap) a ⟨hmem, ha, h⟩
  exact le_trans (by linarith) (le_abs_self _)

/-- **The flow of a gapped segment.** It is a family of unitaries from `1` whose last member
carries the projection below the gap at `0` to the one at `1`. -/
theorem exists_segmentFlow (h₀ : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V) (hW : Integrable W)
    (hγ : 0 < γ)
    (hF : ∀ ω : ℝ, γ ≤ |ω| →
      ∫ t, (W t : ℂ) * Complex.exp ((ω * t : ℝ) * Complex.I) = -Complex.I / ω)
    (hμ : ContinuousOn μ (Icc 0 1))
    (hgap : ∀ r ∈ Icc (0 : ℝ) 1, spectrum ℝ (H₀ + r • V) ∩ Ioo (μ r) (μ r + γ) = ∅) :
    ∃ U : ℝ → E →L[ℂ] E, U 0 = 1 ∧ (∀ r, U r ∈ unitary (E →L[ℂ] E)) ∧
      (∀ r, HasDerivAt U (generatorField (segmentGenerator W H₀ V) r (U r)) r) ∧
      gapProjection (H₀ + V) (μ 1) * U 1 = U 1 * gapProjection H₀ (μ 0) := by
  have hclamp : Continuous fun r : ℝ => max 0 (min r 1) :=
    continuous_const.max (continuous_id.min continuous_const)
  have hcont : Continuous (segmentGenerator W H₀ V) :=
    continuous_smearedEvolution hW (continuous_const.add (hclamp.smul continuous_const))
      (fun r => isSelfAdjoint_segment h₀ hV _) continuous_const
  have hbd : ∀ r, ‖segmentGenerator W H₀ V r‖ ≤ (((∫ t, |W t|) * ‖V‖).toNNReal : ℝ≥0) :=
    fun r => (norm_smearedEvolution_le hW (isSelfAdjoint_segment h₀ hV _) V).trans
      (Real.le_coe_toNNReal _)
  obtain ⟨U, hU0, hUu, hU⟩ :=
    exists_unitary_solution hcont (isSelfAdjoint_segmentGenerator W h₀ hV) hbd
  refine ⟨U, hU0, hUu, hU, ?_⟩
  have hgen : ∀ r ∈ Icc (0 : ℝ) 1,
      smearedEvolution W (H₀ + r • V) V = segmentGenerator W H₀ V r := fun r hr => by
    rw [segmentGenerator, min_eq_left hr.2, max_eq_right hr.1]
  have key := spectralFlow_conj_gapProjection (H := fun r => H₀ + r • V) (H' := fun _ => V)
    hW hγ hF (fun r _ => isSelfAdjoint_segment h₀ hV r) (fun _ _ => hV)
    (fun r _ => finite_spectrum_real _) hgap hμ
    (fun r _ => by
      simpa using (((hasDerivAt_id r).smul_const V).const_add H₀).hasDerivWithinAt (s := Icc 0 1))
    (fun r _ => hUu r)
    (fun r hr => (hU r).hasDerivWithinAt.congr_deriv (by
      simp only [generatorField, hgen r hr]))
    (s := 0) (t := 1) (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  simpa [hU0] using key

/-- The averaged term of the last Hamiltonian, carried back by the flow, commutes with the
projection below the gap at `0`. -/
theorem commute_flowedTerm (h₀ : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V) (hg : Integrable g)
    (hF : ∀ c : ℝ, γ ≤ |c| → ∫ t, (g t : ℂ) * Complex.exp ((c * t : ℝ) * Complex.I) = 0)
    {μ₁ : ℝ} (hgap : spectrum ℝ (H₀ + V) ∩ Ioo μ₁ (μ₁ + γ) = ∅) {U p B : E →L[ℂ] E}
    (hU : U ∈ unitary (E →L[ℂ] E)) (hflow : gapProjection (H₀ + V) μ₁ * U = U * p)
    (hB : IsSelfAdjoint B) :
    Commute (star U * smearedEvolution g (H₀ + V) B * U) p := by
  have hc := commute_smearedEvolution_gapProjection hg hF (h₀.add hV) hgap hB
  set X := smearedEvolution g (H₀ + V) B
  set Q := gapProjection (H₀ + V) μ₁
  have hflow' : star U * Q = p * star U := by
    calc star U * Q = star U * (Q * U) * star U := by
          simp only [mul_assoc, Unitary.mul_star_self_of_mem hU, mul_one]
      _ = _ := by rw [hflow, ← mul_assoc (star U), Unitary.star_mul_self_of_mem hU, one_mul]
  calc star U * X * U * p = star U * X * (U * p) := mul_assoc _ _ _
    _ = star U * (X * Q) * U := by rw [← hflow]; simp only [mul_assoc]
    _ = star U * Q * X * U := by rw [hc.eq, ← mul_assoc]
    _ = p * (star U * X * U) := by rw [hflow']; simp only [mul_assoc]

omit [FiniteDimensional ℂ E] in
/-- **The flowed term is close to the unperturbed one.** -/
theorem isQuasiLocal_flowedTerm_sub {X : Type*} [Fintype X] [DecidableEq X]
    {P : Finset X → StarSubalgebra ℂ (E →L[ℂ] E)} {G : SiteGeometry X} {u : X}
    (hP : IsLocalNet P) (htop : P Finset.univ = ⊤) (h₀ : IsSelfAdjoint H₀) (hV : IsSelfAdjoint V)
    (hg : Integrable g) (hg1 : ∫ t, g t = 1)
    (hmom : ∀ k : ℕ, Integrable fun t => (1 + |t|) ^ k * |g t|)
    {Mh MU : ℕ → ℝ} {qh qU : ℕ → ℕ} (hMh : ∀ k, 0 ≤ Mh k) (hMU : ∀ k, 0 ≤ MU k)
    (hevol : ∀ t, IsSpreading P G u (heisenberg (H₀ + V) t) (fun k => (1 + |t|) ^ k * Mh k) qh)
    {U : ℝ → E →L[ℂ] E} (hU0 : U 0 = 1)
    (hU : ∀ r, HasDerivAt U (generatorField (segmentGenerator W H₀ V) r (U r)) r)
    (hflow : ∀ r ∈ Icc (0 : ℝ) 1, IsSpreading P G u (fun a => star (U r) * a * U r) MU qU)
    {q v : E →L[ℂ] E} (hqH : Commute H₀ q) {C₁ C₂ C₃ : ℕ → ℝ}
    (h₁ : IsQuasiLocal P G u (Complex.I • (V * q - q * V)) C₁) (h₂ : IsQuasiLocal P G u v C₂)
    (h₃ : ∀ r ∈ Icc (0 : ℝ) 1, IsQuasiLocal P G u
      (Complex.I • (segmentGenerator W H₀ V r * q - q * segmentGenerator W H₀ V r)) C₃) :
    IsQuasiLocal P G u (star (U 1) * smearedEvolution g (H₀ + V) (q + v) * U 1 - q) fun k =>
      spreadProfile MU qU (fun j => (∫ t, (1 + |t|) ^ (j + 1) * |g t|) * spreadProfile Mh qh C₁ j
        + (∫ t, (1 + |t|) ^ j * |g t|) * spreadProfile Mh qh C₂ j) k +
      spreadProfile MU qU C₃ k := by
  have hH := h₀.add hV
  have e : (H₀ + V) * q - q * (H₀ + V) = V * q - q * V := by
    rw [add_mul, mul_add, hqH.eq]
    abel
  have ha := isQuasiLocal_smearedEvolution_sub_self hP htop hg hg1 hmom hH hMh hevol
    (a := q) (C := C₁) (by rwa [e])
  have hb := h₂.smearedEvolution hP htop hg hmom hH hMh hevol
  have hc := (ha.add hb).conj hP htop hMU (hflow 1 (right_mem_Icc.2 zero_le_one))
  have hd := IsQuasiLocal.conj_sub hP htop (isSelfAdjoint_segmentGenerator W h₀ hV) hU0
    zero_le_one (fun r _ => (hU r).hasDerivWithinAt) hMU hflow (a := q) h₃
  have hsum := hc.add hd
  simp only [one_mul] at hsum
  rw [smearedEvolution_add hg hH]
  convert hsum using 1
  rw [mul_add, add_mul, mul_add, add_mul, mul_sub, sub_mul]
  abel

end LatticeDynamics
