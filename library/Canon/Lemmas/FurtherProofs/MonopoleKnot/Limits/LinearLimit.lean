/-
Limits of solutions of linear equations of Dirac type whose coefficients converge.
-/
import Canon.Lemmas.Gauge.Patching.LimitCocycle
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.BoundedPart
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.FrameLimits
import Canon.Lemmas.FurtherProofs.PropertyP.UniqueContinuation.Connected

/-!
# Limits of solutions of linear equations

Functions on a framed manifold of dimension four solve linear equations of first order whose
coefficients converge to those of an equation of Dirac type.  If they are bounded in square mean, a
subsequence converges near each point, and a limit which is zero on an open set is zero near the
point.

## Main result

* `FurtherProofs.MonopoleKnot.exists_subseq_of_linear`: limits of solutions.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Module Filter SmoothConvergence

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- **Solutions of linear equations** whose coefficients converge to those of an equation of Dirac
type: if they are bounded in square mean, a subsequence converges near each point, and the limit has
unique continuation. -/
theorem exists_subseq_of_linear (hE : finrank ℝ E = 4) {e : Fin 4 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) {γ : Fin 4 → V →L[ℝ] W} (hγ : PropertyP.IsDiracSymbol γ)
    {O : Set M} (hO : IsOpen O) {A : ℕ → Fin 4 → M → V →L[ℝ] W} {B : ℕ → M → V →L[ℝ] W}
    (hA : ∀ n i, ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ (A n i))
    (hB : ∀ n, ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ (B n))
    (hA' : ∀ j, ∀ L ⊆ O, IsCompact L → ∀ i,
      IsSupClose e L j atTop (fun n => A n i) fun _ _ => γ i)
    (hB' : ∀ j, ∀ L ⊆ O, IsCompact L → IsSupCauchy e L j B) {w : ℕ → M → V}
    (hw : ∀ n, ContMDiff I 𝓘(ℝ, V) ∞ (w n))
    (hsol : ∀ n, ∀ y ∈ O, ∑ i, A n i y (frameDeriv e i (w n) y) + B n y (w n y) = 0)
    (hsize : ∀ L ⊆ O, IsCompact L → ∃ D : ℝ≥0, ∀ n, sobolevSize e L 0 (w n) ≤ D) {x : M}
    (hx : x ∈ O) : ∃ (s : Set M) (φ : ℕ → ℕ) (f : M → ℝ), IsOpen s ∧ x ∈ s ∧ StrictMono φ ∧
      TendstoUniformlyOn (fun n y => ‖w (φ n) y‖ ^ 2) f atTop s ∧
      ∀ U ⊆ s, IsOpen U → U.Nonempty → EqOn f 0 U → EqOn f 0 s := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  obtain ⟨K, hK, hxK, hKO⟩ := exists_compact_subset hO hx
  let r (n : ℕ) (y : M) : W := ∑ i, A n i y (frameDeriv e i (w n) y) + B n y (w n y) + 0
  have hr (j : ℕ) (L : Set M) (hLO : L ⊆ O) (hL : IsCompact L) :
      Tendsto (fun p : ℕ × ℕ => sobolevSize e L j (r p.1 - r p.2)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr fun p => sobolevSize_fun_zero.symm.trans
      (sobolevSize_congr_of_subset hL.measurableSet hO hLO (fun y hy => ?_) j)
    simp only [r, Pi.sub_apply, hsol _ y hy, sub_self]
  obtain ⟨φ, hφ, hlim⟩ := exists_subseq_of_moving hE he hγ hO (q := fun _ _ => 0) (P := 0) hA hB
    (fun _ => contMDiff_const) hA' hB' (fun _ _ _ _ => isSupClose_refl _ _) (fun _ => rfl)
    (fun _ _ _ _ _ _ => rfl) hw (fun _ _ => rfl) hr (fun L _ _ => ⟨0, fun _ _ _ => by simp⟩) hsize
    hK hKO
  obtain ⟨w₀, hw₀⟩ := exists_tendstoNearM he isOpen_interior
    (fun n y _ => (hw (φ n)).contMDiffAt) fun j L hL _ => tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (hlim j) (fun _ => zero_le) fun _ =>
        sobolevSize_mono (hL.trans interior_subset)
  -- the inequality for the limit
  obtain ⟨C, hC⟩ := (hB' 0 K hKO hK).exists_le he hB hK
  have hle (y : M) (hy : y ∈ interior K) :
      ‖∑ i, γ i (frameDeriv e i w₀ y)‖ ≤ C * ‖w₀ y‖ := by
    have hyO := hKO (interior_subset hy)
    have h1 (i : Fin 4) : Tendsto (fun n => A (φ n) i y (frameDeriv e i (w (φ n)) y)) atTop
        (𝓝 (γ i (frameDeriv e i w₀ y))) :=
      ((continuous_fst.clm_apply continuous_snd).tendsto (γ i, frameDeriv e i w₀ y)).comp
        ((((hA' 0 {y} (singleton_subset_iff.2 hyO) isCompact_singleton i).tendsto_apply
          (mem_singleton y)).comp hφ.tendsto_atTop).prodMk_nhds
            ((hw₀ y hy).frameDeriv he i).tendsto_apply)
    refine le_of_tendsto_of_tendsto' (tendsto_finsetSum Finset.univ fun i _ => h1 i).norm
      ((hw₀ y hy).tendsto_apply.norm.const_mul (C : ℝ)) fun n => ?_
    rw [eq_neg_of_add_eq_zero_left (hsol (φ n) y hyO), norm_neg]
    exact (B (φ n) y).le_of_opNorm_le (ENNReal.coe_le_coe.1 ((enorm_le_supSize (k := 0)
      (interior_subset hy)).trans (hC (φ n)))) (w (φ n) y)
  have hsmooth (y : M) (hy : y ∈ interior K) : ContMDiffAt I 𝓘(ℝ, V) ∞ w₀ y := by
    obtain ⟨U, hU, hyU, -, h⟩ := (hw₀ y hy).exists_contMDiffOn
    exact h.contMDiffAt (hU.mem_nhds hyU)
  obtain ⟨U, hU, hlimU⟩ := ((hw₀ x hxK).comp isOpen_univ (contDiff_norm_sq ℝ).contDiffOn
    (mem_univ _)).exists_nhds_norm_sub_lt
  obtain ⟨s, hsU, hs, hxs, hsc⟩ := PropertyP.exists_isOpen_isPreconnected (I := I)
    (inter_mem hU (isOpen_interior.mem_nhds hxK))
  refine ⟨s, φ, fun y => ‖w₀ y‖ ^ 2, hs, hxs, hφ, Metric.tendstoUniformlyOn_iff.2 fun ε hε =>
    (hlimU ε hε).mono fun n h y hy => ?_, fun U' hU's hU' ⟨y, hy⟩ h0 z hz => ?_⟩
  · rw [dist_comm, dist_eq_norm]
    exact h y (hsU hy).1
  · have h1 : EqOn w₀ 0 s := hγ.eqOn_zero_of_norm_sum_le he hs hsc
      (fun y hy => ((hsmooth y (hsU hy).2).of_le (WithTop.coe_le_coe.2 le_top)).contMDiffWithinAt)
      continuousOn_const (fun y hy => hle y (hsU hy).2) (hU's hy)
      (eventually_of_mem (hU'.mem_nhds hy) fun z hz =>
        norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h0 hz)))
    show ‖w₀ z‖ ^ 2 = 0
    rw [h1 hz, Pi.zero_apply, norm_zero, zero_pow two_ne_zero]

end FurtherProofs.MonopoleKnot
