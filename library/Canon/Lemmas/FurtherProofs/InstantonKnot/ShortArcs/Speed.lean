/-
The speed of curves in Riemannian manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Cylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Identification
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.LoopGauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.CirclePath
import Canon.Lemmas.FurtherProofs.InstantonKnot.ShortArcs.Near

/-!
# The speed of curves

The square of the speed of a curve is the sum of the squares of the coefficients of its velocity.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.exists_sum_coeff_sq_le`: the speeds of a family of
  closed curves are bounded.
* `FurtherProofs.InstantonKnot.MetricFrame.IsIdentification.sum_coeff_sq_eq`: the speed of a curve
  in a slice of a cylinder.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}

/-- The coefficients of a combination of the frame. -/
theorem coeff_sum_smul (T : MetricFrame I M n) (x : M) (c : Fin n → ℝ) (i : Fin n) :
    T.coeff i x (∑ j, c j • T.frame j x) = c i := by
  have h (j : Fin n) : T.coeff i x (T.frame j x) = if j = i then 1 else 0 := by
    have hk := T.mem_source_index x
    rw [T.frame_eq_sum_gauge (T.index x) j x, map_sum, ← Matrix.one_apply,
      ← T.transpose_mul_turn (T.index x) x, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul, T.coeff_gauge_apply hk]; rfl
  rw [map_sum]
  simp [map_smul, h]

/-- The square of the length in a gauge. -/
theorem sum_coeff_sq (T : MetricFrame I M n) {k : T.Index} {x : M} (hk : x ∈ T.source k)
    (v : TangentSpace I x) :
    ∑ i, T.coeff i x v ^ 2 = ∑ i, (T.isLocalFrameOn k).coeff i x v ^ 2 := by
  have h := T.sum_coeff_smul_eq hk v fun i => T.coeff i x v
  simpa only [smul_eq_mul, ← T.coeff_gauge hk, ← sq] using h

/-- **The speeds of a family of closed curves** are bounded. -/
theorem exists_sum_coeff_sq_le [FiniteDimensional ℝ E] (T : MetricFrame I M n) {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {q : ℝ × Y → M} (hq : ContMDiff 𝓘(ℝ, ℝ × Y) I ∞ q)
    (hq1 : ∀ y, Function.Periodic (fun s => q (s, y)) 1) {K : Set Y} (hK : IsCompact K) :
    ∃ a, ∀ y ∈ K, ∀ s, ∑ i, T.coeff i (q (s, y))
      (mfderiv 𝓘(ℝ) I (fun s => q (s, y)) s (1 : ℝ)) ^ 2 ≤ a ^ 2 := by
  let B (p : ℝ × Y) : ℝ := ∑ i, T.coeff i (q p) (velocity I q p) ^ 2
  have hB : Continuous B := continuous_iff_continuousAt.2 fun p => by
    have hk := T.mem_source_index (q p)
    refine ContinuousAt.congr (f := fun p' => ∑ i, (T.isLocalFrameOn (T.index (q p))).coeff i (q p')
      (velocity I q p') ^ 2) (tendsto_finsetSum _ fun i _ =>
        (contDiffAt_coeff_velocity hq hk i).continuousAt.tendsto.pow 2) ?_
    filter_upwards [hq.continuous.continuousAt.preimage_mem_nhds
      ((T.isOpen_source (T.index (q p))).mem_nhds hk)] with p' hp'
    exact (T.sum_coeff_sq hp' _).symm
  have hd {g : ℝ → ℝ × Y} {s : ℝ} (hg : HasFDerivAt g (.toSpanSingleton ℝ (1, 0)) s) :
      ∑ i, T.coeff i (q (g s)) (mfderiv 𝓘(ℝ) I (fun s => q (g s)) s (1 : ℝ)) ^ 2 = B (g s) := by
    have h := (hq.mdifferentiableAt (x := g s) (by simp)).hasMFDerivAt.comp s hg.hasMFDerivAt
    refine Finset.sum_congr rfl fun i _ => congrArg (fun v => T.coeff i (q (g s)) v ^ 2) ?_
    refine (congrArg (fun L : ℝ →L[ℝ] TangentSpace I (q (g s)) => L 1) h.mfderiv).trans ?_
    exact congrArg (mfderiv 𝓘(ℝ, ℝ × Y) I q (g s)) (one_smul ℝ ((1, 0) : ℝ × Y))
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hK |>.exists_bound_of_continuousOn
    hB.continuousOn
  refine ⟨C + 1, fun y hy s => ?_⟩
  have h1 : (fun r => q (r - ⌊s⌋, y)) = fun r => q (r, y) :=
    funext fun r => by simpa using (hq1 y).sub_int_mul_eq (x := r) ⌊s⌋
  have h2 : ∑ i, T.coeff i (q (s, y)) (mfderiv 𝓘(ℝ) I (fun s => q (s, y)) s (1 : ℝ)) ^ 2 =
      B (s - ⌊s⌋, y) := by
    refine (congrArg (fun γ : ℝ → M => ∑ i, T.coeff i (γ s) (mfderiv 𝓘(ℝ) I γ s (1 : ℝ)) ^ 2)
      h1.symm).trans (hd (g := fun r => (r - ⌊s⌋, y)) ?_)
    exact (((hasDerivAt_id s).sub_const _).prodMk (hasDerivAt_const s y)).hasFDerivAt
  have h3 := (le_abs_self _).trans (hC (s - ⌊s⌋, y)
    ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, hy⟩)
  have h4 : 0 ≤ B (s - ⌊s⌋, y) := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [h2]
  nlinarith

/-- **The speed of a curve in a slice** of a cylinder. -/
theorem IsIdentification.sum_coeff_sq_eq {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] {T' : MetricFrame I' N n}
    {T : MetricFrame I M (n + 1)} {j : OpenPartialHomeomorph (ℝ × N) M}
    (h : T'.cylinder.IsIdentification T j) {γ : ℝ → N} {t s : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ) I' γ s) (hs : (t, γ s) ∈ j.source) :
    ∑ i, T.coeff i (j (t, γ s)) (mfderiv 𝓘(ℝ) I (fun s => j (t, γ s)) s (1 : ℝ)) ^ 2 =
      ∑ i, T'.coeff i (γ s) (mfderiv 𝓘(ℝ) I' γ s (1 : ℝ)) ^ 2 := by
  let c : Fin (n + 1) → ℝ :=
    Fin.cons 0 fun i => T'.coeff i (γ s) (mfderiv 𝓘(ℝ) I' γ s (1 : ℝ))
  have h1 : mfderiv 𝓘(ℝ) I (fun s => j (t, γ s)) s (1 : ℝ) =
      ∑ i, c i • T.frame i (j (t, γ s)) := by
    have h2 := ((h.contMDiffAt hs).mdifferentiableAt (by simp)).hasMFDerivAt.comp s
      ((hasMFDerivAt_const t s).prodMk hγ.hasMFDerivAt)
    refine (congrArg (fun L : ℝ →L[ℝ] TangentSpace I (j (t, γ s)) => L 1) h2.mfderiv).trans ?_
    have h3 : ((0, mfderiv 𝓘(ℝ) I' γ s (1 : ℝ)) : ℝ × E') =
        ∑ i, c i • cylinderFrame T'.frame i (t, γ s) := by
      rw [sum_smul_cylinderFrame]
      exact Prod.ext rfl (T'.sum_coeff_smul (γ s) _).symm
    refine (congrArg (mfderiv (𝓘(ℝ, ℝ).prod I') I j (t, γ s)) h3).trans ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).trans
      (congrArg (c i • ·) (h.mfderiv_frame i _ hs))
  rw [h1]
  simp only [T.coeff_sum_smul]
  simp [Fin.sum_univ_succ, c]

end FurtherProofs.InstantonKnot.MetricFrame
