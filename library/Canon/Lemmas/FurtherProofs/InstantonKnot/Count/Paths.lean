/-
Homotopies and paths of metrics and perturbations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.GluedFamily
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Paths and homotopies of data

Two families of metrics and perturbations on a four-manifold with a bundle, with the same
parameters, are joined by a homotopy.  It does not move what they have in common far out.  So two
data are joined by a path, and two paths with the same ends by a disc.  Two families which agree
near a wall can be put together; so a path can be put after another one.

## Main results

* `FurtherProofs.InstantonKnot.Family.exists_homotopy`: the homotopy.
* `FurtherProofs.InstantonKnot.Family.exists_path_of_means`,
  `FurtherProofs.InstantonKnot.Family.exists_path`: the path.
* `FurtherProofs.InstantonKnot.Family.exists_pasted`: families on two sides of a wall.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter Metric
open FurtherProofs.PropertyP (FormSpace)
open Real (smoothTransition)

noncomputable section

namespace FurtherProofs.InstantonKnot.Family

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {Q : Perturbation F} {Λ Λ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']

private theorem smoothTransition_mem (s : ℝ) : smoothTransition s ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg s, smoothTransition.le_one s⟩

section Same

variable {P P' : Family F Λ} {𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))}
  (h𝒟 : Q.IsPathClosed 𝒟) (h : P.IsIn W Q 𝒟) (h' : P'.IsIn W Q 𝒟)
include h𝒟 h h'

/-- **Two families with the same parameters are joined by a homotopy.**  Where they agree far out it
does not move them. -/
theorem exists_homotopy [FiniteDimensional ℝ Λ] {r : ℝ} (hr : 0 ≤ r)
    (hP : ∀ l, r < ‖l‖ → P.AgreesAt l P' l) : ∃ R : Family F (Λ × ℝ), R.IsIn W Q 𝒟 ∧ ∀ l t,
      (t ≤ -1 / 2 ∨ r + 1 ≤ ‖l‖ → R.AgreesAt (l, t) P l) ∧
        (1 / 2 ≤ t ∨ r + 1 ≤ ‖l‖ → R.AgreesAt (l, t) P' l) := by
  have hT := smoothTransition.contDiff (n := ⊤)
  let f : ContDiffBump (0 : Λ) := ⟨r + 1 / 2, r + 1, by linarith, by linarith⟩
  have hf : ContDiff ℝ ∞ fun z : Λ × ℝ => f z.1 := f.contDiff.comp contDiff_fst
  have h1 {z : Λ × ℝ} (hz : r < ‖z.1‖) :
      (P.comp contDiff_fst).AgreesAt z (P'.comp contDiff_fst) z := hP z.1 hz
  have h2 : tsupport (fun z : Λ × ℝ => 1 - f z.1 * smoothTransition (2 - 8 * z.2 ^ 2)) ⊆
      {z | r + 1 / 2 ≤ ‖z.1‖} ∪ {z | 1 / 8 ≤ z.2 ^ 2} := by
    refine closure_minimal (fun z hz => ?_) ((isClosed_le continuous_const (by fun_prop)).union
      (isClosed_le continuous_const (by fun_prop)))
    by_contra! hc
    obtain ⟨h3, h4⟩ : ‖z.1‖ < r + 1 / 2 ∧ z.2 ^ 2 < 1 / 8 := by simpa using hc
    refine hz ?_
    dsimp only
    rw [f.one_of_mem_closedBall (mem_closedBall_zero_iff.2 h3.le),
      smoothTransition.one_of_one_le (by linarith), one_mul, sub_self]
  obtain ⟨R, hR, hR'⟩ := exists_glued
    (ψ := fun z : Λ × ℝ => smoothTransition (4 * z.2 + 1 / 2))
    (χ := fun z => 1 - f z.1 * smoothTransition (2 - 8 * z.2 ^ 2)) (hT.comp (by fun_prop))
    (fun z => smoothTransition_mem _) (contDiff_const.sub (hf.mul (hT.comp (by fun_prop))))
    (h.comp contDiff_fst) (h'.comp contDiff_fst) h𝒟 (fun z => ⟨sub_nonneg.2 (mul_le_one₀ f.le_one
      (smoothTransition_mem _).1 (smoothTransition_mem _).2), sub_le_self _ (mul_nonneg f.nonneg
        (smoothTransition_mem _).1)⟩) fun z hz => by
      rcases h2 hz with h3 | h3
      · have h4 : r < ‖z.1‖ := by linarith [show r + 1 / 2 ≤ ‖z.1‖ from h3]
        exact .inr (.inr ((continuous_fst.norm.continuousAt.eventually_const_lt h4).mono
          fun z' h5 => h1 h5))
      have h3 : 1 / 8 ≤ z.2 ^ 2 := h3
      rcases lt_or_ge z.2 (-1 / 8) with h4 | h4
      · refine .inl ?_
        filter_upwards [continuous_snd.continuousAt.eventually_lt_const h4] with z' h5
        exact smoothTransition.zero_of_nonpos (by linarith)
      · have h5 : 1 / 8 < z.2 := by nlinarith
        refine .inr (.inl ?_)
        filter_upwards [continuous_snd.continuousAt.eventually_const_lt h5] with z' h5
        exact smoothTransition.one_of_one_le (by linarith)
  refine ⟨R, hR, fun l t => ?_⟩
  have h3 (h3 : 1 / 4 ≤ t ^ 2 ∨ r + 1 ≤ ‖l‖) : 1 - f l * smoothTransition (2 - 8 * t ^ 2) = 1 := by
    rcases h3 with h3 | h3
    · rw [smoothTransition.zero_of_nonpos (by linarith), mul_zero, sub_zero]
    · rw [f.zero_of_le_dist (by rwa [dist_zero_right]), zero_mul, sub_zero]
  refine ⟨fun h4 => (hR' (l, t) (h3 (h4.imp_left fun h => by nlinarith))).1 ?_,
    fun h4 => (hR' (l, t) (h3 (h4.imp_left fun h => by nlinarith))).2 ?_⟩
  · exact h4.imp (fun h4 => smoothTransition.zero_of_nonpos (by linarith))
      fun h4 => h1 (by linarith)
  · exact h4.imp (fun h4 => smoothTransition.one_of_one_le (by linarith))
      fun h4 => h1 (by linarith)

/-- **Two families which agree near the wall `u = 0`** are put together. -/
theorem exists_pasted {u : Λ → ℝ} (hu : ContDiff ℝ ∞ u)
    (hP : ∀ l, |u l| < 1 → P.AgreesAt l P' l) : ∃ R : Family F Λ, R.IsIn W Q 𝒟 ∧
      (∀ l, u l < 1 → R.AgreesAt l P l) ∧ ∀ l, -1 < u l → R.AgreesAt l P' l := by
  obtain ⟨R, hR, hR'⟩ := exists_glued (ψ := fun l => smoothTransition (u l + 1 / 2))
    (χ := fun _ => 1) (smoothTransition.contDiff.comp (hu.add contDiff_const))
    (fun l => smoothTransition_mem _) contDiff_const h h' h𝒟 (fun _ => ⟨zero_le_one, le_rfl⟩)
    fun l _ => by
      have h1 := hu.continuous.continuousAt (x := l)
      rcases lt_or_ge (u l) (-1 / 2) with h2 | h2
      · refine .inl ?_
        filter_upwards [h1.eventually_lt_const h2] with m hm
        exact smoothTransition.zero_of_nonpos (by linarith)
      rcases lt_or_ge (1 / 2) (u l) with h3 | h3
      · refine .inr (.inl ?_)
        filter_upwards [h1.eventually_const_lt h3] with m hm
        exact smoothTransition.one_of_one_le (by linarith)
      · have h4 : |u l| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
        exact .inr (.inr ((h1.abs.eventually_lt_const h4).mono hP))
  refine ⟨R, hR, fun l hl => (hR' l rfl).1 ?_, fun l hl => (hR' l rfl).2 ?_⟩
  · rcases le_or_gt (u l) (-1 / 2) with h1 | h1
    · exact .inl (smoothTransition.zero_of_nonpos (by linarith))
    · exact .inr (hP l (abs_lt.2 ⟨by linarith, hl⟩))
  · rcases le_or_gt (1 / 2) (u l) with h1 | h1
    · exact .inl (smoothTransition.one_of_one_le (by linarith))
    · exact .inr (hP l (abs_lt.2 ⟨hl, by linarith⟩))

end Same

/-- **Two data are joined by a path of means**: of the two metrics and of the two perturbations and
the one that does not change. -/
theorem exists_path_of_means {P : Family F Λ} {P' : Family F Λ'} (h : P.IsOver W Q)
    (h' : P'.IsOver W Q) (l : Λ) (l' : Λ') : ∃ R : Family F ℝ, R.IsOver W Q ∧
      (∀ s ≤ 0, R.AgreesAt s P l) ∧ (∀ s ≥ 1, R.AgreesAt s P' l') ∧ ∀ s,
        (∃ a ∈ Icc (0 : ℝ) 1, ∀ x, (R.metric s).toFun x =
          (1 - a) • (P.metric l).toFun x + a • (P'.metric l').toFun x) ∧
        ∃ b b' : ℝ, 0 ≤ b ∧ 0 ≤ b' ∧ b + b' ≤ 1 ∧ ∀ A x, R.term s A x = Q.toFun A x +
          b • (P.term l A x - Q.toFun A x) + b' • (P'.term l' A x - Q.toFun A x) := by
  have hT := smoothTransition.contDiff (n := ⊤)
  obtain ⟨R, hR, hR'⟩ := exists_mean (h.comp (f := fun _ : ℝ => l) contDiff_const)
    (h'.comp (f := fun _ : ℝ => l') contDiff_const) (ψ := fun s => smoothTransition (4 * s - 3 / 2))
    (χ := fun s => 1 - smoothTransition (2 - 8 * (s - 1 / 2) ^ 2)) (hT.comp (by fun_prop))
    (fun s => smoothTransition_mem _) (contDiff_const.sub (hT.comp (by fun_prop))) fun s hs => by
      have h2 : tsupport (fun s : ℝ => 1 - smoothTransition (2 - 8 * (s - 1 / 2) ^ 2)) ⊆
          {s | 1 / 8 ≤ (s - 1 / 2) ^ 2} :=
        closure_minimal (fun s hs => not_lt.1 fun hc : (s - 1 / 2) ^ 2 < 1 / 8 => hs
          (sub_eq_zero.2 (smoothTransition.one_of_one_le (by linarith)).symm))
          (isClosed_le continuous_const (by fun_prop))
      have h3 : 1 / 8 ≤ (s - 1 / 2) ^ 2 := h2 hs
      rcases lt_or_ge s (3 / 8) with h4 | h4
      · refine .inl ((eventually_lt_nhds h4).mono fun s' h5 => ?_)
        exact smoothTransition.zero_of_nonpos (by linarith)
      · have h5 : 5 / 8 < s := by nlinarith
        refine .inr (.inl ((eventually_gt_nhds h5).mono fun s' h6 => ?_))
        exact smoothTransition.one_of_one_le (by linarith)
  have hχ {s : ℝ} (hs : 1 / 4 ≤ (s - 1 / 2) ^ 2) :
      1 - smoothTransition (2 - 8 * (s - 1 / 2) ^ 2) = 1 := by
    rw [smoothTransition.zero_of_nonpos (by linarith), sub_zero]
  refine ⟨R, hR, fun s hs => ?_, fun s hs => ?_, fun s => ⟨⟨_, smoothTransition_mem _, (hR' s).1⟩,
    (1 - smoothTransition (2 - 8 * (s - 1 / 2) ^ 2)) * (1 - smoothTransition (4 * s - 3 / 2)),
    (1 - smoothTransition (2 - 8 * (s - 1 / 2) ^ 2)) * smoothTransition (4 * s - 3 / 2),
    ?_, ?_, ?_, fun A x => ?_⟩⟩
  · have h1 : smoothTransition (4 * s - 3 / 2) = 0 := smoothTransition.zero_of_nonpos (by linarith)
    refine ⟨MetricFrame.Stretch.ext (funext fun x => ?_), funext₂ fun A x => ?_⟩
    · rw [(hR' s).1, h1]
      simp [comp]
    · rw [(hR' s).2, h1, hχ (by nlinarith)]
      simp [(P.agreesAt_comp contDiff_const s).2]
  · have h1 : smoothTransition (4 * s - 3 / 2) = 1 := smoothTransition.one_of_one_le (by linarith)
    refine ⟨MetricFrame.Stretch.ext (funext fun x => ?_), funext₂ fun A x => ?_⟩
    · rw [(hR' s).1, h1]
      simp [comp]
    · rw [(hR' s).2, h1, hχ (by nlinarith)]
      simp [(P'.agreesAt_comp contDiff_const s).2]
  · exact mul_nonneg (sub_nonneg.2 (smoothTransition_mem _).2)
      (sub_nonneg.2 (smoothTransition_mem _).2)
  · exact mul_nonneg (sub_nonneg.2 (smoothTransition_mem _).2) (smoothTransition_mem _).1
  · rw [← mul_add, sub_add_cancel, mul_one]
    exact sub_le_self _ (smoothTransition_mem _).1
  · rw [(hR' s).2, smul_add, smul_smul, smul_smul, ← add_assoc]
    rfl

/-- **Two data are joined by a path.** -/
theorem exists_path {𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))}
    (h𝒟 : Q.IsPathClosed 𝒟) {P : Family F Λ} {P' : Family F Λ'} (h : P.IsIn W Q 𝒟)
    (h' : P'.IsIn W Q 𝒟) (l : Λ) (l' : Λ') : ∃ R : Family F ℝ, R.IsIn W Q 𝒟 ∧
      (∀ s ≤ 0, R.AgreesAt s P l) ∧ ∀ s ≥ 1, R.AgreesAt s P' l' := by
  obtain ⟨R, hR, hR'⟩ := exists_homotopy h𝒟 (h.comp (f := fun _ : Unit => l) contDiff_const)
    (h'.comp (f := fun _ => l') contDiff_const) le_rfl fun u hu => by simp at hu
  have hf : ContDiff ℝ ∞ fun s : ℝ => ((), s - 1 / 2) := by fun_prop
  refine ⟨R.comp hf, hR.comp hf, fun s hs => (R.agreesAt_comp hf s).trans
    (((hR' () (s - 1 / 2)).1 (.inl (by linarith))).trans ⟨rfl, rfl⟩), fun s hs =>
      (R.agreesAt_comp hf s).trans (((hR' () (s - 1 / 2)).2 (.inl (by linarith))).trans ⟨rfl, rfl⟩)⟩

end FurtherProofs.InstantonKnot.Family
