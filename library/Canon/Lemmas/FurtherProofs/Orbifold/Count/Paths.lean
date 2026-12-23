/-
Homotopies and paths of metrics and perturbations, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.GluedFamily

/-!
# Paths and homotopies of data over orbifolds

## Main results

* `FurtherProofs.Orbifold.Family.exists_homotopy`: the homotopy.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter Metric
open FurtherProofs.PropertyP (FormSpace)
open Real (smoothTransition)

noncomputable section

namespace FurtherProofs.Orbifold.Family

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M]
  [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}
  {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {Q : Perturbation F} {Λ Λ' : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']

private theorem smoothTransition_mem (s : ℝ) : smoothTransition s ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg s, smoothTransition.le_one s⟩

section Same

variable {P P' : Family F Λ} {𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))}
  (h𝒟 : Q.IsPathClosed 𝒟) (h : P.IsIn W Q 𝒟) (h' : P'.IsIn W Q 𝒟)
include h𝒟 h h'

/-- **Two families with the same parameters are joined by a homotopy.**  First the perturbations are
switched off, then the metric moves to the given one.  Where the families agree far out the homotopy
does not move them. -/
theorem exists_homotopy [J.Boundaryless] [FiniteDimensional ℝ Λ] {r : ℝ} (hr : 0 ≤ r)
    (hP : ∀ l, r < ‖l‖ → P.AgreesAt l P' l) : ∃ R : Family F (Λ × ℝ), R.IsIn W Q 𝒟 ∧
      range R.localTerm ⊆ range P.localTerm ∪ range P'.localTerm ∧ ∀ l t,
        (t ≤ -1 / 2 ∨ r + 1 ≤ ‖l‖ → R.AgreesAt (l, t) P l) ∧
          (1 / 2 ≤ t ∨ r + 1 ≤ ‖l‖ → R.AgreesAt (l, t) P' l) := by
  have hT := smoothTransition.contDiff (n := ⊤)
  let f : ContDiffBump (0 : Λ) := ⟨r + 1 / 2, r + 1, by linarith, by linarith⟩
  let s (z : Λ × ℝ) : ℝ := f z.1 * smoothTransition (2 - 8 * z.2 ^ 2)
  have hs : ContDiff ℝ ∞ s := (f.contDiff.comp contDiff_fst).mul (hT.comp (by fun_prop))
  have hs0 {z : Λ × ℝ} (hz : 1 / 4 ≤ z.2 ^ 2 ∨ r + 1 ≤ ‖z.1‖) : s z = 0 := by
    rcases hz with hz | hz
    · rw [show s z = _ * _ from rfl, smoothTransition.zero_of_nonpos (by linarith), mul_zero]
    · rw [show s z = _ * _ from rfl, f.zero_of_le_dist (by rwa [dist_zero_right]), zero_mul]
  have hs1 {z : Λ × ℝ} (hz : z.2 ^ 2 ≤ 1 / 8) (hz' : ‖z.1‖ ≤ r + 1 / 2) : s z = 1 := by
    rw [show s z = _ * _ from rfl, f.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hz'),
      smoothTransition.one_of_one_le (by linarith), one_mul]
  have hs' (a b : ℝ) : ContDiff ℝ ∞ fun z => smoothTransition (a - b * s z) :=
    hT.comp (contDiff_const.sub (contDiff_const.mul hs))
  have key {P : Family F Λ} (h : P.IsIn W Q 𝒟) := (h.comp contDiff_fst).exists_shrunk h𝒟
    (hs' 2 2) (fun _ => smoothTransition_mem _) (hs' 1 2) (fun _ => smoothTransition_mem _)
    fun z => (le_total (s z) (1 / 2)).imp
      (fun h => smoothTransition.one_of_one_le (by linarith))
      fun h => smoothTransition.zero_of_nonpos (by linarith)
  obtain ⟨S, hS, hSt, -, hS0⟩ := key h
  obtain ⟨S', hS', hSt', -, hS0'⟩ := key h'
  have h1 {P S : Family F _} {z : Λ × ℝ} (hz : s z = 0)
      (h : (∀ x, (S.metric z).toFun x = (1 - smoothTransition (2 - 2 * s z)) • 1 +
        smoothTransition (2 - 2 * s z) • (P.metric z).toFun x) ∧ ∀ A x, S.term z A x =
          Q.toFun A x + smoothTransition (1 - 2 * s z) • (P.term z A x - Q.toFun A x)) :
      S.AgreesAt z P z :=
    ⟨MetricFrame.Stretch.ext (funext fun x => by simp [h.1, hz, smoothTransition.one_of_one_le]),
      funext₂ fun A x => by simp [h.2, hz, smoothTransition.one_of_one_le]⟩
  have h2 {z : Λ × ℝ} (hz : s z = 1 ∨ P.AgreesAt z.1 P' z.1) : S.AgreesAt z S' z := by
    refine ⟨MetricFrame.Stretch.ext (funext fun x => ?_), funext₂ fun A x => ?_⟩
    · rw [(hS0 z).1, (hS0' z).1]
      rcases hz with hz | hz
      · simp [hz]
      · rw [show (P.comp contDiff_fst).metric z = (P'.comp contDiff_fst).metric z from hz.1]
    · rw [(hS0 z).2, (hS0' z).2]
      rcases hz with hz | hz
      · simp [hz, smoothTransition.zero_of_nonpos]
      · rw [show (P.comp contDiff_fst).term z = (P'.comp contDiff_fst).term z from hz.2]
  obtain ⟨R, hR, hRt, -, hR'⟩ := exists_glued hS hS'
    (ψ := fun z => smoothTransition (4 * z.2 + 1 / 2)) (hT.comp (by fun_prop)) fun z => by
      rcases lt_or_ge z.2 (-1 / 8) with h3 | h3
      · exact .inl (smoothTransition.zero_of_nonpos (by linarith))
      rcases lt_or_ge (1 / 8) z.2 with h4 | h4
      · exact .inr (.inl (smoothTransition.one_of_one_le (by linarith)))
      · exact .inr (.inr (h2 ((le_or_gt ‖z.1‖ (r + 1 / 2)).imp (hs1 (by nlinarith))
          fun h5 => hP z.1 (by linarith))))
  refine ⟨R, hR, hRt.trans (union_subset_union hSt hSt'),
    fun l t => ⟨fun h3 => ((hR' (l, t)).1 ?_).trans (h1 (hs0 ?_) (hS0 _)),
      fun h3 => ((hR' (l, t)).2 ?_).trans (h1 (hs0 ?_) (hS0' _))⟩⟩
  · exact h3.imp (fun h3 => smoothTransition.zero_of_nonpos (by linarith))
      fun h3 => h2 (.inr (hP l (by linarith)))
  · exact h3.imp_left fun h3 => by nlinarith
  · exact h3.imp (fun h3 => smoothTransition.one_of_one_le (by linarith))
      fun h3 => h2 (.inr (hP l (by linarith)))
  · exact h3.imp_left fun h3 => by nlinarith

end Same

end FurtherProofs.Orbifold.Family
