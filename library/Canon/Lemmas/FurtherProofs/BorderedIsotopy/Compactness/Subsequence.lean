/-
Subsequences of tautological maps of twisted curves with a limit.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.LimitSheets

/-!
# Subsequences with a limit

A subsequence of tautological maps of twisted curves with a limit has the same limit, and the
convergence is uniform on compact sets.

## Main results

* `BorderedFloer.Isotopy.IsLimitMap.comp`: a subsequence has the same limit.
* `BorderedFloer.Isotopy.IsLimitMap.eventually_forall_mem`: uniform convergence on compact sets.
-/

open scoped Topology
open Set Filter HeegaardFloer Metric FloerAnalysis

noncomputable section

namespace BorderedFloer.Isotopy.IsLimitMap

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z} {J : H.StructureFamily} {M : ℕ}
  {w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {W : ℝ × ℝ → SymmetricProductSpace H.Surface H.genus} {B : Set ℂ}

/-- A subsequence has the same limit. -/
theorem comp (h : IsLimitMap H J M w W B) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    IsLimitMap H J M (fun n => w (ψ n)) W B where
  curves := by
    obtain ⟨D, r, hr, hc⟩ := h.curves
    exact ⟨D, fun n => r (ψ n), hr.comp hψ, fun n => hc _⟩
  top_eq := h.top_eq
  continuousOn := h.continuousOn
  tendsto p hp := (h.tendsto p hp).comp ((hψ.tendsto_atTop.comp tendsto_fst).prodMk tendsto_snd)
  finite := h.finite
  eventually_nodup z hz hzB := by
    obtain ⟨U, hU, hev⟩ := h.eventually_nodup z hz hzB
    exact ⟨U, hU, hψ.tendsto_atTop.eventually hev⟩
  eventually_ne_puncture τ hτ := by
    obtain ⟨η, hη, hev⟩ := h.eventually_ne_puncture τ hτ
    exact ⟨η, hη, hψ.tendsto_atTop.eventually hev⟩

/-- **Uniform convergence on compact sets.** -/
theorem eventually_forall_mem (h : IsLimitMap H J M w W B) {C : Set (ℝ × ℝ)} (hC : IsCompact C)
    (hCs : C ⊆ closedStrip) {O : Set (SymmetricProductSpace H.Surface H.genus)} (hO : IsOpen O)
    (hW : ∀ p ∈ C, W p ∈ O) : ∀ᶠ n in atTop, ∀ p ∈ C, stripForm (w n) p ∈ O := by
  refine hC.induction_on (p := fun A => ∀ᶠ n in atTop, ∀ p ∈ A, stripForm (w n) p ∈ O)
    (.of_forall fun n p hp => hp.elim) (fun A A' hA h' => h'.mono fun n hn p hp => hn p (hA hp))
    (fun A A' h1 h2 => (h1.and h2).mono fun n hn p hp => hp.elim (hn.1 p) (hn.2 p)) fun p hp => ?_
  obtain ⟨P, hP, Q, hQ, hPQ⟩ :=
    eventually_prod_iff.1 ((h.tendsto p (hCs hp)).eventually (hO.mem_nhds (hW p hp)))
  exact ⟨{q | Q q}, nhdsWithin_mono p hCs hQ, hP.mono fun n hn q hq => hPQ hn hq⟩

end BorderedFloer.Isotopy.IsLimitMap
