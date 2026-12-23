/-
Convergence of discs off one point.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Continuity

/-!
# Convergence of discs off a point

Discs with a pole whose residue tends to zero converge off one point of the disc, uniformly on
compact sets.

## Main definitions

* `SeidelSmith.TendstoOff`: this convergence.

## Main results

* `SeidelSmith.TendstoOff.eventually_mapsTo`: compact sets are mapped near their limits.
* `SeidelSmith.TendstoOff.eventually_forall`: the same for compact parts of the strip.
-/

open Set Metric Filter HeegaardFloer FloerAnalysis
open scoped Topology unitInterval

noncomputable section

namespace SeidelSmith

variable {X : Type*} [TopologicalSpace X]

/-- The discs `u n` converge to `v` off the point `b`, uniformly on compact sets. -/
def TendstoOff (u : ℕ → C(closedBall (0 : ℂ) 1, X)) (v : C(closedBall (0 : ℂ) 1, X))
    (b : closedBall (0 : ℂ) 1) : Prop :=
  ∀ K : Set (closedBall (0 : ℂ) 1), IsCompact K → b ∉ K →
    Tendsto (fun n => (u n).restrict K) atTop (𝓝 (v.restrict K))

variable {u : ℕ → C(closedBall (0 : ℂ) 1, X)} {v : C(closedBall (0 : ℂ) 1, X)}
  {b : closedBall (0 : ℂ) 1}

/-- Compact sets off the point are mapped near their limits. -/
theorem TendstoOff.eventually_mapsTo (h : TendstoOff u v b) {K : Set (closedBall (0 : ℂ) 1)}
    (hK : IsCompact K) (hb : b ∉ K) {U : Set X} (hU : IsOpen U) (hv : MapsTo v K U) :
    ∀ᶠ n in atTop, MapsTo (u n) K U := by
  have := isCompact_iff_compactSpace.1 hK
  filter_upwards [(h K hK hb).eventually (ContinuousMap.eventually_mapsTo isCompact_univ hU
    fun z _ => hv z.2)] with n hn z hz using hn (mem_univ ⟨z, hz⟩)

/-- What holds near the values of the limit on a compact part of the strip off the point holds, in
the end, for the values there. -/
theorem TendstoOff.eventually_forall {t : ℝ × I} (h : TendstoOff u v (StripPath.stripPoint t))
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKs : K ⊆ strip) (ht : ((t.2 : ℝ), t.1) ∉ K)
    {P : ℝ × ℝ → X → Prop} (hP : ∀ q ∈ K, ∀ᶠ a in 𝓝 (q, stripForm v q), P a.1 a.2) :
    ∀ᶠ n in atTop, ∀ q ∈ K, P q (stripForm (u n) q) := by
  set g : K → closedBall (0 : ℂ) 1 := fun q =>
    StripPath.stripPoint (q.1.2, ⟨q.1.1, (hKs q.2).1⟩) with hg
  have hgc : Continuous g := by fun_prop
  have hval : ∀ (w : C(closedBall (0 : ℂ) 1, X)) (q : K), w (g q) = stripForm w q := fun w q =>
    StripPath.stripArc_eq_stripForm w _ _
  have := isCompact_iff_compactSpace.1 hK
  have hb : StripPath.stripPoint t ∉ range g := by
    rintro ⟨q, hq⟩
    obtain rfl := StripPath.stripPoint_injective hq
    exact ht q.2
  have hr := isCompact_iff_compactSpace.1 (isCompact_range hgc)
  have hc : Continuous fun a : C(range g, X) × K => (a.2.1, a.1 (rangeFactorization g a.2)) :=
    (continuous_subtype_val.comp continuous_snd).prodMk (continuous_fst.eval
      ((hgc.subtype_mk _).comp continuous_snd))
  have h1 := (isCompact_univ (X := K)).eventually_forall_of_forall_eventually
    (x₀ := v.restrict (range g)) (P := fun w q => P q.1 (w (rangeFactorization g q))) fun q _ =>
      (hc.tendsto (v.restrict (range g), q)).eventually (by
        convert hP q q.2 using 3
        exact hval v q)
  filter_upwards [(h _ (isCompact_range hgc) hb).eventually h1] with n hn q hq
  rw [← hval (u n) ⟨q, hq⟩]
  exact hn ⟨q, hq⟩ (mem_univ _)

end SeidelSmith
