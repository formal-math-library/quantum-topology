/-
The twin piece of a passage of a sweep.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Geometry.Proofs.TriplePiece
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.PassageSigns
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.SweepFamily

/-!
# The twin piece of a passage

At a passage of a fine sweep the moving crossing of the pair passes another parallel, which is
above both parallels of the pair or below both, and which both cross in one sense when they run
alike.  So near its time the sweep and the opposite sweep make a twin piece.

## Main result

* `KhovanovStudies.LasagnaBraid.isTwinPiece_passage`: **the piece of a passage.**
-/

noncomputable section

open Set Filter GlFoam FoamCat Lasagna.CableBraid
open Diagram (vertProj SameParam)
open Knot (Link)
open FurtherProofs.LasagnaBraid
open scoped Manifold Topology

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k] {m n : ℕ} {W : Winding m} {X : Exchange W n}
  {S : X.Sweep} {η σ γ d : ℝ}

/-- At a passage the waiting crossing of the pair is not over the triple point. -/
theorem vertProj_waiting_ne (h : S.IsFine η σ γ d) {u : ℝ} {a : Fin n} {υ : ℝ}
    (hu : S.IsPassage η u a υ) :
    vertProj (sweepLink h u X.fst (pairEnd S 1 u)) ≠
      vertProj (sweepLink h u X.fst (pairEnd S 0 u)) := fun he => by
  have far : ∀ {j : Fin m} {τ τ' : ℝ}, W.NearMeet η (X.comp X.fst) j τ τ' → ∀ l : ℤ,
      τ ≠ S.profile.fixedEnd u + l * (2 * Real.pi) := fun {j τ τ'} hn l hτ => by
    obtain ⟨s₀, t₀, hm, hs, -, -⟩ := hn
    have := h.fixed_far u hu.1 j s₀ t₀ hm τ hs.le
    rw [hτ, add_sub_cancel_left, Real.cos_int_mul_two_pi] at this
    exact this.not_gt h.cos_lt_one
  have iff_sign := (S.state u).parallels.sameParam_sign_iff
  rcases (Exchange.Sweep.isTripleTime h hu).sameParam_of_eq X.fst (pairEnd S 1 u) he with
    hs | hs | hs
  · obtain ⟨-, l, hl⟩ := (iff_sign X.fst X.fst (S.profile.movingEnd u)
      (S.profile.fixedEnd u)).1 hs
    exact far hu.2.2 l (by linarith)
  · exact X.fst_ne_snd hs.1.symm
  · obtain ⟨rfl, l, hl⟩ := (iff_sign a X.fst υ (S.profile.fixedEnd u)).1 hs
    exact far hu.2.2.symm l (by linarith)

/-- **The piece of a passage.** -/
theorem isTwinPiece_passage (hN : 2 ≤ N) (h : S.IsFine η σ γ d)
    (h' : S.opposite.IsFine η σ γ d) (hdir : X.dir X.fst = X.dir X.snd) {u : ℝ} {a : Fin n}
    {υ : ℝ} (hu : S.IsPassage η u a υ) :
    ∃ δ > 0, ∀ s t, u - δ < s → s < u → u < t → t < u + δ →
      IsTwinPiece N k
        (Link.Isotopy.alongTo (isLinkFamily_sweepLink h) (rfl : sweepLink h s = sweepLink h s)
          (rfl : sweepLink h t = sweepLink h t))
        (Link.Isotopy.alongTo (isLinkFamily_sweepLink h') (rfl : sweepLink h' s = sweepLink h' s)
          (rfl : sweepLink h' t = sweepLink h' t))
        (fun e => (X.fst, pairEnd S e s)) fun e => (X.fst, pairEnd S e t) := by
  set P := (S.state u).parallels
  let q : Fin 2 → ℝ → ℝ := fun e t =>
    ((X.dir X.snd : ℤ) : ℝ) * ![S.profile.movingEnd t, S.profile.fixedEnd t] e
  have hlt : |S.profile.level u| < 1 :=
    (h.eq_movingEnd hu.2.2 (S.profile.turn_ends_eq_zero hu.1).2).1
  have hlife : ∀ᶠ t in 𝓝 u, |S.profile.level t| < 1 :=
    (S.profile.contDiff_level.continuous.abs.continuousAt).eventually_lt continuousAt_const hlt
  have hev : ∀ᶠ t in 𝓝[≠] u, t ∉ eventTimes h := by
    have := ((eventTimes h).erase u).finite_toSet.isClosed.isOpen_compl.eventually_mem
      (x := u) (by simp)
    filter_upwards [this.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hne hmem
    exact ht (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, hmem⟩))
  have hc : ∀ (i : Fin n) x, sweepLink h u i x 2 = (S.winding u).height i x := fun i x =>
    curve_two (S.winding u) i x
  refine isTwinPiece_of_tripleTime (k := k) hN (isLinkFamily_sweepLink h)
    (isLinkFamily_sweepLink h') (fun t i θ => planeProj_curve_opposite S t i θ)
    (κ := ![X.fst, X.snd, a]) (τ₀ := ![pairEnd S 0 u, q 0 u, P.sign a * υ])
    (Exchange.Sweep.isTripleTime h hu) X.fst_ne_snd
    (planeDet_mul_pos_of_isPassage h hdir hu) ?_ (p := pairEnd S) (q := q)
    (continuous_pairEnd S) ?_ rfl rfl (vertProj_waiting_ne h hu) ?_ ?_ ?_
  · rcases Exchange.Sweep.IsPassage.height_cases h hu with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
    · refine .inl fun v hv => ?_
      rw [hc, hc]
      fin_cases v
      exacts [h₀, h₁, absurd rfl hv]
    · refine .inr fun v hv => ?_
      rw [hc, hc]
      fin_cases v
      exacts [h₀, h₁, absurd rfl hv]
  · intro e
    refine continuous_const.mul ?_
    fin_cases e
    exacts [S.profile.continuous_movingEnd, S.profile.continuous_fixedEnd]
  · filter_upwards [hlife] with t ht e
    have h0 : S.profile.turn t (![S.profile.movingEnd t, S.profile.fixedEnd t] e) = 0 := by
      have := S.profile.turn_ends_eq_zero ht.le
      fin_cases e
      exacts [this.2, this.1]
    exact (Exchange.Sweep.meets_pair h0).vertProj_eq
  · filter_upwards [hev] with t ht using exists_isProjectionOf_sweepLink h ht
  · filter_upwards [hev, hlife.filter_mono nhdsWithin_le_nhds] with t ht hl
    exact isTwinAt_winding h h' hl fun j x hp => ht (mem_eventTimes.2 (.inl ⟨j, x, hp⟩))

end KhovanovStudies.LasagnaBraid

end
