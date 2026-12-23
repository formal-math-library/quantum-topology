/-
The short pairs of a sweep at its two contacts.
-/
import Canon.Lemmas.Diagram.EventBigon
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Shell.Proofs.ShortPair
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.SweepFamily

/-!
# The pair of a sweep at the birth and at the death

Let the two parallels of the pair of a fine sweep have one direction.  At a contact they touch
with one velocity, the upper one being the same at both contacts.  Just inside the life the two
crossings of the pair are short: at the birth the fixed end comes first along the component, at
the death the moving end comes first and the fixed one a turn later.

## Main results

* `KhovanovStudies.LasagnaBraid.exists_isShortPair_sweepLink`: the tangencies and the short pairs.
-/

noncomputable section

open FoamCat Knot Set Metric Filter Lasagna.CableBraid FurtherProofs.LasagnaBraid
open Diagram (vertProj IsTangencyTime)
open scoped Manifold Topology RealInnerProductSpace

namespace KhovanovStudies.LasagnaBraid

variable {m n : ℕ} {W : Winding m} {X : Exchange W n} {S : X.Sweep} {η σ γ d : ℝ}

/-- One parallel of the pair is the upper one at all crossings of the pair. -/
theorem exists_upper (S : X.Sweep) : ∃ hi lo,
    (hi = X.fst ∧ lo = X.snd ∨ hi = X.snd ∧ lo = X.fst) ∧
      ∀ u x, S.profile.turn u x = 0 →
        (S.winding u).height lo ((S.state u).parallels.sign lo * x) <
          (S.winding u).height hi ((S.state u).parallels.sign hi * x) := by
  rcases X.liftSign_ne_zero.lt_or_gt with hl | hl
  · refine ⟨X.snd, X.fst, Or.inr ⟨rfl, rfl⟩, fun u x h0 => ?_⟩
    nlinarith [Exchange.Sweep.height_fst_sub_snd (S := S) h0, S.width_pos]
  · refine ⟨X.fst, X.snd, Or.inl ⟨rfl, rfl⟩, fun u x h0 => ?_⟩
    nlinarith [Exchange.Sweep.height_fst_sub_snd (S := S) h0, S.width_pos]

/-- At a contact the two parallels of a pair of one direction have one velocity. -/
theorem deriv_vertProj_snd_eq_fst (hdir : X.dir X.fst = X.dir X.snd) {u : ℝ}
    (hu : |S.profile.level u| = 1) :
    deriv (fun t => vertProj ((S.winding u).curve X.snd t))
        ((X.dir X.fst : ℤ) * S.profile.movingEnd u) =
      deriv (fun t => vertProj ((S.winding u).curve X.fst t))
        ((X.dir X.fst : ℤ) * S.profile.movingEnd u) := by
  set P := (S.state u).parallels
  have hsign : P.sign X.snd = P.sign X.fst := congrArg (fun e : ℤˣ => ((e : ℤ) : ℝ)) hdir.symm
  have h0 := (S.profile.turn_ends_eq_zero hu.le).2
  have hB : deriv (S.profile.turn u) (S.profile.movingEnd u) = 0 := by
    rw [S.profile.deriv_turn_zero h0, Profile.movingEnd, add_sub_cancel_left, Real.sin_arccos,
      ← sq_abs, hu]
    simp
  have hr := (Exchange.Sweep.meets_pair (S := S) h0).2.1
  have hd1 := S.deriv_radius_winding u X.fst (S.profile.movingEnd u)
  have hd2 := S.deriv_radius_winding u X.snd (S.profile.movingEnd u)
  simp only [if_pos, if_neg X.fst_ne_snd.symm, hB, X.comp_snd, mul_zero, neg_zero] at hd1 hd2
  have ht : (S.winding u).turns X.snd = (S.winding u).turns X.fst := by
    change X.dir X.snd * W.turns (X.comp X.snd) = X.dir X.fst * W.turns (X.comp X.fst)
    rw [hdir, X.comp_snd]
  rw [hsign] at hd2 hr
  change deriv _ (P.sign X.fst * _) = deriv _ (P.sign X.fst * _)
  rw [Winding.deriv_vertProj_curve, Winding.deriv_vertProj_curve, ht, hd2, ← hd1, ← hr]

/-- **The short pairs at the contacts of a sweep.** -/
theorem exists_isShortPair_sweepLink (h : S.IsFine η σ γ d)
    (hdir : X.dir X.fst = X.dir X.snd) :
    ∃ (hi lo : Fin n) (forth : Bool), hi ≠ lo ∧ ∀ u, |S.profile.level u| = 1 →
      ∃ s, IsTangencyTime (fun u i t => vertProj (sweepLink h u i t)) u hi lo s s ∧
        sweepLink h u lo s 2 < sweepLink h u hi s 2 ∧
        0 < ⟪deriv (fun θ => vertProj (sweepLink h u hi θ)) s,
          deriv (fun θ => vertProj (sweepLink h u lo θ)) s⟫ ∧
        ∀ ρ > 0, ∃ δ > 0, ∀ v, |v - u| < δ → |S.profile.level v| < 1 →
          IsShortPair (sweepLink h) u v (vertProj (sweepLink h u hi s)) ρ
            (if S.profile.level u = 1 then forth else !forth)
            (fun a => (X.fst, pairEnd S a v)) hi lo := by
  obtain ⟨hi, lo, hpair, hup⟩ := exists_upper S
  have hhi : hi = X.fst ∨ hi = X.snd := hpair.imp And.left And.left
  have hlo : lo = X.fst ∨ lo = X.snd := hpair.symm.imp And.right And.right
  have hne : hi ≠ lo := by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [X.fst_ne_snd, X.fst_ne_snd.symm]
  set ε : ℝ := ((X.dir X.fst : ℤ) : ℝ) with hε
  have hsign : ∀ {a}, (a = X.fst ∨ a = X.snd) → ∀ u, (S.state u).parallels.sign a = ε := by
    rintro a (rfl | rfl) u
    exacts [rfl, congrArg (fun e : ℤˣ => ((e : ℤ) : ℝ)) hdir.symm]
  refine ⟨hi, lo, decide (X.dir X.fst = 1), hne, fun u hu => ?_⟩
  set τ := S.profile.movingEnd u with hτ
  have hz := (S.profile.turn_ends_eq_zero hu.le).2
  refine ⟨ε * τ, ?_, ?_, ?_, fun ρ hρ => ?_⟩
  · have ht : IsTangencyTime (fun u i t => vertProj (sweepLink h u i t)) u X.fst X.snd
        (ε * τ) (ε * τ) := by
      have := Exchange.Sweep.isTangencyTime h hu
      rwa [hsign (.inr rfl)] at this
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [ht, ht.symm]
  · have := hup u τ hz
    rw [hsign hhi, hsign hlo] at this
    simpa only [sweepLink, Winding.link_apply, curve_two] using this
  · have hv : ∀ {a}, (a = X.fst ∨ a = X.snd) →
        deriv (fun θ => vertProj ((S.winding u).curve a θ)) (ε * τ) =
          deriv (fun θ => vertProj ((S.winding u).curve X.fst θ)) (ε * τ) := by
      rintro a (rfl | rfl)
      exacts [rfl, deriv_vertProj_snd_eq_fst hdir hu]
    simp only [sweepLink, Winding.link_apply]
    rw [hv hhi, hv hlo]
    exact real_inner_self_pos.2 (Winding.deriv_vertProj_curve_ne_zero X.fst _)
  -- the parameters of the two crossings, the fixed end counted a turn later at the death
  obtain ⟨k, hk, hk'⟩ : ∃ k : ℤ, S.profile.fixedEnd u + k * (2 * Real.pi) = τ ∧
      (S.profile.level u = 1 ∧ k = 0 ∨ S.profile.level u = -1 ∧ k = 1) := by
    rcases (abs_eq zero_le_one).1 hu with e | e
    · exact ⟨0, by simp [hτ, Profile.fixedEnd, Profile.movingEnd, e], .inl ⟨e, rfl⟩⟩
    · refine ⟨1, ?_, .inr ⟨e, rfl⟩⟩
      rw [hτ, Profile.fixedEnd, Profile.movingEnd, e, Real.arccos_neg_one]
      push_cast
      ring
  set kk : Fin 2 → ℤ := ![0, k]
  set x : ℝ → Fin 2 → ℝ := fun v => ![S.profile.movingEnd v, S.profile.fixedEnd v] with hx
  set μ : ℝ → Fin 2 → ℝ := fun v a => ε * (x v a + kk a * (2 * Real.pi)) with hμ
  have hμu : ∀ a, μ u a = ε * τ := Fin.forall_fin_two.2
    ⟨by simp [hμ, hx, kk, hτ], by simp [hμ, hx, kk, ← hk]⟩
  -- all branches of the pair keep near the tangency
  set c := vertProj (sweepLink h u hi (ε * τ))
  have hc : ∀ {a}, (a = X.fst ∨ a = X.snd) → vertProj (sweepLink h u a (ε * τ)) = c := by
    intro a ha
    have := fun {b} hb => Exchange.Sweep.vertProj_eq_of_pair (S := S) (u := u) hu.le (a := b) hb
      (τ := τ) (k := 0) (by simp [hτ])
    have h1 := this ha
    have h2 := this hhi
    rw [hsign ha] at h1
    rw [hsign hhi] at h2
    exact h1.trans h2.symm
  have hev : ∀ a, a = X.fst ∨ a = X.snd →
      ∀ᶠ p : ℝ × ℝ in 𝓝 (u, ε * τ), vertProj (sweepLink h p.1 a p.2) ∈ closedBall c ρ := by
    intro a ha
    have hcont : Continuous fun p : ℝ × ℝ => vertProj (sweepLink h p.1 a p.2) :=
      Diagram.vertProjL.continuous.comp (isLinkFamily_sweepLink h a).continuous
    refine hcont.continuousAt.eventually_mem ?_
    rw [hc ha]
    exact closedBall_mem_nhds c hρ
  obtain ⟨r, hr, hball⟩ := eventually_nhds_iff_ball.1
    ((hev X.fst (.inl rfl)).and (hev X.snd (.inr rfl)))
  have hnear : ∀ {a}, (a = X.fst ∨ a = X.snd) → ∀ {v w}, |v - u| < r → |w - ε * τ| < r →
      vertProj (sweepLink h v a w) ∈ closedBall c ρ := by
    intro a ha v w hv hw
    have := hball (v, w) (mem_ball.2 (max_lt hv hw))
    rcases ha with rfl | rfl
    exacts [this.1, this.2]
  have hcont : ∀ a, Continuous fun v => μ v a := Fin.forall_fin_two.2
    ⟨continuous_const.mul (S.profile.continuous_movingEnd.add continuous_const),
      continuous_const.mul (S.profile.continuous_fixedEnd.add continuous_const)⟩
  obtain ⟨δ, hδ, hδ'⟩ := eventually_nhds_iff_ball.1 ((eventually_all (ι := Fin 2)).2 fun a =>
    (hcont a).continuousAt.eventually_mem (x := u) (ball_mem_nhds _ hr))
  refine ⟨min δ r, lt_min hδ hr, fun v hv hl => ?_⟩
  have hμv : ∀ a, |μ v a - ε * τ| < r := fun a => by
    have := mem_ball.1 (hδ' v (mem_ball.2 (hv.trans_le (min_le_left _ _))) a)
    rwa [hμu a, Real.dist_eq] at this
  have hu0 : |u - u| < r := by simpa using hr
  have hvr : |v - u| < r := hv.trans_le (min_le_right _ _)
  have hzero : ∀ a, S.profile.turn v (x v a) = 0 := Fin.forall_fin_two.2
    ⟨(S.profile.turn_ends_eq_zero hl.le).2, (S.profile.turn_ends_eq_zero hl.le).1⟩
  -- the fixed end is first at the birth and the moving one at the death
  have horder : bif (if S.profile.level u = 1 then decide (X.dir X.fst = 1)
      else !decide (X.dir X.fst = 1)) then μ v 1 < μ v 0 else μ v 0 < μ v 1 := by
    have h0 : 0 < Real.arccos (S.profile.level v) := Real.arccos_pos.2 (abs_lt.1 hl).2
    have h1 : Real.arccos (S.profile.level v) < Real.pi := Real.arccos_lt_pi.2 (abs_lt.1 hl).1
    rcases hk' with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;>
      rcases Int.units_eq_one_or (X.dir X.fst) with hd | hd <;>
      simp only [hμ, hx, kk, hε, e, hd, Profile.movingEnd, Profile.fixedEnd] <;>
      norm_num <;> linarith [(abs_lt.1 hl).1, (abs_lt.1 hl).2]
  have harc : ∀ {a}, (a = X.fst ∨ a = X.snd) →
      IsShortArc (sweepLink h) u v c ρ (if S.profile.level u = 1 then decide (X.dir X.fst = 1)
        else !decide (X.dir X.fst = 1)) a (μ v) := by
    intro a ha
    have hw : ∀ w ∈ uIcc (μ v 1) (μ v 0), |w - ε * τ| < r := fun w hw =>
      mem_ball.1 ((convex_ball (ε * τ) r).ordConnected.uIcc_subset (mem_ball.2 (hμv 1))
        (mem_ball.2 (hμv 0)) hw)
    exact ⟨horder, fun w hw' => hnear ha hu0 (hw w hw'), fun w hw' => hnear ha hvr (hw w hw')⟩
  refine ⟨hne, fun a => ?_, μ v, μ v, fun a => ?_, ?_, harc hhi, harc hlo⟩
  · change vertProj ((S.winding u).curve X.fst (ε * x v a)) ∈ closedBall c ρ
    have h1 := hnear (.inl rfl) hu0 (hμv a)
    simp only [sweepLink, Winding.link_apply, hμ, mul_add] at h1
    rwa [show ε * (kk a * (2 * Real.pi)) = ((X.dir X.fst * kk a : ℤ) : ℝ) * (2 * Real.pi) from
      (S.state u).parallels.sign_mul_turns X.fst (kk a),
      (Winding.periodic_curve (W := S.winding u) X.fst).int_mul] at h1
  · have hp : ∀ {b}, (b = X.fst ∨ b = X.snd) → planeProj (sweepLink h v b (μ v a)) =
        planeProj (sweepLink h v X.fst (pairEnd S a v)) := fun {b} hb => by
      have := planeProj_eq_of_pair (S := S) (u := v) (hzero a) hb (k := kk a) rfl
      rwa [hsign hb] at this
    exact ⟨hp hhi, hp hlo⟩
  · have hz1 : S.profile.turn v (x v 1 + kk 1 * (2 * Real.pi)) = 0 := by
      rw [(S.profile.periodic_turn v).int_mul, hzero 1]
    have := hup v _ hz1
    rw [hsign hhi, hsign hlo] at this
    simpa only [sweepLink, Winding.link_apply, curve_two] using this

end KhovanovStudies.LasagnaBraid

end
