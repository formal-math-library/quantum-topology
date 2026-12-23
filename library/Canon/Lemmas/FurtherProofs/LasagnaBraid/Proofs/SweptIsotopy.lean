/-
Isotopies through the windings of a sweep and of the opposite sweep.
-/
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.Shell
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.SweepFamily

/-!
# Isotopies through a sweep

A sweep and the opposite sweep rest near both ends of the time and have the same links there, for
the turn is `-1` or `1` and the offsets are real.  So their links are two isotopies between one
pair of links, each isotopic to the isotopy along its family from the time `0` to the time `1`.

## Main results

* `FurtherProofs.LasagnaBraid.sweepLink_opposite_ends`: one link at each end.
* `FurtherProofs.LasagnaBraid.exists_sweptIsotopies`: **the two isotopies.**
-/

noncomputable section

open Knot Set Lasagna.CableBraid
open scoped Manifold ContDiff

namespace FurtherProofs.LasagnaBraid

variable {m n : ℕ} {W : Winding m} {X : Exchange W n} {S : X.Sweep} {η σ γ d : ℝ}

/-- A turn of absolute value one puts all offsets on the real line. -/
theorem im_offset_eq_zero (Y : X.State) {τ : ℝ} (ht : |Y.turn τ| = 1) (a : Fin n) :
    (Y.offset a τ).im = 0 := by
  have h2 : Y.turn τ ^ 2 = 1 := by rw [← sq_abs, ht, one_pow]
  have hp : (X.turnPoint (Y.turn τ)).im = 0 := by simp [Exchange.turnPoint, h2]
  by_cases h1 : a = X.fst
  · subst h1
    simp [Exchange.State.offset_fst, hp]
  by_cases h3 : a = X.snd
  · subst h3
    simp [Exchange.State.offset_snd, hp]
  simp [Exchange.State.offset_of_ne _ h1 h3]

/-- A fine sweep and the opposite one have one link where the turn has absolute value one. -/
theorem sweepLink_opposite_eq (h : S.IsFine η σ γ d) {u : ℝ}
    (hu : ∀ τ, |S.profile.turn u τ| = 1) :
    sweepLink (S.isFine_opposite h) u = sweepLink h u := by
  refine Link.ext fun a θ => congrFun (congrFun (Parallels.curve_congr
    (P := (S.opposite.state u).parallels) (Q := (S.state u).parallels) rfl rfl
    (funext fun b => funext fun τ => ?_)) a) θ
  show (S.opposite.state u).offset b τ = (S.state u).offset b τ
  rw [Exchange.Sweep.offset_opposite, Complex.conj_eq_iff_im]
  exact im_offset_eq_zero (S.state u) (hu τ) b

/-- A fine sweep and the opposite one have one link at each end. -/
theorem sweepLink_opposite_ends (h : S.IsFine η σ γ d) :
    sweepLink (S.isFine_opposite h) 0 = sweepLink h 0 ∧
      sweepLink (S.isFine_opposite h) 1 = sweepLink h 1 := by
  obtain ⟨δ, hδ, hlo, hhi⟩ := S.profile.exists_still
  exact ⟨sweepLink_opposite_eq h fun τ => by rw [hlo 0 hδ]; simp,
    sweepLink_opposite_eq h fun τ => by rw [hhi 1 (by linarith)]; simp⟩

/-- A family that rests near both ends is an isotopy, which is isotopic to the one along it. -/
theorem exists_isotopy_of_still {Q : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hQ : Link.IsLinkFamily Q) {δ : ℝ} (hδ : 0 < δ) (h0 : ∀ t < δ, Q t = Q 0)
    (h1 : ∀ t > 1 - δ, Q t = Q 1) {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : Q 0 = L) (hL' : Q 1 = L') :
    ∃ f : Link.Isotopy L L', (∀ t, f.toFun t = Q t) ∧
      (Link.Isotopy.alongTo hQ hL hL').IsIsotopic f := by
  subst hL hL'
  set δ' := min δ (1 / 3)
  have hδ' : 0 < δ' := lt_min hδ (by norm_num)
  -- the time at the stage `u` between the profile and the identity
  let w : ℝ → ℝ → ℝ := fun u t =>
    Link.Isotopy.profile t + Real.smoothTransition u * (t - Link.Isotopy.profile t)
  have hw : ContDiff ℝ ∞ fun p : ℝ × ℝ => w p.1 p.2 :=
    (Link.Isotopy.contDiff_profile.comp contDiff_snd).add
      ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
        (contDiff_snd.sub (Link.Isotopy.contDiff_profile.comp contDiff_snd)))
  have hlo : ∀ u t, t < δ' → Q (w u t) = Q 0 := fun u t ht => by
    refine h0 _ ?_
    have hs := Real.smoothTransition.nonneg u
    have hs' := Real.smoothTransition.le_one u
    have := min_le_left δ (1 / 3)
    simp only [w, Link.Isotopy.profile_of_le (show t ≤ 1 / 3 by linarith [min_le_right δ (1 / 3)])]
    rcases le_total 0 t with h | h <;> nlinarith
  have hhi : ∀ u t, 1 - δ' < t → Q (w u t) = Q 1 := fun u t ht => by
    refine h1 _ ?_
    have hs := Real.smoothTransition.nonneg u
    have hs' := Real.smoothTransition.le_one u
    have := min_le_left δ (1 / 3)
    simp only [w, Link.Isotopy.profile_of_ge (show 2 / 3 ≤ t by linarith [min_le_right δ (1 / 3)])]
    rcases le_total 1 t with h | h <;> nlinarith
  let F : ℝ → Link.Isotopy (Q 0) (Q 1) := fun u =>
    { toFun := fun t => Q (w u t)
      contMDiff' := hQ.comp (φ := w u) (hw.comp (contDiff_const.prodMk contDiff_id))
      start' := ⟨δ', hδ', fun t ht => hlo u t ht⟩
      finish' := ⟨δ', hδ', fun t ht => by rw [hhi u t ht, hhi u 1 (by linarith)]⟩
      isReparametrization' := by
        rw [hhi u 1 (by linarith)]
        exact (Link.Isotopy.refl _).isReparametrization' }
  refine ⟨F 1, fun t => congrArg Q (by simp [w]), F, ?_, rfl, fun i => ?_⟩
  · refine Link.Isotopy.eq_of_toFun_eq (funext fun t => congrArg Q ?_)
    simp [w]
  · exact (hQ i).comp ((hw.contMDiff.comp
      (contMDiff_fst.prodMk_space (contMDiff_fst.comp contMDiff_snd))).prodMk
      (contMDiff_snd.comp contMDiff_snd))

/-- **A fine sweep and the opposite one give two isotopies between one pair of links**, isotopic
to the isotopies along their families. -/
theorem exists_sweptIsotopies (h : S.IsFine η σ γ d) :
    ∃ f g : Link.Isotopy (sweepLink h 0) (sweepLink h 1),
      IsSweptBy S f ∧ IsSweptBy S.opposite g ∧
      (Link.Isotopy.alongTo (isLinkFamily_sweepLink h) (rfl : sweepLink h 0 = sweepLink h 0)
        (rfl : sweepLink h 1 = sweepLink h 1)).IsIsotopic f ∧
      (Link.Isotopy.alongTo (isLinkFamily_sweepLink (S.isFine_opposite h))
        (sweepLink_opposite_ends h).1 (sweepLink_opposite_ends h).2).IsIsotopic g := by
  obtain ⟨δ, hδ, hlo, hhi⟩ := S.profile.exists_still
  have key : ∀ {Y : Exchange W n} (R : Y.Sweep) (hR : R.IsFine η σ γ d), R.profile = S.profile →
      (∀ t < δ, sweepLink hR t = sweepLink hR 0) ∧
        ∀ t > 1 - δ, sweepLink hR t = sweepLink hR 1 := by
    intro Y R hR hp
    have hs : ∀ s t, R.profile.turn s = R.profile.turn t → sweepLink hR s = sweepLink hR t :=
      fun s t e => Link.ext fun a θ => congrFun (congrFun (Parallels.curve_congr
        (P := (R.state s).parallels) (Q := (R.state t).parallels) rfl rfl
        (Exchange.State.offset_congr rfl e)) a) θ
    constructor <;> intro t ht <;> refine hs _ _ (funext fun τ => ?_) <;> rw [hp]
    · rw [hlo t ht, hlo 0 hδ]
    · rw [hhi t ht, hhi 1 (by linarith)]
  obtain ⟨f, hf, hfi⟩ := exists_isotopy_of_still (isLinkFamily_sweepLink h) hδ (key S h rfl).1
    (key S h rfl).2 (L := sweepLink h 0) (L' := sweepLink h 1) rfl rfl
  obtain ⟨g, hg, hgi⟩ := exists_isotopy_of_still (isLinkFamily_sweepLink (S.isFine_opposite h)) hδ
    (key S.opposite _ rfl).1 (key S.opposite _ rfl).2 (sweepLink_opposite_ends h).1
    (sweepLink_opposite_ends h).2
  exact ⟨f, g, fun t _ a θ => by rw [hf]; rfl, fun t _ a θ => by rw [hg]; rfl, hfi, hgi⟩

end FurtherProofs.LasagnaBraid

end
