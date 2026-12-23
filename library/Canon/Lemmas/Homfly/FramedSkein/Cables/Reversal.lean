/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Homfly.SolidTorusSkein
import Canon.Lemmas.Homfly.FramedSkein.Cables.Action
import Canon.Lemmas.Homfly.FramedSkein.Cables.TorusWord
import Canon.Lemmas.Homfly.FramedSkein.Spanning.Reverse

/-!
# The flip of the solid torus on the curves `A_m`

The half turn of the solid torus takes the loop on the circle around the core to the same loop
with another phase, run backwards.  So it exchanges `A_m` and `A_(-m)`.

## Main results

* `Homfly.Cables.flip_windingClosure`: the flip of `A_m` is `A_(-m)`.
-/

open Skein Set
open scoped Manifold ContDiff

noncomputable section

namespace Homfly.Cables

open FramedAnnulus
open Braid (IsConfLoop ConfHomotopic strandPerm)
open Braid.ClosedBraid (torusRadius torusHeight torusAngle trackRadius trackHeight trackU_zero
  trackV_zero isConfLoop_torus sameCycle_finRotate_pow minimalPeriod_finRotate_pow
  isConfLoop_strandPos strandPos contDiff_trackRadius contDiff_trackHeight)

/-- The flip is an involution of the skein. -/
theorem flip_flip {R : Type*} [CommRing R] (a z δ : R)
    (x : FramedSkeinAlgebra annulusOrientation a z δ) : flip a z δ (flip a z δ x) = x := by
  refine LinearMap.congr_fun (f := (flip a z δ).comp (flip a z δ)) (g := LinearMap.id)
    (FramedSkein.hom_ext fun n b hb => ?_) x
  rw [LinearMap.comp_apply, flip, FramedSkein.map_mk, FramedSkein.map_mk, LinearMap.id_apply]
  congr 1
  funext i p
  simp [flipAcross]

/-- The phases of a torus loop give homotopic loops. -/
theorem confHomotopic_torus_phases {m : ℕ} (hm : 0 < m) (c : ℝ) :
    ConfHomotopic (finRotate m ^ 1) (torusRadius m 1 0 c) (torusHeight m 1 0 c)
      (torusRadius m 1 0 0) (torusHeight m 1 0 0) := by
  have hψ : ∀ k : Fin m, ContDiff ℝ ∞ fun p : ℝ × ℝ => torusAngle m 1 ((1 - p.1) * c) k p.2 :=
    fun k => by unfold torusAngle; fun_prop
  exact ⟨fun u => torusRadius m 1 0 ((1 - u) * c), fun u => torusHeight m 1 0 ((1 - u) * c),
    fun k => contDiff_trackRadius contDiff_const (hψ k) (fun _ => le_rfl) fun _ => zero_lt_one,
    fun k => contDiff_trackHeight contDiff_const (hψ k) (fun _ => le_rfl) fun _ => zero_lt_one,
    fun _ _ => isConfLoop_torus hm one_pos le_rfl zero_lt_one _, by simp, by simp, by simp,
    by simp⟩

/-- Two loops of one point are homotopic. -/
theorem confHomotopic_one {π : Equiv.Perm (Fin 1)} {r z r' z' : Fin 1 → ℝ → ℝ}
    (h : IsConfLoop π r z) (h' : IsConfLoop π r' z') : ConfHomotopic π r z r' z' := by
  refine ⟨fun u k θ => (1 - Real.smoothTransition u) * r k θ + Real.smoothTransition u * r' k θ,
    fun u k θ => (1 - Real.smoothTransition u) * z k θ + Real.smoothTransition u * z' k θ,
    fun k => ?_, fun k => ?_, fun u _ => ⟨fun k => ?_, fun k => ?_, fun k θ => ?_,
      fun _ _ _ _ _ => Subsingleton.elim _ _, fun k θ => ?_, fun k θ => ?_⟩, ?_, ?_, ?_, ?_⟩
  any_goals simp [Real.smoothTransition.zero, Real.smoothTransition.one]
  · exact ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
      ((h.contDiff_r k).comp contDiff_snd)).add
      ((Real.smoothTransition.contDiff.comp contDiff_fst).mul ((h'.contDiff_r k).comp contDiff_snd))
  · exact ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
      ((h.contDiff_z k).comp contDiff_snd)).add
      ((Real.smoothTransition.contDiff.comp contDiff_fst).mul ((h'.contDiff_z k).comp contDiff_snd))
  · exact (contDiff_const.mul (h.contDiff_r k)).add (contDiff_const.mul (h'.contDiff_r k))
  · exact (contDiff_const.mul (h.contDiff_z k)).add (contDiff_const.mul (h'.contDiff_z k))
  · rcases (Real.smoothTransition.le_one u).lt_or_eq with hσ | hσ
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (h.pos k θ))
        (mul_nonneg (Real.smoothTransition.nonneg u) (h'.pos k θ).le)
    · rw [hσ]
      simpa using h'.pos k θ
  · rw [h.shift_r, h'.shift_r]
  · rw [h.shift_z, h'.shift_z]

/-- The torus loop has the class of the curve with positive crossings, for every width. -/
theorem loopClass_torus_all {m : ℕ} (hm : 0 < m)
    (h : IsConfLoop (finRotate m ^ 1) (torusRadius m 1 0 0) (torusHeight m 1 0 0)) :
    LoopBands.loopClass h = LoopBands.wordClass (crossingWord m (m - 1)) := by
  rcases (Nat.one_le_iff_ne_zero.2 hm.ne').eq_or_lt with rfl | hm2
  · revert h
    rw [show finRotate 1 ^ 1 = strandPerm (crossingWord 1 (1 - 1)) from Subsingleton.elim _ _]
    exact fun h => LoopBands.loopClass_eq_of_confHomotopic
      (confHomotopic_one h (isConfLoop_strandPos _)) h (isConfLoop_strandPos _)
  · exact LoopBands.loopClass_torus hm2 h

/-- The half turn carries the band of the loop to that of the opposite phase run backwards. -/
theorem flipUp_band {m : ℕ} (hm : 0 < m) (ε : ℝ) (p : ℝ × ℝ) :
    flipUp (LoopBands.band (finRotate m ^ 1) (torusRadius m 1 0 0) (torusHeight m 1 0 0) ε
      ⟨0, hm⟩ p) =
    LoopBands.band (finRotate m ^ 1) (torusRadius m 1 0 (m * Real.pi))
      (torusHeight m 1 0 (m * Real.pi)) ε ⟨0, hm⟩ (-p.1, p.2) := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hper : (Function.minimalPeriod (finRotate m ^ 1 : Equiv.Perm (Fin m)) ⟨0, hm⟩ : ℝ) = m :=
    congrArg Nat.cast (minimalPeriod_finRotate_pow (Nat.coprime_one_left m) _)
  have h0 : torusAngle m 1 0 ⟨0, hm⟩ (2 * Real.pi * m * p.1) = 2 * Real.pi * p.1 := by
    simp only [torusAngle]
    field_simp
    simp
  have h1 : torusAngle m 1 (m * Real.pi) ⟨0, hm⟩ (-(2 * Real.pi * m * p.1)) =
      Real.pi - 2 * Real.pi * p.1 := by
    simp only [torusAngle]
    field_simp
    push_cast
    ring
  simp only [flipUp, LoopBands.band, LoopBands.angle, hper, mul_neg, torusRadius, torusHeight, h0,
    h1, trackRadius, trackHeight, trackU_zero, trackV_zero, Real.sin_pi_sub, Real.cos_pi_sub,
    ← Circle.exp_neg, neg_div]

variable {R : Type*} [CommRing R] (a z δ : R)

/-- The flip of a curve with positive crossings only is that curve run backwards. -/
theorem flip_closure_crossingWord {m : ℕ} (hm : 0 < m) :
    flip a z δ (FramedAnnulus.closure a z δ (crossingWord m (m - 1))) =
      closureReversed a z δ (crossingWord m (m - 1)) := by
  have h := isConfLoop_torus hm one_pos (le_refl (0 : ℝ)) zero_lt_one 0
  have h' := isConfLoop_torus hm one_pos (le_refl (0 : ℝ)) zero_lt_one (m * Real.pi)
  obtain ⟨ε₀, hε₀⟩ := LoopBands.exists_width h
  obtain ⟨ε₁, hε₁⟩ := LoopBands.exists_width h'
  have hε := hε₀.mono (lt_min hε₀.1 hε₁.1) (min_le_left ε₀ ε₁)
  have hε' := hε₁.mono (lt_min hε₀.1 hε₁.1) (min_le_right ε₀ ε₁)
  set f : Fin 1 → Fin m := fun _ => ⟨0, hm⟩
  have hf : LoopBands.IsBase (finRotate m ^ 1) f := fun k =>
    ⟨0, sameCycle_finRotate_pow hm (Nat.coprime_one_left m) _ k, fun c _ => Subsingleton.elim _ _⟩
  have e := LoopBands.mk_band_of_loopClass_eq a z δ h hε hf (loopClass_torus_all hm h)
  have e' := LoopBands.mk_band_of_loopClass_eq a z δ h' hε' hf
    ((LoopBands.loopClass_eq_of_confHomotopic (confHomotopic_torus_phases hm _) h' h).trans
      (loopClass_torus_all hm h))
  obtain ⟨Φ, hΦ⟩ := FramedSkein.exists_reverse (o := thickenedOrientation annulusOrientation)
    (a := a) (z := z) (δ := δ)
  have hrev : closureReversed a z δ (crossingWord m (m - 1)) =
      Φ (FramedAnnulus.closure a z δ (crossingWord m (m - 1))) := (hΦ _ _ _).symm
  rw [hrev]
  conv_rhs => rw [← e']
  rw [← e, ← map_flipUp_eq, FramedSkein.map_mk, hΦ]
  congr 1
  funext i p
  exact flipUp_band hm _ p

variable {K : Type*} [Field K] (v s : Kˣ)

/-- **The flip exchanges `A_m` and `A_(-m)`.** -/
theorem flip_windingClosure {m : ℤ} (hm : m ≠ 0) :
    flip _ _ _ (windingClosure v s m) = windingClosure v s (-m) := by
  have key : ∀ k : ℕ, 0 < k →
      flip _ _ _ (windingClosure v s k) = windingClosure v s (-(k : ℤ)) := fun k hk => by
    have e : crossingWord k (k - 1) = List.ofFn fun l : Fin (k - 1) => (l, true) :=
      congrArg List.ofFn (funext fun l => Prod.ext rfl (decide_eq_true l.isLt))
    have h := flip_closure_crossingWord (↑v⁻¹ : K) ((s : K) - ↑s⁻¹)
      (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) hk
    rw [e] at h
    rw [windingClosure, windingClosure, if_pos (Int.natCast_nonneg k), if_neg (by omega)]
    simp only [Int.natAbs_natCast]
    rw [show (-(k : ℤ)).natAbs = k by simp]
    exact h
  rcases lt_or_gt_of_ne hm with h | h
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k : ℤ) := ⟨m.natAbs, by omega⟩
    rw [← key k (by omega), flip_flip, neg_neg]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k : ℤ) := ⟨m.natAbs, by omega⟩
    exact key k (by omega)

end Homfly.Cables
