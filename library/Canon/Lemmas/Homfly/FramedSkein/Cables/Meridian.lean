/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Homfly.FramedSkein.Cables.Bands
import Canon.Lemmas.Homfly.FramedSkein.Spanning.Annulus

/-!
# The meridian and the twisted cores

The meridian of the solid torus is the trivial circle, and the cable of slope `(1, k)` is the
core with `k` turns of the framing.

## Main results

* `Homfly.Cables.shellMap_decorate_meridian`: the meridian gives `δ`.
* `Homfly.Cables.shellMap_decorate_twist`: the slope `(1, k)` gives `v ^ k` times the core.
-/

open Skein Function Matrix Real Set
open scoped Manifold ContDiff

noncomputable section

namespace Homfly.Cables

open TorusPlacement TorusAlgebra FramedAnnulus
open Skein.Lens (solidCover solidCover_apply)

/-- The matrix of the meridian. -/
def meridianMatrix : SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

/-- The matrix of the slope `(1, k)`. -/
def twistMatrix (k : ℤ) : SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, 0; k, 1], by simp [Matrix.det_fin_two]⟩

/-- A coordinate cube across the annulus whose ring runs as the meridian. -/
def discCube : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  meridianCube ∘ₗ signs ![1, -1, -1]

/-- The coordinate cube across the annulus as a map. -/
def discBall (q : EuclideanSpace ℝ (Fin 3)) : (Circle × ℝ) × ℝ :=
  solidCover (2 * π) (discCube q)

/-- It is an oriented ball. -/
theorem isOrientedBall_discBall :
    IsOrientedBall (thickenedOrientation annulusOrientation) discBall := by
  set L := LinearMap.toContinuousLinearMap discCube
  have hdet : 0 < LinearMap.det discCube := by
    rw [discCube, LinearMap.det_comp, det_signs]
    simpa using det_meridianCube
  refine ⟨(Lens.contMDiff_solidCover _).comp (L.contDiff (n := ∞)).contMDiff, fun x => ?_,
    fun p hp q hq he => ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp (Lens.preserves_solidCover Real.two_pi_pos (L x))
      (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (by
        rw [show (⇑discCube : _ → _) = ⇑L from rfl, L.fderiv]
        exact hdet))
      ((Lens.contMDiff_solidCover _).mdifferentiableAt (by simp))
      ((L.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp))
  · obtain ⟨⟨m, hm⟩, h1, h2⟩ := exists_int_of_solidCover_eq he
    have hm0 : m = 0 := TorusAlgebra.eq_zero_of_abs_cast_lt_one (by
      have h1 := abs_le.1 (hp 2)
      have h2 := abs_le.1 (hq 2)
      simp [discCube, signs, meridianCube] at hm
      rw [abs_lt]
      constructor <;> linarith)
    subst hm0
    simp [discCube, signs, meridianCube] at hm h1 h2
    ext l
    fin_cases l <;> simp <;> linarith

/-- The core of the cable of the meridian moves to that of the trivial circle. -/
def meridianPath (v : ℝ) (_ : Fin 1) (t : ℝ) : (Circle × ℝ) × ℝ :=
  solidCover (2 * π) !₂[(1 - v) / 8, ((1 - v) * exp 2 + v) * cos (2 * π * t),
    -(((1 - v) * exp 2 + v) * sin (2 * π * t))]

/-- The moving circle is a family of cores. -/
theorem isCoreFamily_meridianPath : Fibred.IsCoreFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ,
    ℝ)) meridianPath := by
  refine isCoreFamily_solidCover (k := 0) (U := fun v _ => (1 - v) / 8)
    (Y := fun v t => ((1 - v) * exp 2 + v) * cos (2 * π * t))
    (G := fun v t => -(((1 - v) * exp 2 + v) * sin (2 * π * t))) (by fun_prop) (by fun_prop)
    (by fun_prop) (fun v t => by simp) (fun v t => by simp [mul_add, cos_add_two_pi])
    (fun v t => by simp [mul_add, sin_add_two_pi]) (fun v hv t => ?_) fun v hv t t' n _ hy hg => ?_
  all_goals
    have hr : (1 - v) * exp 2 + v ≠ 0 := by
      have := one_le_exp (show (0 : ℝ) ≤ 2 by norm_num)
      nlinarith [hv.1, hv.2]
  · have hd : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * π)
    by_cases hs : sin (2 * π * t) = 0
    · refine Or.inr (Or.inr ?_)
      rw [(hd.sin.const_mul ((1 - v) * exp 2 + v)).fun_neg.deriv]
      have hc : cos (2 * π * t) ≠ 0 := fun hc => by
        simpa [hs, hc] using sin_sq_add_cos_sq (2 * π * t)
      simp [hr, hc, pi_ne_zero]
    · refine Or.inr (Or.inl ?_)
      rw [(hd.cos.const_mul ((1 - v) * exp 2 + v)).deriv]
      simp [hr, hs, pi_ne_zero]
  · obtain ⟨l, hl⟩ := exists_int_of_cos_eq_of_sin_eq (mul_left_cancel₀ hr hy)
      (mul_left_cancel₀ hr (neg_injective hg))
    exact ⟨l, hl⟩

variable {R : Type*} [CommRing R] (a : Rˣ) (z δ : R)

/-- The meridian cable is the trivial circle. -/
theorem shellMap_decorate_meridian :
    shellMap (a : R) z δ (decorate (a : R) z δ meridianMatrix
      (FramedAnnulus.closure (a : R) z δ (n := 1) ([] : List (Fin (1 - 1) × Bool)))) =
      δ • (1 : FramedSkeinAlgebra annulusOrientation (a : R) z δ) := by
  obtain ⟨hb, e⟩ := exists_shellMap_decorate_core (a : R) z δ meridianMatrix
  have hc : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (circleBand discBall) := by
    have e : circleBand discBall = fun _ p => discBall (tiltedBand 0 p) := by
      funext i p
      simp [circleBand, tiltedBand, flatRing]
    rw [e]
    exact SkeinModule.isBandFamily_comp_tiltedBand isOrientedBall_discBall 0
  have he : bandSet (Fin.elim0 : Fin 0 → ℝ × ℝ → (Circle × ℝ) × ℝ) = ∅ :=
    eq_empty_of_forall_notMem fun _ ⟨i, _⟩ => i.elim0
  have hB := (IsBandFamily.of_fin_zero Fin.elim0).append hc (by simp [he])
  have hw : totalLinkingIntegral (fun i p => unknotTube (circleBand discBall i p)) =
      4 * π * ((0 : ℤ) : ℝ) := by
    rw [totalLinkingIntegral]
    simp only [Fin.sum_univ_one, Int.cast_zero, mul_zero]
    refine gaussLinking_eq_zero_of_snd_fst_eq_const (k := 0) (fun t => ?_) fun t => ?_ <;>
      simp [edgeCurve, Knot.coords3_apply, circleBand, flatRing, discBall, discCube, signs,
        meridianCube, solidCover_apply, unknotTube]
  have hw' : totalLinkingIntegral (fun i p => unknotTube (cable meridianMatrix i p)) =
      4 * π * ((0 : ℤ) : ℝ) := by
    rw [totalLinkingIntegral_cable]
    simp [meridianMatrix]
  have h := FramedSkein.mk_eq_zpow_smul_of_isCoreFamily (T := unknotTube) (by simp) a z δ
    contMDiff_unknotTube injective_unknotTube preserves_unknotTube isCoreFamily_meridianPath hb hc
    (fun i t => ?_) (fun i t => ?_) hw' hw
  · rw [sub_self, zpow_zero, Units.val_one, one_smul] at h
    rw [e, ← h]
    exact (FramedSkein.mk_congr _ _ _ _
      (OrientedLinkClass.mk_eq_of_reindex _ hB (finCongr (Nat.zero_add 1).symm) fun i => by
        rw [show finCongr (Nat.zero_add 1).symm i = Fin.natAdd 0 i from Fin.ext (by simp),
          Fin.append_right])).trans
      (FramedSkein.mk_circle (IsBandFamily.of_fin_zero _) hB isOrientedBall_discBall (by simp [he]))
  · rw [cable_core]
    simp [meridianPath, meridianMatrix, neg_div]
  · simp [meridianPath, circleBand, flatRing, discBall, discCube, signs, meridianCube,
      solidCover_apply]
    constructor <;> ring

/-- The core of the cable of slope `(1, k)` shrinks to the core. -/
def twistPath (k : ℤ) (v : ℝ) (_ : Fin 1) (t : ℝ) : (Circle × ℝ) × ℝ :=
  solidCover (2 * π) !₂[t, (1 - v) * (exp 2 * cos (2 * π * (k * t) - π / 4)) - v,
    (1 - v) * -(exp 2 * sin (2 * π * (k * t) - π / 4))]

/-- The shrinking curve is a family of cores. -/
theorem isCoreFamily_twistPath (k : ℤ) : Fibred.IsCoreFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ,
    ℝ)) (twistPath k) := by
  refine isCoreFamily_solidCover (k := 1) (U := fun _ t => t)
    (Y := fun v t => (1 - v) * (exp 2 * cos (2 * π * (k * t) - π / 4)) - v)
    (G := fun v t => (1 - v) * -(exp 2 * sin (2 * π * (k * t) - π / 4))) (by fun_prop)
    (by fun_prop) (by fun_prop) (fun v t => by simp) (fun v t => ?_) (fun v t => ?_)
    (fun v _ t => Or.inl (by simp)) fun v _ t t' n h _ _ => ⟨-n, by push_cast; linarith⟩
  · simp only [show 2 * π * (k * (t + 1)) - π / 4 =
      2 * π * (k * t) - π / 4 + k * (2 * π) by ring, cos_add_int_mul_two_pi]
  · simp only [show 2 * π * (k * (t + 1)) - π / 4 =
      2 * π * (k * t) - π / 4 + k * (2 * π) by ring, sin_add_int_mul_two_pi]

/-- The slope `(1, k)` gives the core with `- k` turns. -/
theorem shellMap_decorate_twist (k : ℤ) :
    shellMap (a : R) z δ (decorate (a : R) z δ (twistMatrix k)
      (FramedAnnulus.closure (a : R) z δ (n := 1) ([] : List (Fin (1 - 1) × Bool)))) =
      ((a ^ (-k) : Rˣ) : R) •
        FramedAnnulus.closure (a : R) z δ (n := 1) ([] : List (Fin (1 - 1) × Bool)) := by
  set c := FramedAnnulus.closure (a : R) z δ (n := 1) ([] : List (Fin (1 - 1) × Bool))
  have hn : Braid.ClosedBraid.numCycles
      (Braid.strandPerm (n := 1) ([] : List (Fin (1 - 1) × Bool))) = 1 := by decide
  have hb' := (isBandFamily_braidBands (n := 1) ([] : List (Fin (1 - 1) × Bool))).reindex
    (finCongr hn.symm).injective
  obtain ⟨w, hw⟩ := (hb'.comp_of_preserves contMDiff_unknotTube injective_unknotTube
    preserves_unknotTube).exists_int_totalLinkingIntegral
  have key : ∀ k : ℤ, shellMap (a : R) z δ (decorate (a : R) z δ (twistMatrix k) c) =
      ((a ^ (-k - w) : Rˣ) : R) • c := fun k => by
    obtain ⟨hb, e⟩ := exists_shellMap_decorate_core (a : R) z δ (twistMatrix k)
    have hk : totalLinkingIntegral (fun i p => unknotTube (cable (twistMatrix k) i p)) =
        4 * π * ((-k : ℤ) : ℝ) := by
      rw [totalLinkingIntegral_cable]
      simp [twistMatrix]
    have h := FramedSkein.mk_eq_zpow_smul_of_isCoreFamily (T := unknotTube) (by simp) a z δ
      contMDiff_unknotTube injective_unknotTube preserves_unknotTube (isCoreFamily_twistPath k)
      hb hb' (fun i t => ?_) (fun i t => ?_) hk hw
    · rw [e, show c = ((a ^ (w - -k) : Rˣ) : R) • FramedSkein.mk _ (a : R) z δ _ hb from
        (FramedSkein.mk_congr _ _ _ _
          (OrientedLinkClass.mk_eq_of_reindex _ _ (finCongr hn) fun i => rfl)).trans h,
        smul_smul, ← Units.val_mul, ← _root_.zpow_add, show -k - w + (w - -k) = 0 by ring,
        zpow_zero, Units.val_one, one_smul]
    · rw [cable_core]
      simp [twistPath, twistMatrix]
    · erw [braidBands_nil_one]
      simp [twistPath, solidCover_apply]
  have h1 : twistMatrix 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h0 := key 0
  rw [h1, map_shell_decorate_one, neg_zero, zero_sub] at h0
  rw [key k, show -k - w = -k + -w by ring, _root_.zpow_add, Units.val_mul, mul_smul, ← h0]

end Homfly.Cables
