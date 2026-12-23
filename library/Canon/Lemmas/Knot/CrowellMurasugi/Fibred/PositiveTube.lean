/-
Tubes of positive frame around every component of a link.
-/
import Canon.Lemmas.Knot.MeridianLinking
import Canon.Lemmas.Knot.OrientedSurfaceOfSphere
import Canon.Lemmas.Knot.TubeFlip
import Canon.Lemmas.Knot.TubeFrame
import Canon.Lemmas.Knot.TubeTransfer

/-!
# Tubes of positive frame

Reflecting the disc coordinate on the solid tori of negative frame turns any tube of a link of
`ℝ³` into one with all frames positive (`Knot.Tube.exists_forall_coreFrameDet_pos`).  The inverse
stereographic projection keeps the frames positive
(`Knot.Tube.frameDet_toSphere_pos`).
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Knot.Tube

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- A tube may be chosen component by component between a tube and its conjugate. -/
theorem exists_tube_apply_eq_ite (T : Tube L) (b : Fin n → Bool) :
    ∃ T' : Tube L, ∀ i p, T' i p = if b i then T.conj i p else T i p := by
  refine ⟨{ toFun := fun i => if b i then T.conj i else T i
            contMDiff' := fun i => ?_
            periodic' := fun i t w => ?_
            mfderiv_injective' := fun i p => ?_
            injective' := fun i j s t w w' h => ?_
            core' := fun i t => ?_ }, fun i p => ?_⟩
  · split_ifs
    exacts [T.conj.contMDiff i, T.contMDiff i]
  · split_ifs
    exacts [T.conj.periodic i t w, T.periodic i t w]
  · cases hb : b i
    · rw [if_neg Bool.false_ne_true]
      exact T.mfderiv_injective i p
    · rw [if_pos rfl]
      exact T.conj.mfderiv_injective i p
  · have key : ∀ k (u : ℝ) (z : ℂ), (if b k then T.conj k else T k) (u, z) =
        T k (u, if b k then (starRingEnd ℂ) z else z) := fun k u z => by
      split_ifs <;> rfl
    rw [key, key] at h
    obtain ⟨rfl, hw, hk⟩ := T.injective h
    refine ⟨rfl, ?_, hk⟩
    split_ifs at hw
    · exact (starRingEnd ℂ).injective hw
    · exact hw
  · split_ifs
    exacts [T.conj.core i t, T.core i t]
  · show (if b i then T.conj i else T i) p = _
    split_ifs <;> rfl

/-- **Every link of space has a tube with positive frames.** -/
theorem exists_forall_coreFrameDet_pos (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ T : Tube L, ∀ i, 0 < T.coreFrameDet i := by
  classical
  obtain ⟨T⟩ := Tube.nonempty L
  obtain ⟨T', hT'⟩ := exists_tube_apply_eq_ite T fun i => decide (T.coreFrameDet i < 0)
  refine ⟨T', fun i => ?_⟩
  rcases lt_or_gt_of_ne (T.coreFrameDet_ne_zero i) with h | h
  · have e : T' i = T i ∘ discConj := funext fun p => by
      rw [hT', decide_eq_true h, if_pos rfl]
      rfl
    have hd : ∀ v, fderiv ℝ (T' i) (0, 0) v = fderiv ℝ (T i) (0, 0) (discConj v) := fun v => by
      rw [e, fderiv_comp _ ((T.contDiff_apply i).differentiable (by simp) _)
        discConj.differentiableAt, discConj.fderiv]
      simp
    have hneg : ((0 : ℝ), -Complex.I) = -((0 : ℝ), Complex.I) := by simp
    have hflip : T'.coreFrameDet i = -T.coreFrameDet i := by
      simp only [coreFrameDet, hd, discConj_apply, map_zero, map_one, Complex.conj_I, hneg, map_neg]
      simp only [GaussLinking.det3, Prod.fst_neg, Prod.snd_neg]
      ring
    linarith
  · have e : T' i = T i := funext fun p => by
      rw [hT', decide_eq_false (not_lt.2 h.le), if_neg Bool.false_ne_true]
    rwa [coreFrameDet, e]

/-- **The inverse stereographic projection keeps frames positive.** -/
theorem frameDet_toSphere_pos (T : Tube L) {i : Fin n} (h : 0 < T.coreFrameDet i) :
    0 < frameDet (fun p => (T.toSphere i p : EuclideanSpace ℝ (Fin 4))) (0, 0) := by
  obtain ⟨J, hJ, hfr⟩ := det_stereoInv_frame (T i (0, 0))
  have hd : ∀ v, fderiv ℝ (fun p => (T.toSphere i p : EuclideanSpace ℝ (Fin 4))) (0, 0) v =
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) => (stereoInv y : EuclideanSpace ℝ (Fin 4)))
        (T i (0, 0)) (fderiv ℝ (T i) (0, 0) v) := fun v => by
    have e : (fun p => (T.toSphere i p : EuclideanSpace ℝ (Fin 4))) =
        (fun y : EuclideanSpace ℝ (Fin 3) => (stereoInv y : EuclideanSpace ℝ (Fin 4))) ∘ T i := rfl
    rw [e, fderiv_comp _ (contDiff_coe_stereoInv.differentiable (by simp) _)
      ((T.contDiff_apply i).differentiable (by simp) _)]
    rfl
  have key : frameDet (fun p => (T.toSphere i p : EuclideanSpace ℝ (Fin 4))) (0, 0) =
      J * T.coreFrameDet i := by
    have h4 := hfr (fderiv ℝ (T i) (0, 0) (1, 0)) (fderiv ℝ (T i) (0, 0) (0, 1))
      (fderiv ℝ (T i) (0, 0) (0, Complex.I))
    rw [frameDet, coreFrameDet]
    simp only [hd]
    refine Eq.trans ?_ (h4.trans ?_)
    · congr 1
      ext a c
      fin_cases a <;> rfl
    · congr 1
      simp [GaussLinking.det3, coords3_apply, Matrix.det_fin_three]
      ring
  rw [key]
  exact mul_pos hJ h

end Knot.Tube
