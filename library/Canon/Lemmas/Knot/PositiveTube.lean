/-
Tubes of knots of space whose frame at the marked point is positive.
-/
import Canon.Lemmas.Knot.MeridianLinking
import Canon.Lemmas.Knot.TubeExistence
import Canon.Lemmas.Knot.TubeFlip

/-!
# Tubes of positive frame

The conjugate of a tube has the opposite frame, so every neighbourhood of a knot of Euclidean
3-space holds a tube whose meridian has linking number `1` with the knot.

## Main results

* `Knot.Tube.coreFrameDet_conj`: the frame of the conjugate tube.
* `Knot.Tube.exists_positive_closedTube_subset`: positive tubes inside a neighbourhood.
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace Knot.Tube

/-- The conjugate tube has the opposite frame. -/
theorem coreFrameDet_conj {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (T : Tube L)
    (i : Fin n) : T.conj.coreFrameDet i = -T.coreFrameDet i := by
  have h : ∀ v, fderiv ℝ (T.conj i) (0, 0) v = fderiv ℝ (T i) (0, 0) (discConj v) := fun v => by
    have e : T.conj i = T i ∘ discConj := rfl
    rw [e, fderiv_comp _ ((T.contDiff_apply i).differentiable (by simp) _)
      discConj.differentiableAt, discConj.fderiv]
    simp
  have hneg : ((0 : ℝ), -Complex.I) = -((0 : ℝ), Complex.I) := by simp
  simp only [coreFrameDet, h, discConj_apply, map_zero, map_one, Complex.conj_I, hneg, map_neg]
  simp only [GaussLinking.det3, Prod.fst_neg, Prod.snd_neg]
  ring

/-- Every neighbourhood of a knot of space holds a tube of positive frame. -/
theorem exists_positive_closedTube_subset
    (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hU : IsOpen U) (hKU : K.carrier ⊆ U) :
    ∃ T : Tube K, T.closedTube ⊆ U ∧ 0 < T.coreFrameDet 0 := by
  obtain ⟨T, hT⟩ := exists_closedTube_subset K hU hKU
  rcases lt_or_gt_of_ne (T.coreFrameDet_ne_zero 0) with h | h
  · refine ⟨T.conj, fun x hx => hT ?_, by rw [coreFrameDet_conj]; linarith⟩
    obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hx
    refine mem_iUnion.2 ⟨i, (t, starRingEnd ℂ w), ⟨mem_univ _, ?_⟩, rfl⟩
    rwa [mem_closedBall_zero_iff, Complex.norm_conj, ← mem_closedBall_zero_iff]
  · exact ⟨T, hT, h⟩

end Knot.Tube
