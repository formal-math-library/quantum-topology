/-
Tubes about a knot with its rings and about the twisted knot.
-/
import Canon.Bridge.Proofs.Knot.CircleTube
import Canon.Lemmas.FurtherProofs.HaydenSundberg.RingLink
import Canon.Lemmas.FurtherProofs.HaydenSundberg.TwistFilling

/-!
# Tubes about a knot with its rings

Disjoint tubes about a knot and about the circles of sites are a tube of the link that they form,
and the twist carries the tube of the knot to a tube of the twisted knot.

## Main definitions

* `FurtherProofs.HaydenSundberg.IsTwistTubes.ringTube`: the tube of the knot and the circles.
* `FurtherProofs.HaydenSundberg.IsTwistTubes.twistedTube`: the tube of the twisted knot.
-/

noncomputable section

open Set Metric Topology Function
open scoped Manifold ContDiff

namespace FurtherProofs.HaydenSundberg

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {r : ℕ}
  {κ : Fin r → ℂ × ℝ → N} {K : Knot.Link (𝓡 3) N 1} {T : Knot.Tube K} {s : ℝ}

namespace IsTwistTubes

variable (h : IsTwistTubes κ (T.circleTube 0) s) (hK : Disjoint K.carrier (twistCircles κ))
include h

omit h in
/-- The first tube, read on the line, is the tube of the knot. -/
theorem twistTubes_zero_exp :
    (fun p : ℝ × ℂ => twistTubes κ (T.circleTube 0) s (0, (Circle.exp p.1, p.2))) = T 0 :=
  T.circleTube_comp_exp 0

/-- The tubes about a knot and the circles of the sites as a tube of the link that they form. -/
def ringTube : Knot.Tube (ringLink h.isTwistSites hK) where
  toFun i p := twistTubes κ (T.circleTube 0) s (i, (Circle.exp p.1, p.2))
  contMDiff' := Fin.cases (by rw [twistTubes_zero_exp]; exact T.contMDiff 0) fun i =>
    contMDiff_site_rimTube h.isTwistSites i h.nonneg
  periodic' i t w := by simp only [Circle.periodic_exp t]
  mfderiv_injective' := Fin.cases (by rw [twistTubes_zero_exp]; exact T.mfderiv_injective 0)
    fun i => injective_mfderiv_site_rimTube h.isTwistSites i h.nonneg
  injective' i j a b w w' e := by
    have e' := h.injective e
    simp only [Prod.mk.injEq] at e'
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e'.2.1
    exact ⟨e'.1, e'.2.2, m, by linarith⟩
  core' := Fin.cases (fun t => (T.circleTube_exp 0 t 0).trans (T.core 0 t)) fun i t =>
    (congrFun (site_circle_eq i s) t).symm

/-- The tubes, read on the circle. -/
theorem circleTube_ringTube (i : Fin (r + 1)) (q : Circle × ℂ) :
    (h.ringTube hK).circleTube i q = twistTubes κ (T.circleTube 0) s (i, q) := by
  obtain ⟨a, w⟩ := q
  obtain ⟨t, rfl⟩ := Circle.exp_surjective a
  exact (h.ringTube hK).circleTube_exp i t w

/-- The exterior of the tubes. -/
theorem exterior_ringTube : (h.ringTube hK).exterior = twistExterior κ (T.circleTube 0) s := by
  refine congrArg compl (Set.ext fun x => mem_iUnion.trans ⟨?_, ?_⟩)
  · rintro ⟨i, p, hp, rfl⟩
    exact ⟨(i, Circle.exp p.1, p.2), mem_ball_zero_iff.1 hp.2, rfl⟩
  · rintro ⟨⟨i, a, w⟩, hw, rfl⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective a
    exact ⟨i, (t, w), ⟨trivial, mem_ball_zero_iff.2 hw⟩, rfl⟩

/-- The tube of the knot avoids the circles. -/
theorem tube_notMem_twistCircles (p : ℝ × ℂ) : T 0 p ∉ twistCircles κ := by
  intro hc
  obtain ⟨i, q, hq, e⟩ := mem_iUnion.1 hc
  obtain ⟨a, -, rfl⟩ := image_rimTube_core (s := s) |>.symm.subset hq
  have e' : twistTubes κ (T.circleTube 0) s (i.succ, a) =
      twistTubes κ (T.circleTube 0) s (0, (Circle.exp p.1, p.2)) :=
    e.trans (T.circleTube_exp 0 p.1 p.2).symm
  exact Fin.succ_ne_zero i (congrArg Prod.fst (h.injective e'))

/-- The twist carries the tube of the knot to a tube of the twisted knot. -/
def twistedTube (n : Fin r → ℤ) : Knot.Tube (twistedLink h.isTwistSites hK n) where
  toFun i p := twist κ n (T i p)
  contMDiff' i p := by
    have := K.t2Space
    obtain rfl := Subsingleton.elim i 0
    exact (h.isTwistSites.contMDiffAt_twist n (h.tube_notMem_twistCircles p)).comp p
      (T.contMDiff 0 p)
  periodic' i t w := congrArg (twist κ n) (T.periodic i t w)
  mfderiv_injective' i p := by
    have := K.t2Space
    obtain rfl := Subsingleton.elim i 0
    have hp := h.tube_notMem_twistCircles p
    have hc := mfderiv_comp p ((h.isTwistSites.contMDiffAt_twist n hp).mdifferentiableAt (by simp))
      ((T.contMDiff 0).mdifferentiable (by simp) p)
    exact hc ▸ (h.isTwistSites.injective_mfderiv_twist n hp).comp (T.mfderiv_injective 0 p)
  injective' i j a b w w' e := T.injective (h.isTwistSites.injective_twist n e)
  core' i t := congrArg (twist κ n) (T.core i t)

/-- The exterior of the tube of the twisted knot. -/
theorem exterior_twistedTube (n : Fin r → ℤ) :
    (h.twistedTube hK n).exterior = twistedExterior κ (T.circleTube 0) n := by
  refine congrArg compl (Set.ext fun x => mem_iUnion.trans ⟨?_, ?_⟩)
  · rintro ⟨i, p, hp, rfl⟩
    obtain rfl := Subsingleton.elim i 0
    exact ⟨(0, Circle.exp p.1, p.2), mem_ball_zero_iff.1 hp.2,
      congrArg (twist κ n) (T.circleTube_exp 0 p.1 p.2)⟩
  · rintro ⟨⟨i, a, w⟩, hw, rfl⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective a
    exact ⟨0, (t, w), ⟨trivial, mem_ball_zero_iff.2 hw⟩,
      congrArg (twist κ n) (T.circleTube_exp 0 t w).symm⟩

end IsTwistTubes

end FurtherProofs.HaydenSundberg

end
