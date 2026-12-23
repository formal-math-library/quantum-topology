/-
The values of a mollified lift of a drawn diagram.
-/
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.Rounding.Lifts
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.Rounding.Shear

/-!
# The values of a rounded lift

A mollified lift is the lift further than the radius of the bump from the ends of the intervals, and
near such an end it is the rounded corner of the two velocities.  It depends on the lift near the
parameter alone (`FloerLinks.SphereLoops.mollify_congr`), and a coordinate that is affine there
is unchanged.

## Main results

* `FloerLinks.SphereLoops.Lifts.mollify_apply_eq`: away from the corners nothing changes.
* `FloerLinks.SphereLoops.mollify_coord_eq`: a coordinate that is affine stays.
* `FloerLinks.SphereLoops.Lifts.mollify_corner`: the rounded corner.
* `FloerLinks.SphereLoops.Lifts.hasDerivAt_mollify`: the velocity away from the corners.
-/

open Set Filter Topology AffineMap GlFoam FoamCat Knot

noncomputable section

namespace FloerLinks.SphereLoops

/-- Space. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

variable {D : DrawnDiagram} {n : ℕ} {P : Fin n → ℝ → Space} {comp : Fin D.numEdges → Fin n}
  {lo hi : Fin D.numEdges → ℝ} (φ : ContDiffBump (0 : ℝ))

/-- The end of the segment before is the start. -/
theorem head_symm_succEdge (e : Fin D.numEdges) : D.head (D.succEdge.symm e) = D.tail e := by
  rw [← D.tail_succEdge, Equiv.apply_symm_apply]

/-- A coordinate of the mollification where that coordinate of the path is affine. -/
theorem mollify_coord_eq {q : ℝ → Space} (hq : Continuous q) {x u : ℝ} (k : Fin 3)
    (h : ∀ y, |y - x| ≤ φ.rOut → q y k = q x k + (y - x) * u) :
    mollify φ q x k = q x k := by
  have h1 : mollify φ q x k = mollify φ (fun t => q t k) x := by
    rw [mollify_apply, mollify_apply]
    have := (EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm (integrable_mollify φ hq x)
    refine this.symm.trans (MeasureTheory.integral_congr_ae (.of_forall fun t => ?_))
    simp
  rw [h1]
  exact mollify_eq_of_affine φ (q := fun t => q t k) (u := u) fun y hy => by
    rw [smul_eq_mul]; exact h y hy

section Values

variable (hL : Lifts D P comp lo hi)
include hL

/-- A corner may be sheared. -/
theorem Lifts.shear_hyp (e : Fin D.numEdges) :
    det2 (planeVel D lo hi (D.succEdge.symm e)) (planeVel D lo hi e) ≠ 0 ∨
      planeVel D lo hi e = planeVel D lo hi (D.succEdge.symm e) :=
  hL.corner _ _ (head_symm_succEdge e).symm

/-- The mollified curves are periodic. -/
theorem Lifts.mollify_periodic (i : Fin n) :
    Function.Periodic (mollify φ (P i)) (2 * Real.pi) :=
  periodic_mollify φ (hL.periodic i)

/-- Away from the ends of the intervals the mollification changes nothing. -/
theorem Lifts.mollify_apply_eq {i : Fin n} {θ : ℝ} {e : Fin D.numEdges} (he : comp e = i) {z : ℤ}
    (h : θ + z * (2 * Real.pi) ∈ Icc (lo e + φ.rOut) (hi e - φ.rOut)) :
    mollify φ (P i) θ = P i θ := by
  subst he
  rw [← (hL.mollify_periodic φ (comp e)).int_mul z θ, ← (hL.periodic (comp e)).int_mul z θ]
  refine mollify_eq_of_affine φ (u := spaceVel P comp lo hi e) fun y hy => ?_
  obtain ⟨h1, h2⟩ := abs_le.1 hy
  rw [hL.apply_eq e (θ := y) ⟨by linarith [h.1], by linarith [h.2]⟩,
    hL.apply_eq e (θ := θ + z * (2 * Real.pi))
      ⟨by linarith [h.1, φ.rOut_pos], by linarith [h.2, φ.rOut_pos]⟩]
  module

/-- The curve near a corner. -/
theorem Lifts.apply_corner (e : Fin D.numEdges) {y : ℝ}
    (h₁ : y - lo e ≤ hi e - lo e)
    (h₂ : lo e - y ≤ hi (D.succEdge.symm e) - lo (D.succEdge.symm e)) :
    P (comp e) y = P (comp e) (lo e) +
      (y - lo e) • ((1 / 2 : ℝ) • (spaceVel P comp lo hi (D.succEdge.symm e) +
        spaceVel P comp lo hi e)) +
      |y - lo e| • ((1 / 2 : ℝ) • (spaceVel P comp lo hi e -
        spaceVel P comp lo hi (D.succEdge.symm e))) := by
  rcases le_total (lo e) y with hy | hy
  · rw [hL.apply_eq e (θ := y) ⟨hy, by linarith⟩, abs_of_nonneg (sub_nonneg.2 hy)]
    module
  obtain ⟨hc, z, hz⟩ := hL.next _ e (head_symm_succEdge e).symm
  set d := D.succEdge.symm e
  have hP : ∀ t, P (comp e) t = P (comp d) (t - z * (2 * Real.pi)) := fun t => by
    rw [hc]
    exact ((hL.periodic (comp d)).sub_int_mul_eq z).symm
  rw [hP y, hP (lo e), hL.apply_eq d (θ := y - z * (2 * Real.pi)) ⟨by linarith, sub_le_iff_le_add.2
      (hy.trans hz.le)⟩,
    hL.apply_eq d (θ := lo e - z * (2 * Real.pi)) ⟨by linarith [hL.lt d], sub_le_iff_le_add.2
        hz.le⟩,
    abs_of_nonpos (sub_nonpos.2 hy)]
  module

/-- **The rounded corner.** -/
theorem Lifts.mollify_corner (e : Fin D.numEdges) {x : ℝ}
    (h₁ : |x - lo e| + φ.rOut ≤ hi e - lo e)
    (h₂ : |x - lo e| + φ.rOut ≤ hi (D.succEdge.symm e) - lo (D.succEdge.symm e)) :
    mollify φ (P (comp e)) x = P (comp e) (lo e) +
      (x - lo e) • ((1 / 2 : ℝ) • (spaceVel P comp lo hi (D.succEdge.symm e) +
        spaceVel P comp lo hi e)) +
      roundedAbs φ (x - lo e) • ((1 / 2 : ℝ) • (spaceVel P comp lo hi e -
        spaceVel P comp lo hi (D.succEdge.symm e))) := by
  rw [← mollify_bend φ]
  refine mollify_congr φ fun y hy => hL.apply_corner e ?_ ?_
  · linarith [(abs_le.1 hy).2, le_abs_self (x - lo e)]
  · linarith [(abs_le.1 hy).1, neg_abs_le (x - lo e)]

/-- The shadow at a point near a corner. -/
theorem Lifts.planeProj_corner (e : Fin D.numEdges) {y : ℝ}
    (h₁ : y - lo e ≤ hi e - lo e)
    (h₂ : lo e - y ≤ hi (D.succEdge.symm e) - lo (D.succEdge.symm e)) :
    planeProj (P (comp e) y) = D.tail e +
      (y - lo e) • ((1 / 2 : ℝ) • (planeVel D lo hi (D.succEdge.symm e) + planeVel D lo hi e)) +
      |y - lo e| • ((1 / 2 : ℝ) • (planeVel D lo hi e -
        planeVel D lo hi (D.succEdge.symm e))) := by
  rw [hL.apply_corner e h₁ h₂]
  simp only [planeProj_add, planeProj_smul, planeProj_sub, hL.tail, hL.planeProj_spaceVel]

/-- The velocity of the rounding at a parameter well inside an interval. -/
theorem Lifts.hasDerivAt_mollify {i : Fin n} {θ : ℝ} {e : Fin D.numEdges} (he : comp e = i)
    {z : ℤ} (h : θ + z * (2 * Real.pi) ∈ Ioo (lo e + φ.rOut) (hi e - φ.rOut)) :
    HasDerivAt (mollify φ (P i)) (spaceVel P comp lo hi e) θ := by
  have hev : ∀ᶠ t in 𝓝 θ, t + z * (2 * Real.pi) ∈ Ioo (lo e + φ.rOut) (hi e - φ.rOut) :=
    (continuous_id.add (continuous_const (y := z * (2 * Real.pi)))).continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds h.1 h.2)
  have h' : HasDerivAt (fun t => P (comp e) (lo e) +
      (t + z * (2 * Real.pi) - lo e) • spaceVel P comp lo hi e) (spaceVel P comp lo hi e) θ := by
    simpa using ((((hasDerivAt_id θ).add_const (z * (2 * Real.pi))).sub_const (lo e)).smul_const
      (spaceVel P comp lo hi e)).const_add (P (comp e) (lo e))
  refine h'.congr_of_eventuallyEq (hev.mono fun t ht => ?_)
  rw [hL.mollify_apply_eq φ he (Ioo_subset_Icc_self ht)]
  subst he
  rw [← (hL.periodic (comp e)).int_mul z t]
  exact hL.apply_eq e ⟨by linarith [ht.1, φ.rOut_pos], ht.2.le.trans (sub_le_self _ φ.rOut_pos.le)⟩

end Values

end FloerLinks.SphereLoops
