/-
The chart of a rounded lift of a drawn diagram.
-/
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.Rounding.Values

/-!
# The chart of a rounded lift

The shears of the corners have separate discs, so their product ends an isotopy and adds the sum of
their displacements.  It carries the shadow of a lift onto the shadow of its mollification.

## Main definitions

* `FloerLinks.SphereLoops.edgeShift`: the shear at the start of a segment.
* `FloerLinks.SphereLoops.IsSmall`: the radius of the bump is small.

## Main results

* `FloerLinks.SphereLoops.exists_shears`: shears with separate discs.
* `FloerLinks.SphereLoops.Lifts.shift_planeProj`: the chart carries the shadow.
-/

open Set AffineMap GlFoam FoamCat Knot

noncomputable section

namespace FloerLinks.SphereLoops

/-- Space. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

variable {D : DrawnDiagram} {n : ℕ} {P : Fin n → ℝ → Space} {comp : Fin D.numEdges → Fin n}
  {lo hi : Fin D.numEdges → ℝ} (φ : ContDiffBump (0 : ℝ))

/-- The displacement of the shear of the corner at which a segment starts. -/
def edgeShift (D : DrawnDiagram) (lo hi : Fin D.numEdges → ℝ) (φ : ContDiffBump (0 : ℝ))
    (e : Fin D.numEdges) (x : ℝ × ℝ) : ℝ × ℝ :=
  cornerShift φ (D.tail e) (planeVel D lo hi (D.succEdge.symm e)) (planeVel D lo hi e) x

/-- The radius of the bump is small: beside the intervals, beside the places of the crossings, and
the shears rest outside separate discs, which meet the segments of their corners alone. -/
structure IsSmall (D : DrawnDiagram) (lo hi : Fin D.numEdges → ℝ) (φ : ContDiffBump (0 : ℝ))
    (ρ : ℝ) : Prop where
  /-- The intervals are long. -/
  length : ∀ e, 4 * φ.rOut ≤ hi e - lo e
  /-- The crossings are away from the ends of their segments. -/
  crossing : ∀ c, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
    lineMap (D.tail (D.overEdge c)) (D.head (D.overEdge c)) s =
      lineMap (D.tail (D.underEdge c)) (D.head (D.underEdge c)) s' →
    (2 * φ.rOut < s * (hi (D.overEdge c) - lo (D.overEdge c)) ∧
      2 * φ.rOut < (1 - s) * (hi (D.overEdge c) - lo (D.overEdge c))) ∧
    (2 * φ.rOut < s' * (hi (D.underEdge c) - lo (D.underEdge c)) ∧
      2 * φ.rOut < (1 - s') * (hi (D.underEdge c) - lo (D.underEdge c)))
  /-- The shears rest outside the discs. -/
  rest : ∀ e x, ρ ≤ dist x (D.tail e) → edgeShift D lo hi φ e x = 0
  /-- The discs are apart and keep to their corners. -/
  clear : ∀ e f : Fin D.numEdges, ∀ x, dist x (D.tail e) < ρ →
    (f ≠ e → ρ ≤ dist x (D.tail f)) ∧
      (x ∈ segment ℝ (D.tail f) (D.head f) → f = e ∨ D.succEdge f = e)

/-- Shears with separate discs are made by one homeomorphism that ends an isotopy. -/
theorem exists_shears {ι : Type*} (g : ι → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (u : ι → ℝ × ℝ → ℝ × ℝ)
    (hg : ∀ e, (∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = g e x) ∧ ∀ x, g e x = x + u e x)
    (hdisj : ∀ e f x, u e x ≠ 0 → u f x ≠ 0 → e = f) (S : Finset ι) :
    ∃ h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), (∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = h x) ∧
      ∀ x, h x = x + ∑ e ∈ S, u e x := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨Homeomorph.refl _, ⟨PlaneIsotopy.refl, fun _ => rfl⟩, fun x => by simp⟩
  | insert e S he ih =>
    obtain ⟨h, hh, hhx⟩ := ih
    refine ⟨h.trans (g e), Adapted.exists_planeIsotopy_trans hh (hg e).1, fun x => ?_⟩
    have hzero : ∀ y, u e y ≠ 0 → ∑ f ∈ S, u f y = 0 := fun y hy =>
      Finset.sum_eq_zero fun f hf => by_contra fun h' => he (hdisj e f y hy h' ▸ hf)
    rw [Homeomorph.trans_apply, (hg e).2, Finset.sum_insert he]
    by_cases hy : u e (h x) = 0
    · have hx : u e x = 0 := by
        by_contra hne
        have hfix : h x = x := by rw [hhx, hzero x hne, add_zero]
        exact hne (hfix ▸ hy)
      rw [hy, hx, add_zero, zero_add, hhx]
    · have hfix : h (h x) = h x := by rw [hhx, hzero _ hy, add_zero]
      have hx : h x = x := h.injective hfix
      rw [hx] at hy ⊢
      rw [hzero x hy, add_zero]

variable {ρ : ℝ}

/-- The discs of the shears are separate. -/
theorem IsSmall.eq_of_shift_ne_zero {φ : ContDiffBump (0 : ℝ)}
    (hsm : IsSmall D lo hi φ ρ) (e f : Fin D.numEdges) (x : ℝ × ℝ)
    (he : edgeShift D lo hi φ e x ≠ 0) (hf : edgeShift D lo hi φ f x ≠ 0) : e = f := by
  by_contra hne
  exact hf (hsm.rest f x ((hsm.clear e f x (lt_of_not_ge fun h => he (hsm.rest e x h))).1
    (Ne.symm hne)))

variable (hL : Lifts D P comp lo hi)
include hL

/-- The shear at the start of a segment rests on the segment away from its start. -/
theorem Lifts.edgeShift_tail_eq_zero (hlen : ∀ e, 4 * φ.rOut ≤ hi e - lo e) (e : Fin D.numEdges)
    {x : ℝ} (hx : x ∈ Icc (lo e) (hi e)) (hr : φ.rOut ≤ x - lo e) :
    edgeShift D lo hi φ e (planeProj (P (comp e) x)) = 0 := by
  have habs : φ.rOut ≤ |x - lo e| := hr.trans (le_abs_self _)
  rw [edgeShift, hL.planeProj_corner e (sub_le_sub hx.2 le_rfl)
      (by linarith [hx.1, hlen (D.succEdge.symm e), φ.rOut_pos]),
    cornerShift_bend φ (hL.shear_hyp e) (Or.inr habs), roundedAbs_eq φ habs, sub_self, zero_smul]

/-- The shear at the end of a segment rests on the segment away from its end. -/
theorem Lifts.edgeShift_head_eq_zero (hlen : ∀ e, 4 * φ.rOut ≤ hi e - lo e) (e : Fin D.numEdges)
    {x : ℝ} (hx : x ∈ Icc (lo e) (hi e)) (hr : φ.rOut ≤ hi e - x) :
    edgeShift D lo hi φ (D.succEdge e) (planeProj (P (comp e) x)) = 0 := by
  obtain ⟨hc, w, hw⟩ := hL.next e _ (D.tail_succEdge e)
  have habs : φ.rOut ≤ |x + w * (2 * Real.pi) - lo (D.succEdge e)| := by
    rw [hw, add_sub_add_right_eq_sub, abs_sub_comm]
    exact hr.trans (le_abs_self _)
  have h2 : lo (D.succEdge e) - (x + w * (2 * Real.pi)) ≤ hi e - lo e := by linarith [hx.1]
  rw [← (hL.periodic (comp e)).int_mul w x, ← hc, edgeShift,
    hL.planeProj_corner (D.succEdge e)
      (by linarith [hx.2, hlen (D.succEdge e), φ.rOut_pos]) (by rwa [Equiv.symm_apply_apply]),
    cornerShift_bend φ (hL.shear_hyp (D.succEdge e)) (Or.inr habs), roundedAbs_eq φ habs, sub_self,
    zero_smul]

variable {φ} (hsm : IsSmall D lo hi φ ρ)
include hsm

/-- The product of the shears carries the shadow of the lift onto that of its rounding. -/
theorem Lifts.shift_planeProj (i : Fin n) (θ : ℝ) :
    planeProj (P i θ) + ∑ e, edgeShift D lo hi φ e (planeProj (P i θ)) =
      planeProj (mollify φ (P i) θ) := by
  classical
  set r := φ.rOut with hr
  have hr0 : 0 < r := φ.rOut_pos
  have hlt : ∀ f x, edgeShift D lo hi φ f x ≠ 0 → dist x (D.tail f) < ρ := fun f x h =>
    lt_of_not_ge fun h' => h (hsm.rest f x h')
  have hon : ∀ (g : Fin D.numEdges), ∀ x ∈ Icc (lo g) (hi g), ∀ f,
      edgeShift D lo hi φ f (planeProj (P (comp g) x)) ≠ 0 → g = f ∨ D.succEdge g = f := by
    intro g x hx f hne
    obtain ⟨s, hs, rfl⟩ := exists_eq_lineMap_of_mem (hL.lt g) hx
    refine (hsm.clear f g _ (hlt f _ hne)).2 ?_
    rw [hL.planeProj_apply g hs, segment_eq_image_lineMap]
    exact mem_image_of_mem _ hs
  -- near a corner the shear of this corner alone moves the shadow
  have hnode : ∀ (e : Fin D.numEdges) (x : ℝ), |x - lo e| ≤ 2 * r →
      planeProj (P (comp e) x) + ∑ f, edgeShift D lo hi φ f (planeProj (P (comp e) x)) =
        planeProj (mollify φ (P (comp e)) x) := by
    intro e x hx
    have hle := hsm.length e
    have hld := hsm.length (D.succEdge.symm e)
    obtain ⟨hl, hu⟩ := abs_le.1 hx
    have hdist : ∀ f ≠ e, edgeShift D lo hi φ f (planeProj (P (comp e) x)) = 0 := by
      intro f hf
      by_contra hne
      rcases le_total (lo e) x with hxe | hxe
      · rcases hon e x ⟨hxe, by linarith⟩ f hne with rfl | rfl
        · exact hf rfl
        · exact hne (hL.edgeShift_head_eq_zero φ hsm.length e ⟨hxe, by linarith⟩ (by linarith))
      · obtain ⟨hc, z, hz⟩ := hL.next _ e (head_symm_succEdge e).symm
        have hmem : x - z * (2 * Real.pi) ∈
            Icc (lo (D.succEdge.symm e)) (hi (D.succEdge.symm e)) :=
          ⟨by linarith, sub_le_iff_le_add.2 (hxe.trans hz.le)⟩
        rw [hc, ← (hL.periodic _).sub_int_mul_eq z] at hne
        rcases hon _ _ hmem f hne with rfl | rfl
        · exact hne (hL.edgeShift_tail_eq_zero φ hsm.length _ hmem (by linarith))
        · exact hf (Equiv.apply_symm_apply _ _)
    rw [Finset.sum_eq_single e (fun f _ hf => hdist f hf) (fun h => absurd (Finset.mem_univ e) h),
      edgeShift, hL.planeProj_corner e (by linarith) (by linarith),
      cornerShift_bend φ (hL.shear_hyp e) (Or.inl hx),
      hL.mollify_corner φ e (by linarith) (by linarith)]
    simp only [planeProj_add, planeProj_smul, planeProj_sub, hL.tail, hL.planeProj_spaceVel]
    module
  obtain ⟨e, he, z, hz⟩ := hL.cover i θ
  subst he
  set x := θ + z * (2 * Real.pi) with hxdef
  rw [← (hL.periodic (comp e)).int_mul z θ, ← (hL.mollify_periodic φ (comp e)).int_mul z θ,
    ← hxdef]
  rcases le_or_gt (x - lo e) (2 * r) with hnear | hfar
  · exact hnode e x (by rwa [abs_of_nonneg (sub_nonneg.2 hz.1)])
  rcases le_or_gt (hi e - x) (2 * r) with hnear | hfar'
  · obtain ⟨hc, w, hw⟩ := hL.next e _ (D.tail_succEdge e)
    rw [← (hL.periodic (comp e)).int_mul w x, ← (hL.mollify_periodic φ (comp e)).int_mul w x, ← hc]
    refine hnode (D.succEdge e) _ ?_
    rw [hw, add_sub_add_right_eq_sub, abs_of_nonpos (sub_nonpos.2 hz.2)]
    linarith
  -- away from the corners nothing moves
  have hxI : x + (0 : ℤ) * (2 * Real.pi) ∈ Icc (lo e + r) (hi e - r) := by
    rw [Int.cast_zero, zero_mul, add_zero]
    constructor <;> linarith
  rw [hL.mollify_apply_eq φ rfl hxI, Finset.sum_eq_zero fun f _ => ?_, add_zero]
  by_contra hne
  rcases hon e x hz f hne with rfl | rfl
  · exact hne (hL.edgeShift_tail_eq_zero φ hsm.length e hz
      ((le_mul_of_one_le_left hr0.le one_le_two).trans hfar.le))
  · exact hne (hL.edgeShift_head_eq_zero φ hsm.length e hz
      ((le_mul_of_one_le_left hr0.le one_le_two).trans hfar'.le))

end FloerLinks.SphereLoops
