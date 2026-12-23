/-
A small circle on the torus has a complement in two pieces.
-/
import Canon.Lemmas.FloerTheory.Naturality.TorusSmallCircles
import Mathlib.Analysis.Normed.Module.Connected

/-!
# A null-homotopic circle is no family of attaching circles

The small circle of the torus bounds a disc, so its complement is not connected and no triangle
data on a diagram with the torus as surface have it as their third family.

## Main results

* `FloerTheory.TriangleStepTests.not_isPreconnected_compl_dotCircle`: the separation.
* `FloerTheory.TriangleStepTests.not_isPreconnected_compl_iUnion_dotCircle`: the same for it as a
  family of one circle.
-/

open Set Metric HeegaardFloer
open FloerTheory.TorusSmallCircles

noncomputable section

namespace FloerTheory.TriangleStepTests

/-- Taking both angles of a complex number is an open map onto the torus. -/
theorem isOpenMap_angles : IsOpenMap AngleTorus.proj :=
  (isLocalHomeomorph_circleExp.isOpenMap.prodMap isLocalHomeomorph_circleExp.isOpenMap).comp
    Complex.equivRealProdCLM.toHomeomorph.isOpenMap

/-- Equal angles of two nearby real numbers. -/
theorem eq_of_exp_eq_of_near {a b : ℝ} (h : |a - b| < 2 * Real.pi)
    (he : Circle.exp a = Circle.exp b) : a = b := by
  rcases lt_trichotomy a b with hlt | rfl | hlt
  · exact absurd he (exp_ne_exp hlt (by linarith [(abs_lt.1 h).1]))
  · rfl
  · exact absurd he.symm (exp_ne_exp hlt (by linarith [(abs_lt.1 h).2]))

/-- Two points less than `6` apart have different images unless they are equal. -/
theorem eq_of_proj_eq_of_dist_lt {z w : ℂ} (h : dist z w < 6)
    (he : AngleTorus.proj z = AngleTorus.proj w) : z = w := by
  rw [dist_eq_norm] at h
  have hr := (Complex.abs_re_le_norm (z - w)).trans_lt h
  have hi := (Complex.abs_im_le_norm (z - w)).trans_lt h
  rw [Complex.sub_re] at hr
  rw [Complex.sub_im] at hi
  refine Complex.ext (eq_of_exp_eq_of_near ?_ (congrArg (fun p : AngleTorus => p.1) he))
    (eq_of_exp_eq_of_near ?_ (congrArg (fun p : AngleTorus => p.2) he)) <;>
    linarith [Real.pi_gt_three]

/-- The small circle separates the torus. -/
theorem not_isPreconnected_compl_dotCircle (h : ℝ) :
    ¬ IsPreconnected (range (dotCircle h))ᶜ := by
  intro hC
  let c : ℂ := (h : ℂ) * Complex.I
  have hr : ∀ q ∈ range (dotCircle h), ∃ z, ‖z - c‖ = 1 / 2 ∧ AngleTorus.proj z = q := by
    rintro _ ⟨u, rfl⟩
    exact ⟨c + 1 / 2 * (u : ℂ), by simp [c, Circle.norm_coe], rfl⟩
  have hclosed : IsClosed (AngleTorus.proj '' closedBall c (1 / 2)) :=
    ((isCompact_closedBall c _).image AngleTorus.continuous_proj).isClosed
  have hcover : (range (dotCircle h))ᶜ ⊆
      AngleTorus.proj '' ball c (1 / 2) ∪ (AngleTorus.proj '' closedBall c (1 / 2))ᶜ := by
    intro q hq
    by_cases hm : q ∈ AngleTorus.proj '' closedBall c (1 / 2)
    · obtain ⟨z, hz, rfl⟩ := hm
      rcases (mem_closedBall.1 hz).lt_or_eq with hlt | heq
      · exact Or.inl (mem_image_of_mem _ (mem_ball.2 hlt))
      · refine absurd ?_ hq
        rw [dist_eq_norm] at heq
        refine ⟨⟨2 * (z - c), mem_sphere_zero_iff_norm.2 (by rw [norm_mul, heq]; norm_num)⟩, ?_⟩
        simp only [dotCircle, c]
        congr 1
        ring
    · exact Or.inr hm
  have hoff : ∀ z, dist z c < 5 → dist z c ≠ 1 / 2 →
      AngleTorus.proj z ∈ (range (dotCircle h))ᶜ := by
    intro z hz hne hmem
    obtain ⟨w, hw, hwz⟩ := hr _ hmem
    have : w = z := eq_of_proj_eq_of_dist_lt
      ((dist_triangle_right w z c).trans_lt (by rw [dist_eq_norm w c, hw]; linarith)) hwz
    exact hne (by rw [← this, dist_eq_norm, hw])
  have hin : AngleTorus.proj c ∈ AngleTorus.proj '' ball c (1 / 2) :=
    mem_image_of_mem _ (mem_ball_self (by norm_num))
  have hd : dist (c + 3) c = 3 := by simp [dist_eq_norm]
  have hout : AngleTorus.proj (c + 3) ∈ (AngleTorus.proj '' closedBall c (1 / 2))ᶜ := by
    rintro ⟨w, hw, hwz⟩
    have hw' := mem_closedBall.1 hw
    have : w = c + 3 := eq_of_proj_eq_of_dist_lt
      ((dist_triangle_right w (c + 3) c).trans_lt (by rw [hd]; linarith)) hwz
    rw [this, hd] at hw'
    norm_num at hw'
  obtain ⟨q, -, hq₁, hq₂⟩ := hC _ _ (isOpenMap_angles _ isOpen_ball) hclosed.isOpen_compl hcover
    ⟨_, hoff c (by simp) (by simp), hin⟩
    ⟨_, hoff (c + 3) (by rw [hd]; norm_num) (by rw [hd]; norm_num), hout⟩
  exact hq₂ (image_mono ball_subset_closedBall hq₁)

/-- As a family of one circle it is no family of attaching circles: the complement is not
connected. -/
theorem not_isPreconnected_compl_iUnion_dotCircle {ι : Type*} [Nonempty ι] (h : ℝ) :
    ¬ IsPreconnected (⋃ _ : ι, range (dotCircle h))ᶜ := by
  rw [iUnion_const]
  exact not_isPreconnected_compl_dotCircle h

end FloerTheory.TriangleStepTests

end
