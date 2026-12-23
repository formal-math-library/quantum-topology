/-
A closed side which is a half space outside a ball of a chart maps to its part in the chart.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.StabilisationBall.CapFunction
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.TietzeExtension

/-!
# Closed sides which are half spaces outside a ball of a chart

Let a closed set be, in a chart onto three-space, a closed side of a function which is the third
coordinate outside a ball.  By the extension theorem of Tietze for the first two coordinates, the
part outside a larger ball maps to the half space.  With the chart in the ball this maps the
closed set to the closed side, so a curve of the ball with a disc in the set has one in the side.

## Main results

* `FurtherProofs.CrossingClass.exists_sideMap`.
-/

noncomputable section

open Set Metric Function Topology

namespace FurtherProofs.CrossingClass

open StabilisationBall

private abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The point with the given first two coordinates on the hemisphere of radius `S` on the side of
`-σ`, or on the plane when it is far out. -/
def dome (S σ : ℝ) (u : ℝ × ℝ) : Space := !₂[u.1, u.2, -σ * √(S ^ 2 - u.1 ^ 2 - u.2 ^ 2)]

theorem continuous_dome (S σ : ℝ) : Continuous (dome S σ) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

theorem le_norm_dome {S σ : ℝ} (hσ : σ ^ 2 = 1) (u : ℝ × ℝ) : S ≤ ‖dome S σ u‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have h1 : ‖dome S σ u‖ ^ 2 = u.1 ^ 2 + u.2 ^ 2 + √(S ^ 2 - u.1 ^ 2 - u.2 ^ 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [dome, mul_pow, hσ]
  rw [h1]
  rcases le_total 0 (S ^ 2 - u.1 ^ 2 - u.2 ^ 2) with h | h
  · rw [Real.sq_sqrt h]
    linarith
  · rw [Real.sqrt_eq_zero_of_nonpos h]
    linarith

theorem dome_eq {σ : ℝ} (hσ : σ ^ 2 = 1) {y : Space} (hy : σ * y 2 ≤ 0) :
    dome ‖y‖ σ (y 0, y 1) = y := by
  have h1 : ‖y‖ ^ 2 - y 0 ^ 2 - y 1 ^ 2 = (σ * y 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, mul_pow, hσ]
    simp only [Real.norm_eq_abs, sq_abs]
    ring
  have h2 : -σ * √(‖y‖ ^ 2 - y 0 ^ 2 - y 1 ^ 2) = y 2 := by
    rw [h1, Real.sqrt_sq_eq_abs, abs_of_nonpos hy]
    linear_combination y 2 * hσ
  ext i
  fin_cases i
  exacts [rfl, rfl, h2]

private theorem continuous_coordPair : Continuous fun y : Space => (y 0, y 1) := by
  fun_prop

variable {X : Type*} [TopologicalSpace X] [T2Space X] [NormalSpace X]
  {ψ : OpenPartialHomeomorph X Space} {κ : Space → ℝ} {R : ℝ}

/-- **A closed side which is a half space outside a ball of a chart** maps to the side in the
chart, by the chart in a given larger ball. -/
theorem exists_sideMap (hψ : ψ.target = univ) (h : IsFlatOutside κ R) {σ : ℝ} (hσ : σ ^ 2 = 1)
    {A : Set X} (hAc : IsClosed A) (hA : ∀ x ∈ ψ.source, x ∈ A ↔ σ * κ (ψ x) ≤ 0) {S : ℝ}
    (hS : R ≤ S) :
    ∃ r : X → Space, ContinuousOn r A ∧ (∀ x ∈ A, σ * κ (r x) ≤ 0) ∧
      ∀ x ∈ ψ.source, ‖ψ x‖ ≤ S → r x = ψ x := by
  classical
  have ht : ∀ y, y ∈ ψ.target := fun y => hψ ▸ mem_univ y
  have hcont : Continuous ψ.symm := ψ.continuousOn_symm.comp_continuous continuous_id ht
  have hmem : ∀ {T : Set Space} x, x ∈ ψ.symm '' T ↔ x ∈ ψ.source ∧ ψ x ∈ T := fun {T} x => by
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨ψ.map_target (ht y), by rwa [ψ.right_inv (ht y)]⟩
    · exact fun hx => ⟨ψ x, hx.2, ψ.left_inv hx.1⟩
  have hBc : IsClosed (ψ.symm '' closedBall 0 S) :=
    ((isCompact_closedBall _ _).image hcont).isClosed
  have hSc : IsClosed (ψ.symm '' sphere 0 S) := ((isCompact_sphere _ _).image hcont).isClosed
  have hOo : IsOpen (ψ.symm '' ball 0 S) :=
    ψ.symm.isOpen_image_of_subset_source isOpen_ball fun y _ => ht y
  -- the two coordinates on the sphere extend
  obtain ⟨Q, hQS⟩ : ∃ Q : C(X, ℝ × ℝ), ∀ x ∈ ψ.symm '' sphere 0 S, Q x = (ψ x 0, ψ x 1) := by
    have h1 : ContinuousOn (fun x => (ψ x 0, ψ x 1)) (ψ.symm '' sphere 0 S) :=
      continuous_coordPair.comp_continuousOn (ψ.continuousOn.mono fun x hx => ((hmem x).1 hx).1)
    obtain ⟨Q, hQ⟩ := ContinuousMap.exists_restrict_eq hSc ⟨_, h1.domRestrict⟩
    exact ⟨Q, fun x hx => DFunLike.congr_fun hQ ⟨x, hx⟩⟩
  let r : X → Space := fun x => if x ∈ ψ.symm '' closedBall 0 S then ψ x else dome S σ (Q x)
  have hdome : ∀ x, σ * κ (dome S σ (Q x)) ≤ 0 := fun x => by
    rw [h.eq_coord _ (hS.trans (le_norm_dome hσ _))]
    have h1 : σ * dome S σ (Q x) 2 = -√(S ^ 2 - (Q x).1 ^ 2 - (Q x).2 ^ 2) := by
      rw [show dome S σ (Q x) 2 = -σ * √(S ^ 2 - (Q x).1 ^ 2 - (Q x).2 ^ 2) from rfl]
      linear_combination -√(S ^ 2 - (Q x).1 ^ 2 - (Q x).2 ^ 2) * hσ
    rw [h1]
    exact neg_nonpos.2 (Real.sqrt_nonneg _)
  refine ⟨r, ?_, fun x hx => ?_, fun x hx hxS =>
    if_pos ((hmem x).2 ⟨hx, mem_closedBall_zero_iff.2 hxS⟩)⟩
  · have h1 : ContinuousOn r (A ∩ ψ.symm '' closedBall 0 S) :=
      (ψ.continuousOn.mono fun x hx => ((hmem x).1 hx.2).1).congr fun x hx => if_pos hx.2
    have h2 : ContinuousOn r (A ∩ (ψ.symm '' ball 0 S)ᶜ) := by
      refine ((continuous_dome S σ).comp Q.continuous).continuousOn.congr fun x hx => ?_
      by_cases hxB : x ∈ ψ.symm '' closedBall 0 S
      · obtain ⟨hs, hn⟩ := (hmem x).1 hxB
        have hn' : ‖ψ x‖ = S := (mem_closedBall_zero_iff.1 hn).antisymm
          (not_lt.1 fun hlt => hx.2 ((hmem x).2 ⟨hs, mem_ball_zero_iff.2 hlt⟩))
        have h3 := (hA x hs).1 hx.1
        rw [h.eq_coord _ (hS.trans hn'.ge)] at h3
        refine (if_pos hxB).trans ?_
        rw [comp_apply, hQS x ((hmem x).2 ⟨hs, mem_sphere_zero_iff_norm.2 hn'⟩)]
        conv_rhs => rw [← hn']
        exact (dome_eq hσ h3).symm
      · exact if_neg hxB
    refine (h1.union_of_isClosed h2 (hAc.inter hBc) (hAc.inter hOo.isClosed_compl)).mono
      fun x hx => ?_
    by_cases hxB : x ∈ ψ.symm '' closedBall 0 S
    · exact .inl ⟨hx, hxB⟩
    · exact .inr ⟨hx, fun hb => hxB (image_mono ball_subset_closedBall hb)⟩
  · by_cases hxB : x ∈ ψ.symm '' closedBall 0 S
    · simp only [r, if_pos hxB]
      exact (hA x ((hmem x).1 hxB).1).1 hx
    · simp only [r, if_neg hxB]
      exact hdome x

end FurtherProofs.CrossingClass

end
