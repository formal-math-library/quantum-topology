/-
Fingers over a straight horizontal piece of a link.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.FreeAngles

/-!
# Fingers over a straight horizontal piece of a link

Near a parameter where a link is straight and horizontal the ribbons of its tube lie in a horizontal
plane, and a finger is a curve in this plane.

## Main definitions

* `FoamCat.KirbyColour.IsFlatSpot T i w θ₀ d`: the flat spots of a component.

## Main results

* `FoamCat.KirbyColour.IsFlatSpot.apply`: the points of the ribbon.
* `FoamCat.KirbyColour.IsFlatSpot.mem_fingerSet_iff`: the points of the finger.
* `FoamCat.KirbyColour.isFlatSpot_of_far`: straight pieces far from the crossings are flat spots.
-/

open scoped Manifold
open Diagram Set

noncomputable section

namespace FoamCat.KirbyColour

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {T : Knot.Tube L} {ε θ₀ d : ℝ}
  {i : Fin n} {w : EuclideanSpace ℝ (Fin 3)} {m : Fin n → ℕ} {y : Parallel m → ℝ}

/-- **A flat spot** of the component `i`: near the angle `θ₀` the link is straight and horizontal,
and no other point of the ribbons is over its ribbon. -/
structure IsFlatSpot (T : Knot.Tube L) (i : Fin n) (w : EuclideanSpace ℝ (Fin 3)) (θ₀ d : ℝ) :
    Prop where
  pos : 0 < d
  horizontal : w 2 = 0
  straight : ∀ s, |s| ≤ d → L i (θ₀ + s) = L i θ₀ + s • w
  clear : ∀ s x j θ x', |s| ≤ d → vertProj (T j (θ, ((x' : ℝ) : ℂ))) =
    vertProj (T i (θ₀ + s, ((x : ℝ) : ℂ))) → T j (θ, (x' : ℂ)) = T i (θ₀ + s, (x : ℂ))

/-- **Straight horizontal pieces far from the crossings** are flat spots. -/
theorem isFlatSpot_of_far {D : PlaneDiagram n} (hD : D.IsProjectionOf L) {ε₀ δ : ℝ}
    (hg : IsFamilyGrid D (fun i t => L i t 2) ε₀ δ) (hT : T.IsRibbon ε) (hε : 2 * ε ≤ ε₀)
    (hd : 0 < d) (hw : w 2 = 0) (hflat : ∀ s, |s| ≤ d → L i (θ₀ + s) = L i θ₀ + s • w)
    (hfar : ∀ j a b, D.IsCrossingParam i j a b → δ + d ≤ |a - θ₀|) : IsFlatSpot T i w θ₀ d := by
  refine ⟨hd, hw, hflat, fun s x j θ x' hs e => ?_⟩
  rw [hT.vertProj_apply hD, hT.vertProj_apply hD] at e
  have hσ := hT.abs_level_le hε
  rcases hg.complete i j _ _ _ _ (hσ x) (hσ x') e.symm with ⟨h1, rfl, k, hk⟩ | ⟨a, b, hab, ha, -⟩
  · have hxx : x = x' := Real.arctan_injective (mul_left_cancel₀ hT.1.ne' (neg_injective h1))
    rw [hxx, show θ = θ₀ + s - k • (2 * Real.pi) by rw [zsmul_eq_mul]; linarith]
    exact (show Function.Periodic (fun u => T i (u, (x' : ℂ))) (2 * Real.pi) from
      fun u => T.periodic i u _).sub_zsmul_eq k
  · have h1 := abs_sub_abs_le_abs_sub (a - θ₀) (a - θ₀ - s)
    rw [sub_sub_cancel, ← abs_neg (a - θ₀ - s), show -(a - θ₀ - s) = θ₀ + s - a by ring] at h1
    linarith [hfar j a b hab]

namespace IsFlatSpot

variable (h : IsFlatSpot T i w θ₀ d)
include h

/-- A smaller flat spot. -/
theorem shift {c d' : ℝ} (hd' : 0 < d') (hc : |c| + d' ≤ d) : IsFlatSpot T i w (θ₀ + c) d' := by
  have key : ∀ {s}, |s| ≤ d' → |c + s| ≤ d := fun hs => (abs_add_le _ _).trans (by linarith)
  refine ⟨hd', h.horizontal, fun s hs => ?_, fun s x j θ x' hs => ?_⟩
  · rw [add_assoc, h.straight _ (key hs), h.straight c (by linarith), add_smul, add_assoc]
  · rw [add_assoc]
    exact h.clear _ x j θ x' (key hs)

/-- No parallel is over the core there. -/
theorem isFreeAngle (hy : ∀ l, y ⟨i, l⟩ ≠ 0) : IsFreeAngle T i y θ₀ := by
  have hL : ∀ θ', T i (θ', ((0 : ℝ) : ℂ)) = L i θ' := fun θ' => by simpa using T.core i θ'
  have h0 := fun j θ x' => h.clear 0 0 j θ x' (by simpa using h.pos.le)
  simp only [add_zero, hL] at h0
  refine ⟨fun θ' e => ?_, fun a θ' e => ?_⟩
  · rw [← hL θ'] at e ⊢
    exact h0 i θ' 0 e
  · obtain ⟨j, l⟩ := a
    have h1 := h0 j θ' _ e
    rw [← hL θ₀] at h1
    obtain ⟨h2, h3, -⟩ := T.injective h1
    obtain rfl : j = i := h2
    exact hy l (Complex.ofReal_injective h3)

/-- The velocity of the link. -/
theorem deriv_eq {s : ℝ} (hs : |s| ≤ d) : deriv (L i) (θ₀ + s) = w := by
  have h1 : HasDerivWithinAt (fun s => L i (θ₀ + s)) (deriv (L i) (θ₀ + s)) (Icc (-d) d) s :=
    (((L.contDiff i).differentiable (by simp) _).hasDerivAt.comp_const_add θ₀ s).hasDerivWithinAt
  have h2 : HasDerivWithinAt (fun s => L i (θ₀ + s)) ((1 : ℝ) • w) (Icc (-d) d) s :=
    ((((hasDerivAt_id s).smul_const w).const_add (L i θ₀)).hasDerivWithinAt).congr
      (fun s hs => h.straight s (abs_le.2 hs)) (h.straight s hs)
  exact ((uniqueDiffOn_Icc (neg_lt_self h.pos) s (abs_le.1 hs)).eq_deriv _ h1 h2).trans
    (one_smul ℝ w)

/-- The link does not rest. -/
theorem sq_add_sq_pos : 0 < w 0 ^ 2 + w 1 ^ 2 := by
  have h1 : w ≠ 0 := by
    rw [← h.deriv_eq (s := 0) (by rw [abs_zero]; exact h.pos.le)]
    exact L.deriv_ne_zero i _
  by_contra! hw
  have h2 : w 0 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  have h3 : w 1 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  refine h1 (PiLp.ext fun j => ?_)
  fin_cases j
  exacts [h2, h3, h.horizontal]

/-- The coordinates of the plane along the link and across it. -/
theorem exists_vertProj_eq (p : EuclideanSpace ℝ (Fin 3)) : ∃ s u : ℝ,
    vertProj p = vertProj (L i θ₀ + s • w - u • leftNormal w) := by
  have hW := h.sq_add_sq_pos
  refine ⟨((p 0 - L i θ₀ 0) * w 0 + (p 1 - L i θ₀ 1) * w 1) / (w 0 ^ 2 + w 1 ^ 2),
    ((p 0 - L i θ₀ 0) * w 1 - (p 1 - L i θ₀ 1) * w 0) / (w 0 ^ 2 + w 1 ^ 2),
    PiLp.ext fun j => ?_⟩
  fin_cases j
  · simp [vertProj]
    field_simp
    ring
  · simp [vertProj]
    field_simp
    ring

omit h in
/-- The distance in these coordinates. -/
theorem norm_vertProj_sub_sq (p w : EuclideanSpace ℝ (Fin 3)) (s u : ℝ) :
    ‖vertProj (p + s • w - u • leftNormal w) - vertProj p‖ ^ 2 =
      (w 0 ^ 2 + w 1 ^ 2) * (s ^ 2 + u ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [vertProj, Fin.sum_univ_two]
  ring

/-- **The ribbon over a flat spot** lies in a horizontal plane. -/
theorem apply (hT : T.IsRibbon ε) {s : ℝ} (hs : |s| ≤ d) (x : ℝ) :
    T i (θ₀ + s, (x : ℂ)) = L i θ₀ + s • w - (ε * Real.arctan x) • leftNormal w := by
  rw [hT.2, Knot.besidePoint, h.deriv_eq hs, h.straight s hs]
  simp [Lasagna.CableBraid.Winding.tubeOffset]

/-- **Over a flat spot a finger is a plane curve.** -/
theorem mem_fingerSet_iff (hT : T.IsRibbon ε) {v : ℝ → ℝ} (hv : Function.Periodic v (2 * Real.pi))
    {s u : ℝ} (hs : |s| ≤ d) (hu : |u| < ε * (Real.pi / 2))
    (huy : ∀ l, u ≠ ε * Real.arctan (y ⟨i, l⟩)) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : vertProj p = vertProj (L i θ₀ + s • w - u • leftNormal w)) :
    p ∈ fingerSet T i y v ↔ p 2 = L i θ₀ 2 ∧ u ^ 2 = ε ^ 2 * v (θ₀ + s) := by
  have hε := hT.1
  have hw := h.horizontal
  have hu' : |u / ε| < Real.pi / 2 := by
    rwa [abs_div, abs_of_pos hε, div_lt_iff₀ hε, mul_comm]
  have harc : Real.arctan (Real.tan (u / ε)) = u / ε :=
    Real.arctan_tan (abs_lt.1 hu').1 (abs_lt.1 hu').2
  have hP : T i (θ₀ + s, ((Real.tan (u / ε) : ℝ) : ℂ)) = L i θ₀ + s • w - u • leftNormal w := by
    rw [h.apply hT hs, harc, mul_div_cancel₀ _ hε.ne']
  rw [← hP] at hp
  constructor
  · rintro (⟨a, θ, rfl⟩ | ⟨θ, x, hx, rfl⟩)
    · obtain ⟨h1, h2, -⟩ := T.injective (h.clear s _ a.1 θ (y a) hs hp)
      obtain ⟨j, l⟩ := a
      obtain rfl : j = i := h1
      refine (huy l ?_).elim
      rw [Complex.ofReal_injective h2, harc, mul_div_cancel₀ _ hε.ne']
    · have h1 := h.clear s _ i θ x hs hp
      obtain ⟨-, h2, k, hk⟩ := T.injective h1
      refine ⟨?_, ?_⟩
      · rw [h1, hP]
        simp [hw]
      · rw [← hv.int_mul k, show θ₀ + s + k * (2 * Real.pi) = θ by linarith, ← hx,
          Complex.ofReal_injective h2, harc, div_pow, mul_div_cancel₀ _ (by positivity)]
  · rintro ⟨h1, h2⟩
    refine Or.inr ⟨θ₀ + s, Real.tan (u / ε), ?_, ?_⟩
    · rw [harc, div_pow, h2, mul_div_cancel_left₀ _ (by positivity)]
    · ext j
      have h3 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 0) hp
      have h4 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 1) hp
      fin_cases j
      · exact h3.symm
      · exact h4.symm
      · show T i _ 2 = p 2
        rw [h1, hP]
        simp [hw]

end IsFlatSpot

end FoamCat.KirbyColour

end
