/-
Functions on an open book that do not change along the turn of the pages near a disc.
-/
import Canon.Lemmas.Manifold.EmbeddedPushforward
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.PagePlane

/-!
# Columns over a disc in a page

A smooth turn of the pages of an open book and a chart of the page of angle `π` give coordinates of
the columns over the chart.  A function of the chart with compact support gives a smooth function
on the manifold which is constant along the columns up to more than a quarter turn.

## Main results

* `FurtherProofs.ContactClass.IsSmoothTurn.isLocalDiffeomorph_turnBox`: the coordinates.
* `FurtherProofs.ContactClass.IsSmoothTurn.exists_columnFunction`: the functions.
-/

open Set Function Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}

/-- The map `g` is a chart of the open page of angle `π`. -/
structure IsPageChart (L : Knot.Link (𝓡 3) M n) (π : M → ℂ) (g : ℂ → M) : Prop where
  /-- It is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ g
  /-- It is injective. -/
  injective : Injective g
  /-- It is an immersion. -/
  injective_mfderiv : ∀ z, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) g z)
  /-- It lies in the page. -/
  mem_page : ∀ z, g z ∈ openPage L π

/-- Twice an arc tangent lies between half a turn to both sides. -/
theorem two_mul_arctan_mem (u : ℝ) : 2 * Real.arctan u ∈ Ioo (-Real.pi) Real.pi :=
  ⟨by linarith [Real.neg_pi_div_two_lt_arctan u], by linarith [Real.arctan_lt_pi_div_two u]⟩

namespace IsSmoothTurn

variable (h : IsSmoothTurn π T H)
include h

/-- The columns are those over the map, turned by a quarter turn. -/
theorem turnBox_eq_turn (g : ℂ → M) : turnBox H g =
    H (Real.pi / 2) ∘ turnBox H fun z => H (-(Real.pi / 2)) (g z) := funext fun p => by
  rw [comp_apply, turnBox, turnBox, ← h.add, ← h.add]
  congr 2
  ring

variable {g : ℂ → M} (hg : IsPageChart L π g)
include hg

/-- A quarter turn carries the chart to a plane in the page of angle `π / 2`. -/
theorem isPagePlane : IsPagePlane L π fun z => H (-(Real.pi / 2)) (g z) where
  contMDiff := (H _).contMDiff.comp hg.contMDiff
  injective_mfderiv z := by
    have h1 := mfderiv_comp z ((H (-(Real.pi / 2))).contMDiff.mdifferentiableAt (x := g z)
      (by simp)) (hg.contMDiff.mdifferentiableAt (x := z) (by simp))
    change Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (H (-(Real.pi / 2)) ∘ g) z)
    rw [h1]
    exact (((H _).isLocalDiffeomorph (g z)).mfderivToContinuousLinearEquiv (by simp)).injective.comp
      (hg.injective_mfderiv z)
  injective := (H _).injective.comp hg.injective
  mem_page z := ⟨h.turn_notMem _ (hg.mem_page z).2, by
    rw [h.angle_turn _ (hg.mem_page z).2, (hg.mem_page z).1, Circle.coe_exp]
    push_cast
    rw [neg_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I, neg_mul_neg,
      mul_one]⟩

/-- The columns over the chart are disjoint. -/
theorem injective_turnBox : Injective (turnBox H g) := by
  rw [h.turnBox_eq_turn g]
  exact (H _).injective.comp ((h.isPagePlane hg).injective_turnBox h)

/-- **The columns over a chart of a page have coordinates.** -/
theorem isLocalDiffeomorph_turnBox [IsManifold (𝓡 3) ∞ M] :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (turnBox H g) := by
  rw [h.turnBox_eq_turn g]
  exact (H _).isLocalDiffeomorph.comp ((h.isPagePlane hg).isLocalDiffeomorph_turnBox h)

/-- **Functions that are constant along the columns.**  A function of the chart with compact support
gives a function on the manifold which is constant along the turn of the pages, to both sides up to
more than a quarter turn, and vanishes off the columns over the support. -/
theorem exists_columnFunction [IsManifold (𝓡 3) ∞ M] [T2Space M] {ζ : ℂ → ℝ}
    (hζ : ContDiff ℝ ∞ ζ) (hc : HasCompactSupport ζ) (h0 : ∀ z, 0 ≤ ζ z) :
    ∃ c : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ c ∧ (∀ x, 0 ≤ c x) ∧ (∀ z, c (g z) = ζ z) ∧
      (∀ x ∈ openPage L π, ∀ s, |s| ≤ 2 * Real.arctan 2 → c (H s x) = c x) ∧
      ∀ x ∈ tsupport c, ∃ s ∈ Ioo (-Real.pi) Real.pi, ∃ z ∈ tsupport ζ, H s (g z) = x := by
  let β : ContDiffBump (0 : ℝ) := ⟨2, 3, by norm_num, by norm_num⟩
  have hi := h.injective_turnBox hg
  let c : M → ℝ := extend (turnBox H g) (fun p => β p.1 * ζ p.2) 0
  have hcz : ∀ s z, |s| ≤ 2 * Real.arctan 2 → c (H s (g z)) = ζ z := fun s z hs => by
    have h1 := abs_le.1 hs
    have h2 := Real.arctan_lt_pi_div_two 2
    have h3 : 2 * Real.arctan (Real.tan (s / 2)) = s := by
      rw [Real.arctan_tan (by linarith) (by linarith)]
      ring
    have h4 : H s (g z) = turnBox H g (Real.tan (s / 2), z) := by rw [turnBox, h3]
    rw [h4]
    refine (hi.extend_apply _ _ _).trans ?_
    rw [β.one_of_mem_closedBall, one_mul]
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
    constructor
    · refine Real.arctan_strictMono.le_iff_le.1 ?_
      rw [Real.arctan_neg]
      linarith
    · exact Real.arctan_strictMono.le_iff_le.1 (by linarith)
  have hz : ∀ z, c (g z) = ζ z := fun z => by
    have := hcz 0 z (by rw [abs_zero]; linarith [Real.arctan_pos.2 (show (0 : ℝ) < 2 by norm_num)])
    rwa [h.turn_zero] at this
  have hsupp : ∀ x ∈ tsupport c, ∃ s ∈ Ioo (-Real.pi) Real.pi, ∃ z ∈ tsupport ζ,
      H s (g z) = x := fun x hx => by
    have h1 : support c ⊆ turnBox H g '' (closedBall 0 3 ×ˢ tsupport ζ) := fun x hx => by
      obtain ⟨p, rfl⟩ : x ∈ range (turnBox H g) := by
        by_contra hx'
        exact hx (extend_apply' _ _ _ hx')
      have h2 : β p.1 * ζ p.2 ≠ 0 := fun h2 => hx ((hi.extend_apply _ _ _).trans h2)
      refine ⟨p, ⟨?_, subset_tsupport _ (right_ne_zero_of_mul h2)⟩, rfl⟩
      by_contra h3
      exact left_ne_zero_of_mul h2 (β.zero_of_le_dist (not_le.1 h3).le)
    obtain ⟨p, hp, rfl⟩ := closure_minimal h1 (((isCompact_closedBall (0 : ℝ) 3).prod hc).image
      (h.isLocalDiffeomorph_turnBox hg).contMDiff.continuous).isClosed hx
    exact ⟨_, two_mul_arctan_mem p.1, p.2, hp.2, rfl⟩
  have hoff : ∀ x ∈ openPage L π, x ∉ range g → ∀ s, |s| ≤ 2 * Real.arctan 2 → c (H s x) = 0 := by
    intro x hx hxg s hs
    by_contra h1
    obtain ⟨t, ht, z, -, hz⟩ := hsupp _ (subset_tsupport _ h1)
    have h2 := abs_le.1 hs
    have h3 := Real.arctan_lt_pi_div_two 2
    have h4 : t = s := by
      rw [← h.arg_neg_angle_turn (hg.mem_page z) (Ioo_subset_Ioc_self ht), hz,
        h.arg_neg_angle_turn hx ⟨by linarith, by linarith⟩]
    rw [h4] at hz
    exact hxg ⟨z, (H s).injective hz⟩
  refine ⟨c, Manifold.contMDiff_extend_zero (h.isLocalDiffeomorph_turnBox hg) hi
    ((β.contDiff.comp contDiff_fst).mul (hζ.comp contDiff_snd)).contMDiff
    ((isCompact_closedBall (0 : ℝ) 3).prod hc) fun p hp => ?_,
    fun x => ?_, hz, fun x hx s hs => ?_, hsupp⟩
  · rw [mem_prod, not_and_or] at hp
    rcases hp with hp | hp
    · rw [β.zero_of_le_dist (not_le.1 hp).le, zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport hp, mul_zero]
  · by_cases hx : x ∈ range (turnBox H g)
    · obtain ⟨p, rfl⟩ := hx
      rw [show c (turnBox H g p) = β p.1 * ζ p.2 from hi.extend_apply _ _ _]
      exact mul_nonneg β.nonneg (h0 _)
    · exact (show c x = 0 from extend_apply' _ _ _ hx).ge
  · by_cases hxg : x ∈ range g
    · obtain ⟨z, rfl⟩ := hxg
      rw [hcz s z hs, hz]
    · have h1 := hoff x hx hxg 0 (by rw [abs_zero]; exact (abs_nonneg s).trans hs)
      rw [h.turn_zero] at h1
      rw [hoff x hx hxg s hs, h1]

end IsSmoothTurn

end FurtherProofs.ContactClass

end
