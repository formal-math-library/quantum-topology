/-
Long boxes along the closed component of a handle slide.
-/
import Canon.Lemmas.Kirby.DiskValue.SlidePosition
import Canon.Lemmas.FurtherNotions.KirbyCable.CouponContents

/-!
# Long boxes along a closed component

A component slides over a closed one, which is in good position.  Long boxes lie along the closed
component between its crossings with the windows.

## Main definitions

* `Kirby.DiskValue.crossingAt`: the crossing at one end of a box.
* `Kirby.DiskValue.IsBoxed`: boxes along a closed curve between its crossings.

## Main results

* `Kirby.DiskValue.IsInPosition.exists_isBoxed`: there are such boxes.
-/

open Set Filter RibbonGraphB FurtherNotions.KirbyCable
open scoped ContDiff Topology

noncomputable section

namespace Kirby.DiskValue

/-- The crossing at the end `x.2` of the box `x.1`. -/
def crossingAt {n : ℕ} (x : Fin (n + 1) × Bool) : Fin (n + 1) :=
  if x.2 then x.1 else x.1 + 1

/-- Every crossing is at one end of exactly one box. -/
theorem bijective_crossingAt {n : ℕ} (e : Bool) :
    Function.Bijective fun k : Fin (n + 1) => crossingAt (k, e) := by
  cases e
  exacts [(Equiv.addRight (1 : Fin (n + 1))).bijective, Function.bijective_id]

variable {ι : Type*} {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {Ω : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {T : ℝ} {n : ℕ} {i : Fin (n + 1) → ι} {dir : Fin (n + 1) → Bool}
  {y μ : Fin (n + 1) → ℝ} {β : ι → ℝ} {ψ : Fin (n + 1) → ℝ → ℝ}

variable (G Ω A i dir y μ β ψ) in
/-- **Long boxes** of the width `ε` along a closed curve, between its crossings.  In each box the
curve runs over the place `3 / 4` and a parallel of it over the place `1 / 4`.  The set `L` lies
outside the boxes. -/
structure IsBoxed (L : Set (ℝ × ℝ × ℝ)) (ε : ℝ) (θ : Fin (n + 1) → ℝ → ℝ) : Prop where
  pos : 0 < ε
  contDiff : ∀ k, ContDiff ℝ ∞ (θ k)
  deriv_neg : ∀ k, ∀ z ∈ Icc (0 : ℝ) 1, deriv (θ k) z < 0
  isCubes : IsCubes fun k => G ∘ A ∘ tubeCoord (θ k) ε
  notMem : ∀ k, ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, A (tubeCoord (θ k) ε q) ∉ L
  eventuallyEq : ∀ x : Fin (n + 1) × Bool, ∀ q ∈ endPart x.2,
    G ∘ A ∘ tubeCoord (θ x.1) ε =ᶠ[𝓝 q]
      sideChart Ω (i (crossingAt x), xor x.2 (dir (crossingAt x))) ∘
        endMap x.2 (xor x.2 (dir (crossingAt x))) (y (crossingAt x)) (2 * ε * μ (crossingAt x))
          (ε * β (i (crossingAt x)))
  exists_end : ∀ k l, ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, G (A (tubeCoord (θ k) ε q)) ∈ Ω l '' Icc 0 1 →
    ∃ e, q ∈ endPart e ∧ i (crossingAt (k, e)) = l
  crossing : ∀ j, ∀ v ∈ Icc (-1 / 2 : ℝ) (1 / 2), ∀ u w : ℝ, |u| ≤ 2 * ε → |w| ≤ ε →
    G (A (ψ j v, u, w)) =
      Ω (i j) (1 / 2 + β (i j) * w, y j - outward (dir j) * (μ j * u), 1 / 2 - outward (dir j) * v)
  exists_time : ∀ s, (∃ k, ∃ z ∈ Icc (0 : ℝ) 1, ∀ p, A (s, p) = A (θ k z, p)) ∨
    ∃ j, ∃ v ∈ Icc (-1 / 2 : ℝ) (1 / 2), ∀ p, A (s, p) = A (ψ j v, p)

/-- **There are long boxes** along a closed curve in good position. -/
theorem IsInPosition.exists_isBoxed (h : IsInPosition G Ω A T i dir y μ β ψ) (hT : 0 < T)
    (hG : ContDiff ℝ ∞ G) (hGi : Function.Injective G)
    (hGd : ∀ q, 0 < det3 (fderiv ℝ G q (1, 0, 0)) (fderiv ℝ G q (0, 1, 0)) (fderiv ℝ G q (0, 0, 1)))
    [Finite ι] (hΩ : IsCubes Ω) (hlevel : ∀ i, ∃ h r : ℝ, 0 < r ∧ ∀ x, (Ω i x).2.2 = h + r * x.2.2)
    (hcube : ∀ s, G (A (s, 0, 0)) ∈ openCube) {L : Set (ℝ × ℝ × ℝ)} (hL : IsClosed L)
    (hAL : ∀ s, A (s, 0, 0) ∉ L) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∃ θ, IsBoxed G Ω A i dir y μ β ψ L ε θ := by
  have hψ' : IsPassage (G ∘ A) Ω (i 0) (dir 0) (y 0) (μ 0) (β (i 0)) fun v => ψ 0 v + T := by
    simpa only [one_smul] using (h.isPassage 0).add_zsmul h.periodic 1
  obtain ⟨ε₁, hε₁, H⟩ := exists_tubeChain h.contDiff hG hGi hGd hΩ hlevel h.isPassage hψ' h.lt
    h.lt_last (by simpa only [h.zero, zero_add] using h.injOn) h.det_neg hcube
    (by simpa only [h.zero, zero_add] using h.exists_eq) hL hAL
  choose τ hτ h1 using fun j => (h.isPassage j).eq
  obtain ⟨j₀, hj₀⟩ := Finite.exists_min τ
  refine ⟨min ε₁ (τ j₀ / 2), lt_min hε₁ (half_pos (hτ j₀)), fun ε ⟨hε, hε'⟩ => ?_⟩
  obtain ⟨h3, h4⟩ := lt_min_iff.1 hε'
  obtain ⟨θ, H1, H2, H3, H4, H5, H6, H7⟩ := H ε ⟨hε, h3⟩
  refine ⟨θ, hε, fun k => (H1 k).1, fun k => (H1 k).2, H2, H3, ?_, fun k l q hq hl => ?_,
    fun j v hv u w hu hw => ?_, fun s => ?_⟩
  · rintro ⟨k, e⟩ q hq
    cases e
    · simpa only [crossingAt, Bool.false_eq_true, if_false, Bool.false_xor] using H5 k q hq
    · simpa only [crossingAt, if_true, Bool.true_xor] using H4 k q hq
  · obtain h5 | h5 := H6 k l q hq hl
    exacts [⟨true, h5⟩, ⟨false, h5⟩]
  · have h5 := hj₀ j
    exact h1 j v ⟨by linarith [hv.1], by linarith [hv.2]⟩ u w (by linarith) (by linarith)
  · obtain ⟨m, h5, -⟩ := existsUnique_add_zsmul_mem_Ico hT s 0
    have h6 : ∀ p, A (s + m • T, p) = A (s, p) := fun p =>
      Function.Periodic.zsmul (f := fun t => A (t, p)) (fun t => h.periodic t p) m s
    rw [zero_add] at h5
    obtain ⟨k, z, hz, h7⟩ | ⟨j, v, hv, h7⟩ | ⟨v, hv, h7⟩ := H7 (s + m • T) (by
      rw [h.zero, zero_add]
      exact Ico_subset_Icc_self h5)
    · exact Or.inl ⟨k, z, hz, fun p => by rw [← h6, h7]⟩
    · exact Or.inr ⟨j, v, hv, fun p => by rw [← h6, h7]⟩
    · exact Or.inr ⟨0, v, hv, fun p => by rw [← h6, h7, h.periodic]⟩

variable {L : Set (ℝ × ℝ × ℝ)} {ε : ℝ} {θ : Fin (n + 1) → ℝ → ℝ}

/-- The end of a box in its window. -/
theorem IsBoxed.exists_eq_end (hb : IsBoxed G Ω A i dir y μ β ψ L ε θ) (hμ : ∀ j, 0 < μ j)
    (hβ : ∀ l, ε * β l ∈ Ioc (0 : ℝ) 1)
    (hrange : ∀ j, endRange (dir j) (y j) (2 * ε * μ j) ⊆ Ioo 0 1) (x : Fin (n + 1) × Bool)
    {q : ℝ × ℝ × ℝ} (hq : q ∈ endPart x.2) :
    ∃ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, G (A (tubeCoord (θ x.1) ε q)) = Ω (i (crossingAt x)) p ∧
      p.1 = 1 / 2 + ε * β (i (crossingAt x)) * (q.1 - 1 / 2) ∧ p.2.1 = y (crossingAt x) +
        outward (dir (crossingAt x)) * (2 * ε * μ (crossingAt x) * (q.2.1 - 3 / 4)) ∧
      p.2.2 ∉ Icc (1 / 3 : ℝ) (2 / 3) := by
  set up := xor x.2 (dir (crossingAt x)) with hup
  have h1 := (hb.eventuallyEq x q hq).eq_of_nhds
  have h2 := endMap_mem (e := x.2) (up := up) (y := y (crossingAt x))
    (η := 2 * ε * μ (crossingAt x)) (ε := ε * β (i (crossingAt x)))
    (by have := hb.pos; have := hμ (crossingAt x); positivity) (Ioc_subset_Icc_self (hβ _))
    (by simpa [hup] using (hrange (crossingAt x)).trans Ioo_subset_Icc_self) hq
  have h3 : 0 ≤ outward (!x.2) * (q.2.2 - level x.2) := by
    have h4 := hq.1.1.2.2
    have h5 := hq.1.2.2.2
    cases x.2 <;> simp [outward, level] <;> simpa using by assumption
  have h10 : xor x.2 up = dir (crossingAt x) := by simp [hup]
  rw [← hup] at h1
  obtain ⟨⟨h4, h5, h6⟩, h7, h8, h9⟩ := h2
  simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one, endMap] at h4 h5 h6 h7 h8 h9
  clear_value up
  refine ⟨_, ⟨⟨h4, h5, ?_⟩, h7, h8, ?_⟩, h1, rfl, by rw [← h10]; rfl, ?_⟩ <;> cases up <;>
    simp only [outward, level, Bool.not_true, Bool.not_false, if_true, Bool.false_eq_true, if_false,
      Prod.snd_zero, Prod.snd_one, endMap, mem_Icc, not_and, not_le] at h3 h6 h9 ⊢ <;>
      first | linarith | (intro h10; linarith)

/-- The ends of the boxes lie in the windows, above or below the coupon. -/
theorem IsBoxed.exists_mem (hb : IsBoxed G Ω A i dir y μ β ψ L ε θ) (hμ : ∀ j, 0 < μ j)
    (hβ : ∀ l, ε * β l ∈ Ioc (0 : ℝ) 1)
    (hrange : ∀ j, endRange (dir j) (y j) (2 * ε * μ j) ⊆ Ioo 0 1) (x : Fin (n + 1) × Bool)
    {q : ℝ × ℝ × ℝ} (hq : q ∈ endPart x.2) :
    ∃ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, G (A (tubeCoord (θ x.1) ε q)) = Ω (i (crossingAt x)) p ∧
      p.2.2 ∉ Icc (1 / 3 : ℝ) (2 / 3) := by
  obtain ⟨p, hp, h1, -, -, h2⟩ := hb.exists_eq_end hμ hβ hrange x hq
  exact ⟨p, hp, h1, h2⟩

end Kirby.DiskValue

end
