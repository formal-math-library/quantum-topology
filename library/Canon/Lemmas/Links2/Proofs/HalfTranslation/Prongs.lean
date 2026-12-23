/-
The number of prongs at a point of a gluing of panels.
-/
import Canon.Lemmas.Surface.Panels.Foliation
import Canon.Published2.HalfTranslation.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The number of prongs

`Surface.Panels.prongs` counts the quarter turns of the panels around a point of the glued surface.
The official `Published2.HalfTranslation.HasProngs` is about natural charts.  For the natural charts
of the glued surface both say the same.

## Main results

* `Published2.Links.HalfTranslation.eq_of_hasProngs`: natural charts around a point have one number
  of prongs there.
* `Published2.Links.HalfTranslation.hasProngs_iff`: for glued panels it is the number of the proofs.
-/

open Filter Topology Metric Set
open Published2.HalfTranslation

namespace Published2.Links.HalfTranslation

variable {X : Type*} [TopologicalSpace X]

/-- A disc without its centre is connected. -/
theorem isPreconnected_ball_diff (r : ℝ) : IsPreconnected (ball (0 : ℂ) r \ {0}) := by
  have h : ball (0 : ℂ) r \ {0} =
      (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) '' (Ioo 0 r ×ˢ univ) := by
    ext z
    constructor
    · rintro ⟨hz, hz0⟩
      exact ⟨(‖z‖, z.arg), ⟨⟨norm_pos_iff.2 hz0, mem_ball_zero_iff.1 hz⟩, mem_univ _⟩,
        Complex.norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨⟨ρ, θ⟩, ⟨⟨h0, hr⟩, -⟩, rfl⟩
      simpa [abs_of_pos h0, h0.ne'] using hr
  rw [h]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)

/-- Natural charts that cover the surface around a point have no fewer prongs at it in one
coordinate than in another. -/
theorem le_of_hasProngs {A : Set (OpenPartialHomeomorph X ℂ)} {q : X}
    (hA : ∀ᶠ y in 𝓝[≠] q, ∃ e ∈ A, y ∈ e.source) {p p' : ℕ} (h : HasProngs A id q p)
    (h' : HasProngs A id q p') : p ≤ p' := by
  obtain ⟨h, hq, h0, hh⟩ := h
  obtain ⟨k, kq, k0, hk⟩ := h'
  rcases p.eq_zero_or_pos with rfl | hp
  · exact Nat.zero_le _
  have hs0 : h.symm 0 = q := by rw [← h0, h.left_inv hq]
  have ht0 : (0 : ℂ) ∈ h.target := h0 ▸ h.map_source hq
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, ∀ z ∈ ball (0 : ℂ) r, z ∈ h.target ∧ h.symm z ∈ k.source ∧
      (z ≠ 0 → ∃ e ∈ A, h.symm z ∈ e.source) := by
    refine Metric.eventually_nhds_iff_ball.1 ?_
    have hc := h.continuousAt_symm ht0
    rw [ContinuousAt, hs0] at hc
    filter_upwards [h.open_target.mem_nhds ht0, hc.eventually (k.open_source.mem_nhds kq),
      hc.eventually (eventually_nhdsWithin_iff.1 hA)] with z hz h1 h2
    refine ⟨hz, h1, fun hz0 => h2 fun he => hz0 ?_⟩
    rw [← h.right_inv hz, mem_singleton_iff.1 he, h0]
  set φ : ℂ → ℂ := fun z => k (h.symm z) with hφ
  -- near each point off the centre the two powers are squares of functions with constant difference
  let Q : ℂ → ℂ → Prop := fun D z => ∀ᶠ w in 𝓝 z, (φ w ^ p' - w ^ p - D) ^ 2 = 4 * D * w ^ p
  have hQ : ∀ z ∈ ball (0 : ℂ) r \ {0}, ∃ D, Q D z := by
    rintro z ⟨hz, hz0⟩
    obtain ⟨hzt, hzk, he⟩ := hball z hz
    obtain ⟨e, heA, hze⟩ := he hz0
    obtain ⟨a, ha⟩ := hh e heA (h.symm z) hze (h.map_target hzt)
    obtain ⟨b, hb⟩ := hk e heA (h.symm z) hze hzk
    refine ⟨(b - a) ^ 2, ?_⟩
    filter_upwards [(h.continuousAt_symm hzt).eventually ha,
      (h.continuousAt_symm hzt).eventually hb, h.open_target.mem_nhds hzt] with w h1 h2 h3
    rw [id, h.right_inv h3] at h1
    rw [← h1, show φ w ^ p' = _ from h2.symm]
    ring
  -- the difference is determined
  have hQu : ∀ z D D', Q D z → Q D' z → D = D' := by
    intro z D D' h1 h2
    by_contra hne
    let P : Polynomial ℂ := .C 4 * .X ^ (2 * p) - .C (2 * (D + D')) * .X ^ p + .C ((D' - D) ^ 2 / 4)
    have hP : P = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot P ((infinite_of_mem_nhds z (h1.and h2)).mono ?_)
      rintro w ⟨e1, e2⟩
      have e3 : φ w ^ p' = (D + D') / 2 - w ^ p := by
        have : (D' - D) * (2 * (φ w ^ p' + w ^ p) - (D + D')) = 0 := by linear_combination e1 - e2
        have := (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (Ne.symm hne))
        linear_combination this / 2
      rw [e3] at e1
      simp only [P, mem_ofPred_eq, Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_sub,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, pow_mul']
      linear_combination e1
    have hc : P.coeff (2 * p) = 4 := by
      rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow, if_pos rfl,
        if_neg (by omega), Polynomial.coeff_C, if_neg (by omega)]
      ring
    simp [hP] at hc
  -- by connectedness the difference is the same everywhere
  obtain ⟨D, hD⟩ : ∃ D, ∀ z ∈ ball (0 : ℂ) r \ {0}, Q D z := by
    have hz₀ : ((r / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) r \ {0} := by
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
        exact half_lt_self hr
      · simpa using hr.ne'
    obtain ⟨D, hD⟩ := hQ _ hz₀
    refine ⟨D, (isPreconnected_ball_diff r).subset_left_of_subset_union
      (u := {z | Q D z}) (v := {z | ∃ D', D' ≠ D ∧ Q D' z}) isOpen_setOfPred_eventually_nhds ?_ ?_
      (fun z hz => ?_) ⟨_, hz₀, hD⟩⟩
    · have : {z | ∃ D', D' ≠ D ∧ Q D' z} = ⋃ D' ∈ {D' | D' ≠ D}, {z | Q D' z} := by
        ext z
        simp
      rw [this]
      exact isOpen_biUnion fun D' _ => isOpen_setOfPred_eventually_nhds
    · rw [disjoint_left]
      rintro z h1 ⟨D', hne, h2⟩
      exact hne (hQu z D' D h2 h1)
    · obtain ⟨D', h'⟩ := hQ z hz
      by_cases hDD : D' = D
      · exact .inl (hDD ▸ h')
      · exact .inr ⟨D', hDD, h'⟩
  -- at the centre it vanishes
  have hφ0 : φ 0 = 0 := by rw [hφ]; beta_reduce; rw [hs0, k0]
  have hφc : ContinuousAt φ 0 :=
    (k.continuousAt (hs0.symm ▸ kq)).comp (h.continuousAt_symm ht0)
  have hlim : ((0 : ℂ) ^ p' - D) ^ 2 = 0 := by
    have hc : ContinuousAt (fun w => (φ w ^ p' - w ^ p - D) ^ 2 - 4 * D * w ^ p) 0 := by fun_prop
    have h1 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    have h2 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), (φ w ^ p' - w ^ p - D) ^ 2 - 4 * D * w ^ p = 0 := by
      filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds 0 hr), self_mem_nhdsWithin] with w hw hw0
      exact sub_eq_zero.2 (hD w ⟨hw, hw0⟩).self_of_nhds
    have := tendsto_nhds_unique_of_eventuallyEq h1 tendsto_const_nhds h2
    simpa [hφ0, hp.ne'] using this
  have hD0 : D = 0 ^ p' := (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hlim)).symm
  -- a point close to the centre
  set ρ : ℝ := min r 1 / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρr : ρ < r := by linarith [min_le_left r 1]
  have hρ1 : ρ < 1 := by linarith [min_le_right r 1]
  have hmem : ∀ ζ : ℂ, ‖ζ‖ = 1 → (ρ : ℂ) * ζ ∈ ball (0 : ℂ) r \ {0} := fun ζ hζ => by
    refine ⟨?_, ?_⟩
    · rwa [mem_ball_zero_iff, norm_mul, hζ, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hρ0]
    · rw [mem_singleton_iff, mul_eq_zero, not_or]
      exact ⟨by exact_mod_cast hρ0.ne', fun h => by simp [h] at hζ⟩
  have hone : ∀ ζ : ℂ, ζ ^ p = 1 → ‖ζ‖ = 1 := fun ζ hζ =>
    Complex.norm_eq_one_of_pow_eq_one hζ hp.ne'
  rcases p'.eq_zero_or_pos with rfl | hp'
  · have h1 := (hD _ (hmem 1 norm_one)).self_of_nhds
    rw [hD0, pow_zero, pow_zero, mul_one] at h1
    have h2 : (ρ ^ p) ^ 2 = 4 * ρ ^ p := by
      have : ((ρ : ℂ) ^ p) ^ 2 = 4 * (ρ : ℂ) ^ p := by linear_combination h1
      exact_mod_cast this
    have h3 : ρ ^ p ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
    have h4 : 0 < ρ ^ p := pow_pos hρ0 p
    nlinarith
  · have hpow : ∀ ζ : ℂ, ζ ^ p = 1 → φ (ρ * ζ) ^ p' = (ρ : ℂ) ^ p := fun ζ hζ => by
      have h1 := (hD _ (hmem ζ (hone ζ hζ))).self_of_nhds
      rw [hD0, zero_pow hp'.ne', mul_zero, zero_mul, sub_zero, mul_pow, hζ, mul_one] at h1
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)
    rw [← (Complex.isPrimitiveRoot_exp p hp.ne').card_nthRootsFinset]
    refine le_trans (Finset.card_le_card_of_injOn (t := Polynomial.nthRootsFinset p' ((ρ : ℂ) ^ p))
      (fun ζ => φ (ρ * ζ)) (fun ζ hζ => ?_) fun ζ hζ ξ hξ he => ?_) ?_
    · exact (Polynomial.mem_nthRootsFinset hp' _).2
        (hpow ζ ((Polynomial.mem_nthRootsFinset hp _).1 hζ))
    · have h1 := hball _ (hmem ζ (hone ζ ((Polynomial.mem_nthRootsFinset hp _).1 hζ))).1
      have h2 := hball _ (hmem ξ (hone ξ ((Polynomial.mem_nthRootsFinset hp _).1 hξ))).1
      exact mul_left_cancel₀ (by exact_mod_cast hρ0.ne')
        (h.symm.injOn h1.1 h2.1 (k.injOn h1.2.1 h2.2.1 he))
    · classical
      rw [Polynomial.nthRootsFinset_def]
      exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)

/-- **The number of prongs is determined.**  If natural charts cover the surface around a point,
then they have only one number of prongs there. -/
theorem eq_of_hasProngs {A : Set (OpenPartialHomeomorph X ℂ)} {q : X}
    (hA : ∀ᶠ y in 𝓝[≠] q, ∃ e ∈ A, y ∈ e.source) {p p' : ℕ} (h : HasProngs A id q p)
    (h' : HasProngs A id q p') : p = p' :=
  (le_of_hasProngs hA h h').antisymm (le_of_hasProngs hA h' h)

variable {D : Type} [TopologicalSpace D] [Finite D] [DiscreteTopology D]

/-- The natural charts of the surface glued from panels: on each panel they are the coordinate of
the panel up to sign and a constant. -/
def naturalCharts (P : Surface.Panels D) : Set (OpenPartialHomeomorph P.Space ℂ) :=
  {e | ∀ y ∈ e.source, P.AffineAt e y LinearMap.id}

/-- **The numbers of prongs agree.**  At the point of the boundary point `u` of a panel the natural
charts of the glued surface have `p` prongs in the official sense exactly when `p` is the number of
prongs that the proofs count in the panels around the point. -/
theorem hasProngs_iff (P : Surface.Panels D) (u : P.Spot) (p : ℕ) :
    HasProngs (naturalCharts P) id (P.pt (P.spotPoint u)) p ↔ p = P.prongs u := by
  have h : HasProngs (naturalCharts P) id (P.pt (P.spotPoint u)) (P.prongs u) := by
    obtain ⟨k, hk, hk0, h⟩ := P.exists_prongChart u
    exact ⟨k, hk, hk0, fun e he x hx hxk => h e x hxk (he x hx)⟩
  refine ⟨fun hp => eq_of_hasProngs ?_ hp h, fun hp => hp ▸ h⟩
  obtain ⟨η, hη⟩ := P.exists_isRadius u
  filter_upwards [nhdsWithin_le_nhds (hη.isOpen_star.mem_nhds hη.mem_star), self_mem_nhdsWithin]
    with y hy hne
  obtain ⟨e, hye, he⟩ := hη.isNatural_of_ne hy hne
  exact ⟨e, he, hye⟩

end Published2.Links.HalfTranslation
