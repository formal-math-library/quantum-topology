/-
The region of a small translate as a factor of a product triangle.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.CutFactor

/-!
# Regions of translates as factors

An embedded triangle whose sides are all there is of three sets inside it, two of the curves
meeting in finitely many points, is a factor: a disc in it with the boundary on two of the sets
that is not constant would cover it and so reach the interior of the opposite side.

## Main results

* `FloerAnalysis.HS.IsTranslateRegion.isTriangleFactor`: the factor.
* `FloerAnalysis.HS.IsTranslateRegion.hasFactorTurns`: the directions along its sides.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter Metric HeegaardFloer HeegaardFloer.ClassMaslov Manifold3

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.HS.IsTranslateRegion

open _root_.FloerAnalysis _root_.FloerAnalysis.HS
open FurtherProofs.RationalSurgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {A₀ : Set S}
  {α β γ : Circle → S} {K E : Set S} {Φ : S → ℂ} {Ψ : ℂ → S} {φ : OpenPartialHomeomorph S ℂ}
  (h : IsTranslateRegion A₀ α β γ K E Φ Ψ φ)

include h

omit [RiemannSurface S] in
/-- The directions of a region turn as straight ones. -/
theorem hasFactorTurns : HasFactorTurns α β γ Ψ := by
  obtain ⟨σa, σb, σc, La, Lb, Lc, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ :=
    h.directions
  have hsrc : ∀ z ∈ closedBall (0 : ℂ) 1, Ψ z ∈ φ.source := fun z hz =>
    h.subset_source (h.region.inv_mapsTo hz)
  exact ⟨φ.symm, φ.target, fun _ => φ, fun z => φ (Ψ z), σa, σb, σc, La, Lb, Lc, 1, 0,
    isImmersedChart_of_mem_maximalAtlas h.mem_maximalAtlas,
    φ.continuousOn.comp h.region.inv_continuousOn hsrc, fun z hz => φ.map_source (hsrc z hz),
    fun z hz => φ.left_inv (hsrc z hz), e4, e5, e6, fun t ht => ⟨e1 t ht, e7 t ht⟩,
    fun t ht => ⟨e2 t ht, e8 t ht⟩, fun t ht => ⟨e3 t ht, e9 t ht⟩, by simpa using e10,
    by simpa using e11, by simpa using e12⟩

/-- **The region is a factor**, when the three sets are inside it the side, and the two curves,
which meet in finitely many points. -/
theorem isTriangleFactor {A B C₀ : Set S} (hA : A ∩ K ⊆ E) (hB : B ∩ K ⊆ range β)
    (hC : C₀ ∩ K ⊆ range γ) (hfin : (range β ∩ range γ).Finite) :
    IsTriangleFactor A B C₀ Ψ := by
  have hR := h.region
  have hK : Ψ '' closedBall 0 1 = K := hR.image_eq
  have hball : Ψ '' ball 0 1 = interior K := by
    refine Subset.antisymm (interior_maximal (hK ▸ image_mono ball_subset_closedBall) ?_)
      fun p hp => ⟨Φ p, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1
        (hR.mapsTo (interior_subset hp))).lt_of_ne fun e => hR.notMem_interior e hp),
        hR.left_inv p (interior_subset hp)⟩
    rcases eq_const_or_isOpen_image isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected
      hR.inv_mdifferentiable with ⟨k, hk⟩ | ho
    · have hh : ((1 / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (by norm_num)
      have := (hR.right_inv 0 (by simp)).symm.trans
        ((congrArg Φ ((hk 0 (by simp)).trans (hk _ hh).symm)).trans
          (hR.right_inv _ (ball_subset_closedBall hh)))
      norm_num at this
    · exact ho _ subset_rfl isOpen_ball
  -- a disc with the boundary on two of the sets that is not constant reaches every side point
  have hmain : ∀ {f : ℂ → S} {z₀ : ℂ} {p q : S}, z₀ = -Complex.I ∨ z₀ = Complex.I →
      ContinuousOn f (closedBall 0 1) → MapsTo f (closedBall 0 1) (Ψ '' closedBall 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z) → f z₀ = p →
      (∀ z : ℂ, ‖z‖ = 1 → ‖Φ (f z)‖ = 1 ∧ f z ≠ q) → q ∈ K → ‖Φ q‖ = 1 →
      ∀ z ∈ closedBall (0 : ℂ) 1, f z = p := by
    intro f z₀ p q hz₀ hf hfK hfd hfp hside hq hqn
    rw [hK] at hfK
    rcases eq_const_or_isOpen_image isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected hfd with
      ⟨k, hk⟩ | ho
    · have he : EqOn f (fun _ => k) (closedBall 0 1) :=
        EqOn.of_subset_closure hk hf continuousOn_const ball_subset_closedBall
          (by rw [closure_ball _ one_ne_zero])
      exact fun z hz => by
        rw [← hfp, he hz, he (by rcases hz₀ with rfl | rfl <;> simp)]
    · obtain ⟨x, hx, hxq⟩ := exists_mem_sphere_of_open_image hf hfK (ho _ subset_rfl isOpen_ball)
        hR.inv_continuousOn hK hball (fun x hx => hR.notMem_interior (hside x hx).1) hq
        (hR.notMem_interior hqn)
      exact absurd hxq (hside x hx).2
  have hAs : ∀ {p : S}, p ∈ K → p ∈ A → ‖Φ p‖ = 1 ∧ 0 ≤ (Φ p).re := fun hp hpA =>
    hR.side_right _ hp (hA ⟨hpA, hp⟩)
  have hBs : ∀ {p : S}, p ∈ K → p ∈ B → ‖Φ p‖ = 1 ∧ (Φ p).re ≤ 0 := fun hp hpB =>
    hR.side_left _ hp (Or.inl (hB ⟨hpB, hp⟩))
  have hCs : ∀ {p : S}, p ∈ K → p ∈ C₀ → ‖Φ p‖ = 1 ∧ (Φ p).re ≤ 0 := fun hp hpC =>
    hR.side_left _ hp (Or.inr (hC ⟨hpC, hp⟩))
  have hcirc : ∀ {z : ℂ}, ‖z‖ = 1 → z ∈ closedBall (0 : ℂ) 1 := fun h =>
    mem_closedBall_zero_iff.2 h.le
  -- a point of a side off the intersection of the two curves
  have havoid : ∀ {a b : ℝ}, a < b → π / 2 ≤ a → b ≤ 3 * π / 2 → ∃ t ∈ Ioo a b,
      Ψ (Complex.exp (t * Complex.I)) ∉ range β ∩ range γ ∧
        (Complex.exp (t * Complex.I)).re < 0 := by
    intro a b hab ha hb
    by_contra hno
    push Not at hno
    refine Ioo_infinite hab (Finite.of_finite_image (f := fun t : ℝ =>
      Ψ (Complex.exp (t * Complex.I))) (hfin.subset ?_) ?_)
    · rintro _ ⟨t, ht, rfl⟩
      by_contra hmem
      have := hno t ht hmem
      rw [Complex.exp_ofReal_mul_I_re] at this
      exact absurd (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [ht.1])
        (by linarith [ht.2])) (not_lt.2 this)
    · intro t ht s hs e
      have e' := congrArg Φ e
      rw [hR.right_inv _ (hcirc (Complex.norm_exp_ofReal_mul_I t)),
        hR.right_inv _ (hcirc (Complex.norm_exp_ofReal_mul_I s)),
        Complex.exp_eq_exp_iff_exists_int] at e'
      obtain ⟨k, hk⟩ := e'
      have hk' : t = s + k * (2 * π) := by simpa using congrArg Complex.im hk
      have hπ := Real.pi_pos
      have h1 : ((k : ℤ) : ℝ) < 1 := by nlinarith [ht.2, hs.1]
      have h2 : ((-1 : ℤ) : ℝ) < k := by push_cast; nlinarith [ht.1, hs.2]
      have h1' : k < 1 := by exact_mod_cast h1
      have h2' : -1 < k := by exact_mod_cast h2
      rw [show k = 0 by omega] at hk'
      simpa using hk'
  have hT := h.hasFactorTurns
  have hπ := Real.pi_pos
  refine ⟨hR.inv_continuousOn, hR.inv_mdifferentiable, fun f hf hfK hfd hfA hfB hfC hv => ?_,
    fun f z₀ hz₀ hf hfK hfd hfp hfA hfB => ?_, fun f z₀ hz₀ hf hfK hfd hfp hfB hfC => ?_,
    fun f z₀ hz₀ hf hfK hfd hfp hfA hfC => ?_⟩
  · rw [hK] at hfK
    refine hR.eqOn_inverse hf hfK hfd
      (fun z hz hre => hA ⟨hfA z hz hre, hfK (hcirc hz)⟩) (fun z hz hre => ?_) hv
    rcases le_total z.im 0 with him | him
    · exact Or.inl (hB ⟨hfB z hz hre him, hfK (hcirc hz)⟩)
    · exact Or.inr (hC ⟨hfC z hz hre him, hfK (hcirc hz)⟩)
  · obtain ⟨t, ht, hq, hre⟩ := havoid (show π / 2 < π by linarith) le_rfl (by linarith)
    set ζ := Complex.exp (t * Complex.I)
    have hn : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I t
    have hΦ := hR.right_inv ζ (hcirc hn)
    have him : 0 ≤ ζ.im := by
      rw [Complex.exp_ofReal_mul_I_im]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) ht.2.le
    refine hmain hz₀ hf hfK hfd hfp (q := Ψ ζ) (fun z hz => ?_) (hR.inv_mapsTo (hcirc hn))
      (by rw [hΦ, hn])
    have hmem : f z ∈ K := hK ▸ hfK (hcirc hz)
    rcases le_total 0 z.re with h0 | h0
    · exact ⟨(hAs hmem (hfA z hz h0)).1, fun e => by
        have := (hAs hmem (hfA z hz h0)).2
        rw [e, hΦ] at this
        linarith⟩
    · exact ⟨(hBs hmem (hfB z hz h0)).1, fun e =>
        hq ⟨e ▸ hB ⟨hfB z hz h0, hmem⟩, (hT.mem hn).2.2 hre.le him⟩⟩
  · have hΦ := hR.right_inv 1 (by simp)
    refine hmain hz₀ hf hfK hfd hfp (q := Ψ 1) (fun z hz => ?_) (hR.inv_mapsTo (by simp))
      (by simp [hΦ])
    have hmem : f z ∈ K := hK ▸ hfK (hcirc hz)
    have hside : ‖Φ (f z)‖ = 1 ∧ (Φ (f z)).re ≤ 0 :=
      (le_total 0 z.re).elim (fun h0 => hBs hmem (hfB z hz h0)) fun h0 => hCs hmem (hfC z hz h0)
    exact ⟨hside.1, fun e => by
      have := hside.2
      rw [e, hΦ, Complex.one_re] at this
      linarith⟩
  · obtain ⟨t, ht, hq, hre⟩ := havoid (show π < 3 * π / 2 by linarith) (by linarith) le_rfl
    set ζ := Complex.exp (t * Complex.I)
    have hn : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I t
    have hΦ := hR.right_inv ζ (hcirc hn)
    have him : ζ.im ≤ 0 := by
      rw [Complex.exp_ofReal_mul_I_im, show t = t - 2 * π + 2 * π by ring, Real.sin_add_two_pi]
      exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [ht.2]) (by linarith [ht.1])
    refine hmain hz₀ hf hfK hfd hfp (q := Ψ ζ) (fun z hz => ?_) (hR.inv_mapsTo (hcirc hn))
      (by rw [hΦ, hn])
    have hmem : f z ∈ K := hK ▸ hfK (hcirc hz)
    rcases le_total 0 z.re with h0 | h0
    · exact ⟨(hAs hmem (hfA z hz h0)).1, fun e => by
        have := (hAs hmem (hfA z hz h0)).2
        rw [e, hΦ] at this
        linarith⟩
    · exact ⟨(hCs hmem (hfC z hz h0)).1, fun e =>
        hq ⟨(hT.mem hn).2.1 hre.le him, e ▸ hC ⟨hfC z hz h0, hmem⟩⟩⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.HS.IsTranslateRegion

end
