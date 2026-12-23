/-
The small triangles of a twist.
-/
import Canon.Lemmas.FloerAnalysis.HS.Proofs.TranslateRegion
import Canon.Lemmas.FurtherProofs.ContactClass.TwistStep.ParallelBand
import Canon.Lemmas.FurtherProofs.ContactClass.TwistStep.TwistWindow

/-!
# The small triangles of a twist

In each band over the page a lower circle, the upper circle at one height and a slowly climbing one
bound a triangle, if the heights climb slowly enough.

## Main results

* `FurtherProofs.ContactClass.congr_isTranslateRegion`: a circle that agrees with the third side
  of a triangle near it.
* `FurtherProofs.ContactClass.IsTwistSurface.eventually_exists_triangle`: the triangles.
-/

open Set Filter Function HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Isotopy
open FloerAnalysis.Surgery (graphCircle range_graphCircle)
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- **A triangle with another third circle** that agrees with the given one near the triangle. -/
theorem congr_isTranslateRegion {A : Set S} {α β γ γ' : Circle → S} {K E : Set S} {Φ : S → ℂ}
    {Ψ : ℂ → S} {φ : OpenPartialHomeomorph S ℂ}
    (h : HS.IsTranslateRegion A α β γ K E Φ Ψ φ) (hγ : ∀ u, γ u ∈ K → γ' =ᶠ[𝓝 u] γ)
    (hγ' : range γ' ∩ K ⊆ range γ) : HS.IsTranslateRegion A α β γ' K E Φ Ψ φ := by
  obtain ⟨σa, σb, σc, La, Lb, Lc, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h.directions
  have hc : ∀ t ∈ Icc (π / 2) π, γ' =ᶠ[𝓝 (σc t)] γ := fun t ht => hγ _ (by
    rw [h2 t ht]
    exact h.region.inv_mapsTo (by simp [Complex.norm_exp_ofReal_mul_I]))
  refine ⟨{ h.region with
      side_left := fun p hp hm => h.region.side_left p hp (hm.imp_right fun hm => hγ' ⟨hm, hp⟩) },
    h.isCompact_side, h.side_subset, h.vertex_mem, h.isClosed_rest, h.mem_maximalAtlas,
    h.subset_source, σa, σb, σc, La, Lb, Lc, h1, fun t ht => (hc t ht).self_of_nhds.trans (h2 t ht),
    h3, h4, h5, h6, h7, fun t ht => ?_, h9, h10⟩
  rw [← h8 t ht]
  congr 1
  refine EventuallyEq.deriv_eq ?_
  have hcont : Tendsto (fun θ : ℝ => σc t * Circle.exp θ) (𝓝 0) (𝓝 (σc t)) := by
    have : Continuous fun θ : ℝ => σc t * Circle.exp θ := by fun_prop
    simpa using this.tendsto 0
  filter_upwards [hcont.eventually (hc t ht)] with θ hθ
  rw [hθ]

variable [RiemannSurface S] [PreconnectedSpace S] {d : ℕ} {a : Fin d → Circle → S}
  {G : Fin d → ℝ × ℝ → S} {B : ℝ × ℝ → S} {Q : Set S} {i₀ : Fin d} {κ k : ℝ} {z : S}

/-- **The small triangles of a twist.**  For a fixed shift and small slopes each band has a
triangle between the three families over the page. -/
theorem IsTwistSurface.eventually_exists_triangle (h : IsTwistSurface a G B Q i₀ κ z)
    (hk : k ∈ Ioo (-(1 / 16) : ℝ) (1 / 16)) (ha : CurveFamily.IsCurveFamily a)
    (hab : CurveFamily.Crosses a (levelCircles G κ)) (i : Fin d) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsSlowTwist G B i₀ κ ε k → ∃ (K E : Set S) (Φ : S → ℂ) (Ψ : ℂ → S)
      (χ : OpenPartialHomeomorph S ℂ),
      HS.IsTranslateRegion (circleSet a) (a i) (levelCircles G κ i) (slowCircles G B i₀ κ ε k i)
        K E Φ Ψ χ ∧
      Ψ (-Complex.I) = a i (Circle.exp (crossAngle κ 0 0)) ∧
      Ψ (-1) = levelCircles G κ i (Circle.exp (Real.arccos k)) ∧
      Ψ Complex.I = a i (Circle.exp (crossAngle κ ε k)) ∧
      ∃ x ∈ Ioo 0 (Real.arccos k), ∃ y ∈ Ioo (crossAngle κ ε k) π,
        K ⊆ G i '' (Ioo x y ×ˢ Ioo (-1) 1) := by
  obtain ⟨hκ, hκ'⟩ := h.height_mem
  have hsin : ∀ t ∈ Ioo 0 π, 0 < Real.sin t := fun t ht => Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hanti := Real.strictAntiOn_cos
  have h0 : Real.arccos k ∈ Ioo 0 π := ⟨Real.arccos_pos.2 (hk.2.trans_le (by norm_num)),
      lt_of_le_of_ne
    (Real.arccos_le_pi k) fun e => (Real.arccos_eq_pi.1 e).not_gt
        (lt_of_le_of_lt (by norm_num) hk.1)⟩
  have c0 : Real.cos (Real.arccos k) = k :=
    Real.cos_arccos (le_trans (by norm_num) hk.1.le) (hk.2.le.trans (by norm_num))
  obtain ⟨h1, c1⟩ := crossAngle_spec (ε := 0) (k := 0) h.height_mem ⟨le_rfl, by norm_num⟩
    ⟨by norm_num, by norm_num⟩
  set τ₀ := Real.arccos k
  set τ₁ := crossAngle κ 0 0
  have h01 : τ₀ < τ₁ := (hanti.lt_iff_gt (Ioo_subset_Icc_self h1) (Ioo_subset_Icc_self h0)).1 (by
    rw [c0]
    linarith [hk.1])
  -- the band about the circle at the height `κ`
  have hlt : ∀ _ : ℝ, |κ| + 1 / 2 ≤ 1 := fun _ => by
    rw [abs_of_pos (lt_of_le_of_lt (by norm_num) hκ)]
    exact le_sub_iff_add_le.1 (hκ'.le.trans (by norm_num))
  set G' := bandAlong (G i) (fun _ => κ) (1 / 2) with hG'
  have hG : IsBand G' := isBand_along (h.isBand i) contDiff_const (fun _ => rfl) (by norm_num) hlt
  have hβ : ∀ s : ℝ, levelCircles G κ i (Circle.exp s) = G' (s, 0) := fun s => by
    rw [h.level_exp, hG', bandAlong, mul_zero, add_zero]
  have hx : a i (Circle.exp τ₁) = G' (τ₁, 0) := by
    rw [h.lower_apply i τ₁ (hsin τ₁ h1).le, ← hβ, h.level_exp]
    congr 2
    linarith
  have hβ1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => levelCircles G κ i (Circle.exp θ) :=
    (((h.isBand i).isSmoothEmbedding_graph contDiff_const (fun _ => rfl)
      fun _ => h.abs_level_lt).contMDiff.comp contMDiff_circleExp).of_le (by simp)
  obtain ⟨N, hN, τ, hτ, key⟩ := HS.exists_translateRegion hG
    (isPositiveAt_along (h.isBand i) (h.isPositiveAt i) contDiff_const (by norm_num) hlt) ha i hβ1
    hβ hx (hab i i _ _ (hx.trans (hβ τ₁).symm)) (lo := τ₀ / 2) (hi := (τ₁ + π) / 2) (θ := τ₀)
    (by linarith [h0.1, h1.2]) ⟨half_lt_self h0.1, by linarith [h0.2]⟩
    ⟨(half_le_self h0.1.le).trans_lt h01, left_lt_add_div_two.2 h1.2⟩ h01.ne'
  -- small slopes
  have hcont : ContinuousAt (fun ε => crossAngle κ ε k) 0 :=
    Real.continuous_arccos.continuousAt.comp (ContinuousAt.div (by fun_prop) (by fun_prop)
      (by norm_num))
  have hc0 : crossAngle κ 0 k = τ₁ := by simp [τ₁, crossAngle]
  have e1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), crossAngle κ ε k < (τ₁ + π) / 2 :=
    (hcont.eventually_lt_const (hc0.trans_lt (left_lt_add_div_two.2 h1.2))).filter_mono
        nhdsWithin_le_nhds
  have e2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), a i (Circle.exp (crossAngle κ ε k)) ∈ N := by
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds (ContinuousAt.eventually_mem
      (f := fun ε => a i (Circle.exp (crossAngle κ ε k)))
      (((ha.continuous i).comp Circle.exp.continuous).continuousAt.comp hcont) ?_)
    show N ∈ 𝓝 (a i (Circle.exp (crossAngle κ 0 k)))
    rw [hc0, hx]
    exact hN
  have e3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < τ / 4 := Filter.Eventually.filter_mono nhdsWithin_le_nhds
    (eventually_lt_nhds (by positivity))
  filter_upwards [e1, e2, e3] with ε h2' hvN hετ hs
  obtain ⟨hε, hε'⟩ := hs.slope_mem
  obtain ⟨h2, c2⟩ := crossAngle_spec h.height_mem ⟨hε.le, hε'⟩ hs.shift_mem
  set τ₂ := crossAngle κ ε k
  have hd s : deriv (fun s => 2 * (slowHeight κ ε k s - κ)) s = 2 * (ε * Real.sin s) := by
    have := ((contDiff_slowHeight (κ := κ) (ε := ε) (k := k)).differentiable (by simp)
      s).hasDerivAt
    rw [deriv_slowHeight] at this
    exact ((this.sub_const κ).const_mul 2).deriv
  have hk1 : |k| ≤ 1 := abs_le.2 ⟨le_trans (by norm_num) hk.1.le, hk.2.le.trans (by norm_num)⟩
  have hslow : slowHeight κ ε k τ₂ = -Real.cos τ₂ / 2 := by
    unfold slowHeight
    linarith
  have hγ s : graphCircle (G i) (slowHeight κ ε k) (Circle.exp s) = G i (s, slowHeight κ ε k s) :=
    Manifold.circleDescent_exp ((h.isBand i).periodic_graph periodic_slowHeight) s
  obtain ⟨K, E, Φ, Ψ, χ, hR, hK, hΨ1, hΨ2, hΨ3⟩ := key (fun s => 2 * (slowHeight κ ε k s - κ))
    (contDiff_const.mul ((contDiff_slowHeight.of_le (by simp)).sub contDiff_const))
    (fun s => by simp only [periodic_slowHeight s]) (fun s => by
      rw [abs_mul, abs_two]
      linarith [abs_slowHeight_sub_le (κ := κ) hε.le hk1 s]) (fun s => by
      rw [hd, abs_mul, abs_two, abs_mul, abs_of_pos hε]
      nlinarith [Real.abs_sin_le_one s])
    (by rw [(slowHeight_eq_iff hε.ne').2 c0, sub_self, mul_zero])
    (by rw [hd]; have := hsin τ₀ h0; positivity)
    (fun s hs hne he => hne (by
      have hsI : s ∈ Ioo 0 π := ⟨(div_nonneg h0.1.le zero_le_two).trans_lt hs.1, hs.2.trans_le
          (add_div_two_lt_right.2 h1.2).le⟩
      have := (slowHeight_eq_iff hε.ne').1 (show slowHeight κ ε k s = κ by linarith)
      exact hanti.injOn (Ioo_subset_Icc_self hsI) (Ioo_subset_Icc_self h0) (this.trans c0.symm)))
    (graphCircle (G i) (slowHeight κ ε k)) (fun s => by
      rw [hγ, hG', bandAlong]
      congr 2
      ring)
    (a i (Circle.exp τ₂)) ⟨mem_range_self _, Circle.exp τ₂, by
      rw [hγ, h.lower_apply i τ₂ (hsin τ₂ h2).le, hslow]⟩ hvN
  have hKG : K ⊆ G i '' (Ioo (τ₀ / 2) ((τ₁ + π) / 2) ×ˢ Ioo (-1) 1) := fun x hx => by
    obtain ⟨p, ⟨hp1, -, hp2⟩, rfl⟩ := hK hx
    exact ⟨(p.1, κ + 1 / 2 * p.2), ⟨hp1, abs_lt.1 (abs_height_along_lt (g := fun _ => κ)
      (by norm_num) hlt p.1 hp2)⟩, rfl⟩
  have hKs : ∀ s, G i (s, slowHeight κ ε k s) ∈ K → 0 < Real.sin s := fun s hs' => by
    obtain ⟨p, ⟨hp1, hp2⟩, he⟩ := hKG hs'
    have hp3 : p.1 ∈ Ioo 0 π := ⟨(div_nonneg h0.1.le zero_le_two).trans_lt hp1.1, hp1.2.trans_le
        (add_div_two_lt_right.2 h1.2).le⟩
    rw [← h.mem_page_iff i (s, slowHeight κ ε k s) (h.abs_slowHeight_lt hs s), ← he]
    exact (h.mem_page_iff i p (abs_lt.2 hp2)).2 (hsin _ hp3)
  refine ⟨K, E, Φ, Ψ, χ, congr_isTranslateRegion hR (fun u hu => ?_) ?_, hΨ1.trans hx.symm,
    hΨ3.trans (hβ τ₀).symm, hΨ2, τ₀ / 2, ⟨div_pos h0.1 zero_lt_two, half_lt_self h0.1⟩, (τ₁ + π) /
        2,
    ⟨h2', add_div_two_lt_right.2 h1.2⟩, hKG⟩
  · obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    have hs0 := hKs s (hγ s ▸ hu)
    have ho : IsOpen {u : Circle | 0 < (u : ℂ).im} :=
      isOpen_lt continuous_const (Complex.continuous_im.comp continuous_subtype_val)
    have him : ∀ t : ℝ, ((Circle.exp t : Circle) : ℂ).im = Real.sin t := fun t => by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    filter_upwards [ho.mem_nhds (show 0 < ((Circle.exp s : Circle) : ℂ).im from (him s).symm ▸ hs0)]
      with u hu
    obtain ⟨t, rfl⟩ := Circle.exp_surjective u
    have ht : 0 < ((Circle.exp t : Circle) : ℂ).im := hu
    rw [him] at ht
    rw [hγ, h.slow_exp_of_sin i (Or.inr ht.le)]
  · rintro _ ⟨⟨u, rfl⟩, hu⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    have hi : i ≠ i₀ ∨ 0 ≤ Real.sin s := or_iff_not_imp_left.2 fun hi => by
      obtain rfl := not_not.1 hi
      by_contra hs0
      have h3 := h.twisted_notMem (s, slowHeight κ ε k s) (h.abs_slowHeight_lt hs s)
        (not_le.1 hs0).le
      rw [h.slow_exp, update_self] at hu
      obtain ⟨p, ⟨hp1, hp2⟩, he⟩ := hKG hu
      have hp3 : p.1 ∈ Ioo 0 π := ⟨(div_nonneg h0.1.le zero_le_two).trans_lt hp1.1, hp1.2.trans_le
          (add_div_two_lt_right.2 h1.2).le⟩
      rw [← he] at h3
      exact h3 ((h.mem_page_iff i p (abs_lt.2 hp2)).2 (hsin _ hp3))
    rw [h.slow_exp_of_sin i hi, ← hγ]
    exact mem_range_self _

end FurtherProofs.ContactClass

end
