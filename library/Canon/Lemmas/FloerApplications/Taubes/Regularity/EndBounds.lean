/-
Bounds for a curve with a transverse frame near its punctures.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.NormalBoxes
import Canon.Lemmas.FloerApplications.Taubes.Regularity.EndSpeed
import Canon.Lemmas.FloerApplications.Taubes.Regularity.FrameBounds

/-!
# Bounds near a puncture

Near a puncture a holomorphic curve with a transverse frame is bounded in finitely many charts of
the three-manifold, with its derivatives.  The part of its derivative in the contact plane decays
exponentially with the height.

## Main results

* `FarFloer.Taubes.exists_eventually_metricLength_sub_le`: the part in the contact plane.
* `FarFloer.Taubes.IsTransverseFrame.exists_isBoundedFrameAt_end`: the bounds.
-/

universe u

open Complex EmbeddedContact Filter HeegaardFloer Manifold3 Metric Set
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M} {σ : v.Domain → ℤˣ}
  {l : v.Domain → ℤ} {e : v.Domain → ℝ × Space} {X : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ}
  {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} {k : ℕ} {τ : Fin k → v.Domain → ℝ × Space} {x₀ : M}

section Coordinate

variable {κ : ℂ → v.Domain} {b : ℂ → ℂ} {Ω : Set ℂ} {ζ : ℂ}

/-- **Bounds from a coordinate** in which the curve and the frame are bounded. -/
theorem IsTransverseFrame.isBoundedAt_of_isCoordinate (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) (hv : IsTransverseFrame α J v σ l e X T A)
    (hκ : IsCoordinate v X κ b Ω) (hζ : ζ ∈ Ω)
    (hx : (v.map (κ ζ)).2 ∈ (extChartAt (𝓡 3) x₀).source) {D : ℂ → ℂ × ℂ →L[ℝ] ℝ × Space}
    (hD : D = fun ζ => ((fderiv ℝ (fun ζ => (v.map (κ ζ)).1) ζ).prod
      (fderiv ℝ (fun ζ => extChartAt (𝓡 3) x₀ (v.map (κ ζ)).2) ζ)).coprod
        (frameInChart x₀ α J e (κ ζ))) (hDζ : DifferentiableAt ℝ D ζ) {C : ℝ} (hC : 1 ≤ C)
    (h1 : ‖D ζ‖ ≤ C) (h2 : ‖fderiv ℝ D ζ‖ ≤ C) (hi : (D ζ).IsInvertible)
    (h3 : ‖(D ζ).inverse‖ ≤ C) :
    IsBoundedAt x₀ v e (C ^ 2) (κ ζ) ∧ ∀ w, ‖normalQuotient α J v e (κ ζ)
      (lineChange x₀ (v.map (κ ζ)).2 (v.map (κ ζ)).2 w)‖ ≤ C * ‖w‖ := by
  have := hv.isCurve.2.1
  have hz := hκ.mem_interior hζ
  have hhz := hv.isCurve.2.2.2.2.2.1 _ hz
  have hvs := hv.isCurve.2.2.2.2.1
  have hd : conj (b ζ) * X (κ ζ) ≠ 0 := mul_ne_zero ((map_ne_zero conj).2 (hκ.ne_zero hζ))
    (hv.isSurfaceField.ne_zero _ hz)
  set d := conj (b ζ) * X (κ ζ)
  have h4 (a c : ℂ) : D ζ (a, c) = chartVelocity x₀ v (κ ζ) (a * d) +
      frameInChart x₀ α J e (κ ζ) c := by
    rw [hD]
    exact congrArg₂ (· + ·) ((DFunLike.congr_fun (prod_fderiv_curve hα hJ hκ hζ hvs hhz hx)
      a).trans (congrArg (lineChange _ x₀ _) (curveDeriv_mul hα hJ hhz a d).symm)) rfl
  have h5 (w : ℂ × ℂ) : ‖w‖ ≤ C * ‖D ζ w‖ := by
    have h5 := ((D ζ).inverse.le_opNorm (D ζ w)).trans
      (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
    rwa [hi.inverse_apply_eq.2 rfl] at h5
  have h6 (a : ℂ) : ‖a‖ ≤ C * ‖chartVelocity x₀ v (κ ζ) (a * d)‖ := by
    have h6 := h5 (a, 0)
    rw [h4, map_zero, add_zero] at h6
    exact (norm_fst_le (a, (0 : ℂ))).trans h6
  have hzi : κ ζ ∈ immersedPart v := by
    refine ⟨hz, (injective_iff_map_eq_zero _).2 fun u hu => ?_⟩
    have h7 := h6 (u / d)
    rw [div_mul_cancel₀ u hd, show chartVelocity x₀ v (κ ζ) u = 0 from
      (congrArg (lineChange _ x₀ _) hu).trans (map_zero _), norm_zero, mul_zero] at h7
    exact (div_eq_zero_iff.1 (norm_le_zero_iff.1 h7)).resolve_right hd
  have hone (ζ : ℂ) : chartSection x₀ v e (κ ζ) = D ζ (0, 1) := by
    have h7 : frameInChart x₀ α J e (κ ζ) 1 = chartSection x₀ v e (κ ζ) :=
      congrArg (lineChange _ x₀ _) ((complexLine_apply _ _ _).trans (by simp))
    simp only [hD, ContinuousLinearMap.coprod_apply, map_zero, zero_add, h7]
  have h01 : ‖((0, 1) : ℂ × ℂ)‖ = 1 := by simp [Prod.norm_def]
  constructor
  · refine ⟨?_, ?_⟩
    · rw [hone]
      refine ((D ζ).le_opNorm _).trans ?_
      rw [h01, mul_one]
      exact h1.trans (le_self_pow₀ hC two_ne_zero)
    · have h7 := ((hv.isSmoothAlong.contMDiffAt_chartSection (isOpen_punctured.mem_nhds hz)
        hx).mdifferentiableAt (by simp)).hasMFDerivAt
      have h8 := (hκ.contMDiffOn.contMDiffAt (hκ.isOpen.mem_nhds hζ)).mdifferentiableAt (by simp)
      have h9 := hasMFDerivAt_unique (h7.comp ζ h8.hasMFDerivAt) ((hDζ.hasFDerivAt.clm_apply
        (hasFDerivAt_const (0, 1) ζ)).hasMFDerivAt.congr_of_eventuallyEq (.of_forall hone))
      refine ⟨_, h7, fun u => ?_⟩
      have h10 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × Space) (chartSection x₀ v e) (κ ζ) u =
          fderiv ℝ D ζ (u / d) (0, 1) := by
        refine (congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × Space) (chartSection x₀ v e) (κ ζ))
          ((div_mul_cancel₀ u hd).symm.trans (hκ.mfderiv_apply hζ (u / d)).symm)).trans
            ((DFunLike.congr_fun h9 (u / d)).trans ?_)
        change D ζ 0 + fderiv ℝ D ζ (u / d) (0, 1) = _
        rw [map_zero, zero_add]
      have h11 := h6 (u / d)
      rw [div_mul_cancel₀ u hd] at h11
      refine (congrArg (norm : ℝ × Space → ℝ) h10).trans_le
        (((fderiv ℝ D ζ).le_opNorm₂ (u / d) (0, 1)).trans ?_)
      rw [h01, mul_one, sq, mul_assoc]
      exact mul_le_mul h2 h11 (norm_nonneg _) (zero_le_one.trans hC)
  · intro w
    obtain ⟨⟨a, c⟩, rfl⟩ : ∃ p, D ζ p = w :=
      ⟨(D ζ).inverse w, (hi.inverse_apply_eq.1 rfl).symm⟩
    have h0 : curveDeriv v (κ ζ) 1 ≠ 0 := fun h =>
      one_ne_zero (α := ℂ) (hzi.2 (h.trans (map_zero _).symm))
    have h7 : lineChange x₀ (v.map (κ ζ)).2 (v.map (κ ζ)).2 (D ζ (a, c)) =
        curveDeriv v (κ ζ) (a * d) + complexLine α J (v.map (κ ζ)).2 (e (κ ζ)) c := by
      rw [h4, map_add]
      exact congrArg₂ (· + ·) (lineChange_lineChange (mem_extChartAt_source _) hx _)
        (lineChange_lineChange (mem_extChartAt_source _) hx _)
    have h8 : normalQuotient α J v e (κ ζ)
        (lineChange x₀ (v.map (κ ζ)).2 (v.map (κ ζ)).2 (D ζ (a, c))) = c := by
      have h9 := normalQuotient_self hα hJ hhz h0 (hv.normalPart_ne_zero _ hzi)
      have h10 := normalQuotient_curveDeriv (e := e) hα hJ hhz h0 (a * d)
      rw [normalQuotient_eq_quotientMap hα hJ hhz h0] at h9 h10 ⊢
      rw [h7, map_add, h10, zero_add, quotientMap_complexLine hα hJ, h9, mul_one]
    rw [h8]
    exact (norm_snd_le (a, c)).trans (h5 _)

/-- The bounds on the image of a coordinate. -/
theorem IsTransverseFrame.exists_forall_isBoundedAt (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) (hv : IsTransverseFrame α J v σ l e X T A)
    (hκ : IsCoordinate v X κ b Ω)
    (hx : ∀ ζ ∈ Ω, (v.map (κ ζ)).2 ∈ (extChartAt (𝓡 3) x₀).source)
    (hV : IsBoundedMap Ω (extChartAt (𝓡 3) x₀).target
      fun ζ => extChartAt (𝓡 3) x₀ (v.map (κ ζ)).2)
    (hD : IsBoundedMap Ω {L | L.IsInvertible} fun ζ =>
      ((fderiv ℝ (fun ζ => (v.map (κ ζ)).1) ζ).prod
        (fderiv ℝ (fun ζ => extChartAt (𝓡 3) x₀ (v.map (κ ζ)).2) ζ)).coprod
          (frameInChart x₀ α J e (κ ζ))) :
    ∃ (K : Set Space) (C : ℝ), IsCompact K ∧ K ⊆ (extChartAt (𝓡 3) x₀).target ∧ ∀ ζ ∈ Ω,
      extChartAt (𝓡 3) x₀ (v.map (κ ζ)).2 ∈ K ∧ IsBoundedAt x₀ v e C (κ ζ) ∧
        ∀ w, ‖normalQuotient α J v e (κ ζ)
          (lineChange x₀ (v.map (κ ζ)).2 (v.map (κ ζ)).2 w)‖ ≤ C * ‖w‖ := by
  obtain ⟨K, hKt, hK, hVK⟩ := hV.exists_isCompact
  obtain ⟨K', hK'i, hK', hDK'⟩ := hD.exists_isCompact
  obtain ⟨C₁, h1⟩ := hD.exists_norm_le hκ.isOpen 1
  obtain ⟨C₂, h2⟩ := hK'.exists_bound_of_continuousOn (f := ContinuousLinearMap.inverse)
    fun L hL => ((hK'i hL).contDiffAt_map_inverse (n := 0)).continuousAt.continuousWithinAt
  set C := max 1 (max C₁ C₂)
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨K, C ^ 2, hK, hKt, fun ζ hζ => ⟨hVK hζ, ?_⟩⟩
  have hC₁ : C₁ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h3 := (h1 ζ hζ 0 zero_le_one).trans hC₁
  have h4 := (h1 ζ hζ 1 le_rfl).trans hC₁
  rw [norm_iteratedFDeriv_zero] at h3
  rw [norm_iteratedFDeriv_one] at h4
  obtain ⟨h5, h6⟩ := hv.isBoundedAt_of_isCoordinate hα hJ hκ hζ (hx ζ hζ) rfl
    ((hD.contDiffOn.contDiffAt (hκ.isOpen.mem_nhds hζ)).differentiableAt (by simp)) hC h3 h4
      (hK'i (hDK' hζ)) ((h2 _ (hDK' hζ)).trans ((le_max_right _ _).trans (le_max_right _ _)))
  exact ⟨h5, fun w => (h6 w).trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hC two_ne_zero)
    (norm_nonneg _))⟩

end Coordinate

/-- Near a puncture the part of the derivative of the curve in the contact plane decays
exponentially with the height. -/
theorem exists_eventually_metricLength_sub_le [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J) (hv : v.IsCurve α J)
    (hX : IsSurfaceField v σ l X) {p : v.Domain} (hp : p ∈ v.punctures) {C : Set M} {m : ℕ}
    (hC : v.IsEnd α p (σ p) C m) : ∃ δ > 0, ∃ K : ℝ, ∀ᶠ z in 𝓝[≠] p, ∃ c : ℂ,
      metricLength α J (v.map z).2
        (curveDeriv v z (X z) - complexLine α J (v.map z).2 (1, 0) c) ≤ K * heightWeight v δ z := by
  have := hv.2.1
  obtain ⟨T, c, δ, K, hT, hδ, h⟩ := exists_end_estimates hα hn hJ hv hX hp hC
  refine ⟨δ / T, div_pos hδ hT, |K| * Real.exp (δ * c / T), ?_⟩
  filter_upwards [h, eventually_mem_interior p] with z ⟨h1, h2⟩ hz
  set u := endTurn v p (σ p) (l p) z
  have hu : ‖u‖ = 1 := norm_endTurn _ _
  have hu' : u * (conj u * X z) = X z := by
    rw [← mul_assoc, mul_conj, normSq_eq_norm_sq, hu]
    simp
  refine ⟨T * u, ?_⟩
  have h3 : curveDeriv v z (X z) - complexLine α J (v.map z).2 (1, 0) (T * u) =
      complexLine α J (v.map z).2 (curveDeriv v z (conj u * X z) - (T, 0)) u := by
    have h3 := curveDeriv_mul hα hJ (hv.2.2.2.2.2.1 z hz) u (conj u * X z)
    have h4 : ((T, 0) : ℝ × Space) = T • (1, 0) := by simp
    rw [hu'] at h3
    rw [h3, complexLine_apply, complexLine_apply, complexLine_apply, map_sub, h4, map_smul,
      re_ofReal_mul, im_ofReal_mul]
    module
  rw [h3, metricLength_complexLine hα hJ, hu, one_mul]
  refine h2.trans ((mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le).trans ?_)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg K)
  rw [heightWeight, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h4 := (abs_sub_abs_le_abs_sub _ _).trans h1
  rw [abs_mul, abs_of_pos hT] at h4
  have h5 := mul_le_mul_of_nonneg_left h4 (div_pos hδ hT).le
  have h6 : δ / T * (T * |(endCoordinate v p (σ p) z).re|) =
      δ * |(endCoordinate v p (σ p) z).re| := by field_simp
  rw [mul_sub, h6] at h5
  rw [mul_div_right_comm]
  linarith

/-- In the chart at `i.1`, with values in `i.2`, the curve and its frame are bounded by `C`. -/
private def IsBoundedIn (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x) (v : Parametrisation M)
    (e : v.Domain → ℝ × Space) (C : ℝ) (i : M × Set Space) (z : v.Domain) : Prop :=
  (v.map z).2 ∈ (extChartAt (𝓡 3) i.1).source ∧ extChartAt (𝓡 3) i.1 (v.map z).2 ∈ i.2 ∧
    IsBoundedAt i.1 v e C z ∧
      ∀ w, ‖normalQuotient α J v e z (lineChange i.1 (v.map z).2 (v.map z).2 w)‖ ≤ C * ‖w‖

/-- Near a puncture the curve and its frame are bounded in finitely many charts. -/
private theorem exists_eventually_isBoundedIn [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J)
    (hv : IsTransverseFrame α J v σ l e X T A) {p : v.Domain} (hp : p ∈ v.punctures) :
    ∃ (C : ℝ) (S : Set (M × Set Space)), S.Finite ∧
      (∀ i ∈ S, IsCompact i.2 ∧ i.2 ⊆ (extChartAt (𝓡 3) i.1).target) ∧
        ∀ᶠ z in 𝓝[≠] p, ∃ i ∈ S, IsBoundedIn α J v e C i z := by
  have := hv.isCurve.2.1
  obtain ⟨ψ, k, hψ, he⟩ := hv.exists_turns
  let Q (A : Set ℝ) : Prop := ∃ (R C : ℝ) (S : Set (M × Set Space)), S.Finite ∧
    (∀ i ∈ S, IsCompact i.2 ∧ i.2 ⊆ (extChartAt (𝓡 3) i.1).target) ∧ ∀ x > R, ∀ t ∈ A, ∃ i ∈ S,
      IsBoundedIn α J v e C i (halfCylinder v p (σ p) x t)
  have h1 : Q (Icc 0 1) := by
    refine isCompact_Icc.induction_on (p := Q) ?_ ?_ ?_ fun t _ => ?_
    · exact ⟨0, 0, ∅, finite_empty, fun _ h => h.elim, fun _ _ _ h => h.elim⟩
    · rintro A A' h ⟨R, C, S, hS, hSK, hb⟩
      exact ⟨R, C, S, hS, hSK, fun x hx t ht => hb x hx t (h ht)⟩
    · rintro A A' ⟨R, C, S, hS, hSK, hb⟩ ⟨R', C', S', hS', hSK', hb'⟩
      have hm {i : M × Set Space} {D : ℝ} {z : v.Domain} (hD : D ≤ max C C') :
          IsBoundedIn α J v e D i z → IsBoundedIn α J v e (max C C') i z := fun h =>
        ⟨h.1, h.2.1, h.2.2.1.mono hD, fun w => (h.2.2.2 w).trans
          (mul_le_mul_of_nonneg_right hD (norm_nonneg _))⟩
      refine ⟨max R R', max C C', S ∪ S', hS.union hS', ?_, ?_⟩
      · rintro i (hi | hi)
        exacts [hSK i hi, hSK' i hi]
      · rintro x hx t (ht | ht)
        · obtain ⟨i, hi, h⟩ := hb x ((le_max_left _ _).trans_lt hx) t ht
          exact ⟨i, .inl hi, hm (le_max_left _ _) h⟩
        · obtain ⟨i, hi, h⟩ := hb' x ((le_max_right _ _).trans_lt hx) t ht
          exact ⟨i, .inr hi, hm (le_max_right _ _) h⟩
    · obtain ⟨x₀, R, ρ, b, hρ, hκ, -, hx, hV, hD⟩ := exists_isBoundedMap_end hα hn hJ hv.isCurve
        hv.isSurfaceField hψ hp (he p hp) ((σ p : ℤ) * t)
      obtain ⟨K, C, hK, hKt, h1⟩ := hv.exists_forall_isBoundedAt hα hJ hκ hx hV hD
      refine ⟨ball t ρ, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds t hρ), R, C, {(x₀, K)},
        finite_singleton _, fun _ h => h ▸ ⟨hK, hKt⟩, fun x hx' t' ht' => ⟨_, rfl, ?_⟩⟩
      have h2 : ((σ p : ℤ) : ℂ) * (x + t' * I) ∈
          {ζ : ℂ | R < σ p * ζ.re ∧ |ζ.im - (σ p : ℤ) * t| < ρ} := by
        rw [mem_ball, Real.dist_eq] at ht'
        rcases Int.units_eq_one_or (σ p) with h | h
        · simpa [h] using ⟨hx', ht'⟩
        · rw [abs_sub_comm] at ht'
          simpa [h, sub_eq_add_neg, add_comm] using ⟨hx', ht'⟩
      exact ⟨hx _ h2, (h1 _ h2).1, (h1 _ h2).2.1, (h1 _ h2).2.2⟩
  obtain ⟨R, C, S, hS, hSK, h1⟩ := h1
  refine ⟨C, S, hS, hSK, (eventually_nhdsNE_iff (σ p)).2 ⟨R, fun x hx t => ?_⟩⟩
  obtain ⟨t', ht', h⟩ := Function.Periodic.exists_mem_Ico₀
    (halfCylinder_add_one (v := v) (p := p) (s := σ p) x) one_pos t
  rw [h]
  exact h1 x hx t' (Ico_subset_Icc_self ht')

theorem chartEndomorphism_complexLine_height (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) {x : M} (hx : x ∈ (extChartAt (𝓡 3) x₀).source) (c : ℂ) :
    chartEndomorphism J x₀ (extChartAt (𝓡 3) x₀ x)
      (lineChange x x₀ x (complexLine α J x (1, 0) c)).2 = 0 := by
  have h2 : complexLine α J x (1, 0) c = (c.re, c.im • reebVector α x) := by
    rw [complexLine_apply, EmbeddedContact.Ends.complexStructure_apply_height]
    simp
  have h3 : (show Space →L[ℝ] Space from J x) (c.im • reebVector α x) = 0 := by
    rw [map_smul, show (show Space →L[ℝ] Space from J x) (reebVector α x) = 0 from
      hJ.2.1 x _ (isReebVector_reebVector hα x), smul_zero]
  rw [h2]
  exact (chartEndomorphism_tangentCoordChange J hx _).trans
    ((congrArg (tangentCoordChange (𝓡 3) x x₀ x) h3).trans (map_zero _))

/-- Sections that vanish near a point. -/
theorem isBoundedAt_of_eventuallyEq_zero {z : v.Domain} {η : v.Domain → ℝ × Space}
    (h : η =ᶠ[𝓝 z] 0) {C : ℝ} (hC : 0 ≤ C) : IsBoundedAt x₀ v η C z := by
  have h1 : chartSection x₀ v η =ᶠ[𝓝 z] fun _ => 0 := h.mono fun y hy =>
    (congrArg (lineChange _ x₀ _) hy).trans (map_zero _)
  refine ⟨?_, 0, (hasMFDerivAt_const 0 z).congr_of_eventuallyEq h1, fun a => ?_⟩
  · rwa [h1.self_of_nhds, norm_zero]
  · exact norm_zero.trans_le (mul_nonneg hC (norm_nonneg _))

/-- **Bounds near a puncture** for a curve with a transverse frame. -/
theorem IsTransverseFrame.exists_isBoundedFrameAt_end [CompactSpace M] [T2Space M]
    (hα : IsContactForm o α) (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J)
    (hv : IsTransverseFrame α J v σ l e X T A) (hτ : ∀ i, tsupport (τ i) ⊆ v.interior)
    {p : v.Domain} (hp : p ∈ v.punctures) :
    ∃ δ > 0, ∃ (C : ℝ) (S : Set (M × Set Space)), S.Finite ∧
      (∀ i ∈ S, IsCompact i.2 ∧ i.2 ⊆ (extChartAt (𝓡 3) i.1).target) ∧ ∀ᶠ z in 𝓝[≠] p,
        ∃ i ∈ S, IsBoundedFrameAt α J i.1 i.2 v e X τ C (heightWeight v δ z) z := by
  have := hv.isCurve.2.1
  obtain ⟨ψ, -, hψ, -⟩ := hv.exists_turns
  obtain ⟨C₁, S, hS, hSK, h1⟩ := exists_eventually_isBoundedIn hα hn hJ hv hp
  obtain ⟨K₁, h2⟩ := exists_metricLength_curveDeriv_le hα hn hJ hv.isCurve hv.isSurfaceField
    fun p hp => (hψ.exists_isEnd p hp).imp fun _ ⟨m, h, _⟩ => ⟨m, h⟩
  obtain ⟨D, m, hD, -⟩ := hψ.exists_isEnd p hp
  obtain ⟨δ, hδ, K₂, h3⟩ :=
    exists_eventually_metricLength_sub_le hα hn hJ hv.isCurve hv.isSurfaceField hp hD
  obtain ⟨C₂, hC₂0, hC₂⟩ : ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ i ∈ S, ∀ x ∈ (extChartAt (𝓡 3) i.1).source,
      extChartAt (𝓡 3) i.1 x ∈ i.2 → ‖chartEndomorphism J i.1 (extChartAt (𝓡 3) i.1 x)‖ ≤ C₂ ∧
        ∀ w, ‖lineChange x i.1 x w‖ ≤ C₂ * metricLength α J x w := by
    have := hS.to_subtype
    choose C _ _ h4 using fun i : S =>
      exists_metricLength_le_chart hα ⟨J, hJ⟩ (hSK i i.2).1 (hSK i i.2).2
    choose C' h5 using fun i : S =>
      (hSK i i.2).1.exists_bound_of_continuousOn ((hJ.1 i.1.1).continuousOn.mono (hSK i i.2).2)
    obtain ⟨B, hB⟩ := (finite_range C).bddAbove
    obtain ⟨B', hB'⟩ := (finite_range C').bddAbove
    refine ⟨max 0 (max B B'), le_max_left _ _, fun i hi x hx hxi =>
      ⟨(h5 ⟨i, hi⟩ _ hxi).trans ?_, fun w => ((h4 ⟨i, hi⟩).self_of_nhds x hx hxi w).trans
        (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))⟩⟩
    · exact (hB' (mem_range_self _)).trans ((le_max_right _ _).trans (le_max_right _ _))
    · exact (hB (mem_range_self _)).trans ((le_max_left _ _).trans (le_max_right _ _))
  set C := max (max C₁ 0) (max (C₂ * K₁) (C₂ * (C₂ * K₂)))
  have hC₁ : C₁ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hC0 : 0 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨δ, hδ, C, S, hS, hSK, ?_⟩
  have h4 : ∀ᶠ z in 𝓝 p, ∀ i, τ i =ᶠ[𝓝 z] 0 := eventually_all.2 fun i =>
    eventually_eventually_nhds.2 (notMem_tsupport_iff_eventuallyEq.1 fun h => hτ i h hp)
  filter_upwards [h1, h3, eventually_mem_interior p, nhdsWithin_le_nhds h4]
    with z ⟨i, hi, hx, hxK, h5, h6⟩ ⟨c, h7⟩ hz h8
  have hg : 0 ≤ heightWeight v δ z := (Real.exp_pos _).le
  obtain ⟨h9, h10⟩ := hC₂ i hi _ hx hxK
  refine ⟨i, hi, hx, hxK, h5.mono hC₁, fun j => isBoundedAt_of_eventuallyEq_zero (h8 j)
    (mul_nonneg hC0 hg), fun w => (h6 w).trans (mul_le_mul_of_nonneg_right hC₁ (norm_nonneg _)),
      ?_, ?_⟩
  · exact (h10 _).trans ((mul_le_mul_of_nonneg_left (h2 z hz) hC₂0).trans
      ((le_max_left _ _).trans (le_max_right _ _)))
  · set r := curveDeriv v z (X z) - complexLine α J (v.map z).2 (1, 0) c
    have h11 : chartVelocity i.1 v z (X z) = lineChange (v.map z).2 i.1 (v.map z).2 r +
        lineChange (v.map z).2 i.1 (v.map z).2 (complexLine α J (v.map z).2 (1, 0) c) := by
      rw [← map_add, sub_add_cancel]
      rfl
    rw [h11, Prod.snd_add, map_add, chartEndomorphism_complexLine_height hα hJ hx, add_zero]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul h9 ((norm_snd_le _).trans
      ((h10 r).trans (mul_le_mul_of_nonneg_left h7 hC₂0))) (norm_nonneg _) hC₂0).trans ?_)
    refine le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hg)
    ring

end FarFloer.Taubes
