/-
Fields close to fields with a Nahm pole.
-/
import Canon.Lemmas.FurtherNotions.NahmPole.GlobalGaugeCloseness
import Canon.Lemmas.StatementNotions.NahmPole.KnotPoleEmpty
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.PoleWindow

/-!
# Fields close to fields with a Nahm pole

Fields that differ by less than the pole at the boundary have the same Nahm pole.

## Main results

* `FurtherNotions.NahmPole.isPoleWindow_of_isClose`: they have the same windows.
* `FurtherNotions.NahmPole.isNahmPole_of_isClose`, `FurtherNotions.NahmPole.isKnotPole_of_isClose`: they
  satisfy the same boundary condition, also along a link.
-/

open Set Filter Gauge KapustinWitten KapustinWitten.StatementNotions
open scoped Manifold ContDiff Topology Matrix Matrix.Norms.Frobenius

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.NahmPole

universe w

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {n : Type*} [Fintype n] [DecidableEq n]
  {G : Submonoid (Matrix n n ℂ)} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)}
  {o : Manifold.Orientation (𝓡∂ 4) W} {t : Fin 3 → Matrix n n ℂ} {F F' : Fields P} {ε ε' : ℝ}
  {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} {i : P.ι} {u v : Coord → Matrix n n ℂ}

/-- Close fields have the same bounds in a gauge smooth up to the boundary. -/
theorem exists_bound_of_isClose (h : IsClose ε' F F') (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W)
    (hi : φ.source ⊆ P.baseSet i)
    (hus : ContDiffOn ℝ ∞ u (domain φ) ∧ ContDiffOn ℝ ∞ v (domain φ)) {K : Set Coord}
    (hK : IsCompact K) (hKd : K ⊆ domain φ) {A₀ Φ₀ : Coord → Fin 4 → Matrix n n ℂ} {C : ℝ}
    (hC : ∀ z ∈ K, 0 < z 3 → ∀ μ,
      ‖v z * F.connectionIn φ i z μ * u z + v z * fderiv ℝ u z (Pi.single μ 1) - A₀ z μ‖ ≤
          C * z 3 ^ (ε - 1) ∧
        ‖v z * F.higgsIn φ i z μ * u z - Φ₀ z μ‖ ≤ C * z 3 ^ (ε - 1)) :
    ∃ C' : ℝ, ∀ z ∈ K, 0 < z 3 → ∀ μ,
      ‖v z * F'.connectionIn φ i z μ * u z + v z * fderiv ℝ u z (Pi.single μ 1) - A₀ z μ‖ ≤
          C' * z 3 ^ (min ε ε' - 1) ∧
        ‖v z * F'.higgsIn φ i z μ * u z - Φ₀ z μ‖ ≤ C' * z 3 ^ (min ε ε' - 1) := by
  obtain ⟨D, hD⟩ := h φ hφ i hi K hK hKd
  obtain ⟨Bu, hBu⟩ := hK.exists_bound_of_continuousOn (hus.1.continuousOn.mono hKd)
  obtain ⟨Bv, hBv⟩ := hK.exists_bound_of_continuousOn (hus.2.continuousOn.mono hKd)
  obtain ⟨B, hB0, hB⟩ := exists_rpow_le_mul_rpow hK
    (show min ε ε' - 1 ≤ ε - 1 by linarith [min_le_left ε ε'])
  obtain ⟨B', hB0', hB'⟩ := exists_rpow_le_mul_rpow hK
    (show min ε ε' - 1 ≤ ε' - 1 by linarith [min_le_right ε ε'])
  refine ⟨|C| * B + |Bv| * (|D| * B') * |Bu|, fun z hz hpos μ => ?_⟩
  have key : ∀ a a' b r : Matrix n n ℂ, ‖v z * a * u z + b - r‖ ≤ C * z 3 ^ (ε - 1) →
      ‖a' - a‖ ≤ D * z 3 ^ (ε' - 1) → ‖v z * a' * u z + b - r‖ ≤
        (|C| * B + |Bv| * (|D| * B') * |Bu|) * z 3 ^ (min ε ε' - 1) := fun a a' b r h1 h2 => by
    have e : v z * a' * u z + b - r = v z * a * u z + b - r + v z * (a' - a) * u z := by
      noncomm_ring
    have hp : 0 ≤ z 3 ^ (ε - 1) := Real.rpow_nonneg hpos.le _
    have hp' : 0 ≤ z 3 ^ (ε' - 1) := Real.rpow_nonneg hpos.le _
    have h3 : C * z 3 ^ (ε - 1) ≤ |C| * (B * z 3 ^ (min ε ε' - 1)) :=
      mul_le_mul (le_abs_self C) (hB z hz hpos) hp (abs_nonneg C)
    have h4 : D * z 3 ^ (ε' - 1) ≤ |D| * (B' * z 3 ^ (min ε ε' - 1)) :=
      mul_le_mul (le_abs_self D) (hB' z hz hpos) hp' (abs_nonneg D)
    have h5 : ‖v z * (a' - a) * u z‖ ≤ |Bv| * (|D| * (B' * z 3 ^ (min ε ε' - 1))) * |Bu| :=
      (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul ((hBv z hz).trans (le_abs_self _)) (h2.trans h4) (norm_nonneg _)
          (abs_nonneg _))) ((hBu z hz).trans (le_abs_self _)) (norm_nonneg _)
        (mul_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (mul_nonneg hB0'
          (Real.rpow_nonneg hpos.le _)))))
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add (h1.trans h3) h5).trans (le_of_eq ?_))
    ring
  refine ⟨key _ _ _ _ (hC z hz hpos μ).1 (hD z hz hpos μ).1, ?_⟩
  have h6 := key _ _ 0 (Φ₀ z μ) (by rw [add_zero]; exact (hC z hz hpos μ).2) (hD z hz hpos μ).2
  rwa [add_zero] at h6

/-- **Close solutions have the same windows.** -/
theorem isPoleWindow_of_isClose (hG : IsCompactSimpleUnitaryGroup G) (hsol : IsSolution g o F')
    (h : IsClose ε' F F') (hε' : 0 < ε') (hφ : IsOrientedChart o φ) (hi : φ.source ⊆ P.baseSet i)
    {e : Coord → Matrix (Fin 4) (Fin 4) ℝ} (hframe : IsGaugedCoframe g φ G e u v) {Ω : Set Coord}
    (hΩd : Ω ∩ closedUpperPart ⊆ domain φ)
    (hw : IsPoleWindow G t ε Ω e
      (fun z μ => v z * F.connectionIn φ i z μ * u z + v z * fderiv ℝ u z (Pi.single μ 1))
      (fun z μ => v z * F.higgsIn φ i z μ * u z)) :
    IsPoleWindow G t (min ε ε') Ω e
      (fun z μ => v z * F'.connectionIn φ i z μ * u z + v z * fderiv ℝ u z (Pi.single μ 1))
      (fun z μ => v z * F'.higgsIn φ i z μ * u z) := by
  refine isPoleWindow_of_isGaugedCoframe hG hsol hφ hi hframe hw.isOpen hΩd hw.coframe hw.det_pos
    hw.product hw.tangential (lt_min hw.exponent hε') fun K hK hKΩ => ?_
  obtain ⟨C, hC⟩ := hw.bound K hK hKΩ
  obtain ⟨C', hC'⟩ := exists_bound_of_isClose (A₀ := 0) h hφ.1 hi hframe.contDiffOn_gauge
    (hK.inter_right isClosed_closedUpperPart) (fun z hz => hΩd ⟨hKΩ hz.1, hz.2⟩)
    fun z hz hpos μ => ⟨by simpa using (hC z ⟨hz.1, hpos⟩ μ).1, (hC z ⟨hz.1, hpos⟩ μ).2⟩
  exact ⟨C', fun z hz μ => ⟨by simpa using (hC' z ⟨hz.1, upperPart_subset hz.2⟩ hz.2 μ).1,
    (hC' z ⟨hz.1, upperPart_subset hz.2⟩ hz.2 μ).2⟩⟩

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- A chart restricted to an open set has the same frame. -/
theorem frame_restrict (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {N : Set W} (hN : IsOpen N)
    {z : Coord} (hz : z ∈ domain (φ.restr N)) :
    (z ∈ domain φ ∧ param φ z ∈ N) ∧ ∀ μ, frame (φ.restr N) z μ = frame φ z μ := by
  have hdom : domain (φ.restr N) = domain φ ∩ param φ ⁻¹' N := by
    ext w
    simp [domain, param, OpenPartialHomeomorph.extend, hN.interior_eq, and_assoc]
  have hz' := hdom.subset hz
  refine ⟨hz', fun μ => ?_⟩
  show mfderivWithin 𝓘(ℝ, Coord) (𝓡∂ 4) (param φ) (domain (φ.restr N)) z _ = _
  rw [hdom, mfderivWithin_congr_set (nhdsWithin_eq_iff_eventuallyEq.1 (nhdsWithin_inter_of_mem'
    (((contMDiffOn_param hφ).continuousOn z hz'.1).preimage_mem_nhdsWithin (hN.mem_nhds hz'.2))))]
  rfl

/-- **Close fields are modelled on the same fields**, in a smaller chart. -/
theorem exists_isModelledBy_restr [CompactSpace W] [T2Space W]
    {e : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {A₀ Φ₀ : Coord → Fin 4 → Matrix n n ℂ}
    (hF : IsModelledBy g o F φ i e ε A₀ Φ₀) (h : IsClose ε' F F') {x : W} (hxφ : x ∈ φ.source) :
    ∃ N, IsOpen N ∧ x ∈ N ∧ IsModelledBy g o F' (φ.restr N) i e (min ε ε') A₀ Φ₀ := by
  obtain ⟨⟨hφ, hp, hi⟩, ⟨he, hge⟩, u, v, C, ⟨hu, hv, huv⟩, hb⟩ := hF
  obtain ⟨N, hN, hxN, hNφ, hNc⟩ := exists_open_between_and_isCompact_closure
    isCompact_singleton φ.open_source (singleton_subset_iff.2 hxφ)
  have hr := fun z (hz : z ∈ domain (φ.restr N)) => frame_restrict hφ.1 hN hz
  have hmem : φ.restr N ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W := restr_mem_maximalAtlas _ hφ.1 hN
  have hsub : domain (φ.restr N) ⊆ domain φ := fun z hz => (hr z hz).1.1
  have hgram : ∀ z ∈ domain (φ.restr N), gram g (φ.restr N) z = gram g φ z := fun z hz => by
    ext μ ν
    simp only [gram, (hr z hz).2]
    rfl
  have hcomp : ∀ z ∈ domain (φ.restr N), ∀ μ,
      F'.connectionIn (φ.restr N) i z μ = F'.connectionIn φ i z μ ∧
        F'.higgsIn (φ.restr N) i z μ = F'.higgsIn φ i z μ := fun z hz μ => by
    simp only [Fields.connectionIn, Fields.higgsIn, component, (hr z hz).2]
    exact ⟨rfl, rfl⟩
  have hKd : coords φ '' closure N ⊆ domain φ := by
    rintro _ ⟨y, hy, rfl⟩
    exact coords_mem_domain (hNφ hy)
  obtain ⟨C', hC'⟩ := exists_bound_of_isClose h hφ.1 hi ⟨hu, hv⟩
    (hNc.image_of_continuousOn ((contMDiffOn_coords hφ.1).continuousOn.mono hNφ)) hKd
    fun z hz hpos μ => hb z (hKd hz) hpos μ
  refine ⟨N, hN, hxN rfl, ⟨⟨hmem, fun z hz => ?_⟩, ⟨hmem, fun z hz => ?_,
      fun z hz z' hz' hzz' => ?_⟩, ?_⟩,
    ⟨fun a b => (he a b).mono (image_mono hsub), fun z hz => ?_⟩, u, v, C',
    ⟨hu.mono hsub, hv.mono hsub, fun z hz => huv z (hsub hz)⟩, fun z hz hpos μ => ?_⟩
  · obtain ⟨b, hb, ho⟩ := hφ.2 z (hsub hz)
    exact ⟨b, fun μ => (hb μ).trans ((hr z hz).2 _).symm, ho⟩
  · rw [hgram z hz]
    exact hp.2.1 z (hsub hz)
  · rw [hgram z hz, hgram z' hz']
    exact hp.2.2 z (hsub hz) z' (hsub hz') hzz'
  · rw [φ.restr_source' _ hN]
    exact inter_subset_left.trans hi
  · rw [hgram z hz]
    exact hge z (hsub hz)
  · have h1 := hC' z ⟨param φ z, subset_closure (hr z hz).1.2, coords_param (hsub hz)⟩ hpos μ
    rwa [← (hcomp z hz μ).1, ← (hcomp z hz μ).2] at h1

/-- **Close fields satisfy the same boundary condition along a link.** -/
theorem isKnotPole_of_isClose [CompactSpace W] [T2Space W] {k : ℕ} {K : Fin k → Set W}
    {d : Fin k → (x : W) → TangentSpace (𝓡∂ 4) x} {H : Fin k → Matrix n n ℂ}
    (hpole : IsKnotPole g o t K d H F) (h : IsClose ε' F F') (hε' : 0 < ε') :
    IsKnotPole g o t K d H F' := by
  obtain ⟨h0, ε, hε, hoff, hon⟩ := hpole
  refine ⟨h0, min ε ε', lt_min hε hε', fun x hx hxK => ?_, fun j x hx => ?_⟩
  · obtain ⟨φ, i, e, hxφ, hF⟩ := hoff x hx hxK
    obtain ⟨N, hN, hxN, hF'⟩ := exists_isModelledBy_restr hF h hxφ
    exact ⟨φ.restr N, i, e, by rw [φ.restr_source' _ hN]; exact ⟨hxφ, hxN⟩, hF'⟩
  · obtain ⟨φ, i, e, A₀, Φ₀, hxφ, hstr, hdis, he, hd, hmod, hF⟩ := hon j x hx
    obtain ⟨N, hN, hxN, hF'⟩ := exists_isModelledBy_restr hF h hxφ
    have hr := fun z (hz : z ∈ domain (φ.restr N)) => frame_restrict hF.1.1.1 hN hz
    have hs : (φ.restr N).source ⊆ φ.source := by
      rw [φ.restr_source' _ hN]
      exact inter_subset_left
    refine ⟨φ.restr N, i, e, A₀, Φ₀, by rw [φ.restr_source' _ hN]; exact ⟨hxφ, hxN⟩,
      fun y hy => hstr y (hs hy), fun l hl => (hdis l hl).mono_left hs,
      fun z hz => he z (hr z hz).1.1, fun z hz hzK => ?_, hmod, hF'⟩
    rw [(hr z hz).2]
    exact hd z (hr z hz).1.1 hzK

/-- **Close fields satisfy the same boundary condition.** -/
theorem isNahmPole_of_isClose [CompactSpace W] [T2Space W] (hG : IsCompactSimpleUnitaryGroup G)
    (ht : IsPrincipalTriple G t) (hpole : IsNahmPole g o t F) (h : IsClose ε' F F')
    (hε' : 0 < ε') : IsNahmPole g o t F' := by
  rw [← KnotPoleEmpty.isKnotPole_iff_isNahmPole hG ht g o (fun j => j.elim0) (fun j => j.elim0)
    (fun j => j.elim0)] at hpole ⊢
  exact isKnotPole_of_isClose hpole h hε'

end FurtherNotions.NahmPole

end
