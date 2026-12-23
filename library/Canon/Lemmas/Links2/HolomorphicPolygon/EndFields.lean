import Canon.Lemmas.FloerApplications.Signs.Triangle.FrameChange
import Canon.Lemmas.Links2.HolomorphicPolygon.VertexDecay

/-!
# Vector fields at the vertices of a triangle

Near a vertex a frame along the triangle that has an end there carries coordinates that die out
exponentially, with their derivatives, to a vector field that decays like a positive power of the
distance to the vertex, its derivative by one power less; and back.

## Main results

* `Published2.Links.HolomorphicPolygon.exists_readField_le`: from the coordinates to the field.
* `Published2.Links.HolomorphicPolygon.exists_coordinates_le`: from the field to the coordinates.
-/

open scoped Manifold ContDiff Topology Real

open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Orientation (EndLimit endRegion)
open HeegaardFloer hiding halfPlanePoint
open Metric Set Filter
open Complex (equivRealProdCLM)
open FarFloer.ContactIndependence (triangleStrip)
open FarFloer.Signs

noncomputable section

namespace Published2.Links.HolomorphicPolygon

section Ends

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × ℝ → F} {l : ℝ → F} {σ : ℤˣ}

theorem abs_eq_of_nonneg_end {q : ℝ × ℝ} (h : 0 ≤ ((σ : ℤ) : ℝ) * q.2) :
    |q.2| = ((σ : ℤ) : ℝ) * q.2 := by
  rcases Int.units_eq_one_or σ with rfl | rfl
  · simpa using h
  · simpa using h

/-- A function with a limit at an end is near it. -/
theorem exists_norm_sub_le_exp (h : EndLimit f l σ) :
    ∃ k > 0, ∃ K R : ℝ, 0 ≤ K ∧ 0 ≤ R ∧ ∀ q ∈ HeegaardFloer.strip, R ≤ ((σ : ℤ) : ℝ) * q.2 →
      ‖f q - l q.1‖ ≤ K * Real.exp (-k * |q.2|) := by
  obtain ⟨T, δ, C, -, hT, hC, hδ, -, hd⟩ := h.exists_bounds_ge 0
  refine ⟨δ, hδ, C, T, hC, hT, fun q hq hR => ?_⟩
  have h2 := hd (Transverse.endMap σ q) ⟨(Transverse.endMap_mem_strip σ hq).1, by
    rw [Transverse.endMap_apply]; exact hR⟩
  rw [Transverse.endMap_endMap, Orientation.endMap_fst, Transverse.endMap_apply] at h2
  rwa [abs_eq_of_nonneg_end (hT.trans hR)]

/-- Inside the strip such a function is differentiable near the end. -/
theorem exists_differentiableAt (h : EndLimit f l σ) :
    ∃ R : ℝ, ∀ q ∈ openStrip, R ≤ ((σ : ℤ) : ℝ) * q.2 → DifferentiableAt ℝ f q := by
  obtain ⟨T, -, -, -, hT, -, -, hb, -⟩ := h.exists_bounds_ge 0
  refine ⟨T + 1, fun q hq hR => ?_⟩
  have hm : halfStrip T ∈ 𝓝 (Transverse.endMap σ q) := by
    rw [Transverse.endMap_apply]
    exact prod_mem_nhds (Icc_mem_nhds hq.1.1 hq.1.2)
      (Ici_mem_nhds (lt_of_lt_of_le (lt_add_one T) hR))
  have h1 := ((hb.1.contDiffAt hm).differentiableAt (by simp)).comp q
    (Transverse.endMap σ).toContinuousLinearEquiv.differentiableAt
  exact h1.congr_of_eventuallyEq (Eventually.of_forall fun p => by
    simp [Transverse.endMap_endMap])

/-- The derivative is bounded by its values in the two directions. -/
theorem norm_fderiv_le_of_directions {q : ℝ × ℝ} (hq : q ∈ openStrip) {b : ℝ}
    (h1 : ‖fderivWithin ℝ f HeegaardFloer.strip q (1, 0)‖ ≤ b)
    (h2 : ‖fderivWithin ℝ f HeegaardFloer.strip q (0, 1)‖ ≤ b) : ‖fderiv ℝ f q‖ ≤ 2 * b := by
  have hs : HeegaardFloer.strip ∈ 𝓝 q :=
    mem_of_superset (isOpen_openStrip.mem_nhds hq) TR.openStrip_subset_strip
  rw [fderivWithin_of_mem_nhds hs] at h1 h2
  have hb := (norm_nonneg _).trans h1
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by simp
  calc ‖fderiv ℝ f q v‖ = ‖v.1 • fderiv ℝ f q (1, 0) + v.2 • fderiv ℝ f q (0, 1)‖ := by
        rw [← map_smul, ← map_smul, ← map_add, ← hv]
    _ ≤ ‖v.1‖ * ‖fderiv ℝ f q (1, 0)‖ + ‖v.2‖ * ‖fderiv ℝ f q (0, 1)‖ :=
        (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul])
    _ ≤ ‖v‖ * b + ‖v‖ * b := by
        gcongr
        · exact norm_fst_le v
        · exact norm_snd_le v
    _ = 2 * b * ‖v‖ := by ring

/-- **A function with the limit zero at an end decays with its derivative.** -/
theorem exists_jet_le_exp (h : EndLimit f (fun _ => 0) σ) :
    ∃ k > 0, ∃ K R : ℝ, ∀ q ∈ openStrip, R ≤ ((σ : ℤ) : ℝ) * q.2 →
      ‖f q‖ ≤ K * Real.exp (-k * |q.2|) ∧ ‖fderiv ℝ f q‖ ≤ K * Real.exp (-k * |q.2|) := by
  have hd : ∀ v : ℝ × ℝ, EndLimit (fun x => fderivWithin ℝ f HeegaardFloer.strip x v)
      (fun _ => 0) σ := fun v => (h.fderivWithin_apply v).congr_limit fun s _ => by simp
  obtain ⟨k₀, hk₀, K₀, R₀, hK₀, -, h₀⟩ := exists_norm_sub_le_exp h
  obtain ⟨k₁, hk₁, K₁, R₁, hK₁, -, h₁⟩ := exists_norm_sub_le_exp (hd (1, 0))
  obtain ⟨k₂, hk₂, K₂, R₂, hK₂, -, h₂⟩ := exists_norm_sub_le_exp (hd (0, 1))
  set k := min k₀ (min k₁ k₂)
  set K := K₀ + 2 * (K₁ + K₂)
  have hle : ∀ {K' k' t b : ℝ}, b ≤ K' * Real.exp (-k' * |t|) → 0 ≤ K' → k ≤ k' →
      b ≤ K' * Real.exp (-k * |t|) := fun {K' k' t b} hb hK' hk' =>
    hb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [abs_nonneg t])) hK')
  refine ⟨k, lt_min hk₀ (lt_min hk₁ hk₂), K, max R₀ (max R₁ R₂), fun q hq hR => ?_⟩
  simp only [max_le_iff] at hR
  have hqs := TR.openStrip_subset_strip hq
  have e₀ := hle (h₀ q hqs hR.1) hK₀ (min_le_left _ _)
  have e₁ := hle (h₁ q hqs hR.2.1) hK₁ ((min_le_right _ _).trans (min_le_left _ _))
  have e₂ := hle (h₂ q hqs hR.2.2) hK₂ ((min_le_right _ _).trans (min_le_right _ _))
  rw [sub_zero] at e₀ e₁ e₂
  have hexp := Real.exp_pos (-k * |q.2|)
  refine ⟨e₀.trans (mul_le_mul_of_nonneg_right (by simp only [K]; linarith) hexp.le), ?_⟩
  refine (norm_fderiv_le_of_directions hq (b := (K₁ + K₂) * Real.exp (-k * |q.2|))
    (e₁.trans (by gcongr; linarith)) (e₂.trans (by gcongr; linarith))).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by simp only [K]; linarith) hexp.le

/-- A function with a limit at an end is bounded with its derivative. -/
theorem exists_jet_le (h : EndLimit f l σ) :
    ∃ M R : ℝ, 0 ≤ M ∧ ∀ q ∈ openStrip, R ≤ ((σ : ℤ) : ℝ) * q.2 →
      ‖f q‖ ≤ M ∧ ‖fderiv ℝ f q‖ ≤ M := by
  have key : ∀ {g : ℝ × ℝ → F} {m : ℝ → F}, EndLimit g m σ →
      ∃ M R : ℝ, 0 ≤ M ∧ ∀ q ∈ openStrip, R ≤ ((σ : ℤ) : ℝ) * q.2 → ‖g q‖ ≤ M := fun {g m} hg => by
    obtain ⟨k, hk, K, R, hK, -, h₀⟩ := exists_norm_sub_le_exp hg
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.contDiffOn_limit.continuousOn
    refine ⟨K + |C|, R, by positivity, fun q hq hR => ?_⟩
    have hqs := TR.openStrip_subset_strip hq
    have e1 := (h₀ q hqs hR).trans (mul_le_of_le_one_right hK (Real.exp_le_one_iff.2
      (by nlinarith [abs_nonneg q.2])))
    have e2 := (hC q.1 hqs.1).trans (le_abs_self C)
    have e3 := norm_le_norm_add_norm_sub' (g q) (m q.1)
    linarith
  obtain ⟨M₀, R₀, hM₀, h₀⟩ := key h
  obtain ⟨M₁, R₁, hM₁, h₁⟩ := key (h.fderivWithin_apply (1, 0))
  obtain ⟨M₂, R₂, hM₂, h₂⟩ := key (h.fderivWithin_apply (0, 1))
  refine ⟨M₀ + 2 * (M₁ + M₂), max R₀ (max R₁ R₂), by positivity, fun q hq hR => ?_⟩
  simp only [max_le_iff] at hR
  refine ⟨(h₀ q hq hR.1).trans (by linarith), (norm_fderiv_le_of_directions hq (b := M₁ + M₂)
    ((h₁ q hq hR.2.1).trans (by linarith)) ((h₂ q hq hR.2.2).trans (by linarith))).trans
      (by linarith)⟩

end Ends

section Fields

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {r : StripRep d X} {x : X} {σ : ℤˣ} {N : ℝ}

/-- At an end the map is in the chart, and the frame read in the chart has an invertible limit. -/
theorem exists_endLimit_frameInChart (hr : IsFramedOn r (endRegion σ N)) (h : r.HasEnd x σ) :
    ∃ (l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (R : ℝ), (∀ s ∈ Icc (0 : ℝ) 1, IsUnit (l s)) ∧
      (∀ q ∈ HeegaardFloer.strip, R ≤ ((σ : ℤ) : ℝ) * q.2 → q ∈ endRegion σ N ∧
        r.map q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x).source) ∧ EndLimit (r.frameInChart x) l σ := by
  obtain ⟨l, l', hll, hl, ⟨R, hR⟩, -, hf, -⟩ := h
  have hmem : ∀ q ∈ HeegaardFloer.strip, max (N + 1) R ≤ ((σ : ℤ) : ℝ) * q.2 → q ∈ endRegion σ N ∧
      r.map q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x).source := fun q hq h => by
    rw [max_le_iff] at h
    exact ⟨⟨hq, show N < _ by linarith⟩, hR q hq h.2⟩
  refine ⟨l, max (N + 1) R, fun s hs => ⟨⟨l s, l' s, (hll s hs).1, (hll s hs).2⟩, rfl⟩, hmem,
    Orientation.endLimit_of_convergesAtEnd (R := max (N + 1) R) (fun p hp => ?_) hl hf⟩
  have hp' := hmem p hp.1 hp.2.le
  exact (contDiffWithinAt_frameInChart hr hp'.1 hp'.2).1.mono fun q hq => (hmem q hq.1 hq.2.le).1

/-- Where a field is smooth, so is its reading in a chart. -/
theorem contDiffAt_readField {u : ℂ → X} {ξ : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (u z)} {z : ℂ}
    (h : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun z => (⟨u z, ξ z⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) z)
    (hx : u z ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x).source) : ContDiffAt ℝ ∞ (readField u ξ x) z := by
  have h2 := ((trivializationAt (Fin d → ℂ) (TangentSpace 𝓘(ℝ, Fin d → ℂ))
      x).contMDiffAt_iff (IM := 𝓘(ℝ, ℂ)) (IB := 𝓘(ℝ, Fin d → ℂ)) (by
        rw [Bundle.Trivialization.mem_source, TangentBundle.trivializationAt_baseSet]
        rwa [extChartAt_source] at hx)).1 h
  refine (contMDiffAt_iff_contDiffAt.1 h2.2).congr_of_eventuallyEq ?_
  filter_upwards [h2.1.continuousAt.eventually_mem ((isOpen_extChartAt_source x).mem_nhds hx)]
    with w hw
  exact (Orientation.trivializationAt_snd_eq hw _).symm

variable {u : ℂ → X} {ξ : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (u z)} {ζ : ℝ × ℝ → Fin d → ℂ} {ρ : ℂ}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Near an end, the field read in the chart through the frame. -/
theorem readField_eq_frameInChart
    (hu : ∀ q ∈ openStrip, N < ((σ : ℤ) : ℝ) * q.2 → u (ρ * stripPoint q) = r.map q ∧
      (show Fin d → ℂ from ξ (ρ * stripPoint q)) = r.frame q (ζ q)) {q : ℝ × ℝ}
    (hq : q ∈ openStrip) (hN : N < ((σ : ℤ) : ℝ) * q.2) :
    readField u ξ x (ρ * stripPoint q) = r.frameInChart x q (ζ q) ∧
      (fun q => readField u ξ x (ρ * stripPoint q)) =ᶠ[𝓝 q] fun q => r.frameInChart x q (ζ q) := by
  have key : ∀ q ∈ openStrip, N < ((σ : ℤ) : ℝ) * q.2 →
      readField u ξ x (ρ * stripPoint q) = r.frameInChart x q (ζ q) := fun q hq hN => by
    rw [readField, StripRep.frameInChart, ← (hu q hq hN).1]
    exact congrArg _ (hu q hq hN).2
  refine ⟨key q hq hN, ?_⟩
  filter_upwards [isOpen_openStrip.mem_nhds hq, (Orientation.isOpen_end σ N).mem_nhds hN]
    with p hp hN' using key p hp hN'

/-- **A field whose coordinates tend to zero at an end decays at the vertex.** -/
theorem exists_readField_le (hρ : ‖ρ‖ = 1) (hr : IsFramedOn r (endRegion σ N)) (he : r.HasEnd x σ)
    (hξ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun z => (⟨u z, ξ z⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) (ball 0 1))
    (hu : ∀ q ∈ openStrip, N < ((σ : ℤ) : ℝ) * q.2 → u (ρ * stripPoint q) = r.map q ∧
      (show Fin d → ℂ from ξ (ρ * stripPoint q)) = r.frame q (ζ q))
    (hζ : EndLimit ζ (fun _ => 0) σ) :
    ∃ δ > (0 : ℝ), ∃ C : ℝ, ∀ᶠ z in 𝓝[ball (0 : ℂ) 1] (ρ * endPoint σ),
      ‖readField u ξ x z‖ ≤ C * ‖z - ρ * endPoint σ‖ ^ δ ∧
        ‖fderiv ℝ (readField u ξ x) z‖ ≤ C * ‖z - ρ * endPoint σ‖ ^ (δ - 1) := by
  obtain ⟨l, R, -, hR, hA⟩ := exists_endLimit_frameInChart hr he
  have hg : EndLimit (fun q => r.frameInChart x q (ζ q)) (fun _ => 0) σ :=
    ((hA.prodMk hζ).comp_contDiff
      (Φ := fun a : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) × (Fin d → ℂ) => a.1 a.2)
      (contDiff_fst.clm_apply contDiff_snd)).congr_limit fun s _ => (map_zero (l s)).symm
  obtain ⟨k, hk, K, R', hK⟩ := exists_jet_le_exp hg
  refine ⟨k / π, by positivity, K, eventually_norm_le_of_strip hρ (R := max R R') hk
    fun q hq hq2 => ?_⟩
  rw [max_le_iff] at hq2
  have hN := (hR q (TR.openStrip_subset_strip hq) hq2.1)
  obtain ⟨e, e'⟩ := readField_eq_frameInChart (x := x) hu hq hN.1.2
  have hb := mul_stripPoint_mem_ball hρ hq
  refine ⟨(contDiffAt_readField (hξ.contMDiffAt (isOpen_ball.mem_nhds hb)) ?_).differentiableAt
    (by simp), ?_⟩
  · rw [(hu q hq hN.1.2).1]
    exact hN.2
  · rw [e, e'.fderiv_eq]
    exact hK q hq hq2.2

/-- **The coordinates of a field that decays at a vertex decay at the end.** -/
theorem exists_coordinates_le (hρ : ‖ρ‖ = 1) (hr : IsFramedOn r (endRegion σ N))
    (he : r.HasEnd x σ)
    (hξ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun z => (⟨u z, ξ z⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) (ball 0 1))
    (hu : ∀ q ∈ openStrip, N < ((σ : ℤ) : ℝ) * q.2 → u (ρ * stripPoint q) = r.map q ∧
      (show Fin d → ℂ from ξ (ρ * stripPoint q)) = r.frame q (ζ q)) {δ C : ℝ} (hδ : 0 < δ)
    (hd : ∀ᶠ z in 𝓝[ball (0 : ℂ) 1] (ρ * endPoint σ),
      ‖readField u ξ x z‖ ≤ C * ‖z - ρ * endPoint σ‖ ^ δ ∧
        ‖fderiv ℝ (readField u ξ x) z‖ ≤ C * ‖z - ρ * endPoint σ‖ ^ (δ - 1)) :
    ∃ K R : ℝ, ∀ q ∈ openStrip, R ≤ ((σ : ℤ) : ℝ) * q.2 →
      ‖ζ q‖ ≤ K * Real.exp (-(π * δ) * |q.2|) ∧
        ‖fderiv ℝ ζ q‖ ≤ K * Real.exp (-(π * δ) * |q.2|) := by
  obtain ⟨l, R, hl, hR, hA⟩ := exists_endLimit_frameInChart hr he
  have hA' := hA.inverse hl
  obtain ⟨M, R₁, hM, hM'⟩ := exists_jet_le hA'
  obtain ⟨R₂, hR₂⟩ := exists_differentiableAt hA'
  have hdiff : ∀ q ∈ openStrip, R ≤ ((σ : ℤ) : ℝ) * q.2 →
      DifferentiableAt ℝ (readField u ξ x) (ρ * stripPoint q) := fun q hq hq2 => by
    have hN := hR q (TR.openStrip_subset_strip hq) hq2
    refine (contDiffAt_readField (hξ.contMDiffAt (isOpen_ball.mem_nhds
      (mul_stripPoint_mem_ball hρ hq))) ?_).differentiableAt (by simp)
    rw [(hu q hq hN.1.2).1]
    exact hN.2
  obtain ⟨K, R₃, hK⟩ := exists_norm_le_of_disc hρ hδ (G := readField u ξ x) (C := C) (by
    filter_upwards [hd, eventually_exists_mul_stripPoint hρ σ R] with z hz ⟨q, hq, hq2, hqz⟩
    exact ⟨hqz ▸ hdiff q hq hq2, hz⟩)
  refine ⟨M * K + M * K, max (max (R + 1) R₁) (max R₂ R₃), fun q hq hq2 => ?_⟩
  simp only [max_le_iff] at hq2
  obtain ⟨⟨h, h₁⟩, h₂, h₃⟩ := hq2
  have hR' : R < ((σ : ℤ) : ℝ) * q.2 := by linarith
  have hinv : ∀ p ∈ openStrip, R ≤ ((σ : ℤ) : ℝ) * p.2 →
      ζ p = Ring.inverse (r.frameInChart x p) (readField u ξ x (ρ * stripPoint p)) :=
    fun p hp hp2 => by
    have hN := hR p (TR.openStrip_subset_strip hp) hp2
    rw [(readField_eq_frameInChart (x := x) hu hp hN.1.2).1]
    exact (DFunLike.congr_fun (Ring.inverse_mul_cancel _
      (Orientation.frameInChart_inverse (hr.1 p hN.1) hN.2)) (ζ p)).symm
  have hev : ζ =ᶠ[𝓝 q] fun p =>
      Ring.inverse (r.frameInChart x p) (readField u ξ x (ρ * stripPoint p)) := by
    filter_upwards [isOpen_openStrip.mem_nhds hq, (Orientation.isOpen_end σ R).mem_nhds hR']
      with p hp hp2 using hinv p hp hp2.le
  obtain ⟨hM₀, hM₁⟩ := hM' q hq h₁
  obtain ⟨hK₀, hK₁⟩ := hK q hq h₃
  have hg : DifferentiableAt ℝ (fun p => readField u ξ x (ρ * stripPoint p)) q :=
    DifferentiableAt.comp q (g := readField u ξ x) (hdiff q hq hR'.le)
      ((hasFDerivAt_stripPoint hq).differentiableAt.const_mul ρ)
  have hexp := Real.exp_pos (-(π * δ) * |q.2|)
  have hle : ∀ {a b : ℝ}, 0 ≤ b → a ≤ M → b ≤ K * Real.exp (-(π * δ) * |q.2|) →
      a * b ≤ M * K * Real.exp (-(π * δ) * |q.2|) := fun hb ha hb' =>
    (mul_le_mul ha hb' hb hM).trans_eq (mul_assoc _ _ _).symm
  rw [hev.fderiv_eq, fderiv_clm_apply (hR₂ q hq h₂) hg, hinv q hq hR'.le, add_mul]
  refine ⟨(ContinuousLinearMap.le_opNorm _ _).trans ((hle (norm_nonneg _) hM₀ hK₀).trans
    (le_add_of_nonneg_left ?_)), (norm_add_le _ _).trans (add_le_add ?_ ?_)⟩
  · exact (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hle (norm_nonneg _) hM₀ hK₀)
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (hle (norm_nonneg _) hM₀ hK₁)
  · refine (ContinuousLinearMap.le_opNorm _ _).trans (hle (norm_nonneg _) ?_ hK₀)
    rwa [ContinuousLinearMap.opNorm_flip]

end Fields

end Published2.Links.HolomorphicPolygon

end
