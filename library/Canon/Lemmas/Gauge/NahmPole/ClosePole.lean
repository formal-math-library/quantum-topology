/-
Fields close to fields with a Nahm pole have the same pole.
-/
import Canon.Lemmas.Gauge.NahmPole.Blending
import Canon.Lemmas.Gauge.NahmPole.CentralPart
import Canon.Lemmas.FurtherNotions.NahmPole.GlobalGaugePole

/-!
# Fields close to fields with a Nahm pole

Fields that differ little enough from fields with a Nahm pole have the same pole.  Blending with the
model solution of a chart makes such fields.

## Main definition

* `KapustinWitten.IsNahmClose`: the difference is small enough.

## Main results

* `KapustinWitten.IsNahmPole.exists_isPoleGauge`: the pole passes to close fields.
* `KapustinWitten.IsNahmClose.blend`: blending with a model keeps fields close.
-/

open Set Filter Topology FurtherNotions.NahmPole ComparisonTheorems.IteratedEdge
open scoped Manifold ContDiff Bundle Matrix

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : W => TangentSpace (𝓡∂ 4) x)} {o : Manifold.Orientation (𝓡∂ 4) W} {t : Fin 3 → 𝔸}
  {F F₁ F₂ : Fields P} {ε : ℝ} {φ ψ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} {i j : P.ι}
  {u v : Coord → 𝔸} {e : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}

variable (g o t F ε) in
/-- The fields `F₁` differ from `F` by `O(y^(ε-1))`, and in the gauges in which `F` satisfies the
Nahm pole boundary condition of exponent `ε` the centraliser parts of the difference that the
condition restricts tend to zero at the boundary. -/
structure IsNahmClose (F₁ : Fields P) : Prop where
  /-- The size of the difference. -/
  isClose : IsClose ε F F₁
  /-- The centraliser parts. -/
  hasCentralLimit : ∀ ⦃φ i u v e⦄, IsPoleGauge g o t F ε φ i u v e → ∀ z ∈ domain φ, z 3 = 0 →
    HasCentralLimit t F F₁ φ i u v z

/-- Fields are close to themselves. -/
theorem IsNahmClose.refl : IsNahmClose g o t F ε F :=
  ⟨IsClose.refl ε F, fun _ _ _ _ _ _ _ _ _ _ _ => by simp [tendsto_const_nhds]⟩

/-- **Close fields satisfy the boundary condition** in the same gauge, near each point. -/
theorem IsNahmClose.exists_isPoleGauge [CompactSpace W] [T2Space W] (h : IsNahmClose g o t F ε F₁)
    (hφ : IsPoleGauge g o t F ε φ i u v e) {x : W} (hx : x ∈ φ.source) :
    ∃ φ', x ∈ φ'.source ∧ IsPoleGauge g o t F₁ ε φ' i u v e := by
  obtain ⟨N, hN, hxN, hNφ, hNc⟩ := exists_open_between_and_isCompact_closure
    isCompact_singleton φ.open_source (singleton_subset_iff.2 hx)
  have hcen := fun z hz hz0 => h.hasCentralLimit hφ z hz hz0
  obtain ⟨⟨hφo, hp, hi⟩, ⟨hu, hv, huv⟩, ⟨he, hge⟩, ⟨C, hC⟩, hlim⟩ := hφ
  have hr := fun z (hz : z ∈ domain (φ.restr N)) => frame_restrict hφo.1 hN hz
  have hmem : φ.restr N ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W := restr_mem_maximalAtlas _ hφo.1 hN
  have hsub : domain (φ.restr N) ⊆ domain φ := fun z hz => (hr z hz).1.1
  have hgram : ∀ z ∈ domain (φ.restr N), gram g (φ.restr N) z = gram g φ z := fun z hz => by
    ext μ ν
    simp only [gram, (hr z hz).2]
    rfl
  have hcomp : ∀ z ∈ domain (φ.restr N), ∀ μ,
      F₁.connectionIn (φ.restr N) i z μ = F₁.connectionIn φ i z μ ∧
        F₁.higgsIn (φ.restr N) i z μ = F₁.higgsIn φ i z μ := fun z hz μ => by
    simp only [Fields.connectionIn, Fields.higgsIn, component, (hr z hz).2]
    exact ⟨rfl, rfl⟩
  have hK : IsCompact (coords φ '' closure N) :=
    hNc.image_of_continuousOn ((contMDiffOn_coords hφo.1).continuousOn.mono hNφ)
  have hKd : coords φ '' closure N ⊆ domain φ := by
    rintro _ ⟨y, hy, rfl⟩
    exact coords_mem_domain (hNφ hy)
  obtain ⟨D, hD⟩ := h.isClose φ hφo.1 i hi _ hK hKd
  obtain ⟨Bu, hBu⟩ := hK.exists_bound_of_continuousOn (hu.continuousOn.mono hKd)
  obtain ⟨Bv, hBv⟩ := hK.exists_bound_of_continuousOn (hv.continuousOn.mono hKd)
  refine ⟨φ.restr N, ?_, ⟨⟨hmem, fun z hz => ?_⟩, ⟨hmem, fun z hz => ?_,
      fun z hz z' hz' hzz' => ?_⟩, ?_⟩, ⟨hu.mono hsub, hv.mono hsub, fun z hz => huv z (hsub hz)⟩,
    ⟨fun a b => (he a b).mono (image_mono hsub), fun z hz => ?_⟩,
    ⟨C + |Bv| * |D| * |Bu|, fun z hz hpos μ => ?_⟩, fun ℓ hℓ z₀ hz₀ h0 => ?_⟩
  · rw [φ.restr_source' _ hN]
    exact ⟨hx, hxN rfl⟩
  · obtain ⟨b, hb, ho⟩ := hφo.2 z (hsub hz)
    exact ⟨b, fun μ => (hb μ).trans ((hr z hz).2 _).symm, ho⟩
  · rw [hgram z hz]
    exact hp.2.1 z (hsub hz)
  · rw [hgram z hz, hgram z' hz']
    exact hp.2.2 z (hsub hz) z' (hsub hz') hzz'
  · rw [φ.restr_source' _ hN]
    exact inter_subset_left.trans hi
  · rw [hgram z hz]
    exact hge z (hsub hz)
  · have hzK : z ∈ coords φ '' closure N :=
      ⟨param φ z, subset_closure (hr z hz).1.2, coords_param (hsub hz)⟩
    have key {a a' p p' : 𝔸} (h1 : ‖p‖ ≤ C * z 3 ^ (ε - 1)) (h2 : ‖a' - a‖ ≤ D * z 3 ^ (ε - 1))
        (e : p' = p + v z * (a' - a) * u z) :
        ‖p'‖ ≤ (C + |Bv| * |D| * |Bu|) * z 3 ^ (ε - 1) := by
      have h3 : ‖v z * (a' - a) * u z‖ ≤ |Bv| * (|D| * z 3 ^ (ε - 1)) * |Bu| :=
        (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
          (mul_le_mul ((hBv z hzK).trans (le_abs_self _)) (h2.trans (mul_le_mul_of_nonneg_right
            (le_abs_self D) (Real.rpow_nonneg hpos.le _))) (norm_nonneg _) (abs_nonneg _)))
          ((hBu z hzK).trans (le_abs_self _)) (norm_nonneg _)
          (mul_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hpos.le _))))
      rw [e]
      exact (norm_add_le _ _).trans ((add_le_add h1 h3).trans (le_of_eq (by ring)))
    rw [(hcomp z hz μ).1, (hcomp z hz μ).2]
    exact ⟨key (hC z (hsub hz) hpos μ).1 (hD z hzK hpos μ).1 (by noncomm_ring),
      key (hC z (hsub hz) hpos μ).2 (hD z hzK hpos μ).2 (by noncomm_ring)⟩
  · have hle := nhdsWithin_mono z₀ (inter_subset_inter_left {z : Coord | 0 < z 3} hsub)
    have h1 := hlim ℓ hℓ z₀ (hsub hz₀) h0
    have h2 := hcen z₀ (hsub hz₀) h0 ℓ hℓ
    have key {f f' p : Coord → 𝔸} (h1 : Tendsto (fun z => ℓ (f z))
        (𝓝[domain φ ∩ {z | 0 < z 3}] z₀) (𝓝 0)) (h2 : Tendsto (fun z => ℓ (f' z))
        (𝓝[domain φ ∩ {z | 0 < z 3}] z₀) (𝓝 0)) (h : ∀ z ∈ domain (φ.restr N), p z = f z + f' z) :
        Tendsto (fun z => ℓ (p z)) (𝓝[domain (φ.restr N) ∩ {z | 0 < z 3}] z₀) (𝓝 0) := by
      have h3 := (h1.add h2).mono_left hle
      rw [add_zero] at h3
      refine h3.congr' (eventually_of_mem self_mem_nhdsWithin fun z hz => ?_)
      exact (map_add ℓ _ _).symm.trans (congrArg ℓ (h z hz.1).symm)
    refine ⟨fun a => key (h1.1 a) (h2.1 a) fun z hz => ?_, key h1.2 h2.2 fun z hz => ?_⟩
    · rw [(hcomp z hz _).1]
      noncomm_ring
    · rw [(hcomp z hz _).2]
      noncomm_ring

/-- The model of a gauge of the boundary condition differs from the fields by what the condition
restricts. -/
theorem IsPoleGauge.conj_model_sub (hψ : IsPoleGauge g o t F ε ψ j u v e) {z : Coord}
    (hz : z ∈ domain ψ) (hpos : 0 < z 3) (μ : Fin 4) (s : 𝔸) :
    v z * (u z * fderiv ℝ v z (Pi.single μ 1) - F.connectionIn ψ j z μ) * u z =
        -(v z * F.connectionIn ψ j z μ * u z + v z * fderiv ℝ u z (Pi.single μ 1)) ∧
      v z * ((z 3)⁻¹ • (u z * s * v z) - F.higgsIn ψ j z μ) * u z =
        -(v z * F.higgsIn ψ j z μ * u z - (z 3)⁻¹ • s) := by
  obtain ⟨-, ⟨hu, hv, huv⟩, -⟩ := hψ
  obtain ⟨-, -, -, h1⟩ := huv z hz
  have hd : domain ψ ∈ 𝓝 z :=
    mem_of_superset ((isOpen_domain_inter_pos ψ).mem_nhds ⟨hz, hpos⟩) inter_subset_left
  have h2 : v z * fderiv ℝ u z (Pi.single μ 1) + fderiv ℝ v z (Pi.single μ 1) * u z = 0 := by
    have h : fderiv ℝ (fun w => v w * u w) z (Pi.single μ 1) = 0 := by
      rw [(show (fun w => v w * u w) =ᶠ[𝓝 z] fun _ => (1 : 𝔸) from
        eventually_of_mem hd fun w hw => (huv w hw).2.2.2).fderiv_eq]
      simp
    rw [fderiv_fun_mul' ((hv.contDiffAt hd).differentiableAt (by simp))
      ((hu.contDiffAt hd).differentiableAt (by simp))] at h
    simpa using h
  constructor
  · rw [mul_sub, sub_mul, ← mul_assoc, h1, one_mul, eq_neg_of_add_eq_zero_right h2]
    abel
  · rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, neg_sub]
    congr 2
    rw [mul_assoc (u z), ← mul_assoc (v z), h1, one_mul, mul_assoc, h1, mul_one]

/-- **Blending close fields with the model of a gauge of the boundary condition** gives close
fields. -/
theorem IsNahmClose.blend [CompactSpace W] [T2Space W] [FiniteDimensional ℝ 𝔸] (hε : 0 < ε)
    (h : IsNahmClose g o t F ε F₁) (hψ : IsPoleGauge g o t F ε ψ j u v e) {χ : W → ℝ}
    (hχ : Continuous χ) (hs : tsupport χ ⊆ ψ.source)
    (hb : IsBlend F₁ F₂ ψ j (fun z μ => u z * fderiv ℝ v z (Pi.single μ 1))
      (fun z μ => (z 3)⁻¹ • (u z *
        (Fin.snoc (fun b => ∑ a, e (Fin.init z) a b • t a) 0 : Fin 4 → 𝔸) μ * v z)) χ) :
    IsNahmClose g o t F ε F₂ := by
  have hψm := hψ.1.1.1
  have hj := hψ.1.2.2
  obtain ⟨hu, hv, huv⟩ := hψ.2.1
  have hclose : IsClose ε F F₂ := hb.isClose hψm hj hχ hs (fun S hS hSd => by
    obtain ⟨C, hC⟩ := hψ.2.2.2.1
    obtain ⟨Bu, hBu⟩ := hS.exists_bound_of_continuousOn (hu.continuousOn.mono hSd)
    obtain ⟨Bv, hBv⟩ := hS.exists_bound_of_continuousOn (hv.continuousOn.mono hSd)
    refine ⟨|Bu| * |C| * |Bv|, fun z hz hpos μ => ?_⟩
    have hy := Real.rpow_nonneg hpos.le (ε - 1)
    have key {a₀ a : 𝔸} (h1 : ‖v z * (a₀ - a) * u z‖ ≤ C * z 3 ^ (ε - 1)) :
        ‖a₀ - a‖ ≤ |Bu| * |C| * |Bv| * z 3 ^ (ε - 1) := by
      have e : a₀ - a = u z * (v z * (a₀ - a) * u z) * v z := by
        rw [mul_assoc (v z), ← mul_assoc (u z), (huv z (hSd hz)).2.2.1, one_mul, mul_assoc,
          (huv z (hSd hz)).2.2.1, mul_one]
      rw [e]
      refine (norm_mul_le _ _).trans ((mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul ((hBu z hz).trans (le_abs_self _)) (h1.trans (mul_le_mul_of_nonneg_right
          (le_abs_self C) hy)) (norm_nonneg _) (abs_nonneg _)))
        ((hBv z hz).trans (le_abs_self _)) (norm_nonneg _) (by positivity)).trans
          (le_of_eq (by ring)))
    have hm := hψ.conj_model_sub (hSd hz) hpos μ
    refine ⟨key ?_, key ?_⟩
    · rw [(hm 0).1, norm_neg]
      exact (hC z (hSd hz) hpos μ).1
    · rw [(hm _).2, norm_neg]
      exact (hC z (hSd hz) hpos μ).2) h.isClose
  refine ⟨hclose, fun φ i u' v' e' hφ z₀ hz₀ h0 => ?_⟩
  by_cases hm : param φ z₀ ∈ tsupport χ
  · have hzψ := hs hm
    refine HasCentralLimit.change hε hφ hψ hclose hz₀ h0 hzψ fun ℓ hℓ => ?_
    have hp : coords ψ (param φ z₀) ∈ domain ψ := coords_mem_domain hzψ
    have hp0 : coords ψ (param φ z₀) 3 = 0 := by
      refine le_antisymm (not_lt.1 fun h => ?_) (nonneg_of_mem_domain hp)
      exact lt_irrefl (0 : ℝ) (h0 ▸ (coords_param_pos_iff hφ.1.1.1 hψm hz₀ hzψ).1 h)
    have h1 := h.hasCentralLimit hψ _ hp hp0 ℓ hℓ
    have h2 := hψ.2.2.2.2 ℓ hℓ _ hp hp0
    have hc : Tendsto (fun z => χ (param ψ z))
        (𝓝[domain ψ ∩ {z | 0 < z 3}] (coords ψ (param φ z₀)))
        (𝓝 (χ (param ψ (coords ψ (param φ z₀))))) :=
      (hχ.comp_continuousOn (contMDiffOn_param hψm).continuousOn _ hp).mono_left
        (nhdsWithin_mono _ inter_subset_left)
    have key {f₁ f q : Coord → 𝔸} (h1 : Tendsto (fun z => ℓ (f₁ z))
        (𝓝[domain ψ ∩ {z | 0 < z 3}] (coords ψ (param φ z₀))) (𝓝 0))
        (h2 : Tendsto (fun z => ℓ (f z))
          (𝓝[domain ψ ∩ {z | 0 < z 3}] (coords ψ (param φ z₀))) (𝓝 0))
        (e : ∀ z ∈ domain ψ, 0 < z 3 →
          q z = (1 - χ (param ψ z)) • f₁ z + χ (param ψ z) • -f z) :
        Tendsto (fun z => ℓ (q z))
          (𝓝[domain ψ ∩ {z | 0 < z 3}] (coords ψ (param φ z₀))) (𝓝 0) := by
      have h3 := ((hc.const_sub 1).mul h1).add (hc.mul h2.neg)
      simp only [mul_zero, neg_zero, add_zero] at h3
      refine h3.congr' (eventually_of_mem self_mem_nhdsWithin fun z hz => ?_)
      simp [e z hz.1 hz.2]
    have hmix (x y a a₁ m : 𝔸) (r : ℝ) : x * ((1 - r) • a₁ + r • m - a) * y =
        (1 - r) • (x * (a₁ - a) * y) + r • (x * (m - a) * y) := by
      rw [← smul_mul_assoc, ← mul_smul_comm, ← smul_mul_assoc, ← mul_smul_comm, ← add_mul,
        ← mul_add]
      congr 2
      module
    refine ⟨fun a => key (h1.1 a) (h2.1 a) fun z hz hpos => ?_,
      key h1.2 h2.2 fun z hz hpos => ?_⟩
    · rw [(hb.eq_add z hz hpos).1, ← (hψ.conj_model_sub hz hpos _ 0).1]
      exact hmix _ _ _ _ _ _
    · have e3 := (hψ.conj_model_sub hz hpos 3 0).2
      rw [smul_zero, sub_zero] at e3
      rw [(hb.eq_add z hz hpos).2, ← e3]
      exact hmix _ _ _ _ _ _
  · intro ℓ hℓ
    have h1 := h.hasCentralLimit hφ z₀ hz₀ h0 ℓ hℓ
    have hev : ∀ᶠ z in 𝓝[domain φ ∩ {z | 0 < z 3}] z₀,
        F₂.connectionIn φ i z = F₁.connectionIn φ i z ∧
          F₂.higgsIn φ i z = F₁.higgsIn φ i z := by
      filter_upwards [nhdsWithin_mono _ inter_subset_left
        (((contMDiffOn_param hφ.1.1.1).continuousOn z₀ hz₀).preimage_mem_nhdsWithin
          ((isClosed_tsupport χ).isOpen_compl.mem_nhds hm)), self_mem_nhdsWithin] with z hz hz'
      exact hb.eq_of_notMem φ hφ.1.1.1 i z hz'.1 hz
    exact ⟨fun a => (h1.1 a).congr' (hev.mono fun z hz => by simp only [hz.1]),
      h1.2.congr' (hev.mono fun z hz => by simp only [hz.2])⟩

/-- **Fields close to fields with a Nahm pole have this pole.**  The boundary condition holds in a
gauge near each boundary point, with one exponent `ε`, and passes to the fields close to `F`. -/
theorem IsNahmPole.exists_isPoleGauge [CompactSpace W] [T2Space W] (h : IsNahmPole g o t F) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ x ∈ (𝓡∂ 4).boundary W, ∃ φ i u v e, x ∈ φ.source ∧
      IsPoleGauge g o t F ε φ i u v e) ∧ ∀ F₁, IsNahmClose g o t F ε F₁ → IsNahmPole g o t F₁ := by
  obtain ⟨ht, ε, hε, hs, hb⟩ := h
  have hp : ∀ x ∈ (𝓡∂ 4).boundary W, ∃ φ i u v e, x ∈ φ.source ∧
      IsPoleGauge g o t F ε φ i u v e := fun x hx => by
    obtain ⟨φ, i, u, v, e, C, ⟨hxφ, h1⟩, h2, h3, h4, h5⟩ := hb x hx
    exact ⟨φ, i, u, v, e, hxφ, h1, h2, h3, ⟨C, h4⟩, h5⟩
  refine ⟨ε, hε, hp, fun F₁ h => ⟨ht, ε, hε, hs, fun x hx => ?_⟩⟩
  obtain ⟨φ, i, u, v, e, hxφ, hφ⟩ := hp x hx
  obtain ⟨φ', hxφ', h1, h2, h3, ⟨C, h4⟩, h5⟩ := h.exists_isPoleGauge hφ hxφ
  exact ⟨φ', i, u, v, e, C, ⟨hxφ', h1⟩, h2, h3, h4, h5⟩

end KapustinWitten
