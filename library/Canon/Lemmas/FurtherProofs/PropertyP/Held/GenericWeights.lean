/-
Generic insertions are transverse to all solutions at once.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Degree.GenericZeros
import Canon.Lemmas.FurtherProofs.PropertyP.Degree.Near
import Canon.Lemmas.FurtherProofs.PropertyP.Held.CountableClasses

/-!
# Generic weights for all solutions

For one solution generic sums of transports have regular zeros.  If the insertions are regular at
such zeros, then up to translations and gauge equivalence there are only countably many solutions,
and so generic sums of transports have regular zeros for all solutions.

## Main definition

* `FurtherProofs.PropertyP.Insertions.withWeight`: insertions with other weights.

## Main result

* `FurtherProofs.PropertyP.IsPlaneMotion.eventually_hasRegularZeros`
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold Module

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}
  [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] [Fintype G] {τ : M → ℝ} {δ : ℝ}
  {K₀ : ℝ≥0} {ι κ : Type*} [Unique ι] [Fintype κ]
  {ht : IsTwist e q} {hK₀ : IsEmbedded he q K₀}
  {hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)} {hτ : IsExhaustion e τ}
  {hτG : ∀ (g : G) (x : M), τ (g • x) = τ x} {hδ : 0 ≤ δ}
  {P : Perturbation (I := I) e q} {C : Insertions e G ι κ ℂ}
  {A₀ : Fin 4 → M → ℍ[ℝ]} {χ : ℕ → M → ℝ} {S : ℝ≥0} {v : Fin 4 → M → ℂ} {ρ : M → ℂ} {μ : ℂ → M → M}

/-- Insertions with other weights. -/
def Insertions.withWeight {Φ : Type*} (C : Insertions e G ι κ Φ) (w : ι → κ → M → ℝ) :
    Insertions e G ι κ Φ := { C with weight := w }

/-- **Generic insertions** are transverse to all solutions near a connection. -/
theorem IsPlaneMotion.eventually_hasRegularZeros (h : IsPlaneMotion G e v ρ μ)
    (hE : finrank ℝ E = 4) (hτt : HasTranslations e τ) (hS : IsSobolevPiece I e univ S)
    (hχ : IsSlowCutoff e G χ) (hA₀ : IsConnection I q A₀) (hA₀b : ∃ K, ∀ i x, ‖A₀ i x‖ ≤ K)
    (hflat : ∀ᶠ x in cocompact M, ∀ i j, curvature he A₀ i j x = 0) (hc : charge he A₀ ≠ 0)
    {n : ℕ} {u : Fin n → κ → M → ℝ} (hu : ∀ k, IsTransportWeight (C.path default) (u k))
    (hC : ∀ c : Fin n → ℝ, (C.withWeight fun _ => C.weight default + ∑ k, c k • u k).IsAdmissible P)
    (hrun : ∀ i k, ∀ y ∈ (C.path i k).source, ∀ s, (C.path i k).point (s, y) ∈ C.region i)
    (hplace : C.place default = fun x => ρ x - 1) (hdom : ∀ x, ρ x = 1 → x ∈ C.domain default)
    (hne : ∀ y, ρ y = 1 → ∀ᶠ t : ℝ in cocompact ℝ,
      transportSum q (C.path default) (C.weight default) (fun i x => A₀ i (μ t x)) y ≠ 0)
    (h0 : ∀ k y, ρ y = 1 → ∀ᶠ t : ℝ in cocompact ℝ,
      transportSum q (C.path default) (u k) (fun i x => A₀ i (μ t x)) y = 0)
    (hlim : ∀ A ∈ solutionsNear he (0 : Perturbation (I := I) e q) A₀,
      ∃ B ∈ solutionsNear he (0 : Perturbation (I := I) e q) A₀, IsGaugeEquivalent e q A B ∧
        ∀ i, Tendsto (fun x => B i x - A₀ i x) (cocompact M) (𝓝 0))
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hs : ∀ c ∈ U, ∀ A ∈ solutionsNear he (0 : Perturbation (I := I) e q) A₀, ∀ y, ρ y = 1 →
      transportSum q (C.path default) (C.weight default + ∑ k, c k • u k) A y = 0 →
        Submodule.span ℝ (range fun k => transportSum q (C.path default) (u k) A y) = ⊤)
    (hreg : ∀ c ∈ U, ∀ z ∈ insertionsNear he (0 : Perturbation (I := I) e q)
      (C.withWeight fun _ => C.weight default + ∑ k, c k • u k) A₀,
      quaternionBasis.det (movedDeriv e ρ q (C.path default) (C.weight default + ∑ k, c k • u k) μ
        z.1 (z.2 default)) ≠ 0 → ∃ B, IsGaugeEquivalent e q z.1 B ∧
          IsRegularWithWeight ht hK₀ hd hτ hτG hδ P
            (C.withWeight fun _ => C.weight default + ∑ k, c k • u k) A₀ B z.2) :
    ∀ᶠ c in residual (Fin n → ℝ), c ∈ U →
      ∀ A ∈ solutionsNear he (0 : Perturbation (I := I) e q) A₀, HasRegularZeros e ρ q
        (C.path default) (C.weight default + ∑ k, c k • u k) μ A := by
  let w : (Fin n → ℝ) → κ → M → ℝ := fun c => C.weight default + ∑ k, c k • u k
  have hw : ∀ c, IsTransportWeight (C.path default) (w c) := fun c =>
    (hC c).isTransportWeight default
  have hw0 : IsTransportWeight (C.path default) (C.weight default) := by
    simpa [w] using hw 0
  have hsum : ∀ c A y, transportSum q (C.path default) (w c) A y =
      transportSum q (C.path default) (C.weight default) A y +
        ∑ k, c k • transportSum q (C.path default) (u k) A y := fun c _ y =>
    transportSum_add_sum_smul c y
  have hcon : ∀ A ∈ solutionsNear he (0 : Perturbation (I := I) e q) A₀, IsConnection I q A :=
    fun A hA => hA.1.1
  have hmove : ∀ A ∈ solutionsNear he (0 : Perturbation (I := I) e q) A₀, ∀ z,
      ∃ X ∈ solutionsNear he (0 : Perturbation (I := I) e q) A₀,
        IsGaugeEquivalent e q (fun i x => A i (μ z x)) X := fun A hA z => by
    obtain ⟨v, hv, hX⟩ := h.exists_mem_solutionsNear he hA₀ z ht hflat hA
    exact ⟨_, hX, v, hv, rfl⟩
  -- one solution
  have hone : ∀ A ∈ solutionsNear he (0 : Perturbation (I := I) e q) A₀, ∃ V, IsOpen V ∧ Dense V ∧
      ∀ c ∈ V ∩ U, HasRegularZeros e ρ q (C.path default) (w c) μ A := fun A hA => by
    obtain ⟨B, hB, hAB, hBl⟩ := hlim A hA
    have hspan : ∀ c ∈ U, ∀ z y, ρ y = 1 →
        transportSum q (C.path default) (w c) (fun i x => B i (μ z x)) y = 0 →
          Submodule.span ℝ (range fun k =>
            transportSum q (C.path default) (u k) (fun i x => B i (μ z x)) y) = ⊤ := by
      intro c hc z y hy hz
      obtain ⟨X, hX, v, hv, rfl⟩ := hmove B hB z
      have hBz := h.isConnection_comp (hcon B hB) z
      have h1 := hs c hc _ hX y hy (((hw c).transportSum_eq_zero_iff ht he hBz ⟨v, hv, rfl⟩).2 hz)
      simp only [(hu _).transportSum_gaugeTransform ht he hBz hv] at h1
      let L : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] :=
        LinearMap.mulRight ℝ (v (C.base default)) ∘ₗ LinearMap.mulLeft ℝ (v y)⁻¹
      have hL : Function.Injective L := fun a b hab => by
        have h2 := ne_zero_of_mem_gaugeGroup hv
        exact mul_left_cancel₀ (inv_ne_zero (h2 y)) (mul_right_cancel₀ (h2 _) hab)
      refine Submodule.map_injective_of_injective hL (le_antisymm (Submodule.map_mono le_top) ?_)
      rw [Submodule.map_span, ← range_comp]
      exact le_top.trans_eq h1.symm
    obtain ⟨V, hV, hVd, H⟩ := h.exists_isOpen_hasRegularZeros he ht hE hw0 hu hA₀ hflat hne h0
      (hcon B hB) hBl hU hUb hspan
    exact ⟨V, hV, hVd, fun c hc => h.hasRegularZeros_congr he ht (hw c) (hcon B hB) hAB.symm
      (H c hc)⟩
  choose! V hVo hVd hV using hone
  -- countably many solutions
  obtain ⟨D, hD, hDd⟩ := TopologicalSpace.exists_countable_dense (Fin n → ℝ)
  choose T hT hTs hTr using fun c => exists_countable_isRegularWithWeight (ht := ht) (hK₀ := hK₀)
    (hd := hd) (hτ := hτ) (hτG := hτG) (hδ := hδ) hE hτt hS hχ hA₀b (hC c) hrun
  have hres : ⋂ c ∈ D, ⋂ b ∈ T c, V b ∈ residual (Fin n → ℝ) :=
    (countable_bInter_mem hD).2 fun c _ => (countable_bInter_mem (hT c)).2 fun b hb =>
      residual_of_dense_open (hVo b (hTs c b hb)) (hVd b (hTs c b hb))
  filter_upwards [hres] with c hcV hcU A hA
  obtain ⟨c₁, hc₁, hc₁D⟩ := hDd.inter_open_nonempty _ (hU.inter (hVo A hA))
    ((hVd A hA).inter_open_nonempty U hU ⟨c, hcU⟩)
  obtain ⟨B, hB, hAB, hBl⟩ := hlim A hA
  have hr : HasRegularZeros e ρ q (C.path default) (w c₁) μ B :=
    h.hasRegularZeros_congr he ht (hw c₁) (hcon A hA) hAB (hV A hA c₁ ⟨hc₁.2, hc₁.1⟩)
  -- a translate of the solution has a point at which the conditions hold
  obtain ⟨z, y, hy, hz⟩ := h.exists_transportSum_eq_zero he ht (hw c₁) hA₀ hflat hc (fun y hy => by
    filter_upwards [hne y hy, eventually_all.2 fun k => h0 k y hy] with t ht ht0
    rwa [hsum, Finset.sum_eq_zero fun k _ => by rw [ht0, smul_zero], add_zero]) hB hBl
  obtain ⟨X, hX, hBX⟩ := hmove B hB z
  have hBz := h.isConnection_comp (hcon B hB) z
  have hXr : HasRegularZeros e ρ q (C.path default) (w c₁) μ X :=
    h.hasRegularZeros_congr he ht (hw c₁) hBz hBX (h.hasRegularZeros_comp hr z)
  have hX0 : transportSum q (C.path default) (w c₁) X y = 0 :=
    ((hw c₁).transportSum_eq_zero_iff ht he hBz hBX).2 hz
  have hmem : (X, fun _ : ι => y) ∈ insertionsNear he (0 : Perturbation (I := I) e q)
      (C.withWeight fun _ => w c₁) A₀ := by
    refine ⟨hX, fun i => Unique.eq_default i ▸ hdom y hy, funext fun i => ?_⟩
    rw [Unique.eq_default i]
    exact Prod.ext hX0 ((congrFun hplace y).trans (by rw [hy, sub_self]; rfl))
  obtain ⟨Y, hXY, hY⟩ := hreg c₁ hc₁.1 _ hmem (by
    have h1 := hXr 0 y hy
    simp only [h.zero] at h1
    exact h1 hX0)
  obtain ⟨b, hb, hYb⟩ := hTr c₁ Y _ hY
  have h1 := hV b (hTs c₁ b hb) c ⟨mem_iInter₂.1 (mem_iInter₂.1 hcV c₁ hc₁D) b hb, hcU⟩
  have h2 := h.hasRegularZeros_comp (h.hasRegularZeros_congr he ht (hw c) (hcon b (hTs c₁ b hb))
    ((hBX.trans hXY).trans hYb).symm h1) (-z)
  refine h.hasRegularZeros_congr he ht (hw c) (hcon B hB) hAB.symm ?_
  simpa only [h.move_neg] using h2

end FurtherProofs.PropertyP
