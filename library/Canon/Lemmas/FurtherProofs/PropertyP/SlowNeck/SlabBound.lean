/-
Bounds for the deformation operator in the slabs of a product end.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.LocalGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductShift
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductTime
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.EndCoercive
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Operator

/-!
# Bounds in slabs

On a product end nothing changes with the time.  So a bound for the deformation operators of the
connections with little energy in the slab round one time holds in the slabs round all later times.

## Main definition

* `FurtherProofs.PropertyP.HasSlabBound he q τ δ Λ l η C t`: the bound in the slab round `t`.

## Main result

* `FurtherProofs.PropertyP.IsProductEnd.hasSlabBound_of_le`: later times.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ}

/-- The forms with support in the slab of width `l` round the time `t` are bounded by the
deformation operator with the weight `exp (δ τ)`, for all connections with little energy near the
slab. -/
def HasSlabBound (he : IsLocalFrameOn I E ∞ e univ) (q : G → ℍ[ℝ]) (τ : M → ℝ) (δ Λ l : ℝ)
    (η C : ℝ≥0) (t : ℝ) : Prop :=
  ∀ (A : Fin 4 → M → ℍ[ℝ]) (w : M → FormSpace), IsConnection I q A →
    (∀ x, |τ x - t| < l + 1 → ∀ i, ‖selfDualCurvature he A i x‖ ≤ Λ) →
    ∫⁻ x in {x | |τ x - t| < l + 1}, ENNReal.ofReal (energyDensity he A x) ∂frameVolume e ≤ η →
    ContMDiff I 𝓘(ℝ, FormSpace) ∞ w → tsupport w ⊆ {x | |τ x - t| ≤ l} →
    IsCarried (twistForm q) imaginaryForms w →
    eLpNorm w 2 (frameVolume e) ≤ C * eLpNorm (fun x => deformationAt he A w x +
      δ • symbolAt e deformationSymbol τ x (w x)) 2 (frameVolume e)

variable [BoundarylessManifold I M] [SigmaCompactSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction G N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {R : N → Matrix (Fin 4) (Fin 4) ℝ}
  {j : OpenPartialHomeomorph (ℝ × N) M}

/-- **Bounds for later times.** -/
theorem IsProductEnd.hasSlabBound_of_le (h : IsProductEnd G f e τ R j)
    (he : IsLocalFrameOn I E ∞ e univ) (hτ : ContMDiff I 𝓘(ℝ) ∞ τ)
    (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) {δ Λ l t₀ t : ℝ} {η C : ℝ≥0} (hl : l + 1 < t₀)
    (h₀ : HasSlabBound he q τ δ Λ l η C t₀) (ht₀ : t₀ ≤ t) : HasSlabBound he q τ δ Λ l η C t := by
  intro A w hA hF hE hw hwt hwG
  set μ := frameVolume e
  obtain ⟨s, hs⟩ : ∃ s, s = t - t₀ := ⟨_, rfl⟩
  obtain ⟨σ, hσ, hσs, hσj⟩ := h.exists_translation s
  have hs0 : 0 ≤ s := hs ▸ sub_nonneg.2 ht₀
  have hσ0 : ∀ {x}, 0 < τ x → x ∈ σ.source := fun {x} hx => (hσs x).2 ⟨hx, by linarith⟩
  have hσe : ∀ {x}, 0 < τ x → ∃ y, j (τ x, y) = x ∧ σ x = j (τ x + s, y) := fun {x} hx => by
    obtain ⟨y, hy⟩ := h.exists_eq hx
    refine ⟨y, hy, ?_⟩
    conv_lhs => rw [← hy]
    exact hσj (τ x, y) hx (by linarith)
  have hστ : ∀ {x}, 0 < τ x → τ (σ x) = τ x + s := fun {x} hx => by
    obtain ⟨y, -, hy⟩ := hσe hx
    rw [hy, h.height _ (by linarith)]
  have hσG : ∀ (g : G) {x}, 0 < τ x → σ (g • x) = g • σ x := fun g x hx => by
    obtain ⟨y, hy, hy'⟩ := hσe hx
    rw [hy', ← h.smul g _ y (by linarith), ← hσj (τ x, g • y) hx (by linarith), h.smul g _ y hx, hy]
  have hτc := hτ.continuous
  obtain ⟨a, ha⟩ : ∃ a, a = t₀ - (l + 1) := ⟨_, rfl⟩
  have ha0 : 0 < a := ha ▸ sub_pos.2 hl
  -- the slabs
  set S₀ : Set M := {x | |τ x - t₀| < l + 1}
  set S : Set M := {x | |τ x - t| < l + 1}
  have hSm : MeasurableSet S := (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have hS₀m : MeasurableSet S₀ := (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have hS₀ : ∀ {x}, x ∈ S₀ → a < τ x := fun {x} hx => by
    have h1 : |τ x - t₀| < l + 1 := hx
    linarith [(abs_lt.1 h1).1]
  have hτt : ∀ {x}, 0 < τ x → τ (σ x) - t = τ x - t₀ := fun {x} hx => by
    rw [hστ hx, hs]
    ring
  have hSσ : σ ⁻¹' S ∩ σ.source = S₀ := by
    ext x
    refine ⟨fun ⟨hx, hx'⟩ => ?_, fun hx => ?_⟩
    · show |τ x - t₀| < l + 1
      rwa [← hτt ((hσs x).1 hx').1]
    · have h0 := ha0.trans (hS₀ hx)
      refine ⟨?_, hσ0 h0⟩
      show |τ (σ x) - t| < l + 1
      rwa [hτt h0]
  have hSt : S ⊆ σ.target := fun y hy => by
    have h1 : |τ y - t| < l + 1 := hy
    replace h1 := (abs_lt.1 h1).1
    obtain ⟨z, hz⟩ := h.exists_eq (x := y) (by linarith)
    have h2 := hσj (τ y - s, z) (by linarith) (by linarith)
    rw [sub_add_cancel, hz] at h2
    rw [← h2]
    exact σ.map_source (hσ0 (by rw [h.height _ (by linarith)]; linarith))
  have hσm : AEMeasurable σ (μ.restrict S₀) :=
    (hσ.aemeasurable μ).mono_measure (Measure.restrict_mono (hSσ ▸ inter_subset_right) le_rfl)
  have hμ : (μ.restrict S₀).map σ = μ.restrict S := by
    rw [← hSσ, ← Measure.restrict_restrict' σ.open_source.measurableSet,
      ← Measure.restrict_map_of_aemeasurable (hσ.aemeasurable μ) hSm, hσ.map_restrict,
      Measure.restrict_restrict hSm, inter_eq_left.2 hSt]
  have hnorm : ∀ {v v' : M → FormSpace}, Continuous v → (∀ x ∉ S, v x = 0) →
      (∀ x ∉ S₀, v' x = 0) → (∀ x ∈ S₀, v' x = v (σ x)) → eLpNorm v' 2 μ = eLpNorm v 2 μ :=
    fun {v v'} hv h1 h2 h3 => by
    rw [← eLpNorm_restrict_eq_of_support_subset (s := S) fun x hx => by_contra fun h => hx (h1 x h),
      ← eLpNorm_restrict_eq_of_support_subset (s := S₀) fun x hx => by_contra fun h => hx (h2 x h),
      ← hμ, eLpNorm_map_measure hv.aestronglyMeasurable hσm]
    exact eLpNorm_congr_ae ((ae_restrict_iff' hS₀m).2 (ae_of_all _ h3))
  -- the translates
  obtain ⟨χ, hχ, hχ1, hχ0, hχG⟩ : ∃ χ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ χ ∧ (∀ x, a < τ x → χ x = 1) ∧
      (∀ x, τ x < a / 2 → χ x = 0) ∧ ∀ (g : G) x, χ (g • x) = χ x := by
    refine ⟨fun x => Real.smoothTransition (2 * τ x / a - 1), ?_, fun x hx => ?_, fun x hx => ?_,
      fun g x => by simp only [hτG]⟩
    · exact (Real.smoothTransition.contDiff.comp
        (by fun_prop : ContDiff ℝ ∞ fun r : ℝ => 2 * r / a - 1)).contMDiff.comp hτ
    · refine Real.smoothTransition.one_of_one_le ?_
      rw [le_sub_iff_add_le, le_div_iff₀ ha0]
      linarith
    · refine Real.smoothTransition.zero_of_nonpos ?_
      rw [sub_nonpos, div_le_one ha0]
      linarith
  have hext : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {v : M → V},
      ContMDiff I 𝓘(ℝ, V) ∞ v → ContMDiff I 𝓘(ℝ, V) ∞ fun x => χ x • v (σ x) :=
    fun {V} _ _ {v} hv x => by
    rcases lt_or_ge (τ x) (a / 2) with hx | hx
    · refine (contMDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt hτc continuous_const).mem_nhds hx] with y hy
      rw [hχ0 y hy, zero_smul]
    · exact (hχ x).smul (hv.contMDiffAt.comp x (hσ.contMDiffOn.contMDiffAt
        (σ.open_source.mem_nhds (hσ0 (by linarith)))))
  have hd : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {v : M → V} {x : M},
      ContMDiff I 𝓘(ℝ, V) ∞ v → x ∈ S₀ → ∀ i,
        frameDeriv e i (fun x => χ x • v (σ x)) x = frameDeriv e i v (σ x) :=
    fun {V} _ _ {v} {x} hv hx i => by
    have h1 : (fun x => χ x • v (σ x)) =ᶠ[𝓝 x] v ∘ σ := by
      filter_upwards [(isOpen_lt continuous_const hτc).mem_nhds (hS₀ hx)] with y hy
      rw [hχ1 y hy, one_smul]
      rfl
    rw [← hσ.frameDeriv_comp (hσ0 (ha0.trans (hS₀ hx))) i (hv.mdifferentiableAt (by simp))]
    unfold frameDeriv
    rw [h1.mfderiv_eq]
    rfl
  set B : Fin 4 → M → ℍ[ℝ] := fun i x => χ x • A i (σ x)
  set v : M → FormSpace := fun x => χ x • w (σ x)
  have hS₀0 : ∀ {x}, x ∈ S₀ → x ∈ σ.source := fun hx => hσ0 (ha0.trans (hS₀ hx))
  have hB1 : ∀ x ∈ S₀, ∀ i, B i x = A i (σ x) := fun x hx i => by
    show χ x • A i (σ x) = A i (σ x)
    rw [hχ1 x (hS₀ hx), one_smul]
  have hv1 : ∀ x ∈ S₀, v x = w (σ x) := fun x hx => by
    show χ x • w (σ x) = w (σ x)
    rw [hχ1 x (hS₀ hx), one_smul]
  have hcurv : ∀ x ∈ S₀, ∀ i k, curvature he B i k x = curvature he A i k (σ x) :=
    fun x hx i k => by
    have h1 : ∀ m n, frameDeriv e m (B n) x = frameDeriv e m (A n) (σ x) := fun m n =>
      hd (hA n).1 hx m
    simp only [curvature, extDeriv, h1, hB1 x hx,
      hσ.structureFunction_eq (he := he) (he' := he) (hS₀0 hx)]
  have hτd : ∀ x ∈ S₀, ∀ i, frameDeriv e i τ (σ x) = frameDeriv e i τ x := fun x hx i => by
    have h1 : τ ∘ σ =ᶠ[𝓝 x] fun x => τ x + s := by
      filter_upwards [(isOpen_lt continuous_const hτc).mem_nhds (hS₀ hx)] with y hy
      exact hστ (ha0.trans hy)
    have h2 := frameDeriv_fun_add e i (hτ.mdifferentiableAt (by simp) (x := x))
      (mdifferentiableAt_const (c := s))
    rw [frameDeriv_fun_const, add_zero] at h2
    rw [← hσ.frameDeriv_comp (hS₀0 hx) i (hτ.mdifferentiableAt (by simp)), ← h2]
    unfold frameDeriv
    rw [h1.mfderiv_eq]
    rfl
  have hvt : tsupport v ⊆ {x | |τ x - t₀| ≤ l} := by
    refine closure_minimal (fun x hx => ?_) (isClosed_le (by fun_prop) continuous_const)
    have h1 : 0 < τ x := by
      by_contra h1
      exact hx (by simp only [v, hχ0 x (by linarith), zero_smul])
    have h2 : σ x ∈ tsupport w := subset_tsupport w fun h2 => hx (by simp only [v, h2, smul_zero])
    have h3 : |τ (σ x) - t| ≤ l := hwt h2
    rwa [hτt h1] at h3
  have hzero : ∀ (A : Fin 4 → M → ℍ[ℝ]) {w : M → FormSpace} {x : M}, x ∉ tsupport w →
      deformationAt he A w x + δ • symbolAt e deformationSymbol τ x (w x) = 0 :=
    fun A {w} {x} hx => by
    simp [deformationAt, frameDeriv_eq_zero_of_notMem_tsupport _ _ hx,
      image_eq_zero_of_notMem_tsupport hx]
  have hwS : ∀ x ∉ S, x ∉ tsupport w := fun x hx h1 => hx ((hwt h1).trans_lt (lt_add_one l))
  have hvS : ∀ x ∉ S₀, x ∉ tsupport v := fun x hx h1 => hx ((hvt h1).trans_lt (lt_add_one l))
  have h1 := h₀ B v (fun i => ⟨hext (hA i).1, fun x => ?_, fun g x => ?_⟩) (fun x hx i => ?_) ?_
    (hext hw) hvt ⟨fun x => ?_, fun g x => ?_⟩
  · rw [hnorm hw.continuous (fun x hx => image_eq_zero_of_notMem_tsupport (hwS x hx))
      (fun x hx => image_eq_zero_of_notMem_tsupport (hvS x hx)) hv1, hnorm (v := fun x =>
        deformationAt he A w x + δ • symbolAt e deformationSymbol τ x (w x)) ?_
        (fun x hx => hzero A (hwS x hx)) (fun x hx => hzero B (hvS x hx)) fun x hx => ?_] at h1
    · exact h1
    · have h2 : Continuous (symbolAt e deformationSymbol τ) := continuous_finsetSum _ fun i _ =>
        (contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn i)) hτ).continuous.smul
          continuous_const
      exact (continuous_deformationAt (fun i => (hA i).1.continuous) hw).1.add
        ((h2.clm_apply hw.continuous).const_smul δ)
    · have h2 : ∀ k, frameDeriv e k v x = frameDeriv e k w (σ x) := hd hw hx
      simp only [deformationAt, symbolAt, h2, hv1 x hx, hτd x hx,
        deformationPotential_comp (he := he) (he' := he) hσ (hS₀0 hx) fun i => (hB1 x hx i).symm]
  · simp [B, (hA i).2.1]
  · show χ (g • x) • A i (σ (g • x)) = q g * χ x • A i (σ x) * (q g)⁻¹
    rcases lt_or_ge 0 (τ x) with hx | hx
    · rw [hχG, hσG g hx, (hA i).2.2, mul_smul_comm, smul_mul_assoc]
    · simp [hχG, hχ0 x (by linarith)]
  · have h2 := hF (σ x) (by rw [hτt (ha0.trans (hS₀ hx))]; exact hx) i
    simpa only [selfDualCurvature, selfDual, hcurv x hx] using h2
  · refine le_trans (le_of_eq ?_) hE
    rw [← hμ, lintegral_map' (hA.continuous_energyDensity.measurable.ennreal_ofReal.aemeasurable)
      hσm]
    refine setLIntegral_congr_fun hS₀m fun x hx => ?_
    simp only [energyDensity, hcurv x hx]
  · exact imaginaryForms.smul_mem _ (hwG.mem _)
  · show χ (g • x) • w (σ (g • x)) = twistForm q g (χ x • w (σ x))
    rcases lt_or_ge 0 (τ x) with hx | hx
    · rw [hχG, hσG g hx, hwG.smul, map_smul]
    · simp [hχG, hχ0 x (by linarith)]

end FurtherProofs.PropertyP
