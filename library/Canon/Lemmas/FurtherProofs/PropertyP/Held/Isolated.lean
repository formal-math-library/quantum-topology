/-
Regular solutions with insertions are isolated.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Multiple
import Canon.Lemmas.FurtherProofs.PropertyP.Held.LocalSolution
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Separation

/-!
# Regular solutions with insertions are isolated

Let the linearised problems with a weight be invertible at two solutions of the equation of
anti-self-duality with insertions.  If these are close to each other, then they are equivalent.
Both have a solution near them for each small multiple of a perturbation on the ends, and this is
the same one.

## Main definition

* `FurtherProofs.PropertyP.IsRegularWithWeight`: regular solutions with insertions.

## Main result

* `FurtherProofs.PropertyP.IsRegularWithWeight.exists_isGaugeEquivalent`: they are isolated.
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
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G] {τ : M → ℝ} {δ : ℝ}
  {K₀ : ℝ≥0} {ι κ Φ : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup Φ] [NormedSpace ℂ Φ]
  (ht : IsTwist e q) (hK₀ : IsEmbedded he q K₀)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) (hτ : IsExhaustion e τ)
  (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) (hδ : 0 ≤ δ)

/-- **Regular solutions with insertions** of the equation without perturbation: the linearised
problem with the weight `exp (δ τ)` is invertible, and small multiples of the perturbation `P` are
small at this solution. -/
structure IsRegularWithWeight (P : Perturbation (I := I) e q) (C : Insertions e G ι κ Φ)
    (A₀ A : Fin 4 → M → ℍ[ℝ]) (x : ι → M) : Prop where
  mem : (A, x) ∈ insertionsNear he (0 : Perturbation (I := I) e q) C A₀
  exists_hasGap : ∃ K, HasGap (I := I) e q A K
  exists_isInvertible (hA : IsConnection I q A)
    (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)) :
    ∃ l, IsInsertionLinearization 0 C A x (deformationOperator ht hA hm) l ∧
      (weightedProblem l (C.derivPoints q A x) ht hA hm hτ hτG hδ).IsInvertible
  eventually_isSmallAt (hA : IsConnection I q A)
    (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)) {r : ℝ≥0} (hr : 0 < r) :
    ∀ᶠ c : ℝ in 𝓝[>] 0,
      (c • P).IsSmallAt δ ht hA hm hK₀ hd hτ hτG (2 * P.majorant.bound) r

namespace IsRegularWithWeight

variable {ht hK₀ hd hτ hτG hδ} {P : Perturbation (I := I) e q} {C : Insertions e G ι κ Φ}
  {A₀ A : Fin 4 → M → ℍ[ℝ]} {x : ι → M} [FiniteDimensional ℂ Φ] {χ : ℕ → M → ℝ} {S : ℝ≥0}
  (hE : finrank ℝ E = 4) (hτt : HasTranslations e τ) (hS : IsSobolevPiece I e univ S)
  (hχ : IsSlowCutoff e G χ) (hA₀ : ∃ K, ∀ i x, ‖A₀ i x‖ ≤ K) (hC : C.IsAdmissible P)
  (hrun : ∀ i k, ∀ y ∈ (C.path i k).source, ∀ s, (C.path i k).point (s, y) ∈ C.region i)
include hE hτt hS hχ hA₀ hC hrun

/-- Small multiples of the perturbation have one solution near a regular one. -/
private theorem exists_solution_smul
    (h : IsRegularWithWeight ht hK₀ hd hτ hτG hδ P C A₀ A x) :
    ∃ r : ℝ≥0, 0 < r ∧ ∀ η : ℝ≥0, 0 < η → ∀ᶠ c : ℝ in 𝓝[>] 0,
      ∃ (J : TwistedJets (twistForm q) imaginaryForms he) (w : M → FormSpace) (v : ι → ℍ[ℝ]),
        (IsSmoothJet J w ∧ ‖J‖ ≤ η ∧ ‖v‖ ≤ η ∧
          (A + components w, fun i => frameShift e (x i) (v i)) ∈ insertionsNear he (c • P) C A₀) ∧
        ∀ y ∈ insertionsNear he (c • P) C A₀, ∀ B, ∀ v' : ι → ℍ[ℝ], IsGaugeEquivalent e q y.1 B →
          ‖v'‖ ≤ r → (y.2 = fun i => frameShift e (x i) (v' i)) →
          eLpNorm (toForm (B - A)) 2 (frameVolume e) ≤ r →
          eLpNorm (toForm (B - A)) 4 (frameVolume e) ≤ r →
          IsGaugeEquivalent e q y.1 (A + components w) ∧
            y.2 = fun i => frameShift e (x i) (v i) := by
  have hA := h.mem.1.1.isConnection
  have hm : MemLp (deformationPotential he A) ∞ (frameVolume e) := by
    obtain ⟨N, hN⟩ := hτt.exists_structureFunction_le he (hτ.isCompact_le 1)
    obtain ⟨K, hK⟩ := h.mem.1.2.exists_norm_le_of_bounded hA₀
    exact memLp_top_deformationPotential (fun i => (hA i).1.continuous) hN hK
  obtain ⟨l, hl, hT⟩ := h.exists_isInvertible hA hm
  obtain ⟨r₀, hr₀, H⟩ := exists_insertion_of_weight ht hA hm hK₀ hd hτ hτG hδ hE hτt hS hχ hA₀
    hC.zero hrun h.mem h.exists_hasGap hl hT (2 * P.majorant.bound)
  obtain ⟨r, hr, -, H₀⟩ := H r₀ hr₀ le_rfl
  refine ⟨r, hr, fun η hη => ?_⟩
  obtain ⟨η', hη', hη'η, hη'r, hη'₀, hη'K⟩ : ∃ η' : ℝ≥0, 0 < η' ∧ η' ≤ η ∧ η' ≤ r ∧ η' ≤ r₀ ∧
      K₀ * η' ≤ r := by
    have hlim : ∀ {a : ℝ≥0} {f : ℝ≥0 → ℝ≥0}, 0 < a → Continuous f → f 0 = 0 →
        ∀ᶠ s in 𝓝[>] (0 : ℝ≥0), f s ≤ a := fun ha hf h0 =>
      ((hf.tendsto' 0 0 h0).eventually_le_const ha).filter_mono nhdsWithin_le_nhds
    have h0 : ∀ᶠ s : ℝ≥0 in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
    obtain ⟨η', h1, h2, h3, h4, h5⟩ := (h0.and ((hlim hη continuous_id rfl).and
      ((hlim hr continuous_id rfl).and ((hlim hr₀ continuous_id rfl).and
        (hlim hr (continuous_const.mul continuous_id) (mul_zero K₀)))))).exists
    exact ⟨η', h1, h2, h3, h4, h5⟩
  obtain ⟨ε, hε, -, H₁⟩ := H η' hη' hη'₀
  filter_upwards [h.eventually_isSmallAt hA hm hr, h.eventually_isSmallAt hA hm hε] with c hc₀ hc₁
  obtain ⟨-, J₀, w₀, v₀, -, hu⟩ := H₀ (c • P) (hC.smul c) hc₀
  obtain ⟨-, J, w, v, ⟨hw, hJ, hv, -, hmem⟩, -⟩ := H₁ (c • P) (hC.smul c) hc₁
  have h1 : toForm (A + components w - A) = w := by
    rw [add_sub_cancel_left]
    rfl
  have h2 : ‖J‖ₑ ≤ η' := by
    rw [enorm_eq_nnnorm]
    exact_mod_cast (hJ : (‖J‖₊ : ℝ) ≤ η')
  obtain ⟨h3, h4⟩ := hu _ hmem _ v (.refl _) (hv.trans hη'r) rfl
    (by rw [h1]; exact (hw.eLpNorm_two_le.trans h2).trans (by exact_mod_cast hη'r))
    (by
      rw [h1]
      refine (hw.eLpNorm_le hK₀).trans ((mul_le_mul_right h2 _).trans ?_)
      exact_mod_cast hη'K)
  refine ⟨J, w, v, ⟨hw, hJ.trans hη'η, hv.trans hη'η, hmem⟩, fun y hy B v' hB hv' hyv h2 h4' => ?_⟩
  obtain ⟨h5, h6⟩ := hu y hy B v' hB hv' hyv h2 h4'
  exact ⟨h5.trans h3.symm, h6.trans h4.symm⟩

/-- **Regular solutions with insertions are isolated.** -/
theorem exists_isGaugeEquivalent (h : IsRegularWithWeight ht hK₀ hd hτ hτG hδ P C A₀ A x) :
    ∃ r : ℝ≥0, 0 < r ∧ ∀ᶠ x' in 𝓝 x, ∀ A' B,
      IsRegularWithWeight ht hK₀ hd hτ hτG hδ P C A₀ A' x' → IsGaugeEquivalent e q A' B →
      eLpNorm (toForm (B - A)) 2 (frameVolume e) ≤ r →
      eLpNorm (toForm (B - A)) 4 (frameVolume e) ≤ r → IsGaugeEquivalent e q A' A ∧ x' = x := by
  obtain ⟨r, hr, H⟩ := h.exists_solution_smul hE hτt hS hχ hA₀ hC hrun
  have hx : ∀ᶠ x' in 𝓝 x, ∃ v : ι → ℍ[ℝ], ‖v‖ ≤ r ∧ x' = fun i => frameShift e (x i) (v i) := by
    have hr' := Metric.closedBall_mem_nhds (0 : ℍ[ℝ]) (NNReal.coe_pos.2 hr)
    have h1 : ∀ i, ∀ᶠ x' in 𝓝 x, ∃ ξ ∈ Metric.closedBall (0 : ℍ[ℝ]) r,
        frameShift e (x i) ξ = x' i := fun i => (continuous_apply i).continuousAt.eventually
      (eventually_exists_frameShift_eq he (x i) hr')
    filter_upwards [eventually_all.2 h1] with x' hx'
    choose v hv hvx using hx'
    exact ⟨v, (pi_norm_le_iff_of_nonneg r.2).2 fun i => mem_closedBall_zero_iff.1 (hv i),
      funext fun i => (hvx i).symm⟩
  refine ⟨r / 2, half_pos hr, ?_⟩
  filter_upwards [hx.eventually_nhds] with x' hx' A' B h' ⟨g, hg, hgB⟩ h2 h4
  subst hgB
  have hA := h.mem.1.1.isConnection
  have hA' := h'.mem.1.1.isConnection
  obtain ⟨r', hr', H'⟩ := h'.exists_solution_smul hE hτt hS hχ hA₀ hC hrun
  -- small radii
  have hlim : ∀ {a : ℝ≥0} {f : ℝ≥0 → ℝ≥0}, 0 < a → Continuous f → f 0 = 0 →
      ∀ᶠ s in 𝓝[>] (0 : ℝ≥0), f s ≤ a := fun ha hf h0 =>
    ((hf.tendsto' 0 0 h0).eventually_le_const ha).filter_mono nhdsWithin_le_nhds
  have hshift : ∀ᶠ η : ℝ≥0 in 𝓝[>] 0, ∀ v : ι → ℍ[ℝ], ‖v‖ ≤ η → ∃ v' : ι → ℍ[ℝ], ‖v'‖ ≤ r ∧
      (fun i => frameShift e (x' i) (v i)) = fun i => frameShift e (x i) (v' i) := by
    have h1 : Tendsto (fun (v : ι → ℍ[ℝ]) i => frameShift e (x' i) (v i)) (𝓝 0) (𝓝 x') :=
      tendsto_pi_nhds.2 fun i => by
        have h1 := eventually_contMDiffAt_frameShift (e := e) (x := x' i)
        have h3 := h1.self_of_nhds.continuousAt.tendsto.comp
          ((continuous_apply i).tendsto (0 : ι → ℍ[ℝ]))
        rwa [frameShift_zero] at h3
    obtain ⟨s, hs, hs'⟩ := Metric.eventually_nhds_iff_ball.1 (h1.eventually hx')
    have h2 : ∀ᶠ η : ℝ≥0 in 𝓝[>] 0, (η : ℝ) < s :=
      (((by fun_prop : Continuous fun η : ℝ≥0 => (η : ℝ)).tendsto' 0 0 rfl).eventually_lt_const
        hs).filter_mono nhdsWithin_le_nhds
    filter_upwards [h2] with η hη v hv
    exact hs' v (mem_ball_zero_iff.2 (hv.trans_lt hη))
  have h0 : ∀ᶠ s : ℝ≥0 in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  obtain ⟨η, hη, hsep, hηr, hηK, hηs⟩ := (h0.and
    ((eventually_isGaugeEquivalent (he := he) ht hA' hA x' x).and
      ((hlim (half_pos hr) continuous_id rfl).and ((hlim (half_pos hr)
        (continuous_const.mul continuous_id) (mul_zero K₀)).and hshift)))).exists
  obtain ⟨c, ⟨J, w, v, ⟨hw, hJ, hv, -⟩, hu⟩, J', w', v', ⟨hw', hJ', hv', hmem'⟩, -⟩ :=
    ((H η hη).and (H' η hη)).exists
  -- the solution near `A'` is close to `A`
  have hn : ‖J'‖ₑ ≤ η := by
    rw [enorm_eq_nnnorm]
    exact_mod_cast (hJ' : (‖J'‖₊ : ℝ) ≤ η)
  have hB := hA'.add hw'.isConnection
  have h5 : ∀ {p : ℝ≥0∞}, 1 ≤ p → eLpNorm w' p (frameVolume e) ≤ (r / 2 : ℝ≥0) →
      eLpNorm (toForm (gaugeTransform e g A' - A)) p (frameVolume e) ≤ (r / 2 : ℝ≥0) →
      eLpNorm (toForm (gaugeTransform e g (A' + components w') - A)) p (frameVolume e) ≤ r := by
    intro p hp h1 h2
    have h6 : toForm (gaugeTransform e g (A' + components w') - A) =
        toForm (gaugeTransform e g (A' + components w') - gaugeTransform e g A') +
          toForm (gaugeTransform e g A' - A) := by
      funext x
      ext i : 1
      exact (sub_add_sub_cancel _ _ _).symm
    have h7 : eLpNorm (toForm (gaugeTransform e g (A' + components w') - gaugeTransform e g A')) p
        (frameVolume e) = eLpNorm w' p (frameVolume e) := by
      refine eLpNorm_congr_norm_ae (ae_of_all _ fun x => ?_)
      rw [norm_toForm_gaugeTransform_sub hg.2.1, add_sub_cancel_left]
      rfl
    have h8 : (r : ℝ≥0∞) = (r / 2 : ℝ≥0) + (r / 2 : ℝ≥0) := by
      rw [← ENNReal.coe_add, add_halves]
    rw [h6, h8]
    refine (eLpNorm_add_le ?_ ?_ hp).trans (add_le_add (h7.trans_le h1) h2)
    · exact ((hB.gaugeTransform ht he hg).continuous_toForm_sub
        (hA'.gaugeTransform ht he hg)).aestronglyMeasurable
    · exact ((hA'.gaugeTransform ht he hg).continuous_toForm_sub hA).aestronglyMeasurable
  obtain ⟨v₁, hv₁, hx₁⟩ := hηs v' hv'
  obtain ⟨h6, h7⟩ := hu _ hmem' _ v₁ ⟨g, hg, rfl⟩ hv₁ hx₁
    (h5 one_le_two ((hw'.eLpNorm_two_le.trans hn).trans (by exact_mod_cast hηr)) h2)
    (h5 (by norm_num) ((hw'.eLpNorm_le hK₀).trans ((mul_le_mul_right hn _).trans
      (by exact_mod_cast hηK))) h4)
  exact hsep hw' hw hJ' hJ hv' hv h6 h7

end IsRegularWithWeight

end FurtherProofs.PropertyP
