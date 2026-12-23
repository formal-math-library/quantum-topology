/-
Limits of approximate solutions of the perturbed equation of anti-self-duality with bounded energy.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.CutLimit
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.FillFamily
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.NoConcentration
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.QuietPart
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.ShrinkingNeighbourhoods
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Volume

/-!
# Bubbling

A family of connections with bounded energy is considered along an ultrafilter. It solves the
perturbed equation of anti-self-duality approximately where its energy does not concentrate. Then
its energy concentrates at finitely many points, and after the connections are cut off near these
points and far out on the ends they converge to a solution modulo gauge transformations.

## Main definitions

* `FurtherProofs.PropertyP.IsApproximateSolution he P τ ε l A`: the family `A` along `l`.
* `FurtherProofs.PropertyP.IsBubbleLimit he P τ 𝓑 ε l A S B`: the set `S` and the limit `B`.

## Main results

* `FurtherProofs.PropertyP.HasQuietEnds.exists_isBubbleLimit`: **bubbling**.
* `FurtherProofs.PropertyP.HasQuietEnds.exists_isClose_or_isBubbleLimit`: the connections
  converge, or they lose energy.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E₄ H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E₄ ∞ e univ}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {P : Perturbation (I := I) e q}
  {τ : M → ℝ} {𝓑 : Set (Fin 4 → M → ℍ[ℝ])}

/-- The connections of the family `A` have bounded energy and solve the perturbed equation of
anti-self-duality better and better near all points where no energy more than `ε` concentrates. Far
out they solve it on every bounded part of the ends after some index. -/
structure IsApproximateSolution (he : IsLocalFrameOn I E₄ ∞ e univ)
    (P : Perturbation (I := I) e q) (τ : M → ℝ) (ε : ℝ) {κ : Type*} (l : Filter κ)
    (A : κ → Fin 4 → M → ℍ[ℝ]) : Prop where
  isConnection (n : κ) : IsConnection I q (A n)
  exists_energy_le : ∃ C : ℝ≥0, ∀ᶠ n in l,
    ∫⁻ x, ENNReal.ofReal (energyDensity he (A n) x) ∂frameVolume e ≤ C
  exists_norm_le (x : M) : ∃ Λ : ℝ, ∃ V ∈ 𝓝 x, ∀ᶠ n in l, ∀ y ∈ V, ∀ i,
    ‖selfDualCurvature he (A n) i y‖ ≤ Λ + ε * √(energyDensity he (A n) y)
  exists_forall : ∃ Λ : ℝ, ∀ x, (∃ V ∈ 𝓝 x, ∀ᶠ n in l,
      ∫⁻ y in V, ENNReal.ofReal (energyDensity he (A n) y) ∂frameVolume e ≤ ENNReal.ofReal ε) →
    ∃ V ∈ 𝓝 x, (∀ᶠ n in l, ∀ y ∈ V, ∀ i, ‖selfDualCurvature he (A n) i y‖ ≤ Λ) ∧
      ∀ p ∈ ({2, 12 / 5} : Set ℝ≥0∞), Tendsto (fun n => eLpNorm
        (selfDualForm (selfDualCurvature he (A n) + P.toFun (A n))) p
        ((frameVolume e).restrict V)) l (𝓝 0)
  exists_eq : ∃ t₀ : ℝ, ∀ t : ℝ, ∀ᶠ n in l, ∀ x, t₀ < τ x → τ x < t → ∀ i,
    selfDualCurvature he (A n) i x + P.toFun (A n) i x = 0

/-- The energy of the connections `A n` concentrates at the points of `S`, more than `ε` at each.
The connections converge to the solution `B` modulo gauge transformations, after they are cut off
near these points and far out on the ends. -/
structure IsBubbleLimit (he : IsLocalFrameOn I E₄ ∞ e univ) (P : Perturbation (I := I) e q)
    (τ : M → ℝ) (𝓑 : Set (Fin 4 → M → ℍ[ℝ])) (ε : ℝ) {κ : Type*} (l : Filter κ)
    (A : κ → Fin 4 → M → ℍ[ℝ]) (S : Set M) (B : Fin 4 → M → ℍ[ℝ]) : Prop where
  finite : S.Finite
  lt_lintegral : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ᶠ n in l, ENNReal.ofReal ε <
    ∫⁻ y in V, ENNReal.ofReal (energyDensity he (A n) y) ∂frameVolume e
  exists_lintegral_le : ∀ x ∉ S, ∀ δ > 0, ∃ V ∈ 𝓝 x, ∀ᶠ n in l,
    ∫⁻ y in V, ENNReal.ofReal (energyDensity he (A n) y) ∂frameVolume e ≤ ENNReal.ofReal δ
  isSolution : IsSolution he P B
  exists_norm_le : ∃ K : ℝ, ∀ i x, ‖B i x‖ ≤ K
  exists_hasGap : ∃ C, HasGap (I := I) e q B C
  exists_isCutNear : ∃ t : ℝ≥0 → ℝ, ∀ δ : ℝ≥0∞, 0 < δ → ∀ W ∈ 𝓝ˢ S, ∀ c : ℝ, ∃ K Z,
    IsCompact K ∧ IsCompact (interior Z)ᶜ ∧ S ⊆ interior Z ∧ Z ⊆ W ∪ {x | c ≤ τ x} ∧
      ∀ᶠ n in l, ∃ A', IsCutNear he P (A n) A' B Z K δ ∧
        ∀ r : ℝ≥0, δ ≤ r → IsQuiet he q τ 𝓑 A' (t r) r

/-- **The error of the equation** tends to zero if no energy concentrates and the equation holds far
out. -/
theorem IsApproximateSolution.tendsto_eLpNorm {ε : ℝ} {κ : Type*} {l : Filter κ}
    {A : κ → Fin 4 → M → ℍ[ℝ]} (h : IsApproximateSolution he P τ ε l A) (hτ : IsExhaustion e τ)
    {t : ℝ} (ht : ∀ᶠ n in l, ∀ x, t < τ x → ∀ i,
      selfDualCurvature he (A n) i x + P.toFun (A n) i x = 0)
    (hsmall : ∀ x, ∃ V ∈ 𝓝 x, ∀ᶠ n in l, ∫⁻ y in V, ENNReal.ofReal (energyDensity he (A n) y)
      ∂frameVolume e ≤ ENNReal.ofReal ε) (p : ℝ≥0∞) (hp : p ∈ ({2, 12 / 5} : Set ℝ≥0∞)) :
    Tendsto (fun n => eLpNorm (selfDualForm (selfDualCurvature he (A n) + P.toFun (A n))) p
      (frameVolume e)) l (𝓝 0) := by
  obtain ⟨Λ, hΛ⟩ := h.exists_forall
  have hp1 := one_le_and_ne_top hp
  have h1 := tendsto_eLpNorm_restrict hp1.1 hp1.2 (hτ.isCompact_le t) fun x _ =>
    (hΛ x (hsmall x)).imp fun V h => ⟨h.1, h.2.2 p hp⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ => zero_le) (ht.mono fun n hn => ?_)
  have hU : {x | t < τ x} ∪ {x | τ x ≤ t} = univ := eq_univ_of_forall fun x => lt_or_ge t (τ x)
  have h3 := eLpNorm_restrict_union_le (μ := frameVolume e) hp1.1 hp1.2
    (selfDualForm (selfDualCurvature he (A n) + P.toFun (A n))) {x | t < τ x} {x | τ x ≤ t}
  rw [hU, Measure.restrict_univ] at h3
  refine h3.trans_eq ?_
  have h2 : ∀ x, t < τ x →
      selfDualForm (selfDualCurvature he (A n) + P.toFun (A n)) x = 0 := fun x hx => by
    ext i : 1
    exact Fin.cases rfl (hn x hx) i
  rw [eLpNorm_congr_ae (g := 0) (ae_restrict_of_forall_mem
    (isOpen_lt continuous_const hτ.contMDiff.continuous).measurableSet h2), eLpNorm_zero,
    zero_add]

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [Fintype G]

/-- **Bubbling.** -/
theorem HasQuietEnds.exists_isBubbleLimit (hQ : HasQuietEnds he P τ 𝓑) (ht : IsTwist e q)
    {χ : ℕ → M → ℝ} (hχ : IsSlowCutoff e G χ) (hτ : IsExhaustion e τ)
    (hτG : ∀ (g : G) x, τ (g • x) = τ x) {N₀ : ℝ}
    (hN₀ : ∀ x i j k, |structureFunction he i j k x| ≤ N₀) {C₁ : ℝ≥0}
    (hC₁ : IsSobolevPiece I e univ C₁) (hx : ∀ x : M, HasOuterExtension I q x) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε₀ ∈ Ioc 0 ε₁, ∀ {κ : Type*} {l : Ultrafilter κ}
      {A : κ → Fin 4 → M → ℍ[ℝ]}, IsApproximateSolution he P τ ε₀ l A →
        ∃ S B, IsBubbleLimit he P τ 𝓑 ε₀ l A S B := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have hτc := hτ.contMDiff.continuous
  obtain ⟨ε₁, hε₁, hNC⟩ := exists_forall_energy_le I
  refine ⟨ε₁, hε₁, fun ε₀ ⟨hε₀', hε₀⟩ {κ l A} h => ?_⟩
  have hA := h.isConnection
  obtain ⟨C, hC⟩ := h.exists_energy_le
  set μ : κ → Measure M := fun n =>
    (frameVolume e).withDensity fun y => ENNReal.ofReal (energyDensity he (A n) y) with hμ
  have hμC : ∀ᶠ n in l, μ n univ ≤ C := by simpa [hμ] using hC
  have hμm : ∀ n, Measurable fun y => ENNReal.ofReal (energyDensity he (A n) y) := fun n =>
    ((hA n).continuous_energyDensity (he := he)).measurable.ennreal_ofReal
  -- the points at which the energy concentrates
  set S : Set M := {x | ∀ V ∈ 𝓝 x, ¬ ∀ᶠ n in l, μ n V ≤ ENNReal.ofReal ε₀} with hSdef
  have hS : S.Finite := finite_concentration hμC (ENNReal.ofReal_pos.2 hε₀')
  have hSx : ∀ x, x ∈ S ↔ ∀ V ∈ 𝓝 x, ∀ᶠ n in l, ENNReal.ofReal ε₀ <
      ∫⁻ y in V, ENNReal.ofReal (energyDensity he (A n) y) ∂frameVolume e := by
    refine fun x => ⟨fun h V hV => ?_, fun h V hV hn => ?_⟩
    · refine (Ultrafilter.eventually_not.2 (h _ (interior_mem_nhds.2 hV))).mono fun n hn => ?_
      refine (not_le.1 hn).trans_le ?_
      rw [hμ, withDensity_apply _ isOpen_interior.measurableSet]
      exact lintegral_mono_set interior_subset
    · obtain ⟨n, hn, hn'⟩ := (hn.and (h V hV)).exists
      exact hn'.not_ge ((withDensity_apply_le _ _).trans hn)
  have hSG : ∀ g : G, ∀ x ∈ S, g • x ∈ S := by
    refine fun g x hx => (hSx _).2 fun V hV => ?_
    have h1 := (ht.contMDiff_smul g).continuous
    filter_upwards [(hSx x).1 hx _ (h1.continuousAt.preimage_mem_nhds (interior_mem_nhds.2 hV))]
      with n hn
    refine hn.trans_le (le_trans (le_of_eq ?_) (lintegral_mono_set interior_subset))
    rw [← (ht.measurePreserving g).setLIntegral_comp_preimage isOpen_interior.measurableSet (hμm n)]
    simp only [(hA n).energyDensity_smul ht]
  have hann : ∀ x, ∀ ε > 0, ∃ V ∈ 𝓝 x, ∀ W ∈ 𝓝 x, ∀ᶠ n in l,
      ∫⁻ y in V \ W, ENNReal.ofReal (energyDensity he (A n) y) ∂frameVolume e ≤
        ENNReal.ofReal ε := fun x ε hε => by
    obtain ⟨V, hV, hVn⟩ := exists_nhds_forall_measure_sdiff_le hμC x (ENNReal.ofReal_pos.2 hε)
    exact ⟨V, hV, fun W hW => (hVn W hW).mono fun n hn => (withDensity_apply_le _ _).trans hn⟩
  have hF (x) : ∃ Λ : ℝ, ∃ V ∈ 𝓝 x, ∀ᶠ n in l, ∀ y ∈ V, ∀ i,
      ‖selfDualCurvature he (A n) i y‖ ≤ Λ + ε₁ * √(energyDensity he (A n) y) := by
    obtain ⟨Λ, V, hV, hVn⟩ := h.exists_norm_le x
    exact ⟨Λ, V, hV, hVn.mono fun n hn y hy i => (hn y hy i).trans (by gcongr)⟩
  have hsmall : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∀ᶠ n in l,
      ∫⁻ y in V, ENNReal.ofReal (energyDensity he (A n) y) ∂frameVolume e ≤ ENNReal.ofReal ε₀ := by
    intro x hx
    obtain ⟨V, hV⟩ := not_forall.1 (show ¬ ∀ V, V ∈ 𝓝 x → ¬ _ from hx)
    obtain ⟨hV, hVn⟩ := Classical.not_imp.1 hV
    exact ⟨V, hV, (not_not.1 hVn).mono fun n hn => (withDensity_apply_le _ _).trans hn⟩
  obtain ⟨Λ, hΛ⟩ := h.exists_forall
  have hE : ∀ x ∉ S, ∀ ε > 0, ∃ V ∈ 𝓝 x, ∀ᶠ n in l,
      ∫⁻ y in V, ENNReal.ofReal (energyDensity he (A n) y) ∂frameVolume e ≤ ENNReal.ofReal ε :=
    fun x hx => hNC he hA ((hsmall x hx).imp fun V h => ⟨h.1, h.2.mono fun n hn =>
      hn.trans (ENNReal.ofReal_le_ofReal hε₀)⟩) (hF x)
  -- the times
  obtain ⟨b, hb⟩ := (hS.image τ).bddAbove
  obtain ⟨R', hbR', hR'⟩ := hQ.exists_forall_isCut hτc (b + 1)
  obtain ⟨t₁, ht₁⟩ := h.exists_eq
  obtain ⟨ε₂, hε₂, T, hT⟩ := hQ.exists_isCut
  obtain ⟨k₀, hk₀⟩ := exists_forall_measure_sdiff_le hμC (S := fun k : ℕ => {x | (k : ℝ) < τ x})
    (fun i j hij x (hx : (j : ℝ) < τ x) => show (i : ℝ) < τ x from (Nat.cast_le.2 hij).trans_lt hx)
    (fun k => (isOpen_lt continuous_const hτc).measurableSet) (ENNReal.coe_pos.2 hε₂)
  set t₀ : ℝ := max k₀ (max t₁ R')
  -- the sets on which the connections are changed
  obtain ⟨W, hWS, hWV, hWx⟩ := exists_seq_nhdsSet hS
  set η : ℕ → ℝ≥0 := fun m => (1 / 2) ^ m
  have hη0 : ∀ m, 0 < η m := fun m => by positivity
  have hη : Tendsto (fun m => 2 * η m) atTop (𝓝 0) := by
    have h1 := (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 / 2)
      (by rw [← NNReal.coe_lt_coe]; norm_num)).const_mul 2
    rwa [mul_zero] at h1
  set c : ℕ → ℝ := fun m => max (t₀ + T (η m)) m
  choose Z hSZ hZW hZ using fun m => exists_isCut_of_finite (l := l) (η := η m)
    (W := W m ∩ {x | τ x < b + 1}) he P ht hA hS hSG (fun x _ => hx x) (fun x _ => hann x)
    (fun x hx => (hΛ x (hsmall x hx)).imp fun V h => ⟨h.1, h.2.1⟩) (ENNReal.coe_pos.2 (hη0 m))
    (inter_mem (hWS m) ((isOpen_lt hτc continuous_const).mem_nhdsSet.2 fun x hx =>
      (hb (mem_image_of_mem τ hx)).trans_lt (lt_add_one b)))
  have hcut : ∀ m, ∀ᶠ n in l, ∃ A', IsCut he P (A n) A' (Z m ∪ {x | c m ≤ τ x}) ↑(2 * η m) ∧
      (∀ δ, 2 * η m ≤ δ → IsQuiet he q τ 𝓑 A' (t₀ + T δ) δ) ∧
      ∃ R, ∀ x, R < τ x → ∀ i, selfDualCurvature he A' i x + P.toFun A' i x = 0 := by
    intro m
    obtain ⟨k, hk⟩ := exists_nat_ge (c m + T (η m))
    filter_upwards [hZ m, hk₀ k, ht₁ (c m + T (η m))] with n ⟨A', hA'⟩ hn hn'
    have hZt : ∀ x ∈ Z m, τ x ≤ b + 1 := fun x hx => (hZW m hx).2.le
    have h1 : ∀ x, t₀ < τ x → (k₀ : ℝ) < τ x ∧ t₁ < τ x ∧ R' < τ x := fun x hx =>
      ⟨(le_max_left _ _).trans_lt hx, ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hx,
        ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hx⟩
    obtain ⟨A'', h2, h3, h4⟩ := hT (η m) (hη0 m) A' t₀ (c m) hA'.isConnection
      (le_max_of_le_left (Nat.cast_nonneg _)) (le_max_left _ _)
      (fun x hx hx' i => hR' (A n) A' (Z m) _ (hA n) hA' hZt x (h1 x hx).2.2 i
        (hn' x (h1 x hx).2.1 hx' i)) (by
        refine le_trans (setLIntegral_mono (hμm n) fun x hx => ?_) ((lintegral_mono_set
          fun x hx => ?_).trans ((withDensity_apply_le _ _).trans hn))
        · rw [hA'.energyDensity_eq (hA n) fun hxZ =>
            ((hZt x hxZ).trans hbR').not_gt (h1 x hx.1).2.2]
        · exact ⟨(h1 x hx.1).1, fun hxk => (hx.2.trans_le hk).not_gt hxk⟩)
    refine ⟨A'', (hA'.trans h2 ht.ne_zero).mono (le_of_eq ?_), fun δ hδ => h3 δ (le_trans ?_ hδ),
      h4⟩
    · push_cast
      rw [two_mul]
    · rw [two_mul]
      exact le_self_add
  have hZ' : ∀ m, interior (Z m) ⊆ interior (Z m ∪ {x | c m ≤ τ x}) := fun m =>
    interior_mono subset_union_left
  have hZc : ∀ m, IsCompact (interior (Z m ∪ {x | c m ≤ τ x}))ᶜ := fun m => by
    refine (hτ.isCompact_le (c m)).of_isClosed_subset isOpen_interior.isClosed_compl fun x hx => ?_
    refine le_of_not_gt fun (h : c m < τ x) => ?_
    have h1 : {y | c m < τ y} ⊆ Z m ∪ {x | c m ≤ τ x} := fun y (hy : c m < τ y) => .inr hy.le
    exact hx (interior_maximal h1 (isOpen_lt continuous_const hτc) h)
  obtain ⟨B, hB, hBb, hBg, hBc⟩ := hQ.exists_isCutNear ht hχ hτ hτG hN₀ hC₁ hA hC hS hE
    (fun x hx => hΛ x (hsmall x hx)) hZc (fun m => (hSZ m).trans (hZ' m)) (fun x hx => by
      obtain ⟨V, hV, hVm⟩ := hWx x hx
      refine ⟨V ∩ {y | τ y < τ x + 1}, inter_mem hV ((isOpen_lt hτc continuous_const).mem_nhds
        (lt_add_one (τ x))), ?_⟩
      filter_upwards [hVm, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (τ x + 1)]
        with m hm hm'
      refine disjoint_left.2 fun y hy hy' => hy'.elim (fun h => ?_) fun h => ?_
      · exact disjoint_left.1 hm hy.1 (hZW m h).1
      · exact (hy.2.trans_le (hm'.trans (le_max_right _ _))).not_ge h) hη hcut
  refine ⟨S, B, hS, fun x => (hSx x).1, hE, hB, hBb, hBg, fun δ => t₀ + T δ,
    fun ε hε V hV c₀ => ?_⟩
  obtain ⟨K, hK, hKm⟩ := hBc ε hε
  obtain ⟨m, hm, hm1, hm2⟩ := (hKm.and_eventually ((hWV V hV).and
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop c₀))).exists
  exact ⟨K, _, hK, hZc m, (hSZ m).trans (hZ' m), union_subset_union
    ((hZW m).trans (inter_subset_left.trans hm1)) fun x hx =>
      (hm2.trans (le_max_right _ _)).trans hx, hm⟩

/-- **Convergence without bubbles**: little energy is left near every point and far out. -/
theorem HasQuietEnds.exists_isClose (hQ : HasQuietEnds he P τ 𝓑) (ht : IsTwist e q)
    {χ : ℕ → M → ℝ} (hχ : IsSlowCutoff e G χ) (hτ : IsExhaustion e τ)
    (hτG : ∀ (g : G) x, τ (g • x) = τ x) {N₀ : ℝ}
    (hN₀ : ∀ x i j k, |structureFunction he i j k x| ≤ N₀) {C₁ : ℝ≥0}
    (hC₁ : IsSobolevPiece I e univ C₁) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε₀ ∈ Ioc 0 ε₁, ∀ {κ : Type*} {l : Ultrafilter κ}
      {A : κ → Fin 4 → M → ℍ[ℝ]}, IsApproximateSolution he P τ ε₀ l A →
        (∃ t : ℝ, ∀ᶠ n in l, ∀ x, t < τ x → ∀ i,
          selfDualCurvature he (A n) i x + P.toFun (A n) i x = 0) →
        (∀ x, ∃ V ∈ 𝓝 x, ∀ᶠ n in l, ∫⁻ y in V, ENNReal.ofReal (energyDensity he (A n) y)
          ∂frameVolume e ≤ ENNReal.ofReal ε₀) →
        (∃ t : ℝ, ∀ᶠ n in l, ∫⁻ y in {x | t < τ x}, ENNReal.ofReal (energyDensity he (A n) y)
          ∂frameVolume e ≤ ENNReal.ofReal ε₀) →
        ∃ B, IsSolution he P B ∧ (∃ K : ℝ, ∀ i x, ‖B i x‖ ≤ K) ∧ (∃ C, HasGap (I := I) e q B C) ∧
          ∀ ε : ℝ≥0∞, 0 < ε → ∃ K, IsCompact K ∧ ∀ᶠ n in l,
            ∃ g ∈ gaugeGroup I q, IsClose e K (gaugeTransform e g (A n)) B ε := by
  obtain ⟨ε₁, hε₁, hNC⟩ := exists_forall_energy_le I
  obtain ⟨ε₂, hε₂, hQ₂⟩ := hQ.exists_isQuiet
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε₀ ⟨hε₀', hε₀⟩ {κ l A} h ⟨t₁, ht₁⟩ hsmall ⟨t₂, ht₂⟩ => ?_⟩
  have hA := h.isConnection
  obtain ⟨C, hC⟩ := h.exists_energy_le
  obtain ⟨Λ, hΛ⟩ := h.exists_forall
  refine hQ.exists_isSolution_isClose ht hχ hτ hτG hN₀ hC₁ hA (hC.mono fun n hn => ?_)
    (fun x => hNC he hA ((hsmall x).imp fun V h => ⟨h.1, h.2.mono fun n hn => hn.trans
      (ENNReal.ofReal_le_ofReal (hε₀.trans (min_le_left _ _)))⟩) ?_) finite_empty
    (fun x _ => ⟨Λ, (hΛ x (hsmall x)).imp fun V h => ⟨h.1, h.2.1⟩⟩) (fun δ hδ => ?_)
    (ht₁.mono fun n hn => ⟨t₁, hn⟩) (h.tendsto_eLpNorm hτ ht₁ hsmall)
  · exact (lintegral_ofReal_ne_top_iff_integrable
      ((hA n).continuous_energyDensity (he := he)).aestronglyMeasurable
      (ae_of_all _ (energyDensity_nonneg he _))).1 (hn.trans_lt ENNReal.coe_lt_top).ne
  · obtain ⟨Λ, V, hV, hVn⟩ := h.exists_norm_le x
    exact ⟨Λ, V, hV, hVn.mono fun n hn y hy i => (hn y hy i).trans (by
      gcongr
      exact hε₀.trans (min_le_left _ _))⟩
  · obtain ⟨T, hT⟩ := hQ₂ δ hδ
    refine ⟨max T (max t₁ t₂ + T), ?_⟩
    have h1 : max t₁ t₂ ≤ max T (max t₁ t₂ + T) - T := by linarith [le_max_right T (max t₁ t₂ + T)]
    filter_upwards [ht₁, ht₂] with n hn hn'
    refine hT (A n) _ (hA n) (le_max_left _ _) (fun x hx => hn x
      (((le_max_left _ _).trans h1).trans_lt hx)) ((lintegral_mono_set fun x hx =>
        ((le_max_right _ _).trans h1).trans_lt hx).trans (hn'.trans ?_))
    exact (ENNReal.ofReal_le_ofReal (hε₀.trans (min_le_right _ _))).trans_eq
      ENNReal.ofReal_coe_nnreal

/-- **Convergence or loss of energy.** -/
theorem HasQuietEnds.exists_isClose_or_isBubbleLimit (hQ : HasQuietEnds he P τ 𝓑) (ht : IsTwist e q)
    {χ : ℕ → M → ℝ} (hχ : IsSlowCutoff e G χ) (hτ : IsExhaustion e τ)
    (hτG : ∀ (g : G) x, τ (g • x) = τ x) {N₀ : ℝ}
    (hN₀ : ∀ x i j k, |structureFunction he i j k x| ≤ N₀) {C₁ : ℝ≥0}
    (hC₁ : IsSobolevPiece I e univ C₁) (hx : ∀ x : M, HasOuterExtension I q x) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε₀ ∈ Ioc 0 ε₁, ∀ {κ : Type*} {l : Ultrafilter κ}
      {A : κ → Fin 4 → M → ℍ[ℝ]}, IsApproximateSolution he P τ ε₀ l A →
        (∃ t : ℝ, ∀ᶠ n in l, ∀ x, t < τ x → ∀ i,
          selfDualCurvature he (A n) i x + P.toFun (A n) i x = 0) →
        ((∀ x, ∃ V ∈ 𝓝 x, ∀ᶠ n in l, ∫⁻ y in V, ENNReal.ofReal (energyDensity he (A n) y)
            ∂frameVolume e ≤ ENNReal.ofReal ε₀) ∧
          ∃ B, IsSolution he P B ∧ (∃ K : ℝ, ∀ i x, ‖B i x‖ ≤ K) ∧
            (∃ C, HasGap (I := I) e q B C) ∧ ∀ ε : ℝ≥0∞, 0 < ε → ∃ K, IsCompact K ∧ ∀ᶠ n in l,
              ∃ g ∈ gaugeGroup I q, IsClose e K (gaugeTransform e g (A n)) B ε) ∨
        ∃ S B, IsBubbleLimit he P τ 𝓑 ε₀ l A S B ∧ ∀ Z, S ⊆ interior Z →
          IsCompact (interior Z)ᶜ → ∀ᶠ n in l, ENNReal.ofReal ε₀ <
            ∫⁻ y in Z, ENNReal.ofReal (energyDensity he (A n) y) ∂frameVolume e := by
  obtain ⟨ε₁, hε₁, h1⟩ := hQ.exists_isClose ht hχ hτ hτG hN₀ hC₁
  obtain ⟨ε₂, hε₂, h2⟩ := hQ.exists_isBubbleLimit ht hχ hτ hτG hN₀ hC₁ hx
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε₀ ⟨h0, h0'⟩ {κ l A} h heq => or_iff_not_imp_right.2
    fun hno => ?_⟩
  obtain ⟨S, B, hB⟩ := h2 ε₀ ⟨h0, h0'.trans (min_le_right _ _)⟩ h
  obtain ⟨Z, hSZ, hZ, hnot⟩ : ∃ Z, S ⊆ interior Z ∧ IsCompact (interior Z)ᶜ ∧ ∀ᶠ n in l,
      ∫⁻ y in Z, ENNReal.ofReal (energyDensity he (A n) y) ∂frameVolume e ≤ ENNReal.ofReal ε₀ := by
    by_contra! hall
    exact hno ⟨S, B, hB, hall⟩
  have hsmall : ∀ x, ∃ V ∈ 𝓝 x, ∀ᶠ n in l, ∫⁻ y in V, ENNReal.ofReal (energyDensity he (A n) y)
      ∂frameVolume e ≤ ENNReal.ofReal ε₀ := fun x => by
    by_cases hxS : x ∈ S
    · exact ⟨Z, mem_interior_iff_mem_nhds.1 (hSZ hxS), hnot⟩
    · exact hB.exists_lintegral_le x hxS ε₀ h0
  obtain ⟨b, hb⟩ := (hZ.image hτ.contMDiff.continuous).bddAbove
  refine ⟨hsmall, h1 ε₀ ⟨h0, h0'.trans (min_le_left _ _)⟩ h heq hsmall
    ⟨b, hnot.mono fun n hn => (lintegral_mono_set fun x hx => ?_).trans hn⟩⟩
  by_contra hxZ
  exact (hb (mem_image_of_mem τ fun h => hxZ (interior_subset h))).not_gt hx

end FurtherProofs.PropertyP
