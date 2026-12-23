/-
Limits of approximate solutions of the perturbed equation of anti-self-duality with bounded energy.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.QuietTails
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.RestrictLimit
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.ShrinkingNeighbourhoods

/-!
# Bubbling

A family of connections with bounded energy is considered along an ultrafilter.  It solves the
perturbed equation of anti-self-duality approximately where its energy does not concentrate.  Then
its energy concentrates at finitely many points, and after the connections are cut off near these
points and far out on the ends they converge to a solution modulo gauge transformations.

## Main definition

* `FurtherProofs.InstantonKnot.Perturbation.IsBubbleLimit P τ 𝓑 ε l A S B`: the set `S` and the
  limit `B`.

## Main results

* `FurtherProofs.InstantonKnot.Perturbation.HasQuietEnds.exists_isBubbleLimit`: **bubbling**.
* `FurtherProofs.InstantonKnot.Perturbation.HasQuietEnds.exists_isClose_or_isBubbleLimit`: the
  connections converge, or they lose energy.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M (3 + 1)} {F : QuaternionBundle T} {τ : M → ℝ} {P : Perturbation F}
  {𝓠 : Set (Perturbation F)} {𝓑 : Set (M → FormSpace)}

/-- The energy of the connections `A n` concentrates at the points of `S`, more than `ε` at each.
The connections converge to the solution `B` modulo gauge transformations, after they are cut off
near these points and far out on the ends. -/
structure Perturbation.IsBubbleLimit (P : Perturbation F) (τ : M → ℝ) (𝓑 : Set (M → FormSpace))
    (ε : ℝ) {ι : Type*} (l : Filter ι) (A : ι → M → FormSpace) (S : Set M) (B : M → FormSpace) :
    Prop extends F.IsConcentration τ ε l A S where
  isSolution : F.IsSolution P.toFun B
  exists_norm_le : ∃ K : ℝ, ∀ x, ‖B x‖ ≤ K
  exists_hasGap : ∃ C, F.HasGap B C
  exists_isCutNear : ∃ t : ℝ≥0 → ℝ, ∀ δ : ℝ≥0∞, 0 < δ → ∀ W ∈ 𝓝ˢ S, ∀ c : ℝ, ∃ K Z,
    IsCompact K ∧ IsCompact (interior Z)ᶜ ∧ S ⊆ interior Z ∧ Z ⊆ W ∪ {x | c ≤ τ x} ∧
      ∀ᶠ n in l, ∃ A', P.IsCutNear τ (A n) A' B Z K δ ∧
        ∀ r : ℝ≥0, δ ≤ r → F.IsQuiet 𝓑 A' {x | t r < τ x} r

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {Φ : κ → T.End J}

/-- **Bubbling.** -/
theorem Perturbation.HasQuietEnds.exists_isBubbleLimit (hQ : P.HasQuietEnds 𝓠 τ 𝓑)
    (hΦ : IsEndSystem τ Φ) (hE₄ : finrank ℝ E = 4) {N : ℝ}
    (hN : F.imaginaryForms.IsCurvatureBound N) (hx : ∀ x : M, F.HasOuterExtension x) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε₀ ∈ Ioc 0 ε₁, ∀ {ι : Type*} {l : Ultrafilter ι} {A : ι → M → FormSpace},
      P.IsApproximateSolution 𝓠 τ ε₀ l A → ∃ S B, P.IsBubbleLimit τ 𝓑 ε₀ l A S B := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have hτc : Continuous τ := hΦ.contMDiff.continuous
  have hD := F.isEnergyPart_endDensity τ
  obtain ⟨ε₁, hε₁, hex⟩ := exists_isConcentration F τ
  refine ⟨ε₁, hε₁, fun ε₀ hε {ι l A} h => ?_⟩
  obtain ⟨S, hS⟩ := hex ε₀ hε h
  have hA := h.isConnection
  have hE := hS.exists_lintegral_le
  obtain ⟨C, hC⟩ := h.exists_energy_le
  have hμC : ∀ᶠ n in l, T.volume.withDensity (F.endDensity τ (A n)) univ ≤ C := by simpa using hC
  obtain ⟨Λ, hΛ⟩ := h.exists_forall
  -- the times
  obtain ⟨b, hb⟩ := (hS.finite.image τ).bddAbove
  obtain ⟨R', hbR', hR'⟩ := hQ.exists_forall_isCut hτc (b + 1)
  obtain ⟨t₁, ht₁⟩ := h.exists_eq
  obtain ⟨ε₃, hε₃, r, hr⟩ := hQ.exists_isCut
  obtain ⟨k₀, hk₀⟩ := PropertyP.exists_forall_measure_sdiff_le hμC
    (S := fun k : ℕ => {x | (k : ℝ) < τ x})
    (fun i j hij x (hx : (j : ℝ) < τ x) => show (i : ℝ) < τ x from (Nat.cast_le.2 hij).trans_lt hx)
    (fun k => (isOpen_lt continuous_const hτc).measurableSet) (ENNReal.coe_pos.2 hε₃)
  set t₀ : ℝ := max k₀ (max t₁ R')
  -- the sets on which the connections are changed
  obtain ⟨W, hWS, hWV, hWx⟩ := PropertyP.exists_seq_nhdsSet hS.finite
  set η : ℕ → ℝ≥0 := fun m => (1 / 2) ^ m
  have hη0 : ∀ m, 0 < η m := fun m => by positivity
  have hη : Tendsto (fun m => 2 * η m) atTop (𝓝 0) := by
    have h1 := (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 / 2)
      (by rw [← NNReal.coe_lt_coe]; norm_num)).const_mul 2
    rwa [mul_zero] at h1
  set c : ℕ → ℝ := fun m => max (t₀ + r (η m)) m
  choose Z hSZ hZW hZ using fun m => QuaternionBundle.exists_isCut_of_finite (l := l) (η := η m)
    (W := W m ∩ {x | τ x < b + 1}) P hD hA hS.finite (fun x _ => hx x)
    (fun x _ => hS.exists_lintegral_sdiff_le x)
    (fun x hx => (hΛ x (hE x hx)).imp fun V h => ⟨h.1, h.2.1⟩) (ENNReal.coe_pos.2 (hη0 m))
    (inter_mem (hWS m) ((isOpen_lt hτc continuous_const).mem_nhdsSet.2 fun x hx =>
      (hb (mem_image_of_mem τ hx)).trans_lt (lt_add_one b)))
  have hcut : ∀ m, ∀ᶠ n in l, ∃ A', F.IsCut (F.endDensity τ) P.equation (A n) A'
      (Z m ∪ {x | c m ≤ τ x}) ↑(2 * η m) ∧
      (∀ δ, 2 * η m ≤ δ → F.IsQuiet 𝓑 A' {x | t₀ + r δ < τ x} δ) ∧
      ∃ R, ∀ x, R < τ x → P.equation A' x = 0 := by
    intro m
    obtain ⟨k, hk⟩ := exists_nat_ge (c m + r (η m))
    filter_upwards [hZ m, hk₀ k, ht₁ (c m + r (η m))] with n ⟨A', hA'⟩ hn ⟨Q, hQ', hn'⟩
    have hZt : ∀ x ∈ Z m, τ x ≤ b + 1 := fun x hx => (hZW m hx).2.le
    have h1 : ∀ x, t₀ < τ x → (k₀ : ℝ) < τ x ∧ t₁ < τ x ∧ R' < τ x := fun x hx =>
      ⟨(le_max_left _ _).trans_lt hx, ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hx,
        ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hx⟩
    obtain ⟨A'', h2, h3, h4⟩ := hr (η m) (hη0 m) Q hQ' A' t₀ (c m) hA'.isConnection
      (le_max_of_le_left (Nat.cast_nonneg _)) (le_max_left _ _)
      (fun x hx hx' => hR' Q hQ' (A n) A' (Z m) _ (hA n) hA' hZt x (h1 x hx).2.2
        (hn' x (h1 x hx).2.1 hx')) (by
        have h2 : MeasurableSet {x | t₀ < τ x ∧ τ x < c m + r (η m)} :=
          ((isOpen_lt continuous_const hτc).inter (isOpen_lt hτc continuous_const)).measurableSet
        rw [setLIntegral_congr_fun h2 fun x hx => (hA'.exists_curvature_eq (hA n) fun hxZ =>
          ((hZt x hxZ).trans hbR').not_gt (h1 x hx.1).2.2).elim fun v hv =>
            hD.eq_of_curvature_eq hv.1 hv.2]
        refine (lintegral_mono_set fun x hx => ?_).trans ((withDensity_apply_le _ _).trans hn)
        exact ⟨(h1 x hx.1).1, fun hxk => (hx.2.trans_le hk).not_gt hxk⟩)
    refine ⟨A'', (hA'.trans hD h2).mono (le_of_eq ?_), fun δ hδ => h3 δ (le_trans ?_ hδ), h4⟩
    · push_cast
      rw [two_mul]
    · rw [two_mul]
      exact le_self_add
  have hZ' : ∀ m, interior (Z m) ⊆ interior (Z m ∪ {x | c m ≤ τ x}) := fun m =>
    interior_mono subset_union_left
  have hZc : ∀ m, IsCompact (interior (Z m ∪ {x | c m ≤ τ x}))ᶜ := fun m => by
    refine (hΦ.isCompact_le (c m)).of_isClosed_subset isOpen_interior.isClosed_compl fun x hx => ?_
    refine le_of_not_gt fun (h : c m < τ x) => ?_
    have h1 : {y | c m < τ y} ⊆ Z m ∪ {x | c m ≤ τ x} := fun y (hy : c m < τ y) => .inr hy.le
    exact hx (interior_maximal h1 (isOpen_lt continuous_const hτc) h)
  obtain ⟨B, hB, hBb, hBg, hBc⟩ := hQ.exists_isCutNear hΦ hE₄ hN hA hC hS.finite (fun x hx ε hε =>
      (hE x hx ε hε).imp fun V h => ⟨h.1, h.2.mono fun n hn =>
        (lintegral_mono fun y => hD.le (A n) y).trans hn⟩)
    (fun x hx => (hΛ x (hE x hx)).imp fun V h => ⟨h.1, h.2.1⟩) (fun m p hp =>
      PropertyP.tendsto_eLpNorm_restrict (PropertyP.one_le_and_ne_top hp).1
        (PropertyP.one_le_and_ne_top hp).2 (hZc m) fun x hx =>
          (hΛ x (hE x fun hxS => hx ((hSZ m).trans (hZ' m) hxS))).imp fun V h => ⟨h.1, h.2.2 p hp⟩)
    (fun m => (hSZ m).trans (hZ' m)) (fun x hx => by
      obtain ⟨V, hV, hVm⟩ := hWx x hx
      refine ⟨V ∩ {y | τ y < τ x + 1}, inter_mem hV ((isOpen_lt hτc continuous_const).mem_nhds
        (lt_add_one (τ x))), ?_⟩
      filter_upwards [hVm, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (τ x + 1)]
        with m hm hm'
      refine disjoint_left.2 fun y hy hy' => hy'.elim (fun h => ?_) fun h => ?_
      · exact disjoint_left.1 hm hy.1 (hZW m h).1
      · exact (hy.2.trans_le (hm'.trans (le_max_right _ _))).not_ge h) hη hcut
  refine ⟨S, B, hS, hB, hBb, hBg, fun δ => t₀ + r δ, fun ε hε V hV c₀ => ?_⟩
  obtain ⟨K, hK, hKm⟩ := hBc ε hε
  obtain ⟨m, hm, hm1, hm2⟩ := (hKm.and_eventually ((hWV V hV).and
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop c₀))).exists
  exact ⟨K, _, hK, hZc m, (hSZ m).trans (hZ' m), union_subset_union
    ((hZW m).trans (inter_subset_left.trans hm1)) fun x hx =>
      (hm2.trans (le_max_right _ _)).trans hx, hm⟩

/-- **Convergence without bubbles**: little energy is left near every point and far out. -/
theorem Perturbation.HasQuietEnds.exists_isClose (hQ : P.HasQuietEnds 𝓠 τ 𝓑)
    (hΦ : IsEndSystem τ Φ) (hE₄ : finrank ℝ E = 4) {N : ℝ}
    (hN : F.imaginaryForms.IsCurvatureBound N) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε₀ ∈ Ioc 0 ε₁, ∀ {ι : Type*} {l : Ultrafilter ι} {A : ι → M → FormSpace},
      P.IsApproximateSolution 𝓠 τ ε₀ l A →
        (∃ t : ℝ, ∀ᶠ n in l, ∃ Q ∈ 𝓠, ∀ x, t < τ x → Q.equation (A n) x = 0) →
        (∀ x, ∃ V ∈ 𝓝 x, ∀ᶠ n in l,
          ∫⁻ y in V, F.endDensity τ (A n) y ∂T.volume ≤ ENNReal.ofReal ε₀) →
        (∃ t : ℝ, ∀ᶠ n in l,
          ∫⁻ y in {x | t < τ x}, F.endDensity τ (A n) y ∂T.volume ≤ ENNReal.ofReal ε₀) →
        ∃ B, F.IsSolution P.toFun B ∧ (∃ K : ℝ, ∀ x, ‖B x‖ ≤ K) ∧ (∃ C, F.HasGap B C) ∧
          ∀ ε : ℝ≥0∞, 0 < ε → ∃ K, IsCompact K ∧ ∀ᶠ n in l,
            ∃ g ∈ F.gaugeGroup, T.IsClose K (F.gaugeTransform g (A n)) B ε := by
  obtain ⟨ε₁, hε₁, hex⟩ := exists_isConcentration F τ
  obtain ⟨ε₂, hε₂, hQ₂⟩ := hQ.exists_hasQuietTails hΦ.contMDiff.continuous
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε₀ ⟨hε₀', hε₀⟩ {ι l A} h h1 hsmall h2 => ?_⟩
  obtain ⟨S, hS⟩ := hex ε₀ ⟨hε₀', hε₀.trans (min_le_left _ _)⟩ h
  obtain rfl : S = ∅ := eq_empty_of_forall_notMem fun x hx => by
    obtain ⟨V, hV, hVn⟩ := hsmall x
    obtain ⟨n, hn, hn'⟩ := (hVn.and (hS.lt_lintegral x hx V hV)).exists
    exact hn.not_gt hn'
  obtain ⟨B, hB⟩ := hQ.exists_isQuietLimit hΦ hE₄ hN h (hQ₂ h.isConnection h1 (h2.imp fun t ht =>
    ht.mono fun n hn => hn.trans ((ENNReal.ofReal_le_ofReal (hε₀.trans (min_le_right _ _))).trans_eq
      ENNReal.ofReal_coe_nnreal))) hS (by simp)
  exact ⟨B, hB.isSolution, hB.exists_norm_le, hB.exists_hasGap, fun ε => hB.exists_isClose⟩

/-- **Convergence or loss of energy.** -/
theorem Perturbation.HasQuietEnds.exists_isClose_or_isBubbleLimit (hQ : P.HasQuietEnds 𝓠 τ 𝓑)
    (hΦ : IsEndSystem τ Φ) (hE₄ : finrank ℝ E = 4) {N : ℝ}
    (hN : F.imaginaryForms.IsCurvatureBound N) (hx : ∀ x : M, F.HasOuterExtension x) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε₀ ∈ Ioc 0 ε₁, ∀ {ι : Type*} {l : Ultrafilter ι} {A : ι → M → FormSpace},
      P.IsApproximateSolution 𝓠 τ ε₀ l A →
        (∃ t : ℝ, ∀ᶠ n in l, ∃ Q ∈ 𝓠, ∀ x, t < τ x → Q.equation (A n) x = 0) →
        (∃ B, F.IsSolution P.toFun B ∧ (∃ K : ℝ, ∀ x, ‖B x‖ ≤ K) ∧ (∃ C, F.HasGap B C) ∧
          ∀ ε : ℝ≥0∞, 0 < ε → ∃ K, IsCompact K ∧ ∀ᶠ n in l,
            ∃ g ∈ F.gaugeGroup, T.IsClose K (F.gaugeTransform g (A n)) B ε) ∨
        ∃ S B, P.IsBubbleLimit τ 𝓑 ε₀ l A S B ∧ ∀ Z, S ⊆ interior Z →
          IsCompact (interior Z)ᶜ → ∀ᶠ n in l, ENNReal.ofReal ε₀ <
            ∫⁻ y in Z, F.endDensity τ (A n) y ∂T.volume := by
  obtain ⟨ε₁, hε₁, h1⟩ := hQ.exists_isClose hΦ hE₄ hN
  obtain ⟨ε₂, hε₂, h2⟩ := hQ.exists_isBubbleLimit hΦ hE₄ hN hx
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε₀ ⟨h0, h0'⟩ {ι l A} h heq => or_iff_not_imp_left.2
    fun hno => ?_⟩
  obtain ⟨S, B, hB⟩ := h2 ε₀ ⟨h0, h0'.trans (min_le_right _ _)⟩ h
  refine ⟨S, B, hB, fun Z hSZ hZ => ?_⟩
  by_contra hnot
  replace hnot := (Ultrafilter.eventually_not.2 hnot).mono fun n hn => not_lt.1 hn
  refine hno (h1 ε₀ ⟨h0, h0'.trans (min_le_left _ _)⟩ h heq (fun x => ?_) ?_)
  · by_cases hxS : x ∈ S
    · exact ⟨Z, mem_interior_iff_mem_nhds.1 (hSZ hxS), hnot⟩
    · exact (hB.exists_lintegral_le x hxS ε₀ h0).imp fun V h => ⟨h.1, h.2.mono fun n hn =>
        (lintegral_mono fun y => (F.isEnergyPart_endDensity τ).le (A n) y).trans hn⟩
  · obtain ⟨b, hb⟩ := (hZ.image hΦ.contMDiff.continuous).bddAbove
    refine ⟨b, hnot.mono fun n hn => (lintegral_mono_set fun x hx => ?_).trans hn⟩
    by_contra hxZ
    exact (hb (mem_image_of_mem τ fun h => hxZ (interior_subset h))).not_gt hx

end FurtherProofs.InstantonKnot
