/-
Energy which concentrates at points of a four-orbifold is removed in one bundle.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.CutLimit
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Holes
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.ShrinkingNeighbourhoods

/-!
# Fillings

The energy of connections over a four-orbifold concentrates at finitely many points.  A filling near
these points consists of other connections, whose energy does not concentrate there, and which are
the given ones in other gauges off smaller and smaller neighbourhoods of the points.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.IsFilling F Φ l A S O u A'`: a filling over the open
  set `O`.

## Main results

* `FurtherProofs.Orbifold.Perturbation.exists_isFilling`: the gauges extend over the points.
* `FurtherProofs.Orbifold.QuaternionBundle.CanBeFilled.exists_isFilling`: the gauges need not
  extend.
-/

open scoped Manifold Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace selfDualForm)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {ι : Type*} {l : Filter ι}
  {A : ι → M → FormSpace} {S O : Set M}

/-- Choices which are possible for most indices, with a property which holds for all of them. -/
theorem exists_forall_and_eventually {ι X : Type*} {l : Filter ι} {p : X → Prop}
    {r : ι → X → Prop} (h₀ : ∃ x, p x) (h : ∀ᶠ n in l, ∃ x, p x ∧ r n x) :
    ∃ f : ι → X, (∀ n, p (f n)) ∧ ∀ᶠ n in l, r n (f n) := by
  have h1 (n : ι) : ∃ x, p x ∧ ((∃ x, p x ∧ r n x) → r n x) := by
    by_cases h2 : ∃ x, p x ∧ r n x
    · exact h2.imp fun x hx => ⟨hx.1, fun _ => hx.2⟩
    · exact h₀.imp fun x hx => ⟨hx, fun h3 => absurd h3 h2⟩
  choose f hf hr using h1
  exact ⟨f, hf, h.mono hr⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- Functions with the same norms near a point are both small there or not at all. -/
theorem exists_tendsto_eLpNorm_of_norm_eq {V : Type*} [NormedAddCommGroup V] {μ : Measure M}
    {s : Set ℝ≥0∞} {f g : ι → M → V} {x : M} (h : ∃ U ∈ 𝓝 x, ∀ p ∈ s, Tendsto (fun n =>
      eLpNorm (f n) p (μ.restrict U)) l (𝓝 0)) {U : Set M} (hU : U ∈ 𝓝 x)
    (hfg : ∀ᶠ n in l, ∀ y ∈ U, ‖g n y‖ = ‖f n y‖) :
    ∃ U ∈ 𝓝 x, ∀ p ∈ s, Tendsto (fun n => eLpNorm (g n) p (μ.restrict U)) l (𝓝 0) := by
  obtain ⟨U', hU', h⟩ := h
  refine ⟨interior (U ∩ U'), interior_mem_nhds.2 (inter_mem hU hU'), fun p hp => ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h p hp)
    (.of_forall fun _ => zero_le) (hfg.mono fun n hn => ?_)
  rw [eLpNorm_congr_norm_ae (ae_restrict_of_forall_mem isOpen_interior.measurableSet
    fun y hy => hn y (interior_subset hy).1)]
  exact eLpNorm_mono_measure _ (Measure.restrict_mono (interior_subset.trans inter_subset_right)
    le_rfl)

/-- The energy of the connections `A' n` does not concentrate in `O`, and there they solve the
equation `Φ` better and better.  Off smaller and smaller neighbourhoods of `S` they are `A n` in the
gauges `u n`. -/
structure QuaternionBundle.IsFilling (F : QuaternionBundle T)
    (Φ : (M → FormSpace) → M → FormSpace) (l : Filter ι) (A : ι → M → FormSpace) (S O : Set M)
    (u : ι → M → ℍ[ℝ]) (A' : ι → M → FormSpace) : Prop where
  isConnection (n : ι) : F.IsConnection (A' n)
  eventually {V : Set M} : V ∈ 𝓝ˢ S → ∀ᶠ n in l, ∀ x ∈ O \ V,
    (F.IsSmoothAt (u n) x ∧ ‖u n x‖ = 1) ∧ A' n x = F.gaugeTransform (u n) (A n) x
  isCalmAt {x : M} : x ∈ O → F.IsCalmAt l A' x
  exists_tendsto {x : M} : x ∈ O → ∃ V ∈ 𝓝 x, ∀ p ∈ errorExponents, Tendsto (fun n =>
    eLpNorm (Φ (A' n)) p (T.volume.restrict V)) l (𝓝 0)

variable [I.Boundaryless] [T2Space M]

/-- **Energy which concentrates at finitely many points** is removed, if gauges near these points
extend. -/
theorem Perturbation.exists_isFilling (P : Perturbation F) {ρ : ι → ℝ} (hρ : Tendsto ρ l atTop)
    (hA : ∀ n, F.IsConnection (A n)) (hS : S.Finite) (hx : ∀ x ∈ S, F.HasOuterExtension x)
    (hO : IsOpen O) (hSO : S ⊆ O)
    (hann : ∀ x ∈ S, ∀ ε : ℝ, 0 < ε → ∃ V ∈ 𝓝 x, ∀ W ∈ 𝓝 x, ∀ᶠ n in l,
      ∫⁻ y in V \ W, ENNReal.ofReal (F.energyDensity (A n) y) ∂T.volume ≤ ENNReal.ofReal ε)
    (hΛ : ∀ x ∈ S, ∀ ν : ℝ, 0 < ν → ∃ Λ : ℝ, ∃ V ∈ 𝓝 x, ∀ᶠ n in l, ∀ y ∈ V, ∀ i,
      ‖F.selfDualCurvature (A n) i y‖ ≤ Λ + ν * √(F.energyDensity (A n) y))
    (hE : ∀ x ∈ O \ S, F.IsCalmAt l A x)
    (hF : ∀ x ∈ O \ S, ∃ V ∈ 𝓝 x, ∀ p ∈ errorExponents, Tendsto (fun n =>
      eLpNorm (P.equation (A n)) p (T.volume.restrict V)) l (𝓝 0)) :
    ∃ u A', F.IsFilling P.equation l A S O u A' := by
  have : SecondCountableTopology M := secondCountableTopology_quotient I M
  have : LocallyCompactSpace M := locallyCompactSpace_quotient I M
  set D : (M → FormSpace) → M → ℝ≥0∞ := fun A x => ENNReal.ofReal (F.energyDensity A x)
  have hD : F.IsEnergyPart D := ⟨fun _ _ => le_rfl, fun hv h =>
    congrArg ENNReal.ofReal (QuaternionBundle.norm_eq_of_curvature_eq hv h).2⟩
  obtain ⟨W, hWS, hWV, -⟩ := PropertyP.exists_seq_nhdsSet hS
  set η : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal (1 / (j + 1)) with hη
  have hη0 (j : ℕ) : 0 < η j := ENNReal.ofReal_pos.2 Nat.one_div_pos_of_nat
  choose Z hSZ hZW hZ using fun j => QuaternionBundle.exists_isCut_of_finite P hD hA hS hx hann hΛ
    (mem_of_superset (hO.mem_nhdsSet.2 hSO) fun x hxO hxS => hF x ⟨hxO, hxS⟩) (hη0 j) (hWS j)
  obtain ⟨K, hK, hSK, hKO⟩ := exists_compact_between hS.isCompact hO hSO
  choose V hV hVn using fun (x : S) (j : ℕ) => hann x x.2 (1 / (j + 1)) Nat.one_div_pos_of_nat
  have := hS.fintype
  obtain ⟨j, hj, hjn⟩ := exists_tendsto_atTop hρ fun j => (hZ j).and
    (((eventually_all_finite (finite_Iic j)).2 fun i _ => eventually_all.2 fun x : S =>
      hVn x i _ (mem_interior_iff_mem_nhds.1 (hSZ j x.2))).and
      ((eventually_all_finite finite_errorExponents).2 fun q hq => ENNReal.tendsto_nhds_zero.1
        (PropertyP.tendsto_eLpNorm_restrict (one_le_and_ne_top hq).1 (one_le_and_ne_top hq).2
          (hK.diff (isOpen_interior (s := Z j))) fun x hx => by
            obtain ⟨U, hU, hUq⟩ := hF x ⟨hKO hx.1, fun hxS => hx.2 (hSZ j hxS)⟩
            exact ⟨U, hU, hUq q hq⟩) (η j) (hη0 j)))
  have hηj : Tendsto (fun n => η (j n)) l (𝓝 0) := by
    have h2 := ENNReal.tendsto_ofReal ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hj)
    simpa [hη] using h2
  obtain ⟨A', hA', hcut⟩ := exists_forall_and_eventually (p := F.IsConnection)
    ⟨0, QuaternionBundle.isConnection_zero⟩
      (hjn.mono fun n hn => hn.1.imp fun A' h => ⟨h.isConnection, h⟩)
  obtain ⟨u, -, hu⟩ := exists_forall_and_eventually (p := fun _ => True) ⟨1, trivial⟩
    (hcut.mono fun n hn => hn.exists_gauge.imp fun u hu => ⟨trivial, hu⟩)
  have hgauge {V : Set M} (hV : V ∈ 𝓝ˢ S) : ∀ᶠ n in l, ∀ x ∈ O \ V,
      (F.IsSmoothAt (u n) x ∧ ‖u n x‖ = 1) ∧ A' n x = F.gaugeTransform (u n) (A n) x := by
    filter_upwards [hu, hj.eventually (hWV V hV)] with n hn h1 x hx
      using hn x fun hxZ => hx.2 (h1 (hZW _ hxZ))
  refine ⟨u, A', hA', hgauge, fun {x} hxO => ?_, fun {x} hxO => ?_⟩
  · by_cases hxS : x ∈ S
    · intro δ hδ
      obtain ⟨i, hi⟩ := exists_nat_one_div_lt (half_pos hδ)
      refine ⟨interior (V ⟨x, hxS⟩ i), interior_mem_nhds.2 (hV ⟨x, hxS⟩ i), ?_⟩
      filter_upwards [hjn, hcut, hj.eventually_ge_atTop i] with n hn hcn hni
      refine (hcn.setLIntegral_le hD (hA n) isOpen_interior.measurableSet).trans
        ((add_le_add ((lintegral_mono_set (sdiff_subset_sdiff_left interior_subset)).trans
          (hn.2.1 i hni ⟨x, hxS⟩)) (ENNReal.ofReal_le_ofReal
            (Nat.one_div_le_one_div hni))).trans ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · obtain ⟨U, hU, B, hB, hUB⟩ := Filter.disjoint_iff.1
        (disjoint_nhds_nhdsSet.2 fun h => hxS (hS.isClosed.closure_eq ▸ h))
      refine (hE x ⟨hxO, hxS⟩).of_energyDensity_eq rfl hU ?_
      filter_upwards [hcut, hj.eventually (hWV B hB)] with n hn h1 y hy
      obtain ⟨v, hv, h2⟩ := hn.exists_curvature_eq (hA n) fun hyZ =>
        disjoint_left.1 hUB hy (h1 (hZW _ hyZ))
      exact (QuaternionBundle.norm_eq_of_curvature_eq hv h2).2
  · obtain ⟨U, hU, hUq⟩ : ∃ U ∈ 𝓝 x, ∀ q ∈ errorExponents, Tendsto (fun n =>
        eLpNorm (P.equation (A n)) q (T.volume.restrict (U \ Z (j n)))) l (𝓝 0) := by
      have h1 {f : ι → ℝ≥0∞} {U : Set M} {q : ℝ≥0∞} (hf : Tendsto f l (𝓝 0)) (h : ∀ᶠ n in l,
          eLpNorm (P.equation (A n)) q (T.volume.restrict (U \ Z (j n))) ≤ f n) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf
          (.of_forall fun _ => zero_le) h
      by_cases hxS : x ∈ S
      · refine ⟨K, mem_interior_iff_mem_nhds.1 (hSK hxS), fun q hq => h1 hηj ?_⟩
        filter_upwards [hjn] with n hn
        exact (eLpNorm_mono_measure _ (Measure.restrict_mono
          (sdiff_subset_sdiff_right interior_subset) le_rfl)).trans (hn.2.2 q hq)
      · obtain ⟨U, hU, hUq⟩ := hF x ⟨hxO, hxS⟩
        exact ⟨U, hU, fun q hq => h1 (hUq q hq) (.of_forall fun n =>
          eLpNorm_mono_measure _ (Measure.restrict_mono sdiff_subset le_rfl))⟩
    refine ⟨U, hU, fun q hq => ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (hUq q hq).add hηj) (.of_forall fun _ => zero_le) ?_
    filter_upwards [hcut] with n hn using hn.eLpNorm_restrict_le q hq U

/-- **Energy which concentrates at finitely many points** is removed, if it can be.  The term of the
perturbation is supposed to vanish near these points. -/
theorem QuaternionBundle.CanBeFilled.exists_isFilling (h : F.CanBeFilled l A S) (P : Perturbation F)
    (hA : ∀ n, F.IsConnection (A n)) (hS : S.Finite) {N : Set M} (hN : IsOpen N) (hSN : S ⊆ N)
    (hP : ∀ A, ∀ x ∈ N, P.toFun A x = 0) (hE : ∀ x ∈ N \ S, F.IsCalmAt l A x)
    (hF : ∀ x ∈ N \ S, ∃ V ∈ 𝓝 x, ∀ p ∈ errorExponents, Tendsto (fun n =>
      eLpNorm (P.equation (A n)) p (T.volume.restrict V)) l (𝓝 0)) :
    ∃ (O : Set M) (u : ι → M → ℍ[ℝ]) (A' : ι → M → FormSpace), IsOpen O ∧ S ⊆ O ∧ O ⊆ N ∧
      F.IsFilling P.equation l A S O u A' := by
  have : LocallyCompactSpace M := locallyCompactSpace_quotient I M
  obtain ⟨O, u, A', hO, hSO, hON, hA', hu, hc, ht⟩ := h N (hN.mem_nhdsSet.2 hSN)
  have hP' (B : M → FormSpace) {y : M} (hy : y ∈ O) :
      P.equation B y = selfDualForm (F.selfDualCurvature B) y := by
    rw [Perturbation.equation, Pi.add_apply, hP B y (hON hy), add_zero]
  have key {x : M} (hx : x ∈ O \ S) : ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ᶠ n in l, ∀ y ∈ U,
      ‖P.equation (A' n) y‖ = ‖P.equation (A n) y‖ ∧
        F.energyDensity (A' n) y = F.energyDensity (A n) y := by
    obtain ⟨U, hU, B, hB, hUB⟩ := Filter.disjoint_iff.1
      (disjoint_nhds_nhdsSet.2 fun h => hx.2 (hS.isClosed.closure_eq ▸ h))
    have hUO : IsOpen (interior U ∩ O) := isOpen_interior.inter hO
    refine ⟨_, hUO, ⟨mem_interior_iff_mem_nhds.2 hU, hx.1⟩, (hu B hB).mono fun n hn y hy => ?_⟩
    have h1 (z : M) (hz : z ∈ interior U ∩ O) := hn z
      ⟨hz.2, fun h => disjoint_left.1 hUB (interior_subset hz.1) h⟩
    rw [hP' _ hy.2, hP' _ hy.2]
    exact norm_eq_of_curvature_eq (h1 y hy).1.2
      (curvature_eq_of_gaugeTransform hUO (fun z _ => (hA n).1.isDiffAt z) h1 hy)
  refine ⟨O, u, A', hO, hSO, hON, hA', fun {V} hV => hu V hV, fun {x} hx => ?_, fun {x} hx => ?_⟩
  · by_cases hxS : x ∈ S
    · exact hc x hxS
    · obtain ⟨U, hU, hxU, hn⟩ := key ⟨hx, hxS⟩
      exact (hE x ⟨hON hx, hxS⟩).of_energyDensity_eq rfl (hU.mem_nhds hxU)
        (hn.mono fun n hn y hy => (hn y hy).2)
  · by_cases hxS : x ∈ S
    · exact exists_tendsto_eLpNorm_of_norm_eq (ht x hxS) (hO.mem_nhds hx)
        (.of_forall fun n y hy => congrArg norm (hP' _ hy))
    · obtain ⟨U, hU, hxU, hn⟩ := key ⟨hx, hxS⟩
      exact exists_tendsto_eLpNorm_of_norm_eq (hF x ⟨hON hx, hxS⟩) (hU.mem_nhds hxU)
        (hn.mono fun n hn y hy => (hn y hy).1)

end FurtherProofs.Orbifold
