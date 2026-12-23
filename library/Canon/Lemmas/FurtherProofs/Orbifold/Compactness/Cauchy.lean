/-
Families of connections over an orbifold without concentration are Cauchy modulo gauge
transformations.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.Patches
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.PointPatch
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Families of connections without concentration over orbifolds

A family of connections on a four-orbifold is considered along an ultrafilter.  If the energy does
not concentrate at points, the self-dual curvature is locally bounded in `L^(5/2)` and the ends
carry patches, then the connections are close to each other in `L²` and in `L⁴` modulo gauge
transformations.

The orbifold is covered by the ends and by finitely many patches at other points.  The latter exist
for every precision on the same open sets, so that their number may depend on the ends.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_gauge_of_eLpNorm`
-/

open scoped Manifold Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}
  {A : κ → M → FormSpace}

omit [I.Boundaryless] [T2Space M] in
/-- A patch with a larger error. -/
theorem IsPatch.mono {l : Filter κ} {u : κ → M → ℍ[ℝ]} {U : Set M} {ε ε' : ℝ≥0∞}
    (h : F.IsPatch l A u U ε) (hε : ε ≤ ε') : F.IsPatch l A u U ε' :=
  { h with
    exists_eLpNorm_le := by
      obtain ⟨s, hs, hs'⟩ := h.exists_eLpNorm_le
      exact ⟨s, hs, fun m hm n hn k hk => (hs' m hm n hn k hk).trans hε⟩
    exists_enorm_le := by
      obtain ⟨K, hK, s, hs, hs'⟩ := h.exists_enorm_le
      exact ⟨K, hK, s, hs, fun m hm n hn x hx => (hs' m hm n hn x hx).trans hε⟩ }

/-- **Families of connections without concentration are Cauchy** along ultrafilters, modulo gauge
transformations, if their self-dual curvatures are locally bounded in a Lebesgue space. -/
theorem exists_gauge_of_eLpNorm {l : Ultrafilter κ} (hA : ∀ n, F.IsConnection (A n))
    (hE : ∀ (x : M) (ε : ℝ), 0 < ε → ∃ V ∈ 𝓝 x, ∀ᶠ n in l,
      ∫⁻ y in V, ENNReal.ofReal (F.energyDensity (A n) y) ∂T.volume ≤ ENNReal.ofReal ε)
    (hF : ∀ x : M, ∃ Λ : ℝ≥0, ∃ V ∈ 𝓝 x, ∀ᶠ n in l, ∀ i,
      eLpNorm (F.selfDualCurvature (A n) i) (5 / 2) (T.volume.restrict V) ≤ Λ)
    (hend : ∀ ε : ℝ≥0∞, 0 < ε → ∃ (u : κ → M → ℍ[ℝ]) (U : Set M), IsCompact Uᶜ ∧
      F.IsPatch l A u U ε) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K, IsCompact K ∧ ∃ s ∈ l, ∀ m ∈ s, ∀ n ∈ s, ∃ g ∈ F.gaugeGroup,
      T.IsClose K (F.gaugeTransform g (A m)) (A n) ε := by
  have : LocallyCompactSpace M := OrbifoldSpace.locallyCompactSpace_quotient I M
  have hδ : (0 : ℝ≥0∞) < ε / 6 := ENNReal.div_pos hε.ne' (by norm_num)
  by_contra hG
  obtain ⟨u₀, U₀, hU₀, hu₀⟩ := hend (ε / 6) hδ
  choose K hK hxK using fun x : M => exists_compact_mem_nhds x
  choose U hxU hUK hU using fun x => exists_isPatch_of_eLpNorm hA (hE x) (hF x) (hxK x)
  obtain ⟨t, -, ht⟩ := hU₀.elim_nhds_subcover U fun x _ =>
    (hU x 1 one_pos).choose_spec.isOpen.mem_nhds (hxU x)
  have hδ' : (0 : ℝ≥0∞) < ε / 6 / Fintype.card t := ENNReal.div_pos hδ.ne' (by simp)
  choose u hu using fun x : t => hU x _ hδ'
  have hcov : ⋃ k : Option t, k.elim U₀ (fun x => U x) = univ := eq_univ_of_forall fun x => by
    by_cases h0 : x ∈ U₀
    · exact mem_iUnion.2 ⟨none, h0⟩
    · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht h0)
      exact mem_iUnion.2 ⟨some ⟨y, hy⟩, hxy⟩
  have hmeet (k m : Option t) (hkm : k ≠ m) :
      ∃ K, IsCompact K ∧ k.elim U₀ (fun x => U x) ∩ m.elim U₀ (fun x => U x) ⊆ K := by
    rcases k with _ | k
    · rcases m with _ | m
      · exact absurd rfl hkm
      · exact ⟨K m, hK m, inter_subset_right.trans (hUK m)⟩
    · exact ⟨K k, hK k, inter_subset_left.trans (hUK k)⟩
  obtain ⟨L, hL, s, hs, h⟩ := exists_gauge_of_isPatch (F := F) (l := l) hA (ν := Option t)
    (u := fun k => k.elim u₀ u) (U := fun k => k.elim U₀ fun x => U x)
    (ε := fun k => k.elim (ε / 6) fun _ => ε / 6 / Fintype.card t) (Option.forall.2 ⟨hu₀, hu⟩)
    hcov hmeet (pos_iff_ne_zero.2 (mul_ne_zero two_ne_zero hδ.ne'))
  refine hG ?_
  refine ⟨L, hL, s, hs, fun m hm n hn => (h m hm n hn).imp fun g hg => ⟨hg.1, hg.2.mono subset_rfl
    ?_⟩⟩
  simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  calc _ ≤ 2 * (ε / 6 + ε / 6) + 2 * (ε / 6) := by
        gcongr
        exact ENNReal.mul_div_le
    _ = 6 * (ε / 6) := by ring
    _ = ε := ENNReal.mul_div_cancel (by norm_num) (by norm_num)

end FurtherProofs.Orbifold.QuaternionBundle
