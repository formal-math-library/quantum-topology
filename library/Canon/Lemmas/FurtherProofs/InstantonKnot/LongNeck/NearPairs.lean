/-
Connections on long necks near pairs of connections on the halves.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.JointGlue
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.SeparatePairs

/-!
# Connections near pairs of connections on the halves

Two matched connections on the halves of a long neck are glued.  The connections on longer and
longer necks of which a transform is close to the glued ones form a filter.  Jointly equivalent
pairs have the same filter, and otherwise the filters are disjoint.

## Main definition

* `FurtherProofs.InstantonKnot.LongNeck.nearPair`: the filter of a pair.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_isClose_trans`: the triangle inequality for
  transforms.
* `FurtherProofs.InstantonKnot.LongNeck.tendsto_nearPair`: connections which tend to a pair.
* `FurtherProofs.InstantonKnot.LongNeck.nearPair_eq`: jointly equivalent pairs.
* `FurtherProofs.InstantonKnot.LongNeck.disjoint_nearPair`: other pairs.
* `FurtherProofs.InstantonKnot.LongNeck.eventually_mem_nearPair`: pairs which are near each other.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

namespace QuaternionBundle

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {A B C : M → FormSpace}
  {δ δ' : ℝ≥0∞}

/-- A transform of the second connection is close to the first. -/
theorem exists_isClose_symm (h : ∃ u ∈ F.gaugeGroup, T.IsClose univ (F.gaugeTransform u A) B δ) :
    ∃ u ∈ F.gaugeGroup, T.IsClose univ (F.gaugeTransform u B) A δ := by
  obtain ⟨u, hu, h⟩ := h
  obtain ⟨v, hv, hvA⟩ := IsGaugeEquivalent.symm (F := F) (A := A) ⟨u, hu, rfl⟩
  refine ⟨v, hv, h.symm.of_norm_eq fun x => ?_⟩
  conv_lhs => rw [← hvA]
  exact norm_gaugeTransform_sub_gaugeTransform (hv.2 x) _ _

/-- **The triangle inequality** for transforms. -/
theorem exists_isClose_trans [T2Space M] [BoundarylessManifold I M] [SigmaCompactSpace M]
    (hA : F.IsConnection A) (hB : F.IsConnection B) (hC : F.IsConnection C)
    (h : ∃ u ∈ F.gaugeGroup, T.IsClose univ (F.gaugeTransform u A) B δ)
    (h' : ∃ u ∈ F.gaugeGroup, T.IsClose univ (F.gaugeTransform u B) C δ') :
    ∃ u ∈ F.gaugeGroup, T.IsClose univ (F.gaugeTransform u A) C (δ + δ') := by
  obtain ⟨u, hu, h⟩ := h
  obtain ⟨v, hv, h'⟩ := h'
  refine ⟨u * v, mul_mem hu hv, ?_⟩
  rw [gaugeTransform_mul hu hv, ← union_self univ]
  exact MetricFrame.IsClose.trans (h.of_norm_eq fun x =>
    norm_gaugeTransform_sub_gaugeTransform (hv.2 x) _ _) h'
    (((hA.gaugeTransform hu).gaugeTransform hv).1.sub
      (hB.gaugeTransform hv).1).stronglyMeasurable.aestronglyMeasurable
    ((hB.gaugeTransform hv).1.sub hC.1).stronglyMeasurable.aestronglyMeasurable

end QuaternionBundle

namespace LongNeck

open QuaternionBundle

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*}
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R]
  [ChartedSpace H₂ R] [IsManifold I₂ ∞ R] {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4}
  {s : L → ℝ} {s' : R → ℝ} {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)}
  {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)} {p q : (L → FormSpace) × (R → FormSpace)}

/-- The connections on longer and longer necks of which a transform is close to the connections
which are glued from the pair `p`. -/
def nearPair (l : Filter ι) (F : ∀ i, QuaternionBundle (T i))
    (X : ∀ i, LongNeck T' s T'' s' (T i) (r i)) (p : (L → FormSpace) × (R → FormSpace)) :
    Filter (Σ i, M i → FormSpace) :=
  comap Sigma.fst l ⊓ 𝓟 {A | (F A.1).IsConnection A.2} ⊓ ⨅ (δ : ℝ≥0) (_ : 0 < δ),
    𝓟 {A | ∃ g ∈ (F A.1).gaugeGroup,
      (T A.1).IsClose univ ((F A.1).gaugeTransform g A.2) ((X A.1).glue p.1 p.2) δ}

/-- **Connections which tend to a pair.** -/
theorem tendsto_nearPair {Z : Type*} {l' : Filter Z} {A : Z → Σ i, M i → FormSpace} :
    Tendsto A l' (nearPair l F X p) ↔ Tendsto (fun z => (A z).1) l' l ∧
      (∀ᶠ z in l', (F (A z).1).IsConnection (A z).2) ∧ ∀ δ : ℝ≥0, 0 < δ → ∀ᶠ z in l',
        ∃ g ∈ (F (A z).1).gaugeGroup, (T (A z).1).IsClose univ
          ((F (A z).1).gaugeTransform g (A z).2) ((X (A z).1).glue p.1 p.2) δ := by
  simp only [nearPair, tendsto_inf, tendsto_comap_iff, tendsto_principal, tendsto_iInf, and_assoc]
  rfl

theorem hasBasis_nearPair : (nearPair l F X p).HasBasis (fun q : Set ι × ℝ≥0 => q.1 ∈ l ∧ 0 < q.2)
    fun q => {A | A.1 ∈ q.1 ∧ (F A.1).IsConnection A.2 ∧ ∃ g ∈ (F A.1).gaugeGroup,
      (T A.1).IsClose univ ((F A.1).gaugeTransform g A.2) ((X A.1).glue p.1 p.2) q.2} := by
  refine (((l.basis_sets.comap Sigma.fst).inf_principal _).inf (hasBasis_biInf_principal'
    (fun δ hδ δ' hδ' => ⟨min δ δ', lt_min hδ hδ', ?_, ?_⟩) ⟨1, one_pos⟩)).congr
      (fun _ => Iff.rfl) fun q _ => Set.ext fun A => and_assoc
  · rintro A ⟨g, hg, h⟩
    exact ⟨g, hg, h.mono subset_rfl (ENNReal.coe_le_coe.2 (min_le_left _ _))⟩
  · rintro A ⟨g, hg, h⟩
    exact ⟨g, hg, h.mono subset_rfl (ENNReal.coe_le_coe.2 (min_le_right _ _))⟩

variable [∀ i, BoundarylessManifold I (M i)] [∀ i, SigmaCompactSpace (M i)] [∀ i, T2Space (M i)]

/-- **Pairs which are near each other.**  Let the connections `φ i s` on longer and longer necks
tend to the pairs `ψ s`.  Then the connections near `ψ s` are near `ψ t` if `s` is near `t`. -/
theorem eventually_mem_nearPair {Z : Type*} [TopologicalSpace Z] {φ : ∀ i, Z → M i → FormSpace}
    {ψ : Z → (L → FormSpace) × (R → FormSpace)} {t : Z}
    (hψ : ∀ s i, (F i).IsConnection ((X i).glue (ψ s).1 (ψ s).2))
    (ht : Tendsto (fun p => (⟨p.1, φ p.1 p.2⟩ : Σ i, M i → FormSpace)) (l ×ˢ 𝓝 t)
      (nearPair l F X (ψ t)))
    (hs : ∀ᶠ s in 𝓝 t, Tendsto (fun i => (⟨i, φ i s⟩ : Σ i, M i → FormSpace)) l
      (nearPair l F X (ψ s)))
    {U : Set (Σ i, M i → FormSpace)} (hU : U ∈ nearPair l F X (ψ t)) :
    ∀ᶠ s in 𝓝 t, U ∈ nearPair l F X (ψ s) := by
  obtain ⟨⟨V, ρ⟩, ⟨hV, hρ⟩, hVU⟩ := hasBasis_nearPair.mem_iff.1 hU
  have h1 := ht (hasBasis_nearPair.mem_of_mem (i := (V, ρ / 2)) ⟨hV, half_pos hρ⟩)
  filter_upwards [(Filter.eventually_swap_iff.1 (mem_map.1 h1)).curry, hs] with s h2 h3
  have h4 := h3 (hasBasis_nearPair.mem_of_mem (i := (V, ρ / 2 / 2)) ⟨hV, half_pos (half_pos hρ)⟩)
  refine Filter.mem_of_superset (hasBasis_nearPair.mem_of_mem
    (i := (V ∩ {i | _} ∩ {i | _}, ρ / 2 / 2))
      ⟨inter_mem (inter_mem hV h2) (mem_map.1 h4), half_pos (half_pos hρ)⟩) ?_
  rintro A ⟨⟨⟨h5, h6⟩, h7⟩, hA, h8⟩
  have h9 := exists_isClose_trans hA (hψ s A.1) h7.2.1 h8 (exists_isClose_symm h7.2.2)
  have h10 := exists_isClose_trans hA h7.2.1 (hψ t A.1) h9 h6.2.2
  rw [← ENNReal.coe_add, ← ENNReal.coe_add, add_halves, add_halves] at h10
  exact hVU ⟨h5, hA, h10⟩

variable [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace L]
  [BorelSpace L] [BoundarylessManifold I₁ L] [SigmaCompactSpace L] [T2Space L]
  [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂] [MeasurableSpace R] [BorelSpace R]
  [BoundarylessManifold I₂ R] [SigmaCompactSpace R] [T2Space R]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {F' : QuaternionBundle T'}
  {F'' : QuaternionBundle T''} {η κ κ' : Type*} [Finite η] {K : η → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  (hr : Tendsto r l atTop) (hX : ∀ i, (X i).JoinsEnds (F i) W' W'')
  (hp : F'.IsConnection p.1 ∧ F''.IsConnection p.2)
  (hq : F'.IsConnection q.1 ∧ F''.IsConnection q.2)
  (hpm : W'.AreMatched W'' p.1 p.2) (hqm : W'.AreMatched W'' q.1 q.2)
include hr hX hp hq hpm hqm

/-- **Jointly equivalent pairs** have the same near connections. -/
theorem nearPair_eq [Finite κ] (h : W'.IsJointlyEquivalent W'' p q) :
    nearPair l F X p = nearPair l F X q := by
  have hglue {p : (L → FormSpace) × (R → FormSpace)}
      (hp : F'.IsConnection p.1 ∧ F''.IsConnection p.2) (i : ι) :
      (F i).IsConnection ((X i).glue p.1 p.2) :=
    (X i).isConnection_glue (hX i).isIdentification_left (hX i).isIdentification_right hp.1 hp.2
  have key {p q : (L → FormSpace) × (R → FormSpace)}
      (hp : F'.IsConnection p.1 ∧ F''.IsConnection p.2)
      (hq : F'.IsConnection q.1 ∧ F''.IsConnection q.2) (h : ∀ δ : ℝ≥0, 0 < δ → ∀ᶠ i in l,
        ∃ u ∈ (F i).gaugeGroup, (T i).IsClose univ ((F i).gaugeTransform u ((X i).glue p.1 p.2))
          ((X i).glue q.1 q.2) δ) : nearPair l F X p ≤ nearPair l F X q := by
    obtain ⟨h1, h2, h3⟩ := tendsto_nearPair.1 (tendsto_id (x := nearPair l F X p))
    refine tendsto_id'.1 (tendsto_nearPair.2 ⟨h1, h2, fun δ hδ => ?_⟩)
    filter_upwards [h2, h3 _ (half_pos hδ), h1.eventually (h _ (half_pos hδ))] with A hA h4 h5
    have h6 := exists_isClose_trans hA (hglue hp A.1) (hglue hq A.1) h4 h5
    rwa [← ENNReal.coe_add, add_halves] at h6
  have h1 (δ : ℝ≥0) (hδ : 0 < δ) := eventually_exists_isClose_glue hr hX hp.1 hp.2 hpm hqm h hδ
  exact le_antisymm (key hp hq h1) (key hq hp fun δ hδ =>
    (h1 δ hδ).mono fun i => exists_isClose_symm)

/-- **Other pairs** have no common near connections. -/
theorem disjoint_nearPair [∀ k, ConnectedSpace (K k).Slice]
    (hg : ∀ B, W'.IsAsymptotic p.1 B → ∀ k, ∃ C, (K k).bundle.HasGap (B (.inl k)) C)
    (h : ¬W'.IsJointlyEquivalent W'' p q) : Disjoint (nearPair l F X p) (nearPair l F X q) := by
  have hglue {p : (L → FormSpace) × (R → FormSpace)}
      (hp : F'.IsConnection p.1 ∧ F''.IsConnection p.2) (i : ι) :
      (F i).IsConnection ((X i).glue p.1 p.2) :=
    (X i).isConnection_glue (hX i).isIdentification_left (hX i).isIdentification_right hp.1 hp.2
  by_contra h0
  obtain ⟨B, B', hB, hB', hBB'⟩ := hpm
  obtain ⟨B₁, B₁', hB₁, hB₁', hBB₁'⟩ := hqm
  refine h (isJointlyEquivalent_of_frequently hr hX hp.1 hp.2 hq.1 hq.2 hB hB' hBB' hB₁ hB₁' hBB₁'
    (fun k => ⟨hB.isConnection hp.1 (.inl k), hg B hB k⟩) fun δ hδ => ?_)
  have h1 : (nearPair l F X p ⊓ nearPair l F X q).NeBot :=
    neBot_iff.2 fun h => h0 (disjoint_iff.2 h)
  obtain ⟨h2, h3, h4⟩ := tendsto_nearPair.1 (tendsto_id'.2 (inf_le_left :
    nearPair l F X p ⊓ nearPair l F X q ≤ _))
  obtain ⟨-, -, h5⟩ := tendsto_nearPair.1 (tendsto_id'.2 (inf_le_right :
    nearPair l F X p ⊓ nearPair l F X q ≤ _))
  refine h2.frequently (Eventually.frequently ?_)
  filter_upwards [h3, h4 _ (half_pos hδ), h5 _ (half_pos hδ)] with A hA h6 h7
  have h8 := exists_isClose_trans (hglue hp A.1) hA (hglue hq A.1) (exists_isClose_symm h6) h7
  rwa [← ENNReal.coe_add, add_halves] at h8

end LongNeck

end FurtherProofs.InstantonKnot
