/-
Isomorphisms of marked bundles over the line times the 3-sphere.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.ConeManifold
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.CoverForm
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Slice
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Unique
import Canon.Lemmas.FurtherProofs.Orbifold.Carry.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.GlueRelative
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.MarkedEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.UnitLift

/-!
# Marked bundles over the line times the 3-sphere

Two bundles over the line times the 3-sphere, which is an orbifold along a surface, have the same
marking. Then they are isomorphic, and on the ends the isomorphism is a given one of the slices up
to an automorphism. At the times at which the second bundle is a cylinder over a slice, the
isomorphism is a frame of this slice.

## Main results

* `FurtherProofs.Orbifold.OrbifoldSpace.mem_regular_of_notMem_singularSet`
* `FurtherProofs.Orbifold.exists_isConjugation_slices`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold
open Metric (sphere)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- A smooth function of the time which is the time before `a` and after `b`, up to constants. -/
private theorem exists_time {a b : ℝ} (hab : a < b) : ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧
    (∀ t < a, ρ t = t - a) ∧ (∀ t, b < t → ρ t = 1 + (t - b)) ∧ ∀ t ∈ Icc a b, ρ t ∈ Icc 0 1 := by
  obtain ⟨ε, hε, hε1, hε2⟩ : ∃ ε > 0, ε ≤ 1 ∧ a + ε ≤ b - ε :=
    ⟨min 1 ((b - a) / 2), lt_min one_pos (by linarith), min_le_left _ _,
      by linarith [min_le_right 1 ((b - a) / 2)]⟩
  let s (c t : ℝ) : ℝ := Real.smoothTransition ((t - c) / ε)
  have hs (c : ℝ) : ContDiff ℝ ∞ (s c) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have h0 {c t : ℝ} (h : t ≤ c) : s c t = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) hε.le)
  have h1 {c t : ℝ} (h : c + ε ≤ t) : s c t = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div hε).2 (by linarith))
  have hs0 (c t : ℝ) : 0 ≤ s c t := Real.smoothTransition.nonneg _
  have hs1 (c t : ℝ) : s c t ≤ 1 := Real.smoothTransition.le_one _
  refine ⟨fun t => (1 - s a t) * (t - a) + s (b - ε) t * (1 + (t - b)), ?_, fun t ht => ?_,
    fun t ht => ?_, fun t ht => ?_⟩
  · exact ((contDiff_const.sub (hs a)).mul (contDiff_id.sub contDiff_const)).add
      ((hs _).mul (contDiff_const.add (contDiff_id.sub contDiff_const)))
  · simp [h0 ht.le, h0 (show t ≤ b - ε by linarith)]
  · simp [h1 (show a + ε ≤ t by linarith), h1 (show b - ε + ε ≤ t by linarith)]
  · rcases le_total t (a + ε) with h | h
    · simp only [h0 (h.trans hε2), zero_mul, add_zero]
      constructor <;> nlinarith [hs0 a t, hs1 a t, ht.1]
    · simp only [h1 h, sub_self, zero_mul, zero_add]
      rcases le_total t (b - ε) with h' | h'
      · simp [h0 h']
      · constructor <;> nlinarith [hs0 (b - ε) t, hs1 (b - ε) t, ht.2]

variable {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × S3)}
  {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {F : QuaternionBundle T}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M]
  {T' : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} {F' : QuaternionBundle T'}
  {N : Type} [TopologicalSpace N] [OrbifoldSpace (𝓡 3) N] {S : MetricFrame (𝓡 3) N 3}
  {B : QuaternionBundle S}

/-- Sections over a cylinder along the graph of a function. -/
private theorem isSmoothAt_graph {f : ℝ × N → ℍ[ℝ]} {β : N → ℝ} {y : N}
    (hf : B.cylinder.IsSmoothAt f (β y, y))
    (hβ : ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ (fun z : Cover (𝓡 3) N => β (proj z)) (lift y)) :
    B.IsSmoothAt (fun z => f (β z, z)) y := by
  have hk := S.cover.mem_source_index (lift y)
  have h1 := (InstantonKnot.MetricBundle.isSmoothAt_iff (F := B.toMetricBundle.cover.cylinder)
    (x := (β y, lift y)) (k := S.cover.index (lift y)) hk).1 hf
  exact ContMDiffAt.comp_of_eq (f := fun z : Cover (𝓡 3) N => (β (proj z), z)) h1
    (hβ.prodMk contMDiffAt_id) (Prod.ext (congrArg β (proj_lift y)) rfl)

/-- **Isomorphisms with a cylinder** give frames of the slice along graphs. -/
private theorem isSmoothAt_slice {i : OpenPartialHomeomorph (ConeManifold D) (ℝ × N)}
    {V : Set (ConeManifold D)} {φ : ConeManifold D → ℍ[ℝ]}
    (h : F.IsConjugation B.cylinder i V φ) (hV : IsOpen V) (hF : F.IsUnitFrame V fun _ => 1)
    {q : N → ConeManifold D} {y : N}
    (hq : ContMDiffAt (M' := ℝ × S3) (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (fun z : Cover (𝓡 3) N => q (proj z)) (lift y))
    (hqi : ∀ z, q z ∈ i.source ∧ (i (q z)).2 = z) (hy : q y ∈ V)
    (hr : (lift y : Cover (𝓡 3) N) ∈ regular) (p : ℍ[ℝ]) :
    B.IsSmoothAt (fun z => φ (q z) * p * (φ (q z))⁻¹) y := by
  obtain ⟨U, hU, -, hUφ⟩ := h.exists_isCovered
  obtain ⟨e, W, he⟩ := hU (q y) (hqi y).1
  have he := he.toIsLift
  have hiq (z : N) : i (q z) = ((i (q z)).1, z) := Prod.ext rfl (hqi z).2
  -- the time is smooth
  have h1 : (lift (q y) : Cover 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D)) ∈ regular := by
    rw [← he.mem_regular_iff he.lift_mem_source, he.apply_lift, hiq]
    exact ⟨trivial, hr⟩
  obtain ⟨Φ, hΦ, hΦe⟩ := ConeManifold.isLocalDiffeomorphAt_toManifold h1
  have h2 : Φ (lift (q y)) = q y := (hΦe hΦ).symm.trans (proj_lift (X := ConeManifold D) (q y))
  have h3 : q y ∈ Φ.target := h2 ▸ Φ.map_source hΦ
  have h4 : Φ.symm (q y) = lift (q y) := by
    have h4 := Φ.left_inv hΦ
    rwa [h2] at h4
  have h5 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) ∞
      (fun z : Cover (𝓡 3) N => Φ.symm (q (proj z))) (lift y) :=
    ContMDiffAt.comp_of_eq (M' := ℝ × S3) (f := fun z : Cover (𝓡 3) N => q (proj z))
      (Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds h3)) hq (congrArg q (proj_lift y))
  have h6 : ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ (fun z : Cover (𝓡 3) N => (i (q (proj z))).1) (lift y) := by
    have h7 : ContMDiffAt (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        (fun z : Cover (𝓡 3) N => e (Φ.symm (q (proj z)))) (lift y) :=
      ContMDiffAt.comp_of_eq (he.contMDiffAt he.lift_mem_source) h5 (by rw [proj_lift, h4])
    refine (contMDiff_fst.contMDiffAt.comp _ h7).congr_of_eventuallyEq ?_
    have h8 := h5.continuousAt.tendsto
    have h9 := hq.continuousAt.tendsto
    rw [proj_lift] at h8 h9
    rw [h4] at h8
    filter_upwards [h8.eventually (e.open_source.mem_nhds he.lift_mem_source),
      h9.eventually (Φ.open_target.mem_nhds h3)] with z hz hz'
    have h10 : (proj (Φ.symm (q (proj z))) : ConeManifold D) = q (proj z) :=
      (hΦe (Φ.symm.map_source hz')).trans (Φ.right_inv hz')
    exact (congrArg (fun x => (i x).1) h10.symm).trans (congrArg Prod.fst (he.proj_apply hz).symm)
  have h7 := MetricBundle.IsCovered.isFibreMap hU.symm |>.isSmoothAt (i.map_source (hqi y).1)
    (s := fun _ => 1 * p * 1⁻¹) (by
      rw [i.left_inv (hqi y).1]
      exact hF.2 _ hy p)
  have h8 : B.cylinder.IsSmoothAt (fun z => φ (i.symm z) * p * (φ (i.symm z))⁻¹)
      ((i (q y)).1, y) := by
    rw [← hiq]
    refine h7.congr_of_eventuallyEq ?_
    have h8 := i.symm.continuousAt (i.map_source (hqi y).1)
    rw [ContinuousAt, i.left_inv (hqi y).1] at h8
    filter_upwards [h8.eventually (i.open_source.mem_nhds (hqi y).1),
      h8.eventually (hV.mem_nhds hy)] with z hz hz'
    simp [hUφ _ ⟨hz, hz'⟩]
  refine (isSmoothAt_graph (β := fun z => (i (q z)).1) h8 h6).congr_of_eventuallyEq
    (.of_forall fun z => ?_)
  simp only [← hiq, i.left_inv (hqi z).1]

/-- The points which an end takes. -/
private theorem mem_target_iff {Y : Type*} [TopologicalSpace Y]
    {e : OpenPartialHomeomorph (ℝ × Y) (ConeManifold D)} {A : Set ℝ}
    (hs : ∀ x, x ∈ e.source ↔ x.1 ∈ A) {c : Y ≃ₜ S3} {a : ℝ}
    (he : ∀ t y, t ∈ A → e (t, y) = (a + t, c y)) (x : ConeManifold D) :
    x ∈ e.target ↔ (x : ℝ × S3).1 - a ∈ A := by
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · have h1 := (hs _).1 (e.map_target hx)
    have h2 := (e.right_inv hx).symm.trans (he _ _ h1)
    rw [h2]
    simpa using h1
  · have h1 : e ((x : ℝ × S3).1 - a, c.symm (x : ℝ × S3).2) = x :=
      (he _ _ hx).trans (Prod.ext (add_sub_cancel _ _) (c.apply_symm_apply _))
    exact h1 ▸ e.map_source ((hs _).2 hx)

/-- **Marked bundles over the line times the 3-sphere** with given slices at the ends. -/
private theorem exists_isConjugation_line {κ : Type*} {K K' : SliceDatum (𝓡 3)}
    {E : Set (ConeManifold D)} (hE : IsMarking 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) E)
    (hF : F.IsMarked E (fun _ : Unit =>
      (singularSet 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) ∪ E)ᶜ) fun _ _ => 1)
    {w : Set M} {O : κ → Set M} {q : κ → M → ℍ[ℝ]} (hF' : F'.IsMarked w O q)
    {j : ConeManifold D ≃ₜ M} (hj : ∀ x, ∃ e, OrbifoldSpace.IsLift (I := 𝓘(ℝ, ℝ).prod (𝓡 3))
      (I' := 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))) j.toOpenPartialHomeomorph x e)
    (hjw : ∀ x, j x ∈ w ↔ x ∈ E)
    (hS : ∀ (b : ℝ) (p : ℝ × S3), ∃ C, IsPreconnected C ∧ p ∈ C ∧ (∃ y ∈ C, b < y.1) ∧
      ∀ y ∈ C, y ∈ D.zeros ↔ p ∈ D.zeros)
    {e₁ : F.EndAt K (-1)} {e₀ : F.EndAt K' 1} {a b : ℝ} (hab : a < b) {c₁ : K.Slice ≃ₜ S3}
    {c₀ : K'.Slice ≃ₜ S3} (he₁ : ∀ t y, t < 0 → e₁.map (t, y) = (a + t, c₁ y))
    (he₀ : ∀ t y, 0 < t → e₀.map (t, y) = (b + t, c₀ y)) {B : QuaternionBundle K.frame}
    {B' : QuaternionBundle K'.frame}
    (hB : B.cylinder.AgreesAlong F'.toMetricBundle (e₁.map.trans j.toOpenPartialHomeomorph))
    (hB' : B'.cylinder.AgreesAlong F'.toMetricBundle (e₀.map.trans j.toOpenPartialHomeomorph))
    {v : Set K.Slice} {v' : Set K'.Slice} (hv : ∀ t y, (t, c₁ y) ∈ E ↔ y ∈ v)
    (hv' : ∀ t y, (t, c₀ y) ∈ E ↔ y ∈ v') {Q : κ → Set K.Slice} {r : κ → K.Slice → ℍ[ℝ]}
    (hQ : ∀ k t y, t < 0 → (j (e₁.map (t, y)) ∈ O k ↔ y ∈ Q k) ∧
      (y ∈ Q k → q k (j (e₁.map (t, y))) = r k y))
    {Q' : κ → Set K'.Slice} {r' : κ → K'.Slice → ℍ[ℝ]}
    (hQ' : ∀ k t y, 0 < t → (j (e₀.map (t, y)) ∈ O k ↔ y ∈ Q' k) ∧
      (y ∈ Q' k → q k (j (e₀.map (t, y))) = r' k y)) {g : K.Slice → ℍ[ℝ]}
    (hg : K.bundle.IsConjugation B (.refl _) (singularSet (𝓡 3) K.Slice ∪ v)ᶜ g)
    (hgr : ∀ k, ContinuousOn (fun y => (r k y)⁻¹ * g y) (Q k)) {g' : K'.Slice → ℍ[ℝ]}
    (hg' : K'.bundle.IsConjugation B' (.refl _) (singularSet (𝓡 3) K'.Slice ∪ v')ᶜ g')
    (hgr' : ∀ k, ContinuousOn (fun y => (r' k y)⁻¹ * g' y) (Q' k)) :
    ∃ φ : ConeManifold D → ℍ[ℝ],
      F.IsConjugation F' j.toOpenPartialHomeomorph
        (singularSet 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) ∪ E)ᶜ φ ∧
      (∀ k, ContinuousOn (fun x => (q k (j x))⁻¹ * φ x) (j ⁻¹' O k)) ∧
      (∃ d, ∀ t y, t < d → φ (t, c₁ y) = g y) ∧ ∃ u : K'.Slice → ℍ[ℝ],
        K'.bundle.IsConjugation K'.bundle (.refl _) (singularSet (𝓡 3) K'.Slice ∪ v')ᶜ u ∧
        ContinuousOn u (singularSet (𝓡 3) K'.Slice ∪ v')ᶜ ∧
          ∃ d, ∀ t y, d < t → φ (t, c₀ y) = g' y * u y := by
  obtain ⟨ρ, hρ, hρa, hρb, hρi⟩ := exists_time hab
  have h1 (t : ℝ) : ρ t < 0 ↔ t < a := by
    refine ⟨fun h => ?_, fun h => by rw [hρa t h]; linarith⟩
    by_contra! ht
    rcases le_or_gt t b with h2 | h2
    · exact h.not_ge (hρi t ⟨ht, h2⟩).1
    · linarith [hρb t h2]
  have h2 (t : ℝ) : 1 < ρ t ↔ b < t := by
    refine ⟨fun h => ?_, fun h => by rw [hρb t h]; linarith⟩
    by_contra! ht
    rcases lt_or_ge t a with h2 | h2
    · linarith [hρa t h2]
    · exact h.not_ge (hρi t ⟨h2, ht⟩).2
  have hs₁ (x : ℝ × K.Slice) : x ∈ e₁.map.source ↔ x.1 ∈ Iio (0 : ℝ) := by
    rw [e₁.mem_source_map, neg_one_mul, neg_pos, mem_Iio]
  have hs₀ (x : ℝ × K'.Slice) : x ∈ e₀.map.source ↔ x.1 ∈ Ioi (0 : ℝ) := by
    rw [e₀.mem_source_map, one_mul, mem_Ioi]
  let τ (x : ConeManifold D) : ℝ := ρ (x : ℝ × S3).1
  have hτ : IsSmoothFunction 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) τ :=
    hρ.contMDiff.comp (contMDiff_fst.comp ConeManifold.contMDiff_proj)
  have hτc (l m : ℝ) : IsCompact (τ ⁻¹' Icc l m) := by
    refine ((isCompact_Icc (a := min a (a + l)) (b := max b (b + m - 1))).prod
      isCompact_univ).of_isClosed_subset (isClosed_Icc.preimage
        (hρ.continuous.comp continuous_fst)) fun x hx => ⟨⟨?_, ?_⟩, mem_univ _⟩
    · by_contra! h3
      obtain ⟨h4, h5⟩ := lt_min_iff.1 h3
      have h6 := hx.1.trans_eq (hρa _ h4)
      linarith
    · by_contra! h3
      obtain ⟨h4, h5⟩ := max_lt_iff.1 h3
      have h6 := (hρb _ h4).symm.trans_le hx.2
      linarith
  have hτS (x : ConeManifold D) : ∃ C, IsPreconnected C ∧ x ∈ C ∧ (∃ y ∈ C, 1 < τ y) ∧ ∀ y ∈ C,
      y ∈ singularSet 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) ↔
        x ∈ singularSet 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) := by
    obtain ⟨C, hC, hxC, ⟨y, hy, hyb⟩, hCS⟩ := hS b x
    rw [ConeManifold.singularSet_eq]
    exact ⟨C, hC, hxC, ⟨y, hy, (h2 _).2 hyb⟩, hCS⟩
  have hτ₁ (t : ℝ) (y : K.Slice) (ht : t < 0) : τ (e₁.map (t, y)) = t := by
    rw [he₁ t y ht]
    exact (hρa _ (by linarith)).trans (add_sub_cancel_left _ _)
  have hτ₀ (t : ℝ) (y : K'.Slice) (ht : 0 < t) : τ (e₀.map (t, y)) = 1 + t := by
    rw [he₀ t y ht]
    exact (hρb _ (by linarith)).trans (by ring)
  have ht₁ : e₁.map.target = {x | τ x < 0} := Set.ext fun x =>
    (mem_target_iff hs₁ he₁ x).trans (sub_neg.trans (h1 _).symm)
  have ht₀ : e₀.map.target = {x | 1 < τ x} := Set.ext fun x =>
    (mem_target_iff hs₀ he₀ x).trans (sub_pos.trans (h2 _).symm)
  obtain ⟨φ, hφ, hφc, ⟨d, hd⟩, u, hu, huc, d', hd'⟩ := hF.exists_isConjugation_ends
    ConeManifold.isLocallyDouble ConeManifold.isSharp hE hF' (j := j.toOpenPartialHomeomorph) rfl
    hj hjw hτ hτc hτS ht₁ ht₀ hτ₁ hτ₀ hB hB' (v := v) (v' := v')
    (fun t y ht => (iff_of_eq (congrArg (· ∈ E) (he₁ t y ht))).trans (hv _ y))
    (fun t y ht => (iff_of_eq (congrArg (· ∈ E) (he₀ t y ht))).trans (hv' _ y))
    (fun k t y ht => (hQ k t y ht).1) (fun k t ht y hy => (hQ k t y ht).2 hy)
    (fun k t y ht => (hQ' k t y ht).1) (fun k t ht y hy => (hQ' k t y ht).2 hy) hg hgr hg' hgr'
  refine ⟨φ, hφ, hφc, ⟨min (a + d) a, fun t y ht => ?_⟩, u, hu, huc, max (b + d') b,
    fun t y ht => ?_⟩
  · obtain ⟨h3, h4⟩ := lt_min_iff.1 ht
    rw [← hd (t - a) y (by linarith), he₁ _ _ (by linarith), add_sub_cancel]
  · obtain ⟨h3, h4⟩ := max_lt_iff.1 ht
    rw [← hd' (t - b) y (by linarith), he₀ _ _ (by linarith), add_sub_cancel]

/-- The points off the singular set are regular. -/
theorem OrbifoldSpace.mem_regular_of_notMem_singularSet [IsNearlyDouble (𝓡 3) N]
    {y : Cover (𝓡 3) N} (hy : proj y ∉ singularSet (𝓡 3) N) : y ∈ regular := by
  by_contra h
  exact hy (proj_mem_singularSet.2 fun W hW hi => h (IsNearlyDouble.isSharp y ⟨W, hW, hi⟩))

/-- **Isomorphisms are frames of the slices** at the times at which the second bundle is a cylinder
along a graph. -/
private theorem isUnitFrame_slice [IsNearlyDouble (𝓡 3) N] {E : Set (ConeManifold D)}
    (hF : F.IsMarked E (fun _ : Unit =>
      (singularSet 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) ∪ E)ᶜ) fun _ _ => 1)
    {j : ConeManifold D ≃ₜ M} {φ : ConeManifold D → ℍ[ℝ]}
    (hφ : F.IsConjugation F' j.toOpenPartialHomeomorph
      (singularSet 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) ∪ E)ᶜ φ)
    {i : OpenPartialHomeomorph M (ℝ × N)} (hi : F'.AgreesAlong B.cylinder.toMetricBundle i)
    {c : N → S3} (hc : ∀ y : N,
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun z : Cover (𝓡 3) N => c (proj z)) (lift y)) {t : ℝ}
    (ht : ∀ y, j (t, c y) ∈ i.source ∧ (i (j (t, c y))).2 = y) {v : Set N}
    (hv : ∀ y, (t, c y) ∈ E ↔ y ∈ v) :
    B.IsUnitFrame (singularSet (𝓡 3) N ∪ v)ᶜ fun y => φ (t, c y) := by
  refine ⟨fun y => hφ.norm_eq_one _, fun y hy p => ?_⟩
  have h1 := hφ.trans_agreesAlong hi
  have h2 : (t, c y) ∈ singularSet 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) ↔
      y ∈ singularSet (𝓡 3) N := by
    obtain ⟨U, hU, -⟩ := h1.exists_isCovered
    obtain ⟨e, W, he⟩ := hU (t, c y) ⟨trivial, (ht y).1⟩
    refine he.toIsLift.mem_singularSet_iff.symm.trans ?_
    rw [singularSet_prod]
    exact (and_iff_right trivial).trans (iff_of_eq (congrArg (· ∈ _) (ht y).2))
  refine isSmoothAt_slice h1 (hF.isUnitLift.isOpen ()) (hF.isUnitLift.isUnitFrame ())
    (q := fun z => (t, c z)) (contMDiffAt_const.prodMk (hc y))
    (fun z => ⟨⟨trivial, (ht z).1⟩, (ht z).2⟩) (fun h => hy (h.imp h2.1 (hv y).1)) ?_ p
  exact mem_regular_of_notMem_singularSet (by
    rw [proj_lift]
    exact fun h => hy (.inl h))

/-- **Marked bundles over the line times the 3-sphere**, where the second one is a cylinder over the
slice `A s` where its points lie in `Y s`. -/
theorem exists_isConjugation_slices {ι κ : Type*} {A : ι → FloerSlice} {π : M → ℝ × S3}
    {c d : ∀ s, (A s).Space ≃ₜ S3}
    (hd : ∀ s (y : (A s).Space), ContMDiffAt (𝓡 3) (𝓡 3) ∞
      (fun z : Cover (𝓡 3) (A s).Space => d s (proj z)) (lift y)) {Y : ι → Set (ℝ × S3)}
    {w : Set S3} {O : κ → Set (ℝ × S3)} {q : κ → ℝ × S3 → ℍ[ℝ]} {Q : ∀ s, κ → Set (A s).Space}
    {r : ∀ s, κ → (A s).Space → ℍ[ℝ]}
    (hF' : F'.IsMarked (π ⁻¹' (univ ×ˢ w)) (fun k => π ⁻¹' O k) fun k x => q k (π x))
    (hq : ∀ s t y, (t, c s y) ∈ Y s → ∀ k, ((t, c s y) ∈ O k ↔ y ∈ Q s k) ∧
      (y ∈ Q s k → q k (t, c s y) = r s k y))
    (hi : ∀ s, ∃ i : OpenPartialHomeomorph M (ℝ × (A s).Space),
      F'.AgreesAlong (A s).bundle.cylinder.toMetricBundle i ∧
        ∀ x, π x ∈ Y s → x ∈ i.source ∧ ∀ t y, π x = (t, c s y) → i x = (t, y))
    {E : Set (ConeManifold D)} (hE : IsMarking 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) E)
    (hF : F.IsMarked E (fun _ : Unit =>
      (singularSet 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) ∪ E)ᶜ) fun _ _ => 1)
    (hEd : ∀ s t y, (t, d s y) ∈ E ↔ y ∈ c s ⁻¹' w)
    (hS : ∀ (b : ℝ) (p : ℝ × S3), ∃ C, IsPreconnected C ∧ p ∈ C ∧ (∃ y ∈ C, b < y.1) ∧
      ∀ y ∈ C, y ∈ D.zeros ↔ p ∈ D.zeros)
    {j : ConeManifold D ≃ₜ M} (hj : ∀ x, ∃ e, OrbifoldSpace.IsLift (I := 𝓘(ℝ, ℝ).prod (𝓡 3))
      (I' := 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))) j.toOpenPartialHomeomorph x e)
    (hjw : ∀ x, (π (j x)).2 ∈ w ↔ x ∈ E)
    (hπ : ∀ s t y, π (j (t, d s y)) ∈ Y s → (π (j (t, d s y))).2 = c s y)
    {v u : ι} {E₁ : QuaternionBundle (A v).frame} {S₁ : SliceTerm E₁}
    {E₀ : QuaternionBundle (A u).frame} {S₀ : SliceTerm E₀}
    {e₁ : F.EndAt ((A v).datum.withBundle E₁ S₁) (-1)}
    {e₀ : F.EndAt ((A u).datum.withBundle E₀ S₀) 1} {a b : ℝ} (hab : a < b)
    (he₁ : ∀ t y, t < 0 → e₁.map (t, y) = (a + t, d v y))
    (he₀ : ∀ t y, 0 < t → e₀.map (t, y) = (b + t, d u y))
    (hB : (A v).bundle.cylinder.AgreesAlong F'.toMetricBundle
      (e₁.map.trans j.toOpenPartialHomeomorph))
    (hB' : (A u).bundle.cylinder.AgreesAlong F'.toMetricBundle
      (e₀.map.trans j.toOpenPartialHomeomorph))
    (hY₁ : ∀ t y, t < a → π (j (t, d v y)) ∈ Y v) (hY₀ : ∀ t y, b < t → π (j (t, d u y)) ∈ Y u)
    {g₁ : (A v).Space → ℍ[ℝ]} {g₀ : (A u).Space → ℍ[ℝ]}
    (hg₁ : E₁.IsConjugation (A v).bundle (.refl _)
      (singularSet (𝓡 3) (A v).Space ∪ c v ⁻¹' w)ᶜ g₁)
    (hg₀ : E₀.IsConjugation (A u).bundle (.refl _)
      (singularSet (𝓡 3) (A u).Space ∪ c u ⁻¹' w)ᶜ g₀)
    (hgc₁ : ∀ k, ContinuousOn (fun y => (r v k y)⁻¹ * g₁ y) (Q v k))
    (hgc₀ : ∀ k, ContinuousOn (fun y => (r u k y)⁻¹ * g₀ y) (Q u k)) :
    ∃ φ : ConeManifold D → ℍ[ℝ],
      F.IsConjugation F' j.toOpenPartialHomeomorph
        (singularSet 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) ∪ E)ᶜ φ ∧
      (∃ l, ∀ t y, t < l → φ (t, d v y) = g₁ y) ∧
      (∃ g, E₀.IsConjugation E₀ (.refl _) (singularSet (𝓡 3) (A u).Space ∪ c u ⁻¹' w)ᶜ g ∧
        ContinuousOn g (singularSet (𝓡 3) (A u).Space ∪ c u ⁻¹' w)ᶜ ∧
          ∃ l, ∀ t y, l < t → φ (t, d u y) = g₀ y * g y) ∧
      ∀ s (J : Set ℝ), (∀ t ∈ J, ∀ y, π (j (t, d s y)) ∈ Y s) →
        (∀ t ∈ J, (A s).bundle.IsUnitFrame (singularSet (𝓡 3) (A s).Space ∪ c s ⁻¹' w)ᶜ
          fun y => φ (t, d s y)) ∧
        ∀ k, ContinuousOn (fun x : ℝ × (A s).Space => (r s k x.2)⁻¹ * φ (x.1, d s x.2))
          (J ×ˢ Q s k) := by
  have h1 (s t y) (h : π (j (t, d s y)) ∈ Y s) (k) : (π (j (t, d s y)) ∈ O k ↔ y ∈ Q s k) ∧
      (y ∈ Q s k → q k (π (j (t, d s y))) = r s k y) := by
    have h0 : π (j (t, d s y)) = ((π (j (t, d s y))).1, c s y) := Prod.ext rfl (hπ s t y h)
    rw [h0] at h ⊢
    exact hq s _ y h k
  have hQ₁ (k t y) (ht : t < 0) : (j (e₁.map (t, y)) ∈ π ⁻¹' O k ↔ y ∈ Q v k) ∧
      (y ∈ Q v k → q k (π (j (e₁.map (t, y)))) = r v k y) := by
    rw [he₁ t y ht]
    exact h1 v _ y (hY₁ _ y (by linarith)) k
  have hQ₀ (k t y) (ht : 0 < t) : (j (e₀.map (t, y)) ∈ π ⁻¹' O k ↔ y ∈ Q u k) ∧
      (y ∈ Q u k → q k (π (j (e₀.map (t, y)))) = r u k y) := by
    rw [he₀ t y ht]
    exact h1 u _ y (hY₀ _ y (by linarith)) k
  obtain ⟨φ, hφ, hφc, h2, h3⟩ := exists_isConjugation_line (K := (A v).datum.withBundle E₁ S₁)
    (K' := (A u).datum.withBundle E₀ S₀) hE hF hF' hj
    (fun x => (and_iff_right trivial).trans (hjw x)) hS (e₁ := e₁) (e₀ := e₀) hab (c₁ := d v)
    (c₀ := d u) he₁ he₀ hB hB' (hEd v) (hEd u) hQ₁ hQ₀ hg₁ hgc₁ hg₀ hgc₀
  refine ⟨φ, hφ, h2, h3, fun s J hJ => ⟨fun t ht => ?_, fun k => ?_⟩⟩
  · obtain ⟨i, hi, hix⟩ := hi s
    refine isUnitFrame_slice hF hφ hi (hd s) (fun y => ?_) (hEd s t)
    have h4 := hix _ (hJ t ht y)
    exact ⟨h4.1, congrArg Prod.snd (h4.2 _ y (Prod.ext rfl (hπ s t y (hJ t ht y))))⟩
  · have h4 : Continuous fun x : ℝ × (A s).Space => ((x.1, d s x.2) : ConeManifold D) :=
      continuous_fst.prodMk ((d s).continuous.comp continuous_snd)
    refine ((hφc k).comp h4.continuousOn fun x hx => ?_).congr fun x hx => ?_
    · exact (h1 s _ _ (hJ _ hx.1 _) k).1.2 hx.2
    · exact congrArg (fun p => p⁻¹ * _) ((h1 s _ _ (hJ _ hx.1 _) k).2 hx.2).symm

end FurtherProofs.Orbifold
