/-
Punctures of bundles which are the same near a closed set.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SameFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Existence

/-!
# Punctures of bundles which are the same near a closed set

Two bundles over a four-orbifold with ends, which are the same near a closed set `C` that contains
the ends, may have the same cones at some other points.  With ends in the place of these points they
are the same near `C` and near the new ends.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_puncture_of_isRelative`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Function TopologicalSpace

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ ι : Type*} {N : κ → SliceDatum J}
  {N₀ : ι → SliceDatum J} {ε : κ → ℝ} {q : ι → M}
  {c : ∀ i, OpenPartialHomeomorph (ℝ × (N₀ i).Slice) M} {r : ι → ℝ} {O : Opens M} {C K : Set M}
  {T T₁ : MetricFrame I M 4} {T' T₁' : MetricFrame I O 4} {F : QuaternionBundle T}
  {F₁ : QuaternionBundle T₁} {F' : QuaternionBundle T'} {F₁' : QuaternionBundle T₁'}
  {W : F.Ends N ε} {W' : F'.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1)}
  {j : OpenPartialHomeomorph O M}

namespace CutCones

variable (d : CutCones I q c r O K)

omit [J.Boundaryless] in
/-- The bundles with the new ends are the same near `C` and near the new ends. -/
private theorem isRelative (hWC : ∀ x, 0 < W.time x → x ∈ C) (hCK : Disjoint C d.region)
    (hj : ∀ y, j y = y) (h : F₁.IsRelative F C)
    {W₁ : F₁.Ends N ε} {W₁' : F₁'.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1)}
    (p : QuaternionBundle.Ends.Puncture W' W j q d.region)
    (p₁ : QuaternionBundle.Ends.Puncture W₁' W₁ j q d.region)
    (hT : T₁'.IsIdentification T' (.refl O))
    (hW' : ∀ i p, (W'.endAt (.inr i)).map p = d.map i (p.1 + 1, p.2))
    (hF : ∀ i (hs : IsOpen {p : ℝ × (N₀ i).Slice | 11 / 12 < p.1}),
      (N₀ i).bundle.cylinder.toMetricBundle.IsIdentification F'.toMetricBundle
        ((d.map i).restrOpen _ hs))
    (hF₁ : ∀ i (hs : IsOpen {p : ℝ × (N₀ i).Slice | 11 / 12 < p.1}),
      (N₀ i).bundle.cylinder.toMetricBundle.IsIdentification F₁'.toMetricBundle
        ((d.map i).restrOpen _ hs)) : F₁'.IsRelative F' (p.outer C) where
  isIdentification_frame := hT
  exists_isIdentification := by
    obtain ⟨K₁, hK₁, -, hKC, e⟩ := h.exists_isIdentification
    set D : Set O := {y | ((y : M) ∈ K₁ ∨ (y : M) ∈ d.region) ∧ d.time y ≤ 23 / 24}
    have hD : IsClosed D :=
      ((hK₁.union p.isClosed).preimage continuous_subtype_val).inter
        (isClosed_le d.isSmoothFunction_time.continuous continuous_const)
    have hDC : Disjoint D (p.outer C) := disjoint_left.2 fun y hy hyC => by
      rcases hyC with hyC | hyC
      · rw [mem_preimage, hj] at hyC
        exact hy.1.elim (fun h => disjoint_left.1 hKC h hyC) fun h => disjoint_left.1 hCK hyC h
      · have h1 : y ∈ {y | 1 ≤ d.time y} := closure_minimal (iUnion_subset fun i z hz => by
          obtain ⟨x, hx, rfl⟩ := (W'.endAt (.inr i)).map.image_source_eq_target.ge hz
          have hx' : 0 < 1 * x.1 := ((W'.endAt (.inr i)).mem_source_map x).1 hx
          show 1 ≤ d.time _
          rw [hW', d.time_map i _ (by show 0 ≤ x.1 + 1; linarith)]
          show 1 ≤ x.1 + 1
          linarith) (isClosed_le continuous_const d.isSmoothFunction_time.continuous) hyC
        have h2 : 1 ≤ d.time y := h1
        linarith [hy.2]
    refine ⟨D, hD, (W'.isEndSystem.isCompact_le 0).of_isClosed_subset hD fun y hy =>
      not_lt.1 fun h => disjoint_left.1 hDC hy (p.mem_outer hWC y h), hDC,
        .of_forall_exists fun y hy => ?_⟩
    by_cases hy' : 11 / 12 < d.time y
    · obtain ⟨i, x, hx, rfl⟩ := d.exists_map_eq y (by linarith)
      rw [d.time_map i x hx] at hy'
      have hs : IsOpen {p : ℝ × (N₀ i).Slice | 11 / 12 < p.1} :=
        isOpen_lt continuous_const continuous_fst
      set g := (d.map i).restrOpen _ hs
      have h5 : d.map i x ∈ g.target :=
        g.map_source ⟨(d.source_eq i).ge (show -1 < x.1 by linarith), hy'⟩
      exact ⟨g.symm.trans g, (hF₁ i hs).symm.trans (hF i hs), ⟨h5, g.map_target h5⟩,
        eventually_of_mem (g.open_target.mem_nhds h5) fun z hz => (g.right_inv hz).symm⟩
    · have h1 : (y : M) ∉ K₁ ∧ (y : M) ∉ d.region :=
        not_or.1 fun h => hy ⟨h, by linarith⟩
      set g := j.trans (.ofSet _ p.isClosed.isOpen_compl)
      have hg : y ∈ g.source := ⟨p.source_eq.ge (mem_univ y), show j y ∈ d.regionᶜ from hj y ▸ h1.2⟩
      refine ⟨_, (p₁.isIdentification.trans e).trans p.isIdentification.symm,
        ⟨⟨hg, ?_⟩, g.map_source hg⟩, eventually_of_mem (g.open_source.mem_nhds hg) fun z hz =>
          (g.left_inv hz).symm⟩
      show j y ∈ K₁ᶜ
      exact hj y ▸ h1.1
  exists_isBundleMap y := by
    obtain ⟨P, hP, U, b, hyP, hU⟩ := h.exists_isBundleMap (j y)
    have hy (y : O) : y ∈ j.source := p.source_eq ▸ mem_univ y
    have h1 := (p₁.isBundleMap.trans hU).trans (p.isBundleMap.symm p.isPositive)
    have hP' : IsOpen (j ⁻¹' P) :=
      hP.preimage (continuousOn_univ.1 (p.source_eq ▸ j.continuousOn))
    have h2 := h1.of_eqOnSource (i := .ofSet _ hP') ⟨ext fun z =>
      ⟨fun hz => ⟨⟨hy z, hz⟩, j.map_source (hy z)⟩, fun hz => hz.1.2⟩,
        fun z _ => (j.left_inv (hy z)).symm⟩
    obtain ⟨V, b', h3, -⟩ := ((hT.restrOpen hP').of_eqOnSource (i := .ofSet _ hP')
      ⟨(univ_inter _).symm, fun _ _ => rfl⟩).exists_isBundleMap h2.map_mul h2.isCovered
    exact ⟨_, hP', V, b', hyP, h3⟩

end CutCones

/-- **Ends in the place of points** for all bundles which are the same near a closed set `C` and
have the same cones near the points.  They are the same near `C` and near the new ends. -/
theorem QuaternionBundle.Ends.exists_puncture_of_isRelative [T2Space M] [Finite ι] (W : F.Ends N ε)
    (hq : q.Injective) (hF : ∀ i, F.IsConeAt (N₀ i) (q i) (c i) (r i))
    (hO : ∀ x, x ∈ O ↔ ∀ i, x ≠ q i) (hK : ∀ i, K ∈ 𝓝 (q i)) (hC : IsClosed C)
    (hWC : ∀ x, 0 < W.time x → x ∈ C) (hqC : ∀ i, q i ∉ C) :
    ∃ (K' : Set M) (T' : MetricFrame I O 4) (F' : QuaternionBundle T')
      (W' : F'.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1)) (j : OpenPartialHomeomorph O M)
      (p : Puncture W' W j q K'), K' ⊆ K ∧ Disjoint C K' ∧ (∀ y, j y = y) ∧
        ∀ {T₁ : MetricFrame I M 4} {F₁ : QuaternionBundle T₁} (h : F₁.IsRelative F C),
          (∀ i, F₁.IsConeAt (N₀ i) (q i) (c i) (r i)) →
            ∃ (T₁' : MetricFrame I O 4) (F₁' : QuaternionBundle T₁')
              (h' : F₁'.IsRelative F' (p.outer C)),
              Nonempty (Puncture (h'.ends W' (p.mem_outer hWC)) (h.ends W hWC) j q K') := by
  obtain ⟨j, hj, hjs, hjt⟩ := T.exists_inclusion hO
  have hK' (i : ι) : K ∩ Cᶜ ∈ 𝓝 (q i) := inter_mem (hK i) (hC.isOpen_compl.mem_nhds (hqC i))
  have hqK (i : ι) : q i ∈ K ∩ Cᶜ := mem_of_mem_nhds (hK' i)
  have hW : ∀ x ∈ K ∩ Cᶜ, W.time x ≤ 0 := fun x hx => not_lt.1 fun h => hx.2 (hWC x h)
  obtain ⟨d⟩ := exists_cutCones hF hq hO hK' hj hjt
  have hdK := d.region_subset hqK
  have hCK : Disjoint C d.region := disjoint_left.2 fun x hx h => (hdK h).2 hx
  obtain ⟨T', F', W', hT', ⟨p⟩, hW', hF'⟩ := d.exists_puncture hF hq hO hqK hj hjs hjt W hW
  refine ⟨d.region, T', F', W', j, p, hdK.trans inter_subset_left, hCK, hj, fun {T₁ F₁} h hF₁ => ?_⟩
  obtain ⟨T₁', F₁', W₁', hT₁', ⟨p₁⟩, hW₁', hF₁'⟩ :=
    d.exists_puncture hF₁ hq hO hqK hj hjs hjt (h.ends W hWC) hW
  have hWW (i : ι) (x : ℝ × (N₀ i).Slice) :
      (W'.endAt (.inr i)).map x = (W₁'.endAt (.inr i)).map x := (hW' i x).trans (hW₁' i x).symm
  refine ⟨T₁', F₁', d.isRelative hWC hCK hj h p p₁
    (hT₁'.isIdentification hT' h.isIdentification_frame F₁ F hj hjs) hW' hF' hF₁', ⟨{ p₁ with
      apply_inl := p.apply_inl
      apply_inr_mem := p.apply_inr_mem
      tendsto := p.tendsto
      exists_rays := p.exists_rays
      exists_factor_eq := fun i => (p₁.exists_factor_eq i).imp fun _ hr x hx =>
        (congrArg p₁.factor (hWW i x)).trans (hr x hx)
      exists_static := ?_ }⟩⟩
  obtain ⟨A, R, hA, hβ⟩ := p₁.exists_static
  exact ⟨A, R, hA, fun i => (hβ i).imp fun _ h x y hx hy => h x y hx ((hWW i x).symm.trans hy)⟩

end FurtherProofs.Orbifold
