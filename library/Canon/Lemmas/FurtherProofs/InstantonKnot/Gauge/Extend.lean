/-
Metrics and bundles which are prescribed along a piece of a manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Gram
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Interpolate
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Measurable
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.RegaugeDivergence
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Union
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Metrics and bundles which are prescribed along a piece

Let a manifold carry a metric and a bundle of quaternion algebras with a connection, and let an open
piece of it carry others, so that the bundles are isomorphic over the piece.  Then there are a
metric and a connection which are those of the piece near a given closed part of it, and the first
ones off the piece.  So metrics and connections need not fit together when manifolds are glued.

## Main definition

* `FurtherProofs.InstantonKnot.MetricBundle.IsCovered`: isomorphisms of bundles over a partial
  diffeomorphism.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_extension`.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology Matrix MeasureTheory
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {j : OpenPartialHomeomorph N M}

namespace MetricBundle

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The map `U x` of the fibres over `x` and `j x`, in gauges. -/
def readMap (F' : MetricBundle T' V) (F : MetricBundle T V) (j : OpenPartialHomeomorph N M)
    (U : N → V ≃ₗᵢ[ℝ] V) (k : T.Index) (l : T'.Index) (x : N) : V →L[ℝ] V :=
  ((F'.turn l x).symm.trans ((U x).trans (F.turn k (j x)))).toContinuousLinearEquiv

/-- The maps `U x` are an isomorphism of the bundles `F'` and `F` over the partial diffeomorphism
`j`. -/
def IsCovered (F' : MetricBundle T' V) (F : MetricBundle T V) (j : OpenPartialHomeomorph N M)
    (U : N → V ≃ₗᵢ[ℝ] V) : Prop :=
  ∀ k l x, x ∈ j.source → j x ∈ T.source k → x ∈ T'.source l →
    ContMDiffAt I' 𝓘(ℝ, V →L[ℝ] V) ∞ (F'.readMap F j U k l) x

variable [FiniteDimensional ℝ V]

/-- An isomorphism of bundles is measurable. -/
theorem measurable_of_isCovered {F' : MetricBundle T' V} {F : MetricBundle T V} {U : N → V ≃ₗᵢ[ℝ] V}
    (hU : F'.IsCovered F j U) (p : V) : ∃ w : M → V, @Measurable M V (borel M) (borel V) w ∧
      ∀ y ∈ j.target, w y = U (j.symm y) p := by
  classical
  borelize M N V
  have := T.countable_index
  have := T'.countable_index
  refine ⟨fun y => if y ∈ j.target then U (j.symm y) p else 0, ?_, fun y hy => if_pos hy⟩
  let s : Option (T.Index × T'.Index) → Set M := fun p => p.elim j.targetᶜ fun p =>
    j.target ∩ j.symm ⁻¹' T'.source p.2 ∩ T.source p.1
  refine measurable_of_forall_restrict (s := s) ?_ ?_ ?_
  · rintro (_ | ⟨k, m⟩)
    · exact j.open_target.measurableSet.compl
    · exact ((j.isOpen_inter_preimage_symm (T'.isOpen_source m)).inter
        (T.isOpen_source k)).measurableSet
  · intro y
    by_cases hy : y ∈ j.target
    · exact ⟨some (T.index y, T'.index (j.symm y)), ⟨hy, T'.mem_source_index _⟩,
        T.mem_source_index y⟩
    · exact ⟨none, hy⟩
  · rintro (_ | ⟨k, m⟩)
    · have h1 : (fun y : s none => if (y : M) ∈ j.target then U (j.symm y) p else 0) = fun _ => 0 :=
        funext fun y => if_neg (show (y : M) ∉ j.target from y.2)
      rw [h1]
      exact measurable_const
    · let b := stdOrthonormalBasis ℝ V
      let g (x : N) : V →L[ℝ] V :=
        ((F'.turn m x).symm.trans ((U x).trans (F.turn k (j x)))).toContinuousLinearEquiv
      have hg (i : Fin (Module.finrank ℝ V)) :
          Measurable fun y : s (some (k, m)) => g (j.symm y) (b i) := by
        have h1 : ContinuousOn (fun y => g (j.symm y) (b i)) (s (some (k, m))) := fun y hy =>
          (((hU k m (j.symm y) (j.map_target hy.1.1) (by rw [j.right_inv hy.1.1]; exact hy.2)
            hy.1.2).continuousAt.comp (j.continuousAt_symm hy.1.1)).clm_apply
              continuousAt_const).continuousWithinAt
        exact h1.domRestrict.measurable
      have h2 : Measurable fun y : s (some (k, m)) => j.symm y :=
        (j.continuousOn_symm.mono fun y hy => hy.1.1).domRestrict.measurable
      have h3 : (fun y : s (some (k, m)) => if (y : M) ∈ j.target then U (j.symm y) p else 0) =
          fun y : s (some (k, m)) => ∑ i, (∑ l, ⟪b l, F'.turn m (j.symm y) p⟫ *
            ⟪F.turn k y (b i), g (j.symm y) (b l)⟫) • b i := by
        funext y
        have h4 : U (j.symm y) p = (F.turn k y).symm (g (j.symm y) (F'.turn m (j.symm y) p)) := by
          simp [g, j.right_inv y.2.1.1]
        rw [if_pos y.2.1.1, h4]
        conv_lhs => rw [← b.sum_repr ((F.turn k y).symm _)]
        refine Finset.sum_congr rfl fun i _ => congrArg (· • b i) ?_
        rw [b.repr_apply_apply, ← (F.turn k y).inner_map_map, LinearIsometryEquiv.apply_symm_apply]
        conv_lhs => rw [← b.sum_repr (F'.turn m (j.symm y) p), map_sum, inner_sum]
        exact Finset.sum_congr rfl fun l _ => by
          rw [map_smul, real_inner_smul_right, b.repr_apply_apply]
      rw [h3]
      refine Finset.measurable_fun_sum _ fun i _ => (Finset.measurable_fun_sum _ fun l _ =>
        (Measurable.inner measurable_const ((F'.measurable_turn m p).comp h2)).mul
          (((F.measurable_turn k (b i)).comp measurable_subtype_coe).inner (hg l))).smul_const _

end MetricBundle

/-- Another metric has the same orientation. -/
theorem MetricFrame.isPositive_stretch (T : MetricFrame I M n) (G : T.Stretch) :
    (T.stretch G).IsPositive T (.refl M) :=
  ⟨contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn, fun x _ => ⟨G.toFun x, G.det_pos x,
    fun i => by
      show mfderiv I I id x (∑ l, G.toFun x i l • T.frame l x) = _
      rw [mfderiv_id]
      rfl⟩⟩

namespace QuaternionBundle

variable {F' : QuaternionBundle T'} {F : QuaternionBundle T} {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- After a change of the frames of the manifold and of the fibres, an isometry which is covered by
an isomorphism of bundles is given by the identity on the fibres. -/
theorem exists_isIsomorphism_regauge (hj : T'.IsIsometry T j)
    (hmul : ∀ x p q, U x (p * q) = U x p * U x q) (hU : F'.IsCovered F.toMetricBundle j U) :
    ∃ (S : M → Matrix (Fin n) (Fin n) ℝ)
      (hS : ∀ y, S y ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
      (hm : ∀ i l, Measurable[borel M] fun y => S y i l) (U₁ : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (hU₁ : ∀ k p, @Measurable M ℍ[ℝ] (borel M) (borel ℍ[ℝ]) fun y => F.turn k y ((U₁ y).symm p))
      (hm₁ : ∀ x p q, U₁ x (p * q) = U₁ x p * U₁ x q),
      F'.IsIsomorphism (F.regauge hS hm U₁ hU₁ hm₁).toMetricBundle j ∧
        (∀ x ∈ j.source, U₁ (j x) = (U x).symm) ∧
          ∀ y ∉ j.target, S y = 1 ∧ U₁ y = .refl ℝ ℍ[ℝ] := by
  classical
  obtain ⟨S, hS, hm, hT, hS1⟩ := hj.exists_regauge
  let U' : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := fun y =>
    if y ∈ j.target then (U (j.symm y)).symm else .refl ℝ ℍ[ℝ]
  have hU'1 {y : M} (hy : y ∉ j.target) : U' y = .refl ℝ ℍ[ℝ] := if_neg hy
  have hU'2 {x : N} (hx : x ∈ j.source) : U' (j x) = (U x).symm := by
    simp only [U', if_pos (j.map_source hx), j.left_inv hx]
  have hU'm (k : T.Index) (p : ℍ[ℝ]) :
      @Measurable M ℍ[ℝ] (borel M) (borel ℍ[ℝ]) fun y => F.turn k y ((U' y).symm p) := by
    obtain ⟨w, hw, hw1⟩ := MetricBundle.measurable_of_isCovered hU p
    borelize M ℍ[ℝ]
    have h1 : Measurable fun y => (U' y).symm p := by
      have h2 : (fun y => (U' y).symm p) = fun y => if y ∈ j.target then w y else p :=
        funext fun y => by
          by_cases hy : y ∈ j.target
          · simp only [U', if_pos hy, hw1 y hy, LinearIsometryEquiv.symm_symm]
          · simp only [if_neg hy, hU'1 hy]
            rfl
      rw [h2]
      exact hw.ite j.open_target.measurableSet measurable_const
    exact (F.stronglyMeasurable_turn k h1.stronglyMeasurable).measurable
  have hU'mul (y : M) (p q : ℍ[ℝ]) : U' y (p * q) = U' y p * U' y q := by
    by_cases hy : y ∈ j.target
    · simp only [U', if_pos hy]
      exact (U (j.symm y)).injective (by simp [hmul])
    · rw [hU'1 hy]
      rfl
  refine ⟨S, hS, hm, U', hU'm, hU'mul, ⟨hT, fun {k l x} hx hk hl => ?_⟩, fun x hx => hU'2 hx,
    fun y hy => ⟨hS1 y hy, hU'1 hy⟩⟩
  refine (hU k l x hx hk hl).congr_of_eventuallyEq ?_
  filter_upwards [j.open_source.mem_nhds hx] with y hy
  refine ContinuousLinearMap.ext fun p => ?_
  show F.turn k (j y) ((U' (j y)).symm ((F'.turn l y).symm p)) = _
  rw [hU'2 hy]
  rfl

/-- The same, in terms of the identity of `M`. -/
theorem exists_isIsomorphism (hj : T'.IsIsometry T j) (hmul : ∀ x p q, U x (p * q) = U x p * U x q)
    (hU : F'.IsCovered F.toMetricBundle j U) :
    ∃ (T₁ : MetricFrame I M n) (F₁ : QuaternionBundle T₁) (U₁ : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
      T₁.IsPositive T (.refl M) ∧ F.IsCovered F₁.toMetricBundle (.refl M) U₁ ∧
        (∀ x p q, U₁ x (p * q) = U₁ x p * U₁ x q) ∧ (∀ x ∈ j.source, U₁ (j x) = (U x).symm) ∧
          F'.IsIsomorphism F₁.toMetricBundle j ∧ (∀ {s : Set M} (hs : IsOpen s),
            Disjoint s j.target →
              F.IsIdentification F₁.toMetricBundle (OpenPartialHomeomorph.ofSet s hs)) ∧
            ∃ g : T.Index → T₁.Index, ∀ k, T₁.source (g k) = T.source k ∧
              T₁.gauge (g k) = T.gauge k ∧ ∀ x p, F₁.turn (g k) x (U₁ x p) = F.turn k x p := by
  obtain ⟨S, hS, hm, U', hU'm, hU'mul, h, hU'2, h1⟩ := exists_isIsomorphism_regauge hj hmul hU
  refine ⟨T.regauge S hS hm, F.regauge hS hm U' hU'm hU'mul, U',
    ⟨contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn, fun x _ => ⟨S x, ?_, fun i => ?_⟩⟩,
    fun k l x _ hk hl => ?_, hU'mul, hU'2, h,
    fun hs hd => MetricBundle.isIdentification_of_gauge ?_ id (fun k x hx hk => hk) ?_ ?_,
    id, fun k => ⟨rfl, T.gauge_regauge hS hm k, fun x p =>
      congrArg (F.turn k x) ((U' x).symm_apply_apply p)⟩⟩
  · rw [(Matrix.mem_specialOrthogonalGroup_iff.1 (hS x)).2]
    exact one_pos
  · show mfderiv I I id x (∑ l, S x i l • T.frame l x) = _
    rw [mfderiv_id]
    rfl
  · refine (F.contMDiffAt_change hk hl).congr_of_eventuallyEq (.of_forall fun y => ?_)
    refine ContinuousLinearMap.ext fun p => ?_
    show F.turn k y ((U' y).symm (U' y ((F.turn l y).symm p))) = _
    rw [LinearIsometryEquiv.symm_apply_apply]
    rfl
  · refine ⟨contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn, fun i x hx => ?_⟩
    show mfderiv I I id x (T.frame i x) = ∑ l, S x i l • T.frame l x
    rw [mfderiv_id, (h1 x (disjoint_left.1 hd hx)).1]
    simp [Matrix.one_apply]
  · intro k x hx
    show (U' x).symm.trans (F.turn k x) = F.turn k x
    rw [(h1 x (disjoint_left.1 hd hx)).2]
    rfl
  · intro k i x hx
    show ∑ l, S x i l • F.form k l x = F.form k i x
    rw [(h1 x (disjoint_left.1 hd hx)).1]
    simp [Matrix.one_apply]

omit [IsManifold I ∞ M] [ChartedSpace H M] in
private theorem ofSet_trans_ofSet_eqOnSource {s : Set M} (hs : IsOpen s) :
    OpenPartialHomeomorph.ofSet s hs ≈
      (OpenPartialHomeomorph.ofSet s hs).trans (OpenPartialHomeomorph.ofSet s hs) := by
  rw [OpenPartialHomeomorph.ofSet_trans_ofSet]
  exact ⟨(inter_self s).symm, fun x _ => rfl⟩

/-- **Metrics and bundles which are prescribed along a piece**, with the same gauges. -/
theorem exists_extension_source [FiniteDimensional ℝ E] [CompleteSpace E'] [T2Space M]
    [SigmaCompactSpace M] (hj : T'.IsPositive T j) (hmul : ∀ x p q, U x (p * q) = U x p * U x q)
    (hU : F'.IsCovered F.toMetricBundle j U) {C : Set M} (hC : IsClosed C) (hCj : C ⊆ j.target) :
    ∃ (T₁ : MetricFrame I M n) (F₁ : QuaternionBundle T₁) (U₁ : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (s : Set N)
      (hs : IsOpen s) (D : Set M) (hD : IsOpen D), (∃ (G : T.Stretch) (g : T.Index → T₁.Index),
        (∀ x, (G.toFun x).PosDef) ∧ ∀ k, T₁.source (g k) = T.source k ∧
          T₁.gauge (g k) = (T.stretch G).gauge k ∧ ∀ x p, F₁.turn (g k) x (U₁ x p) = F.turn k x p) ∧
      (T₁.IsPositive T (.refl M) ∧ F.IsCovered F₁.toMetricBundle (.refl M) U₁ ∧
        (∀ x p q, U₁ x (p * q) = U₁ x p * U₁ x q) ∧
          ∀ x ∈ (j.restrOpen s hs).source, U₁ (j x) = (U x).symm) ∧
        C ⊆ (j.restrOpen s hs).target ∧ j.targetᶜ ⊆ D ∧
          F'.IsIdentification F₁.toMetricBundle (j.restrOpen s hs) ∧
            F.IsIdentification F₁.toMetricBundle (OpenPartialHomeomorph.ofSet D hD) := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  -- two functions which are one near `C`
  have hcut {O : Set M} (hO : IsOpen O) (hCO : C ⊆ O) : ∃ (φ : M → ℝ) (W : Set M),
      ContMDiff I 𝓘(ℝ) ∞ φ ∧ (∀ y, 0 ≤ φ y) ∧ (∀ y, φ y ≤ 1) ∧ tsupport φ ⊆ O ∧ IsOpen W ∧ C ⊆ W ∧
        ∀ y ∈ W, φ y = 1 := by
    obtain ⟨u, hu, hCu, huO⟩ := normal_exists_closure_subset hC hO hCO
    obtain ⟨f, h1, h2, h3⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := ⊤) hC
      (hCu.trans (interior_maximal subset_closure hu))
    obtain ⟨W, hW, hCW, hW1⟩ := eventually_nhdsSet_iff_exists.1 h1
    refine ⟨f, W, f.contMDiff, fun y => (h3 y).1, fun y => (h3 y).2, ?_, hW, hCW, hW1⟩
    exact (closure_minimal (fun y (hy : f y ≠ 0) => by_contra fun h => hy (h2 y h))
      isClosed_closure).trans huO
  obtain ⟨φ, O, hφ, hφ0, hφ1, hφs, hO, hCO, hO1⟩ := hcut j.open_target hCj
  obtain ⟨ψ, W, hψ, -, -, hψs, hW, hCW, hW1⟩ := hcut hO hCO
  have hOj : O ⊆ tsupport φ := fun y hy =>
    subset_tsupport φ (show φ y ≠ 0 by rw [hO1 y hy]; exact one_ne_zero)
  have hWO : W ⊆ O := fun y hy =>
    hψs (subset_tsupport ψ (show ψ y ≠ 0 by rw [hW1 y hy]; exact one_ne_zero))
  obtain ⟨G, hG1, hG⟩ := MetricFrame.exists_isIsometry_stretch hj hφ hφ0 hφ1 hφs
  have hs := j.isOpen_inter_preimage hO
  have hs' := j.isOpen_inter_preimage hW
  obtain ⟨T₁, F₁, U₁, hT₁, hU₁, hm₁, hU₁', h1, h2, g, hg⟩ :=
    exists_isIsomorphism (F := F.stretch G) (hG hs fun x hx => hO1 _ hx.2.2) hmul
      fun k l x hx => hU k l x hx.1
  have hOt : O ⊆ (j.restrOpen _ hs).target := fun y hy =>
    ⟨hφs (hOj hy), j.map_target (hφs (hOj hy)), by
      rwa [mem_preimage, j.right_inv (hφs (hOj hy))]⟩
  obtain ⟨F₂, ht, hf, h3⟩ := exists_interpolation h1 hψ (hψs.trans hOt)
  have hD := (isClosed_tsupport φ).isOpen_compl
  refine ⟨T₁, F₂, U₁, _, hs', _, hD, ⟨G, g, fun x => (hG1 x).1, by rwa [ht]⟩,
    ⟨(hT₁.trans (T.isPositive_stretch G)).of_eqOnSource ?_, fun k l x hx hk hl => ?_, hm₁,
      fun x hx => hU₁' x ⟨hx.1, hx.1, hWO hx.2.2⟩⟩, fun y hy => ⟨hCj hy, j.map_target (hCj hy), ?_⟩,
    compl_subset_compl.2 hφs, (h3 hs' fun x hx => hW1 _ hx.2).of_eqOnSource ?_, ?_⟩
  · rw [OpenPartialHomeomorph.refl_trans]
  · unfold MetricBundle.readMap
    rw [ht]
    exact hU₁ k l x hx hk hl
  · rw [mem_preimage, j.right_inv (hCj hy)]
    exact hCW hy
  · refine ⟨?_, fun x _ => rfl⟩
    show j.source ∩ (j.source ∩ j ⁻¹' W) = j.source ∩ (j.source ∩ j ⁻¹' O) ∩ (j.source ∩ j ⁻¹' W)
    ext x
    exact ⟨fun h => ⟨⟨h.1, h.1, hWO h.2.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  · have h4 : F.IsIdentification (F.stretch G).toMetricBundle
        (OpenPartialHomeomorph.ofSet _ hD) := by
      refine MetricBundle.isIdentification_of_gauge ⟨contMDiff_id.contMDiffOn,
        contMDiff_id.contMDiffOn, fun i x hx => ?_⟩ id (fun k x hx hk => hk) (fun _ _ _ => rfl)
        fun k i x hx => ?_
      · show mfderiv I I id x (T.frame i x) = ∑ l, G.toFun x i l • T.frame l x
        rw [mfderiv_id, (hG1 x).2 (image_eq_zero_of_notMem_tsupport hx)]
        simp [Matrix.one_apply]
      · show ∑ l, G.toFun x i l • F.form k l x = F.form k i x
        rw [(hG1 x).2 (image_eq_zero_of_notMem_tsupport hx)]
        simp [Matrix.one_apply]
    have h5 := h2 hD (disjoint_left.2 fun y hy hy' => hy (hOj (by
      have := hy'.2.2
      rwa [mem_preimage, j.right_inv hy'.1] at this)))
    have h6 : F₁.IsIdentification F₂.toMetricBundle (OpenPartialHomeomorph.ofSet _ hD) :=
      MetricBundle.isIdentification_of_gauge (F₁.isIdentification_ofSet hD).toIsIdentification id
        (fun k x hx hk => hk) (fun k x _ => congrFun (congrFun ht k) x) fun k i x hx =>
          hf k i x (image_eq_zero_of_notMem_tsupport fun h => hx (hOj (hψs h)))
    exact ((h4.trans h5).of_eqOnSource (ofSet_trans_ofSet_eqOnSource hD)).trans h6
      |>.of_eqOnSource (ofSet_trans_ofSet_eqOnSource hD)

/-- **Metrics and bundles which are prescribed along a piece.** -/
theorem exists_extension [FiniteDimensional ℝ E] [CompleteSpace E'] [T2Space M]
    [SigmaCompactSpace M] (hj : T'.IsPositive T j) (hmul : ∀ x p q, U x (p * q) = U x p * U x q)
    (hU : F'.IsCovered F.toMetricBundle j U) {C : Set M} (hC : IsClosed C) (hCj : C ⊆ j.target) :
    ∃ (T₁ : MetricFrame I M n) (F₁ : QuaternionBundle T₁) (U₁ : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (s : Set N)
      (hs : IsOpen s) (D : Set M) (hD : IsOpen D),
      (T₁.IsPositive T (.refl M) ∧ F.IsCovered F₁.toMetricBundle (.refl M) U₁ ∧
        (∀ x p q, U₁ x (p * q) = U₁ x p * U₁ x q) ∧
          ∀ x ∈ (j.restrOpen s hs).source, U₁ (j x) = (U x).symm) ∧
        C ⊆ (j.restrOpen s hs).target ∧ j.targetᶜ ⊆ D ∧
          F'.IsIdentification F₁.toMetricBundle (j.restrOpen s hs) ∧
            F.IsIdentification F₁.toMetricBundle (OpenPartialHomeomorph.ofSet D hD) := by
  obtain ⟨T₁, F₁, U₁, s, hs, D, hD, -, h⟩ := exists_extension_source hj hmul hU hC hCj
  exact ⟨T₁, F₁, U₁, s, hs, D, hD, h⟩

end QuaternionBundle

end FurtherProofs.InstantonKnot
