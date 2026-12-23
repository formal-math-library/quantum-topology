/-
Identifications of bundles on a dense set.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.DenseIsometry
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Paste
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Positive

/-!
# Identifications of bundles on a dense set

Let a partial diffeomorphism identify two bundles at the points of an open dense set, such as the
points with trivial local group of an orbifold.  If in gauges the maps of the fibres extend smoothly
to the other points, then the extensions are a map of the bundles which keeps the connections.

## Main definition

* `FurtherProofs.InstantonKnot.MetricBundle.IsIdentificationOn`: identifications at the points of
  an open set.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsIdentificationOn.of_forall`: smooth extensions in
  gauges suffice.
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_isBundleMap_of_dense`: the map of the
  bundles.
-/

open scoped Manifold ContDiff Topology Matrix Quaternion
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {L : Type*} [TopologicalSpace L] [ChartedSpace H'' L]
  [IsManifold I'' ∞ L] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {T'' : MetricFrame I'' L n} {j : OpenPartialHomeomorph N M} {i : OpenPartialHomeomorph L N}

namespace MetricBundle

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The partial diffeomorphism `j` identifies the bundles at the points of the open set `R`.  The
maps of the fibres extend smoothly to the other points. -/
structure IsIdentificationOn (F' : MetricBundle T' V) (F : MetricBundle T V)
    (j : OpenPartialHomeomorph N M) {R : Set N} (hR : IsOpen R) : Prop where
  contMDiffOn : ContMDiffOn I' I ∞ j j.source
  contMDiffOn_symm : ContMDiffOn I I' ∞ j.symm j.target
  isIdentification : F'.IsIdentification F (j.restrOpen R hR)
  exists_isCovered : ∃ U, F'.IsCovered F j U ∧ ∀ x ∈ j.source ∩ R, U x = .refl ℝ V

variable {F : MetricBundle T V} {F' : MetricBundle T' V} {F'' : MetricBundle T'' V} {R : Set N}
  {hR : IsOpen R}

/-- Identifications. -/
theorem IsIdentification.on (h : F'.IsIdentification F j) (hR : IsOpen R) :
    F'.IsIdentificationOn F j hR where
  contMDiffOn := h.contMDiffOn
  contMDiffOn_symm := h.contMDiffOn_symm
  isIdentification := h.restrOpen hR
  exists_isCovered := ⟨_, h.isCovered, fun _ _ => rfl⟩

namespace IsIdentificationOn

/-- Composites. -/
theorem trans {S : Set L} {hS : IsOpen S} (h : F''.IsIdentificationOn F' i hS)
    (h' : F'.IsIdentificationOn F j hR) (hSR : ∀ x ∈ i.source, i x ∈ R ↔ x ∈ S) :
    F''.IsIdentificationOn F (i.trans j) hS where
  contMDiffOn := h'.contMDiffOn.comp' h.contMDiffOn
  contMDiffOn_symm := h.contMDiffOn_symm.comp' h'.contMDiffOn_symm
  isIdentification := (h.isIdentification.trans h'.isIdentification).of_eqOnSource ⟨by
    ext x
    exact ⟨fun hx => ⟨⟨hx.1.1, hx.2⟩, hx.1.2, (hSR x hx.1.1).2 hx.2⟩,
      fun hx => ⟨⟨hx.1.1, hx.2.1⟩, hx.1.2⟩⟩, fun _ _ => rfl⟩
  exists_isCovered := by
    obtain ⟨U, hU, h1⟩ := h.exists_isCovered
    obtain ⟨W, hW, h2⟩ := h'.exists_isCovered
    refine ⟨_, hU.trans hW h.contMDiffOn, fun x hx => ?_⟩
    rw [h1 x ⟨hx.1.1, hx.2⟩, h2 (i x) ⟨hx.1.2, (hSR x hx.1.1).2 hx.2⟩]
    rfl

variable [FiniteDimensional ℝ V]

/-- Inverses. -/
theorem symm {S : Set M} {hS : IsOpen S} (h : F'.IsIdentificationOn F j hR)
    (hRS : ∀ x ∈ j.source, j x ∈ S ↔ x ∈ R) : F.IsIdentificationOn F' j.symm hS where
  contMDiffOn := h.contMDiffOn_symm
  contMDiffOn_symm := by simpa using h.contMDiffOn
  isIdentification := h.isIdentification.symm.of_eqOnSource ⟨by
    ext y
    refine and_congr_right fun hy => ?_
    have h1 := hRS _ (j.map_target hy)
    rw [j.right_inv hy] at h1
    exact h1, fun _ _ => rfl⟩
  exists_isCovered := by
    obtain ⟨U, hU, h1⟩ := h.exists_isCovered
    refine ⟨_, hU.symm h.contMDiffOn_symm, fun y hy => ?_⟩
    have h2 := hRS _ (j.map_target hy.1)
    rw [j.right_inv hy.1] at h2
    rw [h1 _ ⟨j.map_target hy.1, h2.1 hy.2⟩]
    rfl

/-- It suffices that the maps of the fibres have smooth extensions in the gauges. -/
theorem of_forall (hd : Dense R) (hj : ContMDiffOn I' I ∞ j j.source)
    (hj' : ContMDiffOn I I' ∞ j.symm j.target) (h : F'.IsIdentification F (j.restrOpen R hR))
    (hτ : ∀ {k l x}, x ∈ j.source → j x ∈ T.source k → x ∈ T'.source l →
      ∃ τ : N → V →L[ℝ] V, ContMDiffAt I' 𝓘(ℝ, V →L[ℝ] V) ∞ τ x ∧
        F'.transition F j k l =ᶠ[𝓝[R] x] τ) : F'.IsIdentificationOn F j hR := by
  have hne (x : N) : (𝓝[R] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hd x)
  have hcomp {l : Filter N} {A B : N → V →L[ℝ] V} {a b : V →L[ℝ] V} (hA : Tendsto A l (𝓝 a))
      (hB : Tendsto B l (𝓝 b)) : Tendsto (fun y => (A y).comp (B y)) l (𝓝 (a.comp b)) :=
    ((continuous_fst.clm_comp continuous_snd).tendsto (a, b)).comp (hA.prodMk_nhds hB)
  have hlim (x : N) : ∃ u : V ≃ₗᵢ[ℝ] V, x ∈ j.source → ∀ k l, j x ∈ T.source k → x ∈ T'.source l →
      Tendsto (F'.transition F j k l) (𝓝[R] x) (𝓝 (F'.readMap F j (fun _ => u) k l x)) := by
    by_cases hx : x ∈ j.source
    swap
    · exact ⟨.refl ℝ V, fun h => absurd h hx⟩
    have hk₀ := T.mem_source_index (j x)
    have hl₀ := T'.mem_source_index x
    set k₀ := T.index (j x)
    set l₀ := T'.index x
    obtain ⟨τ, hτ, hτ'⟩ := hτ hx hk₀ hl₀
    have h0 : Tendsto (F'.transition F j k₀ l₀) (𝓝[R] x) (𝓝 (τ x)) :=
      (hτ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hτ'.symm
    have h1 (v : V) : ‖τ x v‖ = ‖v‖ := by
      refine tendsto_nhds_unique
        (((ContinuousLinearMap.apply ℝ V v).continuous.tendsto _).comp h0).norm
          (tendsto_const_nhds.congr fun y => ?_)
      exact (((F'.turn l₀ y).symm.trans (F.turn k₀ (j y))).norm_map v).symm
    let e : V ≃ₗᵢ[ℝ] V := (⟨τ x, h1⟩ : V →ₗᵢ[ℝ] V).toLinearIsometryEquiv rfl
    refine ⟨(F'.turn l₀ x).trans (e.trans (F.turn k₀ (j x)).symm), fun _ k l hk hl => ?_⟩
    have h2 (y : N) : F'.transition F j k l y = (F.change k k₀ (j y)).comp
        ((F'.transition F j k₀ l₀ y).comp (F'.change l₀ l y)) :=
      ContinuousLinearMap.ext fun v => by simp [change_apply, transition_apply]
    have h3 : F'.readMap F j (fun _ => (F'.turn l₀ x).trans (e.trans (F.turn k₀ (j x)).symm)) k l
        x = (F.change k k₀ (j x)).comp ((τ x).comp (F'.change l₀ l x)) := rfl
    rw [h3, funext h2]
    have h4 := (F.contMDiffAt_change hk hk₀).continuousAt.comp (j.continuousAt hx)
    exact hcomp (h4.tendsto.mono_left nhdsWithin_le_nhds) (hcomp h0
      ((F'.contMDiffAt_change hl₀ hl).continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
  choose U hU using hlim
  refine ⟨hj, hj', h, U, fun k l x hx hk hl => ?_, fun x hx => ?_⟩
  · obtain ⟨τ, hτ, hτ'⟩ := hτ hx hk hl
    refine hτ.congr_of_eventuallyEq ?_
    obtain ⟨W, hW, hxW, hWτ⟩ := mem_nhdsWithin.1 hτ'
    filter_upwards [hW.mem_nhds hxW, (T'.isOpen_source l).mem_nhds hl, j.open_source.mem_nhds hx,
      (j.continuousAt hx).preimage_mem_nhds ((T.isOpen_source k).mem_nhds hk),
      (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 (hτ.of_le (by simp))]
      with y hyW hyl hyj hyk hyτ
    refine tendsto_nhds_unique (hU y hyj k l hyk hyl)
      ((hyτ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hyW), self_mem_nhdsWithin] with z hz hz'
      using (hWτ ⟨hz, hz'⟩).symm
  · have hk := T.mem_source_index (j x)
    have hl := T'.mem_source_index x
    have h2 : ContinuousAt (F'.transition F j (T.index (j x)) (T'.index x)) x :=
      (h.contMDiffAt_transition hx hk hl).continuousAt
    have h1 := tendsto_nhds_unique (hU x hx.1 _ _ hk hl) (h2.tendsto.mono_left nhdsWithin_le_nhds)
    refine LinearIsometryEquiv.ext fun v => (F.turn (T.index (j x)) (j x)).injective ?_
    simpa [readMap, transition_apply] using
      congrArg (fun L : V →L[ℝ] V => L (F'.turn (T'.index x) x v)) h1

end IsIdentificationOn

theorem IsIdentificationOn.isIsometry {F : MetricBundle T V} {F' : MetricBundle T' V} {R : Set N}
    {hR : IsOpen R} (h : F'.IsIdentificationOn F j hR) (hd : Dense R) : T'.IsIsometry T j :=
  MetricFrame.isIsometry_of_dense hd h.contMDiffOn h.contMDiffOn_symm fun x hx =>
    ⟨1, one_mem _, fun i => (h.isIdentification.mfderiv_frame i x hx).trans
      (Eq.trans (b := T.frame i (j x)) rfl (by simp [Matrix.one_apply]))⟩

end MetricBundle

namespace QuaternionBundle

variable {F : QuaternionBundle T} {F' : QuaternionBundle T'} {R : Set N} {hR : IsOpen R}

/-- **Identifications at the points of a dense set are maps of the bundles** which keep the
connections. -/
theorem exists_isBundleMap_of_dense [CompleteSpace E] [CompleteSpace E'] (hd : Dense R)
    (h : F'.IsIdentificationOn F.toMetricBundle j hR) :
    ∃ U B, F'.IsBundleMap F j U B (fun _ => 0) ∧ ∀ x ∈ j.source ∩ R, U x = .refl ℝ ℍ[ℝ] := by
  classical
  obtain ⟨W, hW, h1⟩ := h.exists_isCovered
  have hne (x : N) : (𝓝[R] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hd x)
  let U (x : N) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := if x ∈ j.source then W x else .refl ℝ ℍ[ℝ]
  have hUW {x : N} (hx : x ∈ j.source) : U x = W x := if_pos hx
  have hU : F'.IsCovered F.toMetricBundle j U := fun k l x hx hk hl => by
    refine (hW k l x hx hk hl).congr_of_eventuallyEq ?_
    filter_upwards [j.open_source.mem_nhds hx] with y hy
    rw [MetricBundle.readMap, MetricBundle.readMap, hUW hy]
  have hUR : ∀ x ∈ j.source ∩ R, U x = .refl ℝ ℍ[ℝ] := fun x hx => (hUW hx.1).trans (h1 x hx)
  have hmul (y : N) (q r : ℍ[ℝ]) : U y (q * r) = U y q * U y r := by
    by_cases hy : y ∈ j.source
    swap
    · rw [show U y = .refl ℝ ℍ[ℝ] from if_neg hy]
      rfl
    set a := T'.index y
    set c := T.index (j y)
    set S := F'.readMap F.toMetricBundle j U c a with hS
    have h3 : ContinuousAt S y :=
      (hU c a y hy (T.mem_source_index _) (T'.mem_source_index y)).continuousAt
    have h4 (v : ℍ[ℝ]) : Tendsto (fun z => S z v) (𝓝[R] y) (𝓝 (S y v)) :=
      (h3.clm_apply continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
    have h5 (z : N) (v : ℍ[ℝ]) : S z (F'.turn a z v) = F.turn c (j z) (U z v) := by
      simp [hS, MetricBundle.readMap]
    have h6 (v w : ℍ[ℝ]) : S y (v * w) = S y v * S y w := by
      refine tendsto_nhds_unique (h4 (v * w)) (((h4 v).mul (h4 w)).congr' ?_)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (j.open_source.mem_nhds hy)]
        with z hz hz'
      obtain ⟨v, rfl⟩ := (F'.turn a z).surjective v
      obtain ⟨w, rfl⟩ := (F'.turn a z).surjective w
      rw [← F'.turn_mul, h5, h5, h5, hUR z ⟨hz', hz⟩]
      exact (F.turn_mul c (j z) v w).symm
    refine (F.turn c (j y)).injective ?_
    rw [F.turn_mul, ← h5, ← h5, ← h5, F'.turn_mul, h6]
  obtain ⟨B, b, hB⟩ := exists_isBundleMap (h.isIsometry hd).isPositive hmul hU
  have hb0 {z : N} (hz : z ∈ j.source) (hzR : z ∈ R) : b z = 0 := by
    ext i : 1
    refine eq_zero_of_forall_lie (hB.re_eq_zero z i) fun c => ?_
    set k := T.index (j z)
    have hk : j z ∈ T.source k := T.mem_source_index _
    let φ : M → ℍ[ℝ] := fun y => (F.turn k y).symm (F.turn k (j z) c)
    have hφ : F.IsSmoothAt φ (j z) := (MetricBundle.isSmoothAt_iff hk).2
      ((contMDiffAt_const (c := F.turn k (j z) c)).congr_of_eventuallyEq
        (.of_forall fun y => (F.turn k y).apply_symm_apply _))
    have h3 := hB.deriv_comp i hz hφ.isDiffAt
    have h4 : (fun y => (U y).symm (φ (j y))) =ᶠ[𝓝 z] φ ∘ j := by
      filter_upwards [hR.mem_nhds hzR, j.open_source.mem_nhds hz] with y hy hy'
      rw [hUR y ⟨hy', hy⟩]
      rfl
    have h5 : F'.deriv i (φ ∘ j) z = F.deriv i φ (j z) :=
      h.isIdentification.deriv_comp ⟨hz, hzR⟩ hφ.isDiffAt i
    have h6 : B z = 1 := T.eq_of_sum_smul_frame_eq fun i => (hB.mfderiv_frame i hz).symm.trans
      ((h.isIdentification.mfderiv_frame i z ⟨hz, hzR⟩).trans
        (Eq.trans (b := T.frame i (j z)) rfl (by simp [Matrix.one_apply])))
    have h7 : φ (j z) = c := (F.turn k (j z)).symm_apply_apply c
    rw [MetricBundle.deriv_congr_of_eventuallyEq h4, h5, hUR z ⟨hz, hzR⟩, h6] at h3
    simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, h7] at h3
    exact sub_eq_self.1 h3.symm
  have hb {x : N} (hx : x ∈ j.source) : b x = 0 := by
    have h3 : Tendsto (fun z => ‖b z‖) (𝓝[R] x) (𝓝 ‖b x‖) :=
      (hB.isSmoothAt_shift hx).continuousAt_norm.tendsto.mono_left nhdsWithin_le_nhds
    refine norm_eq_zero.1 (tendsto_nhds_unique h3 (tendsto_const_nhds.congr' ?_))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (j.open_source.mem_nhds hx)]
      with z hz hz'
    rw [hb0 hz' hz, norm_zero]
  exact ⟨U, B, { hB with
    re_eq_zero := fun _ _ => rfl
    deriv_comp := fun i hx hφ => by rw [hB.deriv_comp i hx hφ, hb hx] }, hUR⟩

end QuaternionBundle

end FurtherProofs.InstantonKnot
