/-
Markings of a bifold, restricted to an open part off the singular set.
-/
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Affine
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Marking
import Canon.Lemmas.GaugeAnalysis.Marking.Comparison
import Canon.Lemmas.GaugeAnalysis.Marking.CurveComplement
import Canon.Lemmas.FurtherTheorems.DottedFoams.OpenPart

/-!
# Markings over an open part

A marking of a bifold by the data `(U, w)` restricts to one by `w` of each open part of `U` off the
singular set, which is a bifold without singular set.

## Main results

* `GaugeAnalysis.Marking.isMarking_openLift`: the restriction of a marking.
* `GaugeAnalysis.Marking.isLocallyStraight_of_isCodimTwoAt`: submanifolds of codimension two are locally
  straight.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Module TopologicalSpace InstantonWeb FurtherTheorems.DottedFoams

noncomputable section

namespace GaugeAnalysis.Marking

/-- A submanifold of codimension two is locally straight. -/
theorem isLocallyStraight_of_isCodimTwoAt {M : Type*} [TopologicalSpace M] {w : Set M} {n : ℕ}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (h : ∀ m ∈ w, ∃ V, IsCodimTwoAt n V w m) (hF : finrank ℝ F + 2 = n := by simp) :
    IsLocallyStraight w F := fun m hm => by
  obtain ⟨V, hV⟩ := h m hm
  obtain ⟨φ, l, hmφ, hl, hw⟩ := exists_chart_of_isCodimTwoAt hV
  obtain ⟨k, hk, e, he⟩ := exists_lastTwo hl (by simp)
  have hk1 : k = finrank ℝ F := by simpa [← hF] using hk
  let e' : Coord n ≃L[ℝ] F × ℝ × ℝ := e.trans
    ((ContinuousLinearEquiv.ofFinrankEq (by simp [hk1])).prodCongr
      (ContinuousLinearEquiv.ofFinrankEq (by simp)))
  refine ⟨φ.trans ((Homeomorph.addRight (-φ m)).trans e'.toHomeomorph).toOpenPartialHomeomorph,
    by simpa using hmφ, by simp, fun z hz => ?_⟩
  have hz' : z ∈ φ.source := by simpa using hz
  have h0 := (hw m hmφ).1 hm
  have h1 : l (φ z + -φ m) = l (φ z) := by rw [map_add, map_neg, h0, neg_zero, add_zero]
  rw [hw z hz', ← h1, ← he]
  exact (EmbeddingLike.map_eq_zero_iff (f := ContinuousLinearEquiv.ofFinrankEq _)).symm

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {P : BifoldBundle A} {O : Opens M}
  {R U w : Set M}

/-- The trivial lift over a patch. -/
def patchLift (P : BifoldBundle A) (a : Patch A O) : SpinLift P (A.chart a.index '' a.dom) where
  pieces := {(a.index, a.dom)}
  isOpen_piece := by
    rintro _ rfl
    exact ⟨a.isOpen_dom, fun x hx => ⟨(a.mem_dom x hx).1, x, hx, rfl⟩⟩
  exists_piece := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, rfl, x, hx, rfl⟩
  lift _ _ _ _ := 1
  liftsRotation := by
    rintro _ rfl _ rfl x hx y hy e
    rw [a.injOn_chart hx hy e, P.transition_self _ _ (a.mem_dom y hy).1]
    exact FlatModel.liftsRotation_one
  lift_comp := by simp
  continuousOn_lift _ _ _ _ _ _ _ := continuousOn_const

/-- It restricts to smaller patches. -/
theorem isCompatible_patchLift {a b : Patch A O} (e : b.index = a.index) (h : b.dom ⊆ a.dom)
    (T : Set M) : (patchLift P a).IsCompatible (patchLift P b) T fun _ _ => 1 := by
  refine ⟨fun _ _ _ _ => 1, ?_, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ => continuousOn_const⟩
  rintro _ rfl _ rfl x hx y hy hxy -
  simp only [e] at hxy ⊢
  rw [a.injOn_chart hx (h hy) hxy, P.transition_self _ _ (a.mem_dom y (h hy)).1, mul_one]
  exact FlatModel.liftsRotation_one

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

/-- **Markings restrict** to open parts of the marked region. -/
theorem isMarking_openLift {L : SpinLift P R} (hL : L.IsMarking U w)
    (hO : Disjoint (O : Set M) S) (hOU : (O : Set M) ⊆ U) :
    (openLift hO L).IsMarking univ (((↑) : O → M) ⁻¹' w) := by
  have hmem : ∀ m : O, (m : M) ∈ U \ S := fun m => ⟨hOU m.2, disjoint_left.1 hO m.2⟩
  refine ⟨?_, fun m hm => ⟨?_, fun N hN hmN _ K hK => ?_⟩⟩
  · rw [hL.1]
    ext m
    simpa [(hmem m).2] using fun _ => (hmem m).1
  · exact isCodimTwoAt_preimage O.isOpen.isOpenEmbedding_subtypeVal
      (hL.2 m ⟨⟨hm.1.1, (hmem m).1⟩, (hmem m).2⟩).1 hm.1.1 (by simp)
  · -- a lift across `w` of the restriction would agree near the point with a lift on the bifold
    obtain ⟨i, x, hx, e⟩ := exists_isRegularPoint A (hmem m).2
    obtain ⟨a, rfl, hxa, -⟩ := exists_patch (O := O) hx (e ▸ m.2) univ_mem
    obtain ⟨N', u, hN', hmN', hu⟩ :=
      exists_isComparison_nhds K (openLift hO (patchLift P a)) hmN ⟨x, hxa, e⟩
    have hNN : IsOpen (((↑) : O → M) '' (N ∩ N')) :=
      O.isOpen.isOpenMap_subtype_val _ (hN.inter hN')
    obtain ⟨b, hb, hxb, hba⟩ := exists_patch (O := O) hx (e ▸ m.2) (inter_mem
      (a.isOpen_dom.mem_nhds hxa) (((A.continuousOn_chart a.index).continuousAt
        ((A.isOpen_domain _).mem_nhds hx.1)).preimage_mem_nhds
          (hNN.mem_nhds (e.symm ▸ ⟨m, ⟨hmN, hmN'⟩, rfl⟩))))
    have hsub : A.chart b.index '' b.dom ⊆ ((↑) : O → M) '' (N ∩ N') := by
      rintro _ ⟨y, hy, rfl⟩
      exact hb ▸ (hba hy).2
    have h1 := BifoldConnection.isCompatible_trans (BifoldConnection.isBundleIso_refl _)
      (sdiff_subset.trans inter_subset_left)
      (BifoldConnection.isCompatible_mono (sdiff_subset_sdiff_left inter_subset_left) hK)
      (isCompatible_one_iff.2 ⟨u, hu.mono (sdiff_subset.trans inter_subset_right)⟩)
    simp only [one_mul] at h1
    have hT : A.chart b.index '' b.dom \ w ⊆ O := fun y hy => by
      obtain ⟨z, -, rfl⟩ := hsub hy.1
      exact z.2
    have h2 := isCompatible_of_openLift (hO := hO) (L := L) (τ := fun _ _ => 1)
      (BifoldConnection.isCompatible_mono (T' := (↑) ⁻¹' (A.chart b.index '' b.dom \ w))
        (fun y hy => by
          obtain ⟨z, hz, e⟩ := hsub hy.1
          exact ⟨Subtype.ext e ▸ hz, hy.2⟩) h1)
    rw [inter_eq_left.2 hT] at h2
    have h3 := BifoldConnection.isCompatible_trans (BifoldConnection.isBundleIso_refl P)
      (fun y hy => by
        obtain ⟨z, hz, rfl⟩ := hy.1
        exact hb ▸ ⟨z, (hba hz).1, rfl⟩) h2 (isCompatible_patchLift hb (fun z hz => (hba hz).1) _)
    simp only [one_mul] at h3
    refine (hL.2 m ⟨⟨hm.1.1, (hmem m).1⟩, (hmem m).2⟩).2 _
      (A.isOpen_image _ _ b.isOpen_dom fun z hz => (b.mem_dom z hz).1.1) ⟨x, hxb, hb ▸ e⟩
      (fun y hy => ?_) _ h3
    obtain ⟨z, -, rfl⟩ := hsub hy
    exact hmem z

end GaugeAnalysis.Marking
