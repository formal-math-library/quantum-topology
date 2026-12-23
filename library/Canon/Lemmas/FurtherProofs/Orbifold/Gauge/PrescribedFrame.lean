/-
Metrics on orbifolds which are prescribed along pieces.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.CylinderMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Gram
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Isometry
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Trivial
import Canon.Lemmas.FurtherProofs.Orbifold.Partition

/-!
# Prescribed metrics on orbifolds

Let an orbifold with frames have disjoint open pieces with frames of their own and the same
orientation.  Then it has other frames which are those of the pieces near given closed parts of
them.  On an open part where the first frames are already those of the pieces they are kept.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.exists_isIdentification`: one piece.
* `FurtherProofs.Orbifold.MetricFrame.exists_forall_isIdentification`: several pieces.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold.MetricFrame

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {n : ℕ} {T : MetricFrame I X n}

section

variable {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace I' X'] {T' : MetricFrame I' X' n}
  {j : OpenPartialHomeomorph X' X}

/-- Frames which agree on an open set are identified there. -/
theorem isIdentification_ofSet {T₁ : MetricFrame I X n} {s : Set X} (hs : IsOpen s)
    (h : ∀ i z, proj z ∈ s → T₁.cover.frame i z = T.cover.frame i z) :
    T.IsIdentification T₁ (.ofSet s hs) := fun _ hx =>
  ⟨_, isLift_ofSet hs hx, fun i z hz _ => by
    show mfderiv I I id z (T.cover.frame i z) = T₁.cover.frame i z
    rw [mfderiv_id, h i z hz]
    rfl⟩

/-- An isometry is covered by the identity of the trivial bundles. -/
private theorem isCovered_trivial (h : T'.IsIsometry T j) : (MetricBundle.trivial T' ℝ).IsCovered
    (MetricBundle.trivial T ℝ) j fun _ => .refl ℝ ℝ := fun x hx => by
  obtain ⟨e, he, -⟩ := h x hx
  exact ⟨e, fun _ => .refl ℝ ℝ, he, fun _ _ _ _ _ _ => (contMDiffAt_const (c :=
    ContinuousLinearMap.id ℝ ℝ)).congr_of_eventuallyEq (.of_forall fun _ => rfl), fun _ _ => rfl⟩

variable [I.Boundaryless] [I'.Boundaryless] [T2Space X]

/-- **A metric which is prescribed along a piece.**  It does not change where it is already that of
the piece. -/
theorem exists_isIdentification (hj : T'.IsPositive T j) {C D : Set X} (hC : IsClosed C)
    (hCj : C ⊆ j.target) (hD : IsOpen D) (h : T'.IsIdentification T (j.trans (.ofSet D hD))) :
    ∃ (T₁ : MetricFrame I X n) (W D' : Set X) (hW : IsOpen W) (hD' : IsOpen D'),
      T₁.IsPositive T (.refl X) ∧ C ⊆ W ∧ D ⊆ D' ∧ j.targetᶜ ⊆ D' ∧
        T'.IsIdentification T₁ (j.trans (.ofSet W hW)) ∧ T.IsIdentification T₁ (.ofSet D' hD') := by
  obtain ⟨φ, hφ, h0, h1, h2⟩ := exists_isSmoothFunction_zero_one_nhds I
    j.open_target.isClosed_compl hC (disjoint_compl_left_iff_subset.2 hCj)
  obtain ⟨W, hW, hCW, hW1⟩ := eventually_nhdsSet_iff_exists.1 h1
  have hφs : tsupport φ ⊆ j.target := fun y hy => by_contra fun h =>
    notMem_tsupport_iff_eventuallyEq.2 (eventually_nhdsSet_iff_forall.1 h0 y h) hy
  obtain ⟨G, hG1, hG2, hG⟩ := exists_isIsometry_stretch hj hφ (fun y => (h2 y).1)
    (fun y => (h2 y).2) hφs
  have hD' := hD.union (isClosed_tsupport φ).isOpen_compl
  set D' := D ∪ (tsupport φ)ᶜ
  have hs := j.isOpen_inter_preimage hD
  have hT : T'.IsIdentification T (j.restrOpen _ hs) :=
    h.of_eqOnSource ⟨inter_eq_right.2 inter_subset_left, fun _ _ => rfl⟩
  have hGD {y : X} (hy : y ∈ D') : G.toFun y = 1 := by
    by_cases hy' : φ y = 0
    · exact (hG1 y).2 hy'
    · have h3 := hφs (subset_tsupport φ hy')
      have h4 : y ∈ D := hy.resolve_right fun h => h (subset_tsupport φ hy')
      have h5 := hG2 hs hT.isIsometry (j.symm y)
        ⟨j.map_target h3, j.map_target h3, by rwa [mem_preimage, j.right_inv h3]⟩
      rwa [j.right_inv h3] at h5
  have hTG : T.IsIdentification (T.stretch G) (.ofSet D' hD') :=
    isIdentification_ofSet hD' fun i z hz => by
      show ∑ l, G.toFun (proj z) i l • T.cover.frame l z = T.cover.frame i z
      rw [hGD hz]
      simp [Matrix.one_apply]
  have hs' := j.isOpen_inter_preimage hW
  have hj' := hG hs' fun x hx => hW1 _ hx.2.2
  have hTG' : T'.IsIdentification (T.stretch G) ((j.restrOpen _ hs').restrOpen _ hs) :=
    ((hT.trans hTG).restrOpen hs').of_eqOnSource ⟨ext fun x =>
      ⟨fun hx => ⟨⟨⟨hx.1.1, hx.2⟩, .inl hx.2.2⟩, hx.1.2⟩, fun hx => ⟨⟨hx.1.1.1, hx.2⟩, hx.1.1.2⟩⟩,
        fun _ _ => rfl⟩
  obtain ⟨S, R, ⟨hS, hSm⟩, -, key, -, h3⟩ :=
    (isCovered_trivial hj').exists_measurable_of_isIdentification hj' hD' hs hTG'.trivial
      fun x hx hx' => ⟨hx.1, hx'.resolve_right fun h => h (subset_tsupport φ
        (show φ (j x) ≠ 0 by rw [hW1 _ hx.2.2]; exact one_ne_zero))⟩
  have hT₁ (i : Fin n) (z : Cover I X) : ((T.stretch G).regauge S hS hSm).cover.frame i z =
      ∑ l, (S (proj z) * G.toFun (proj z)) i l • T.cover.frame l z :=
    (InstantonKnot.sum_mul_smul (S (proj z)) (G.toFun (proj z)) (fun l => T.cover.frame l z) i).symm
  refine ⟨(T.stretch G).regauge S hS hSm, W, D', hW, hD', fun y _ => ⟨_, isLift_refl y,
    contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn, fun z _ => ⟨S (proj z) * G.toFun (proj z),
      ?_, fun i => ?_⟩⟩, hCW, subset_union_left,
    (compl_subset_compl.2 hφs).trans subset_union_right, fun x hx => ?_,
    isIdentification_ofSet hD' fun i z hz => ?_⟩
  · rw [Matrix.det_mul, (Matrix.mem_specialOrthogonalGroup_iff.1 (hS _)).2, one_mul]
    exact G.det_pos _
  · show mfderiv I I id z (((T.stretch G).regauge S hS hSm).cover.frame i z) = _
    rw [mfderiv_id, hT₁]
    rfl
  · obtain ⟨e, V, he, h4⟩ := key x ⟨hx.1, hx⟩
    refine ⟨e, he.toIsLift.congr fun y hy => ⟨(he.proj_mem_source hy).2, rfl⟩,
      fun i {y} hy hy' => ?_⟩
    have h5 : T'.cover.derivMatrix (T.stretch G).cover e y = S (proj (e y)) := by
      rw [he.proj_apply hy]
      obtain rfl | hr := hy'
      · rw [h4, proj_lift]
      · obtain ⟨e₁, V₁, h₁, h6⟩ := key _ (he.proj_mem_source hy)
        rw [he.toIsLift.derivMatrix_eq T' (T.stretch G) hy hr h₁.toIsLift, h6]
    rw [InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T'.cover (T.stretch G).cover e y i, h5]
    rfl
  · rw [hT₁, hGD hz, (h3 _ (.inr hz)).1]
    simp [Matrix.one_apply]

end

/-- **Metrics which are prescribed along disjoint pieces.**  They do not change where they are
already those of the pieces. -/
theorem exists_forall_isIdentification [I.Boundaryless] [I'.Boundaryless] [T2Space X] {κ : Type*}
    [Finite κ] {Y : κ → Type*} [∀ k, TopologicalSpace (Y k)] [∀ k, OrbifoldSpace I' (Y k)]
    {T' : ∀ k, MetricFrame I' (Y k) n} {j : ∀ k, OpenPartialHomeomorph (Y k) X}
    (hj : ∀ k, (T' k).IsPositive T (j k))
    (hd : Pairwise (Function.onFun Disjoint fun k => (j k).target)) {C : κ → Set X}
    (hC : ∀ k, IsClosed (C k)) (hCj : ∀ k, C k ⊆ (j k).target) {D : Set X} (hD : IsOpen D)
    (h : ∀ k, (T' k).IsIdentification T ((j k).trans (.ofSet D hD))) :
    ∃ T₁ : MetricFrame I X n, T₁.IsPositive T (.refl X) ∧ T.IsIdentification T₁ (.ofSet D hD) ∧
      ∀ k, ∃ W, ∃ hW : IsOpen W, C k ⊆ W ∧
        (T' k).IsIdentification T₁ ((j k).trans (.ofSet W hW)) := by
  classical
  have := Fintype.ofFinite κ
  suffices H : ∀ A : Finset κ, ∃ T₁ : MetricFrame I X n, T₁.IsPositive T (.refl X) ∧
      T.IsIdentification T₁ (.ofSet D hD) ∧ ∀ k ∈ A, ∃ W, ∃ hW : IsOpen W, C k ⊆ W ∧
        (T' k).IsIdentification T₁ ((j k).trans (.ofSet W hW)) by
    obtain ⟨T₁, h1, h2, h3⟩ := H Finset.univ
    exact ⟨T₁, h1, h2, fun k => h3 k (Finset.mem_univ k)⟩
  intro A
  induction A using Finset.cons_induction with
  | empty =>
    have h1 : T.IsIdentification T (.refl X) := fun x _ => ⟨_, isLift_refl x, fun i z _ _ => by
      show mfderiv I I id z (T.cover.frame i z) = T.cover.frame i z
      rw [mfderiv_id]
      rfl⟩
    exact ⟨T, h1.isPositive, isIdentification_ofSet hD fun _ _ _ => rfl, fun k hk =>
      absurd hk (Finset.notMem_empty k)⟩
  | cons l A hl ih =>
    obtain ⟨T₀, h1, h2, h3⟩ := ih
    have h4 := (hj l).trans h1.symm
    rw [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.trans_refl] at h4
    obtain ⟨T₁, W, D', hW, hD', h5, hCW, hDD', hjD', h6, h7⟩ :=
      exists_isIdentification h4 (hC l) (hCj l) hD (((h l).trans h2).of_eqOnSource
        ⟨ext fun x => ⟨fun hx => ⟨hx, hx.2⟩, fun hx => hx.1⟩, fun _ _ => rfl⟩)
    have h8 := h5.trans h1
    rw [OpenPartialHomeomorph.trans_refl] at h8
    refine ⟨T₁, h8, (h2.trans h7).of_eqOnSource ⟨ext fun x => ⟨fun hx => ⟨hx, hDD' hx⟩,
      fun hx => hx.1⟩, fun _ _ => rfl⟩, fun k hk => ?_⟩
    rcases Finset.mem_cons.1 hk with rfl | hk
    · exact ⟨W, hW, hCW, h6⟩
    · obtain ⟨W', hW', hCW', h9⟩ := h3 k hk
      refine ⟨W' ∩ D', hW'.inter hD', fun y hy => ⟨hCW' hy, hjD' fun hy' => ?_⟩,
        (h9.trans h7).of_eqOnSource ⟨ext fun x => ⟨fun hx => ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩,
          fun hx => ⟨hx.1.1, hx.1.2, hx.2⟩⟩, fun _ _ => rfl⟩⟩
      exact disjoint_left.1 (hd fun h : k = l => hl (h ▸ hk)) (hCj k hy) hy'

end FurtherProofs.Orbifold.MetricFrame
