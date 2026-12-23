/-
Sections of a vector bundle which are linearly independent off a set of codimension two.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SmoothAt
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Connected
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Level
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Generic sections

A vector bundle of rank at least three has two smooth sections which are linearly independent off a
set of codimension two.

## Main result

* `FurtherProofs.Orbifold.exists_isSlight_setOf_not_linearIndependent`: such sections.
-/

open Set Module Function Filter MeasureTheory
open scoped Manifold ContDiff Topology

namespace FurtherProofs.Orbifold

/-- Unions of two sets of codimension two. -/
private theorem dimH_image_union_le {M E : Type*} [EMetricSpace E] {f : M → E} {A B S : Set M}
    {d : ENNReal} (hA : dimH (f '' (S ∩ A)) + 2 ≤ d) (hB : dimH (f '' (S ∩ B)) + 2 ≤ d) :
    dimH (f '' (S ∩ (A ∪ B))) + 2 ≤ d := by
  rw [inter_union_distrib_left, image_union, dimH_union, ← max_add_add_right]
  exact max_le hA hB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : InstantonKnot.MetricFrame I M n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : InstantonKnot.MetricBundle T V}

/-- Sections are linearly independent on an open set. -/
private theorem isClosed_setOf_not_linearIndependent {s t : M → V} (hs : F.IsSmooth s)
    (ht : F.IsSmooth t) : IsClosed {x | ¬LinearIndependent ℝ ![s x, t x]} := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
  have h1 (y : M) : LinearIndependent ℝ ![s y, t y] ↔
      LinearIndependent ℝ ![F.read (T.index x) s y, F.read (T.index x) t y] := by
    have h4 : F.turn (T.index x) y ∘ ![s y, t y] =
        ![F.read (T.index x) s y, F.read (T.index x) t y] :=
      funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    rw [← h4]
    exact (LinearMap.linearIndependent_iff (F.turn (T.index x) y).toLinearEquiv.toLinearMap
      (LinearEquiv.ker _)).symm
  have h2 := (T.isOpen_source (T.index x)).mem_nhds (T.mem_source_index x)
  have h3 : ContinuousAt (fun y => ![F.read (T.index x) s y, F.read (T.index x) t y]) x := by
    refine continuousAt_pi.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · exact (hs (T.index x)).continuousOn.continuousAt h2
    · exact (ht (T.index x)).continuousOn.continuousAt h2
  exact (h3.eventually ((h1 x).1 (not_not.1 hx)).eventually).mono fun y hy =>
    not_not.2 ((h1 y).2 hy)

variable [FiniteDimensional ℝ V]

/-- A constant vector in a gauge, cut off by a function. -/
private theorem isSmooth_smul_turn_symm {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) {k : T.Index}
    (hk : tsupport χ ⊆ T.source k) (v : V) : F.IsSmooth fun x => χ x • (F.turn k x).symm v := by
  refine InstantonKnot.MetricBundle.isSmooth_iff.2 fun x => ?_
  by_cases hx : x ∈ tsupport χ
  · refine (InstantonKnot.MetricBundle.isSmoothAt_iff (hk hx)).2 ?_
    have h1 : F.read k (fun x => χ x • (F.turn k x).symm v) = fun x => χ x • v :=
      funext fun y => by simp [InstantonKnot.MetricBundle.read]
    rw [h1]
    exact (hχ.smul contMDiff_const).contMDiffAt
  · have h1 : ContMDiffAt I 𝓘(ℝ, V) ∞ (F.read (T.index x) fun _ => 0) x :=
      contMDiffAt_const.congr_of_eventuallyEq (.of_forall fun y => map_zero (F.turn _ y))
    refine InstantonKnot.MetricBundle.IsSmoothAt.congr_of_eventuallyEq (f := fun _ => 0) h1 ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
    rw [hy, Pi.zero_apply, zero_smul]

variable [FiniteDimensional ℝ E] [I.Boundaryless] {W : Submodule ℝ V}

/-- A section is changed on a part of a gauge by a constant vector.  For some vectors the points of
this part where it is a multiple of another section have codimension two. -/
private theorem exists_dimH_add_two_le (hE : 2 ≤ finrank ℝ E) (hW : 3 ≤ finrank ℝ W) {s r : M → V}
    (hs : F.IsSmooth s) (hr : F.IsSmooth r) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) {k : T.Index}
    (hk : support χ ⊆ T.source k) {C : Set M} (hC : C.Countable) :
    ∃ v ∈ W, ∀ c ∈ C, dimH (extChartAt I c '' ((extChartAt I c).source ∩
      {x | χ x ≠ 0 ∧ ∃ l : ℝ, r x + χ x • (F.turn k x).symm v = l • s x})) + 2 ≤ finrank ℝ E := by
  borelize ↥W
  let φ (c : M) (p : E × ℝ) : W := W.orthogonalProjectionOnto
    ((χ ((extChartAt I c).symm p.1))⁻¹ • (p.2 • F.read k s ((extChartAt I c).symm p.1) -
      F.read k r ((extChartAt I c).symm p.1)))
  let O (c : M) : Set E := (extChartAt I c).target ∩ (extChartAt I c).symm ⁻¹' support χ
  have hO (c : M) : IsOpen (O c) :=
    (contMDiffOn_extChartAt_symm (n := ∞) c).continuousOn.isOpen_inter_preimage
      (isOpen_extChartAt_target c) (hχ.continuous.isOpen_support)
  have h1 (c : M) {f : M → V} (hf : F.IsSmooth f) :
      ContDiffOn ℝ 1 (fun z => F.read k f ((extChartAt I c).symm z)) (O c) :=
    (((hf k).comp ((contMDiffOn_extChartAt_symm c).mono inter_subset_left)
      fun z hz => hk hz.2).contDiffOn).of_le (by simp)
  have h2 (c : M) : ContDiffOn ℝ 1 (fun z => χ ((extChartAt I c).symm z)) (O c) :=
    ((hχ.comp_contMDiffOn ((contMDiffOn_extChartAt_symm c).mono inter_subset_left)).contDiffOn
      ).of_le (by simp)
  have h3 (c : M) : ContDiffOn ℝ 1 (φ c) (O c ×ˢ univ) := by
    have h4 : MapsTo Prod.fst (O c ×ˢ (univ : Set ℝ)) (O c) := fun p hp => hp.1
    have h5 := (h1 c hs).comp contDiffOn_fst h4
    have h6 := (h1 c hr).comp contDiffOn_fst h4
    have h7 := ((h2 c).comp contDiffOn_fst h4).inv fun p hp => hp.1.2
    exact W.orthogonalProjectionOnto.contDiff.comp_contDiffOn
      (h7.smul ((contDiffOn_snd.smul h5).sub h6))
  obtain ⟨v, hv⟩ := ((ae_ball_iff hC).2 fun c _ => ae_dimH_inter_preimage_le
    (Measure.addHaar : Measure W) ((hO c).prod isOpen_univ) (h3 c)).exists
  refine ⟨v, v.2, fun c hc => ?_⟩
  have h4 : extChartAt I c '' ((extChartAt I c).source ∩
      {x | χ x ≠ 0 ∧ ∃ l : ℝ, r x + χ x • (F.turn k x).symm v = l • s x}) ⊆
        Prod.fst '' (O c ×ˢ univ ∩ φ c ⁻¹' {v}) := by
    rintro _ ⟨x, ⟨hx, hx0, l, hl⟩, rfl⟩
    refine ⟨(extChartAt I c x, l), ⟨⟨⟨(extChartAt I c).map_source hx, ?_⟩, mem_univ _⟩, ?_⟩, rfl⟩
    · rwa [mem_preimage, (extChartAt I c).left_inv hx]
    · have h5 : l • F.read k s x - F.read k r x = χ x • (v : V) := by
        have h6 := congrArg (F.turn k x) hl
        rw [map_add, map_smul, map_smul, LinearIsometryEquiv.apply_symm_apply] at h6
        exact sub_eq_of_eq_add' h6.symm
      simp only [φ, mem_preimage, mem_singleton_iff, (extChartAt I c).left_inv hx, h5]
      rw [inv_smul_smul₀ hx0]
      exact W.orthogonalProjectionOnto_mem_subspace_eq_self v
  calc _ ≤ ((finrank ℝ (E × ℝ) - finrank ℝ W : ℕ) : ENNReal) + 2 :=
        add_le_add_left ((dimH_mono h4).trans ((LipschitzWith.prod_fst.dimH_image_le _).trans
          (hv c hc))) 2
    _ ≤ _ := by
        rw [finrank_prod, finrank_self]
        norm_cast
        omega

/-- **A generic section** is a multiple of a given one only on a set of codimension two. -/
private theorem exists_isSmooth_dimH_add_two_le [T2Space M] [SigmaCompactSpace M] [Nonempty M]
    (hE : 2 ≤ finrank ℝ E) (hW : 3 ≤ finrank ℝ W) (hF : ∀ k x, ∀ v ∈ W, F.turn k x v ∈ W)
    {s : M → V} (hs : F.IsSmooth s) {C : Set M} (hC : C.Countable) :
    ∃ t : M → V, F.IsSmooth t ∧ (∀ x, t x ∈ W) ∧ ∀ x, ∃ N ∈ 𝓝 x, ∀ c ∈ C,
      dimH (extChartAt I c '' ((extChartAt I c).source ∩ (N ∩ {y | ∃ l : ℝ, t y = l • s y}))) + 2 ≤
        finrank ℝ E := by
  have : Countable T.Index := T.countable_index
  have : Nonempty T.Index := ⟨T.index (Classical.arbitrary M)⟩
  obtain ⟨e, he⟩ := exists_surjective_nat T.Index
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate I (isClosed_univ (X := M))
    (fun n => T.source (e n)) (fun n => T.isOpen_source _) fun x _ => by
      obtain ⟨n, hn⟩ := he (T.index x)
      exact mem_iUnion.2 ⟨n, hn ▸ T.mem_source_index x⟩
  have hW' (k x) {v : V} (hv : v ∈ W) : (F.turn k x).symm v ∈ W := by
    have h1 : W.map (F.turn k x).toLinearEquiv.toLinearMap = W :=
      Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.2 (hF k x))
        (LinearEquiv.finrank_map_eq _ _)
    obtain ⟨w, hw, rfl⟩ := h1.ge hv
    exact ((F.turn k x).symm_apply_apply w).symm ▸ hw
  choose! v hv hv' using fun (n : ℕ) (r : M → V) (hr : F.IsSmooth r) =>
    exists_dimH_add_two_le hE hW hs hr (f n).contMDiff ((subset_tsupport _).trans (hf n)) hC
  let q (n : ℕ) : M → V :=
    n.rec (fun _ => 0) fun n r x => r x + f n x • (F.turn (e n) x).symm (v n r)
  have hq (n : ℕ) : F.IsSmooth (q n) := by
    induction n with
    | zero =>
      exact fun k => contMDiffOn_const.congr fun y _ => map_zero (F.turn k y)
    | succ n ih =>
      exact InstantonKnot.MetricBundle.isSmooth_iff.2 fun x => (ih.isSmoothAt x).add
        ((isSmooth_smul_turn_symm (f n).contMDiff (hf n) _).isSmoothAt x)
  have hqW (n : ℕ) (x : M) : q n x ∈ W := by
    induction n with
    | zero => exact W.zero_mem
    | succ n ih => exact W.add_mem ih (W.smul_mem _ (hW' _ _ (hv n _ (hq n))))
  have hsmall (n : ℕ) (c : M) (hc : c ∈ C) : dimH (extChartAt I c '' ((extChartAt I c).source ∩
      {x | (∃ i < n, f i x ≠ 0) ∧ ∃ l : ℝ, q n x = l • s x})) + 2 ≤ finrank ℝ E := by
    induction n with
    | zero => simpa using mod_cast hE
    | succ n ih =>
      refine le_trans (add_le_add_left (dimH_mono (image_mono (inter_subset_inter_right _ ?_))) 2)
        (dimH_image_union_le ih (hv' n (q n) (hq n) c hc))
      rintro x ⟨⟨i, hi, hx⟩, l, hl⟩
      by_cases h1 : f n x = 0
      · refine .inl ⟨⟨i, (Nat.lt_succ_iff.1 hi).lt_of_ne fun h => hx (h ▸ h1), hx⟩, l, ?_⟩
        rw [← hl]
        exact ((congrArg (q n x + ·) (by rw [h1, zero_smul])).trans (add_zero _)).symm
      · exact .inr ⟨h1, l, hl⟩
  have hloc (x : M) : ∃ N ∈ 𝓝 x, ∃ m, ∀ y ∈ N, ∀ i, f i y ≠ 0 → i < m := by
    obtain ⟨N, hN, h1⟩ := f.locallyFinite x
    obtain ⟨m, hm⟩ := h1.bddAbove
    exact ⟨N, hN, m + 1, fun y hy i hi => Nat.lt_succ_of_le (hm ⟨y, hi, hy⟩)⟩
  choose N hN m hm using hloc
  have hconst (x y : M) (hy : y ∈ N x) (j : ℕ) (hj : m x ≤ j) : q j y = q (m x) y := by
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      have h1 : f j y = 0 := by_contra fun h => (hm x y hy j h).not_ge hj
      exact ((congrArg (q j y + ·) (by rw [h1, zero_smul])).trans (add_zero _)).trans ih
  have ht (x y : M) (hy : y ∈ N x) : q (m y) y = q (m x) y :=
    (hconst y y (mem_of_mem_nhds (hN y)) _ (le_max_left _ (m x))).symm.trans
      (hconst x y hy _ (le_max_right _ _))
  refine ⟨fun x => q (m x) x, InstantonKnot.MetricBundle.isSmooth_iff.2 fun x =>
    ((hq (m x)).isSmoothAt x).congr_of_eventuallyEq (eventually_of_mem (hN x) (ht x)),
    fun x => hqW _ x, fun x => ⟨N x, hN x, fun c hc => ?_⟩⟩
  refine le_trans (add_le_add_left (dimH_mono (image_mono (inter_subset_inter_right _ ?_))) 2)
    (hsmall (m x) c hc)
  rintro y ⟨hy, l, hl⟩
  obtain ⟨i, hi⟩ := f.exists_pos_of_mem (mem_univ y)
  exact ⟨⟨i, hm x y hy i hi.ne', hi.ne'⟩, l, (ht x y hy).symm.trans hl⟩

/-- **Two generic sections** of the part with values in `W` of a vector bundle. -/
theorem exists_isSlight_setOf_not_linearIndependent [T2Space M] [SigmaCompactSpace M]
    (F : InstantonKnot.MetricBundle T V) (hE : 2 ≤ finrank ℝ E) {W : Submodule ℝ V}
    (hW : 3 ≤ finrank ℝ W) (hF : ∀ k x, ∀ v ∈ W, F.turn k x v ∈ W) :
    ∃ s t : M → V, F.IsSmooth s ∧ F.IsSmooth t ∧ (∀ x, s x ∈ W) ∧ (∀ x, t x ∈ W) ∧
      IsSlight I {x | ¬LinearIndependent ℝ ![s x, t x]} := by
  rcases isEmpty_or_nonempty M with h0 | h0
  · exact ⟨isEmptyElim, isEmptyElim, fun k x => isEmptyElim x, fun k x => isEmptyElim x,
      fun x => isEmptyElim x, fun x => isEmptyElim x, by
        rw [eq_empty_of_isEmpty {x : M | _}]; exact isClosed_empty, fun x => isEmptyElim x⟩
  obtain ⟨C, hC, hC'⟩ := countable_cover_nhds_of_sigmaCompact fun x : M =>
    extChartAt_source_mem_nhds (I := I) x
  obtain ⟨s, hs, hsW, hs'⟩ := exists_isSmooth_dimH_add_two_le (F := F) hE hW hF (s := fun _ => 0)
    (fun k => contMDiffOn_const.congr fun y _ => map_zero (F.turn k y)) hC
  obtain ⟨t, ht, htW, ht'⟩ := exists_isSmooth_dimH_add_two_le hE hW hF hs hC
  refine ⟨s, t, hs, ht, hsW, htW, .of_forall (isClosed_setOf_not_linearIndependent hs ht) hE
    fun x _ => ?_⟩
  obtain ⟨c, hc, hx⟩ := mem_iUnion₂.1 (hC'.ge (mem_univ x))
  obtain ⟨N₁, hN₁, h3⟩ := hs' x
  obtain ⟨N₂, hN₂, h4⟩ := ht' x
  refine ⟨(extChartAt I c).source ∩ (N₁ ∩ N₂), inter_mem ((isOpen_extChartAt_source c).mem_nhds hx)
    (inter_mem hN₁ hN₂), (extChartAt I c).target, _, (extChartAt I c).symm,
    isOpen_extChartAt_target c, ?_, contMDiffOn_extChartAt_symm c, ?_,
    dimH_image_union_le (h3 c hc) (h4 c hc)⟩
  · exact image_subset_iff.2 fun y hy => (extChartAt I c).map_source hy.1
  · rintro y ⟨⟨hy, hy₁, hy₂⟩, h5⟩
    refine ⟨extChartAt I c y, ⟨y, ⟨hy, ?_⟩, rfl⟩, (extChartAt I c).left_inv hy⟩
    by_cases h6 : s y = 0
    · exact .inl ⟨hy₁, 0, by rw [h6, smul_zero]⟩
    · refine .inr ⟨hy₂, ?_⟩
      have h7 := mt (LinearIndependent.pair_iff' h6).2 h5
      push Not at h7
      exact h7.imp fun _ h => h.symm

end FurtherProofs.Orbifold
