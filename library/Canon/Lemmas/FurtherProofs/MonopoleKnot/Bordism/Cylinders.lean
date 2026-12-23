/-
Spin-c structures on cylinders.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationRefl
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Fields
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Pieces
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Spin-c structures on cylinders

A cylinder has one spin-c structure with given data at the incoming ends.  The data at the outgoing
ends have the same spin-c structures.

## Main results

* `FurtherProofs.MonopoleKnot.Bordism.IsCylinder.nonempty_structure`: the structure exists.
* `FurtherProofs.MonopoleKnot.Bordism.IsCylinder.isEquiv`: it is unique.
* `FurtherProofs.MonopoleKnot.Bordism.IsCylinder.homologous`: the fields at both ends.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The field on a part of a neck which is moved in time. -/
theorem SpincBundle.HasField.of_translate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
    {S : SpincBundle T} {Y : FramedSlice} {c c' : OpenPartialHomeomorph (ℝ × Y.Slice) M}
    {v : (y : Y.Slice) → TangentSpace (𝓡 3) y} (hv : S.HasField c v) (r : ℝ)
    (h : ∀ p ∈ c'.source, translate Y.Slice r p ∈ c.source ∧ c' p = c (translate Y.Slice r p)) :
    S.HasField c' v := by
  obtain ⟨h1, h0, g, hg⟩ := hv
  have h2 : (cylinderSpinors Y.isLocalFrameOn h1 h0).IsIso (cylinderSpinors Y.isLocalFrameOn h1 h0)
    (translate Y.Slice r) 1 := .of_isIdentification ((sliceSpinors Y.isLocalFrameOn h1
      h0).toMetricBundle.isIdentification_translate r)
  exact ⟨h1, h0, _, (h2.trans hg).mono (fun p hp => ⟨trivial, (h p hp).1⟩) fun p hp => (h p hp).2⟩

namespace Bordism.IsCylinder

variable {m : ℕ} {Y : Fin m → FramedSlice} {X : Bordism Y Y}
  {c : ∀ i, OpenPartialHomeomorph (ℝ × (Y i).Slice) X.Space} (h : X.IsCylinder c)
  {N M : ∀ i, (Y i).FloerData}
include h

/-- The field at an incoming end is that of the cylinder. -/
theorem hasField_of_incoming {S : SpincStructure X.frame} {i : Fin m}
    {v : (y : (Y i).Slice) → TangentSpace (𝓡 3) y} (hv : S.bundle.HasField (X.incoming i).map v) :
    S.bundle.HasField (c i) v := by
  obtain ⟨r, hr⟩ := h.exists_shift
  refine .of_restrOpen ordConnected_univ ((h.source_eq i).trans univ_prod_univ.symm)
    (S.isIdentification_frame (h.isIdentification i)) (isOpen_Iio (a := -r))
    ⟨-r - 1, sub_one_lt (-r), trivial⟩ (hv.of_translate r fun p hp => ?_)
  have h1 : (translate (Y i).Slice r p).1 < 0 := lt_neg_iff_add_neg.1 hp.2
  refine ⟨((X.incoming i).mem_source_map _).2 (mul_pos_of_neg_of_neg (by norm_num) h1), Eq.trans ?_
      ((hr i _).1 h1).symm⟩
  exact congrArg (c i) (Prod.ext (add_sub_cancel_right p.1 r).symm rfl)

/-- The field at an outgoing end is that of the cylinder. -/
theorem hasField_of_outgoing {S : SpincStructure X.frame} {i : Fin m}
    {v : (y : (Y i).Slice) → TangentSpace (𝓡 3) y} (hv : S.bundle.HasField (X.outgoing i).map v) :
    S.bundle.HasField (c i) v := by
  obtain ⟨r, hr⟩ := h.exists_shift
  refine .of_restrOpen ordConnected_univ ((h.source_eq i).trans univ_prod_univ.symm)
    (S.isIdentification_frame (h.isIdentification i)) (isOpen_Ioi (a := r))
    ⟨r + 1, lt_add_one r, trivial⟩ (hv.of_translate (-r) fun p hp => ?_)
  have h1 : 0 < (translate (Y i).Slice (-r) p).1 :=
    (sub_pos.2 hp.2).trans_eq (sub_eq_add_neg p.1 r)
  refine ⟨((X.outgoing i).mem_source_map _).2 (mul_pos zero_lt_one h1), Eq.trans ?_
      ((hr i _).2 h1).symm⟩
  exact congrArg (c i) (Prod.ext (neg_add_cancel_right p.1 r).symm rfl)

/-- The field of the cylinder is that at the outgoing end. -/
theorem hasField_outgoing {S : SpincStructure X.frame} {i : Fin m}
    {v : (y : (Y i).Slice) → TangentSpace (𝓡 3) y} (hv : S.bundle.HasField (c i) v) :
    S.bundle.HasField (X.outgoing i).map v := by
  obtain ⟨r, hr⟩ := h.exists_shift
  exact hv.of_translate r fun p hp => ⟨h.source_eq i ▸ mem_univ _,
    (hr i p).2 (by linarith [((X.outgoing i).mem_source_map p).1 hp])⟩

/-- The fields at both ends are those of the cylinder. -/
theorem hasField (S : X.Structure N M) (i : Fin m) :
    S.bundle.HasField (c i) (N i).field ∧ S.bundle.HasField (c i) (M i).field :=
  ⟨h.hasField_of_incoming (S.incoming i), h.hasField_of_outgoing (S.outgoing i)⟩

/-- **Cylinders have spin-c structures** with the same data at both ends. -/
theorem nonempty_structure (N : ∀ i, (Y i).FloerData) : Nonempty (X.Structure N N) := by
  obtain ⟨r, hr⟩ := h.exists_shift
  let S (i : Fin m) := (N i).toSliceDatum.spinc
  have h1 (i : Fin m) : (N i).toSliceDatum.metric.cylinder.IsIdentification X.frame (c i) :=
    ⟨(h.isIdentification i).1, (h.isIdentification i).2, (h.isIdentification i).3⟩
  have h2 (i : Fin m) : (SpincBundle.gather h1 h.iUnion_target h.disjoint S).HasField (c i)
      (N i).field := ⟨(N i).contMDiff_field, (N i).field_ne_zero, 1,
    SpincBundle.isIso_gather h1 h.iUnion_target h.disjoint S i⟩
  have hs (i : Fin m) (p : ℝ × (Y i).Slice) : p ∈ (c i).source := h.source_eq i ▸ mem_univ p
  refine ⟨⟨⟨.gather h1 h.iUnion_target, MetricFrame.isIdentification_refl_iff.2 rfl, _⟩,
    fun i => (h2 i).of_translate (-r) fun p hp => ⟨hs i _, ?_⟩,
    fun i => (h2 i).of_translate r fun p hp => ⟨hs i _, ?_⟩⟩⟩
  · have h3 := ((X.incoming i).mem_source_map p).1 hp
    exact (hr i p).1 (by linarith)
  · have h3 := ((X.outgoing i).mem_source_map p).1 hp
    exact (hr i p).2 (by linarith)

/-- They are unique. -/
theorem isEquiv (S S' : X.Structure N M) : S.IsEquiv S' := by
  have h1 (i : Fin m) : ∃ g, S.bundle.IsIso S'.bundle (.ofSet _ (c i).open_target) g := by
    obtain ⟨_, _, g, hg⟩ := (h.hasField S i).1
    obtain ⟨_, _, g', hg'⟩ := (h.hasField S' i).1
    exact ⟨_, (hg.symm.trans hg').mono (fun x hx => ⟨hx, (c i).symm.map_source hx⟩) fun x hx =>
      ((c i).right_inv hx).symm⟩
  choose g hg using h1
  choose k hk using fun x => mem_iUnion.1 (h.iUnion_target.ge (mem_univ x))
  refine ⟨fun x => g (k x) x, SpincBundle.isIso_of_nhds (S'.isIdentification_frame
    S.isIdentification) fun x _ => ⟨_, _, hk x, hg (k x), ?_⟩⟩
  filter_upwards [(c (k x)).open_target.mem_nhds (hk x)] with y hy
  exact ⟨rfl, congrArg (g · y) (h.disjoint.eq (Set.not_disjoint_iff.2 ⟨y, hk y, hy⟩))⟩

/-- The fields at both ends are homologous. -/
theorem homologous (S : X.Structure N M) (i : Fin m) :
    SmoothEulerStructure.Homologous (𝓡 3) (N i).field (M i).field :=
  (h.hasField S i).1.homologous (h.hasField S i).2 univ_nonempty
    ((h.source_eq i).trans univ_prod_univ.symm)

end Bordism.IsCylinder

end FurtherProofs.MonopoleKnot
