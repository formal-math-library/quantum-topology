/-
Metric frames and bundles in frames that need not be continuous, from smooth local frames and
cocycles.
-/
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Basic

/-!
# Frames that need not be continuous, from smooth local frames

Smooth orthonormal frames on the sets of a countable open cover give a frame at every point: that
of the first set which contains it.  In the same way a bundle given by smooth changes of frames,
with a connection given by its potentials in these frames, becomes a bundle whose sections are
functions.

## Main definitions

* `FurtherProofs.InstantonKnot.FrameCover I M n`: smooth frames on the sets of an open cover.
* `FurtherProofs.InstantonKnot.FrameCover.toMetricFrame`: the frame at every point.
* `FurtherProofs.InstantonKnot.BundleCover C V`: changes of frames and potentials.
* `FurtherProofs.InstantonKnot.BundleCover.toMetricBundle`: the bundle.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace MeasureTheory Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- The coefficients of a vector field in a smooth frame on an open set are smooth where the field
is. -/
theorem contMDiffAt_coeff {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {ι : Type*} [Fintype ι]
    {e : ι → (x : M) → TangentSpace I x} {u : Set M} (he : IsLocalFrameOn I E ∞ e u)
    (hu : IsOpen u) {v : (x : M) → TangentSpace I x} {x₀ : M} (hx₀ : x₀ ∈ u)
    (hv : ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, v x⟩ : TangentBundle I M)) x₀) (j : ι) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun x => he.coeff j x (v x)) x₀ := by
  set t := trivializationAt E (TangentSpace I) x₀ with ht
  have hx₀t : x₀ ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  have hW : ∀ j, ContMDiffAt I 𝓘(ℝ, E) ∞ (fun y => (t ⟨y, e j y⟩).2) x₀ := fun j =>
    (Bundle.contMDiffAt_section x₀).1 (he.contMDiffAt hu hx₀ j)
  have hV : ContMDiffAt I 𝓘(ℝ, E) ∞ (fun y => (t ⟨y, v y⟩).2) x₀ :=
    (Bundle.contMDiffAt_section x₀).1 hv
  let A : M → (ι → ℝ) →L[ℝ] E := fun y =>
    ∑ j : ι, (ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ).smulRight (t ⟨y, e j y⟩).2
  have hA : ContMDiffAt I 𝓘(ℝ, (ι → ℝ) →L[ℝ] E) ∞ A x₀ := by
    refine contMDiffAt_finsetSum fun j _ => ?_
    exact (ContinuousLinearMap.smulRightL ℝ (ι → ℝ) E
      (ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ)).contMDiff.contMDiffAt.comp x₀ (hW j)
  let eqv : ∀ y (hy : y ∈ t.baseSet) (_ : y ∈ u), (ι → ℝ) ≃L[ℝ] E := fun y hy hyu =>
    (((he.toBasisAt hyu).equivFun.symm).trans
      (t.continuousLinearEquivAt ℝ y hy).toLinearEquiv).toContinuousLinearEquiv
  have heqv : ∀ y (hy : y ∈ t.baseSet) (hyu : y ∈ u) (c : ι → ℝ),
      eqv y hy hyu c = (t ⟨y, ∑ j, c j • e j y⟩).2 := by
    intro y hy hyu c
    show (t.continuousLinearEquivAt ℝ y hy) ((he.toBasisAt hyu).equivFun.symm c) = _
    rw [Module.Basis.equivFun_symm_apply]
    simp only [IsLocalFrameOn.toBasisAt_coe]
    rfl
  have hAeq : ∀ y (hy : y ∈ t.baseSet) (hyu : y ∈ u), A y = (eqv y hy hyu : (ι → ℝ) →L[ℝ] E) := by
    intro y hy hyu
    ext c
    rw [ContinuousLinearEquiv.coe_coe, heqv y hy hyu c]
    show (∑ j : ι, (ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ).smulRight
      (t ⟨y, e j y⟩).2) c = (t.continuousLinearEquivAt ℝ y hy) (∑ j, c j • e j y)
    rw [map_sum, _root_.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    rfl
  have hinv : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] (ι → ℝ)) ∞
      (fun y => ContinuousLinearMap.inverse (A y)) x₀ := by
    have h1 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (A x₀) := by
      rw [hAeq x₀ hx₀t hx₀]
      exact contDiffAt_map_inverse _
    exact h1.comp_contMDiffAt hA
  refine ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j).contMDiff.contMDiffAt.comp x₀
    (hinv.clm_apply hV)).congr_of_eventuallyEq ?_
  filter_upwards [t.open_baseSet.mem_nhds hx₀t, hu.mem_nhds hx₀] with y hy hyu
  have h : (fun j => he.coeff j y (v y)) =
      ContinuousLinearMap.inverse (A y) (t ⟨y, v y⟩).2 := by
    rw [hAeq y hy hyu, ContinuousLinearMap.inverse_equiv]
    symm
    rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_eq, heqv y hy hyu]
    exact congrArg (fun w' : TangentSpace I y => (t ⟨y, w'⟩).2) (he.coeff_sum_eq v hyu)
  exact congrFun h j

/-- Smooth frames on the sets of a countable open cover of a manifold, which differ by rotations. -/
structure FrameCover (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (n : ℕ) where
  /-- The index set of the cover. -/
  Index : Type
  countable_index : Countable Index
  /-- The sets of the cover. -/
  source : Index → Set M
  isOpen_source (k : Index) : IsOpen (source k)
  exists_mem_source (x : M) : ∃ k, x ∈ source k
  /-- The frame on a set of the cover. -/
  frame : Index → Fin n → (x : M) → TangentSpace I x
  isLocalFrameOn (k : Index) : IsLocalFrameOn I E ∞ (frame k) (source k)
  exists_turn (k l : Index) (x : M) : x ∈ source k → x ∈ source l →
    ∃ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ∀ i, frame k i x = ∑ j, R i j • frame l j x

variable {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}

namespace FrameCover

variable (C : FrameCover I M n)

/-- An enumeration of the cover. -/
def rank : C.Index → ℕ :=
  haveI := C.countable_index
  (Countable.exists_injective_nat C.Index).choose

theorem injective_rank : Function.Injective C.rank :=
  haveI := C.countable_index
  (Countable.exists_injective_nat C.Index).choose_spec

/-- The first set of the cover which contains a point. -/
def first (x : M) : C.Index :=
  Function.argminOn C.rank {k | x ∈ C.source k} (C.exists_mem_source x)

theorem mem_source_first (x : M) : x ∈ C.source (C.first x) :=
  Function.argminOn_mem C.rank {k | x ∈ C.source k} (C.exists_mem_source x)

/-- The set is the first one exactly when it contains the point and no earlier one does. -/
theorem first_eq_iff {x : M} {k : C.Index} :
    C.first x = k ↔ x ∈ C.source k ∧ ∀ l, C.rank l < C.rank k → x ∉ C.source l := by
  constructor
  · rintro rfl
    exact ⟨C.mem_source_first x, fun l hl hx =>
      Function.not_lt_argminOn C.rank {k | x ∈ C.source k} hx hl⟩
  · rintro ⟨hk, h⟩
    refine C.injective_rank (le_antisymm (not_lt.1 fun hlt => ?_) (not_lt.1 fun hlt => ?_))
    · exact Function.not_lt_argminOn C.rank {k | x ∈ C.source k} hk hlt
    · exact h _ hlt (C.mem_source_first x)

/-- The first set depends measurably on the point. -/
theorem measurable_first : @Measurable M C.Index (borel M) ⊤ C.first := by
  borelize M
  let : MeasurableSpace C.Index := ⊤
  have := C.countable_index
  refine measurable_to_countable' fun k => ?_
  have h : C.first ⁻¹' {k} =
      C.source k ∩ ⋂ l, ⋂ (_ : C.rank l < C.rank k), (C.source l)ᶜ := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, first_eq_iff, mem_inter_iff, mem_iInter,
      mem_compl_iff]
  rw [h]
  exact (C.isOpen_source k).measurableSet.inter (MeasurableSet.iInter fun l =>
    MeasurableSet.iInter fun _ => (C.isOpen_source l).measurableSet.compl)

/-- A function which is continuous on each set of the cover, for the first set that contains the
point, is measurable. -/
theorem measurable_of_continuousOn {X : Type*} [TopologicalSpace X] {s : Set M} (hs : IsOpen s)
    {f : C.Index → M → X} (hf : ∀ l, ContinuousOn (f l) (s ∩ C.source l)) (c : X)
    {F : M → X} (hF : ∀ x ∈ s, F x = f (C.first x) x) (hF' : ∀ x ∉ s, F x = c) :
    @Measurable M X (borel M) (borel X) F := by
  classical
  borelize M
  borelize X
  let : MeasurableSpace C.Index := ⊤
  have := C.countable_index
  have h : F = (fun p : C.Index × M => (s ∩ C.source p.1).piecewise (f p.1) (fun _ => c) p.2) ∘
      fun x => (C.first x, x) := by
    funext x
    by_cases hx : x ∈ s
    · simp only [Function.comp_apply, hF x hx]
      rw [piecewise_eq_of_mem _ _ _ (show x ∈ s ∩ C.source (C.first x) from
        ⟨hx, C.mem_source_first x⟩)]
    · simp only [Function.comp_apply, hF' x hx]
      rw [piecewise_eq_of_notMem _ _ _ fun h => hx h.1]
  rw [h]
  refine Measurable.comp ?_ (C.measurable_first.prodMk measurable_id)
  refine measurable_from_prod_countable_right fun l => ?_
  exact (hf l).measurable_piecewise continuousOn_const
    (hs.inter (C.isOpen_source l)).measurableSet

open scoped Classical in
/-- The rotation from the frame of the first set to that of the set `k`. -/
def turn (k : C.Index) (x : M) : Matrix (Fin n) (Fin n) ℝ :=
  if h : x ∈ C.source k then (C.exists_turn k (C.first x) x h (C.mem_source_first x)).choose else 1

theorem turn_mem (k : C.Index) (x : M) :
    C.turn k x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  unfold turn
  split_ifs with h
  · exact (C.exists_turn k (C.first x) x h (C.mem_source_first x)).choose_spec.1
  · exact one_mem _

theorem frame_eq_sum {k : C.Index} {x : M} (h : x ∈ C.source k) (i : Fin n) :
    C.frame k i x = ∑ j, C.turn k x i j • C.frame (C.first x) j x := by
  rw [turn, dif_pos h]
  exact (C.exists_turn k (C.first x) x h (C.mem_source_first x)).choose_spec.2 i

/-- The entries of the rotation are coefficients in the frame of the first set. -/
theorem turn_eq_coeff {k : C.Index} {x : M} (h : x ∈ C.source k) (i j : Fin n) :
    C.turn k x i j = (C.isLocalFrameOn (C.first x)).coeff j x (C.frame k i x) := by
  have hb := C.mem_source_first x
  rw [(C.isLocalFrameOn (C.first x)).coeff_apply_of_mem hb (C.frame k i), C.frame_eq_sum h i,
    map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single j]
  · rw [map_smul, ← (C.isLocalFrameOn (C.first x)).toBasisAt_coe hb j, Module.Basis.repr_self]
    simp
  · intro l _ hl
    rw [map_smul, ← (C.isLocalFrameOn (C.first x)).toBasisAt_coe hb l, Module.Basis.repr_self]
    simp [hl]
  · simp

/-- The frame at every point, that of the first set which contains it. -/
def toMetricFrame : MetricFrame I M n where
  frame i x := C.frame (C.first x) i x
  Index := C.Index
  countable_index := C.countable_index
  source := C.source
  isOpen_source := C.isOpen_source
  exists_mem_source := C.exists_mem_source
  turn := C.turn
  turn_mem := C.turn_mem
  measurable_turn k i j := by
    have h := C.measurable_of_continuousOn (C.isOpen_source k)
      (f := fun l x => (C.isLocalFrameOn l).coeff j x (C.frame k i x)) (fun l => ?_)
      ((1 : Matrix (Fin n) (Fin n) ℝ) i j) (F := fun x => C.turn k x i j)
      (fun x hx => C.turn_eq_coeff hx i j) fun x hx => by simp only [turn, dif_neg hx]
    · rwa [← BorelSpace.measurable_eq (α := ℝ)] at h
    · exact fun x hx => (contMDiffAt_coeff (C.isLocalFrameOn l) (C.isOpen_source l) hx.2
        ((C.isLocalFrameOn k).contMDiffAt (C.isOpen_source k) hx.1 i) j).continuousAt
          |>.continuousWithinAt
  isLocalFrameOn k := (C.isLocalFrameOn k).congr fun i x hx => C.frame_eq_sum hx i

/-- A family of functions on the sets of the cover as one function: its value on the first set that
contains the point. -/
def glue {X : Type*} (s : C.Index → M → X) (x : M) : X := s (C.first x) x

end FrameCover

/-- A vector bundle with a metric connection over a manifold with a cover by framed sets, given by
its changes of frames and by the potentials of the connection. -/
structure BundleCover (C : FrameCover I M n) (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] where
  /-- The change of frames to the set `k` from the set `l`. -/
  change : C.Index → C.Index → M → V ≃ₗᵢ[ℝ] V
  contMDiffOn_change (k l : C.Index) (p : V) :
    ContMDiffOn I 𝓘(ℝ, V) ∞ (fun x => change k l x p) (C.source k ∩ C.source l)
  change_change (k l m : C.Index) (x : M) (p : V) : x ∈ C.source k → x ∈ C.source l →
    x ∈ C.source m → change k l x (change l m x p) = change k m x p
  /-- The potential of the connection in the frame on the set `k`. -/
  potential : C.Index → (x : M) → TangentSpace I x →ₗ[ℝ] V →ₗ[ℝ] V
  contMDiffOn_potential (k : C.Index) (i : Fin n) (p : V) :
    ContMDiffOn I 𝓘(ℝ, V) ∞ (fun x => potential k x (C.frame k i x) p) (C.source k)
  inner_potential (k : C.Index) (x : M) (v : TangentSpace I x) (p q : V) :
    ⟪potential k x v p, q⟫ + ⟪p, potential k x v q⟫ = 0
  /-- The law of the change of frames. -/
  change_potential (k l m : C.Index) (i : Fin n) (x : M) (p : V) : x ∈ C.source k →
    x ∈ C.source l → x ∈ C.source m → change k l x (potential l x (C.frame m i x) p) =
      frameDeriv (C.frame m) i (fun y => change k l y p) x +
        potential k x (C.frame m i x) (change k l x p)

namespace BundleCover

variable {C : FrameCover I M n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (B : BundleCover C V)

open scoped Classical in
/-- The change of frames to the set `k` from the first set that contains the point. -/
def turn (k : C.Index) (x : M) : V ≃ₗᵢ[ℝ] V :=
  if x ∈ C.source k then B.change k (C.first x) x else LinearIsometryEquiv.refl ℝ V

theorem turn_of_mem {k : C.Index} {x : M} (h : x ∈ C.source k) :
    B.turn k x = B.change k (C.first x) x :=
  if_pos h

/-- The two changes from the frames of the first set differ by the change of frames. -/
theorem turn_symm_turn {k l : C.Index} {x : M} (hk : x ∈ C.source k) (hl : x ∈ C.source l)
    (p : V) : B.turn k x ((B.turn l x).symm p) = B.change k l x p := by
  rw [B.turn_of_mem hk, B.turn_of_mem hl, ← B.change_change k l _ x _ hk hl (C.mem_source_first x),
    LinearIsometryEquiv.apply_symm_apply]

/-- The bundle whose sections are functions. -/
def toMetricBundle : MetricBundle C.toMetricFrame V where
  turn := B.turn
  measurable_turn k p := C.measurable_of_continuousOn (C.isOpen_source k)
    (f := fun l x => B.change k l x p) (fun l => (B.contMDiffOn_change k l p).continuousOn) p
    (fun x hx => by rw [B.turn_of_mem hx]) fun x hx => by simp [turn, hx]
  contMDiffOn_turn k l p := (B.contMDiffOn_change k l p).congr fun x hx =>
    B.turn_symm_turn hx.1 hx.2 p
  form k i x := B.potential k x (C.frame (C.first x) i x)
  contMDiffOn_form k i p := (B.contMDiffOn_potential k i p).congr fun x hx => by
    rw [C.frame_eq_sum hx i, map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul]; rfl
  inner_form k i x := B.inner_potential k x _
  turn_form k l i x p hk hl := by
    have h : (fun y => B.turn k y ((B.turn l y).symm p)) =ᶠ[𝓝 x] fun y => B.change k l y p := by
      filter_upwards [(C.isOpen_source k).mem_nhds hk, (C.isOpen_source l).mem_nhds hl]
        with y hy hy' using B.turn_symm_turn hy hy' p
    rw [B.turn_symm_turn hk hl, B.turn_symm_turn hk hl,
      B.change_potential k l _ i x p hk hl (C.mem_source_first x), frameDeriv, frameDeriv,
      h.mfderiv_eq]
    rfl

/-- Read on a set of the cover, a section given there is itself. -/
theorem read_glue {s : C.Index → M → V}
    (hs : ∀ k l x, x ∈ C.source k → x ∈ C.source l → B.change k l x (s l x) = s k x)
    {k : C.Index} {x : M} (hx : x ∈ C.source k) :
    B.toMetricBundle.read k (C.glue s) x = s k x :=
  (congrArg (fun e : V ≃ₗᵢ[ℝ] V => e (s (C.first x) x)) (B.turn_of_mem hx)).trans
    (hs k _ x hx (C.mem_source_first x))

/-- A section is smooth when it is in the frames on the sets of the cover. -/
theorem isSmooth_glue {s : C.Index → M → V}
    (hs : ∀ k l x, x ∈ C.source k → x ∈ C.source l → B.change k l x (s l x) = s k x)
    (h : ∀ k, ContMDiffOn I 𝓘(ℝ, V) ∞ (s k) (C.source k)) :
    B.toMetricBundle.IsSmooth (C.glue s) := fun k =>
  (h k).congr fun _ hx => B.read_glue hs hx

/-- Every function is the section which it is in the frames on the sets of the cover. -/
theorem glue_read (f : M → V) : C.glue (fun k => B.toMetricBundle.read k f) = f := by
  funext x
  have hx := C.mem_source_first x
  have h : B.turn (C.first x) x (f x) = f x := by
    rw [B.turn_of_mem hx]
    exact (B.change (C.first x) (C.first x) x).injective
      (B.change_change _ _ _ x _ hx hx hx)
  exact h

/-- The changes of frames carry the readings of a section into each other. -/
theorem change_read (f : M → V) {k l : C.Index} {x : M} (hk : x ∈ C.source k)
    (hl : x ∈ C.source l) :
    B.change k l x (B.toMetricBundle.read l f x) = B.toMetricBundle.read k f x := by
  show B.change k l x (B.turn l x (f x)) = B.turn k x (f x)
  rw [B.turn_of_mem hk, B.turn_of_mem hl, B.change_change k l _ x _ hk hl (C.mem_source_first x)]

/-- A bundle of quaternion algebras, from changes of frames which are algebra automorphisms and
potentials which are derivations. -/
def toQuaternionBundle (B : BundleCover C ℍ[ℝ])
    (hmul : ∀ k l x p q, B.change k l x (p * q) = B.change k l x p * B.change k l x q)
    (hder : ∀ k x v p q,
      B.potential k x v (p * q) = B.potential k x v p * q + p * B.potential k x v q) :
    QuaternionBundle C.toMetricFrame where
  toMetricBundle := B.toMetricBundle
  turn_mul k x p q := by
    show B.turn k x (p * q) = B.turn k x p * B.turn k x q
    unfold turn
    split_ifs
    · exact hmul _ _ _ _ _
    · rfl
  form_mul k i x := hder k x _

end BundleCover

end FurtherProofs.InstantonKnot
