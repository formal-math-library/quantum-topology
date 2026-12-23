/-
Spin-c structures on the product of the line and a three-manifold.
-/
import Canon.Lemmas.Manifold.FramingDiffeomorph
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.PositiveComponents
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Line
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Structures
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Between
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Natural
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Patches
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Pull
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Slices
import Canon.Lemmas.SeibergWitten.Pullback
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.SeibergWitten.Pullback.Core

/-!
# Spin-c structures on lines

Let two framed three-manifolds with vector fields be identified such that the fields have one class.
Then the product of the line and one of them has a spin-c structure whose ends are those of the two
fields.  It is the only one.

## Main definitions

* `FurtherProofs.MonopoleKnot.Bordism.ofLine`: the product of the line and a slice as a bordism.
* `FurtherProofs.MonopoleKnot.Bordism.line`: the same with the product metric.

## Main results

* `FurtherProofs.MonopoleKnot.Bordism.exists_isLine`: two data of one class are joined by a line.
* `FurtherProofs.MonopoleKnot.Bordism.IsLine.agreesAlong`: a line has the spin-c structure of its
  incoming end.
* `FurtherProofs.MonopoleKnot.Bordism.IsLine.isEquiv`: it has one structure between two data.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {Y Y' : FramedSlice}

section Classes

variable {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] {o : Manifold.Orientation (𝓡 3) Z} {s : Manifold.VectorFieldClass (𝓡 3) Z}
  {N : Y.FloerData} {N' : Y'.FloerData} {f : Y.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Z} {f' : Y'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Z}

omit [IsManifold (𝓡 3) ∞ Z] in
variable (f f') in
private theorem mfderiv_trans_symm (y : Y'.Slice) (w : TangentSpace (𝓡 3) y) :
    (mfderiv (𝓡 3) (𝓡 3) f (f'.trans f.symm y) (mfderiv (𝓡 3) (𝓡 3) (f'.trans f.symm) y w) :
      EuclideanSpace ℝ (Fin 3)) = mfderiv (𝓡 3) (𝓡 3) f' y w := by
  have h1 := mfderiv_comp y (f.mdifferentiable (by simp) (f'.trans f.symm y))
    ((f'.trans f.symm).mdifferentiable (by simp) y)
  rw [show f ∘ f'.trans f.symm = f' from funext fun y => f.apply_symm_apply (f' y)] at h1
  exact (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => L w) h1).symm

/-- The frames of two data of one oriented manifold have one orientation. -/
private theorem orientation_eq (hf : N.toSliceDatum.IsOver o s f)
    (hf' : N'.toSliceDatum.IsOver o s f') (y : Y.Slice) :
    (Y.isLocalFrameOn.toBasisAt (mem_univ y)).orientation =
      ((isLocalFrameOn_pushFrame (f'.trans f.symm) Y'.isLocalFrameOn).toBasisAt
        (mem_univ y)).orientation := by
  obtain ⟨y, rfl⟩ := (f'.trans f.symm).surjective y
  set A : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (f.mfderivToContinuousLinearEquiv (by simp) (f'.trans f.symm y)).toLinearEquiv
  set A' : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (f'.mfderivToContinuousLinearEquiv (by simp) y).toLinearEquiv
  set b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (isLocalFrameOn_pushFrame (f'.trans f.symm) Y'.isLocalFrameOn).toBasisAt
      (mem_univ (f'.trans f.symm y))
  set b' : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    Y'.isLocalFrameOn.toBasisAt (mem_univ y)
  set c : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    Y.isLocalFrameOn.toBasisAt (mem_univ (f'.trans f.symm y))
  have h1 : b.map A = b'.map A' := Module.Basis.eq_of_apply_eq fun i => by
    have h2 : b i = mfderiv (𝓡 3) (𝓡 3) (f'.trans f.symm) y (Y'.frame i y) :=
      (IsLocalFrameOn.toBasisAt_coe _ _ _).trans (pushFrame_apply (f'.trans f.symm) _ i y)
    have h3 : b' i = Y'.frame i y := IsLocalFrameOn.toBasisAt_coe _ _ _
    rw [Module.Basis.map_apply, Module.Basis.map_apply, h2, h3]
    exact mfderiv_trans_symm f f' y _
  set σ := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm
  have h2 {x z : Z} (h : x = z) : (o.toFun x : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))))) = o.toFun z := by rw [h]
  have h3 : ((c.map A).reindex σ).orientation = ((b.map A).reindex σ).orientation := by
    rw [h1]
    exact (hf.orientation_eq (f'.trans f.symm y)).trans
      ((h2 (f.apply_symm_apply (f' y))).trans (hf'.orientation_eq y).symm)
  rw [Module.Basis.orientation_reindex, Module.Basis.orientation_reindex,
    Module.Basis.orientation_map, Module.Basis.orientation_map] at h3
  exact (_root_.Orientation.map _ A).injective ((_root_.Orientation.reindex ..).injective h3)

/-- The vector fields of two data of one class are homologous. -/
private theorem homologous (hf : N.toSliceDatum.IsOver o s f)
    (hf' : N'.toSliceDatum.IsOver o s f') : SmoothEulerStructure.Homologous (𝓡 3) N.field
      (pushFrame (f'.trans f.symm) (fun _ : Unit => N'.field) ()) := by
  obtain ⟨u, hu, hs, h1⟩ := hf.exists_field
  obtain ⟨v, hv, hs', h2⟩ := hf'.exists_field
  have h3 := SmoothEulerStructure.Homologous.pullback_diffeomorph (F := f)
    (Quotient.exact (hs.trans hs'.symm))
  have h4 : (fun y => (mfderiv (𝓡 3) (𝓡 3) f.symm (f y) (u (f y)) : TangentSpace (𝓡 3) y)) =
      N.field := funext fun y => (congrArg (mfderiv (𝓡 3) (𝓡 3) f.symm (f y)) (h1 y)).trans
        (mfderiv_symm_mfderiv f (by simp) y _ rfl _)
  have h5 : (fun y => (mfderiv (𝓡 3) (𝓡 3) f.symm (f y) (v (f y)) : TangentSpace (𝓡 3) y)) =
      pushFrame (f'.trans f.symm) (fun _ : Unit => N'.field) () := funext fun y => by
    obtain ⟨y, rfl⟩ := (f'.trans f.symm).surjective y
    refine Eq.trans ?_ (pushFrame_apply (f'.trans f.symm) _ () y).symm
    refine Eq.trans (congrArg (mfderiv (𝓡 3) (𝓡 3) f.symm _) ?_)
      (mfderiv_symm_mfderiv f (by simp) (f'.trans f.symm y) _ rfl _)
    exact (congrArg (fun z => (v z : EuclideanSpace ℝ (Fin 3))) (f.apply_symm_apply (f' y))).trans
      ((h2 y).trans (mfderiv_trans_symm f f' y _).symm)
  rwa [h4, h5] at h3

end Classes

/-- The end of the cylinder over `Y` with negative times. -/
abbrev FramedSlice.past (Y : FramedSlice) : OpenPartialHomeomorph (ℝ × Y.Slice) (ℝ × Y.Slice) :=
  (Y.metric.cylinderEnd (-1) (by norm_num)).map

/-- The end of the cylinder over `Y` with positive times. -/
abbrev FramedSlice.future (Y : FramedSlice) : OpenPartialHomeomorph (ℝ × Y.Slice) (ℝ × Y.Slice) :=
  (Y.metric.cylinderEnd 1 (by norm_num)).map

namespace Bordism

/-- A diffeomorphism of the slices of cylinders. -/
abbrev lift (φ : Y'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y.Slice) :
    OpenPartialHomeomorph (ℝ × Y'.Slice) (ℝ × Y.Slice) :=
  (OpenPartialHomeomorph.refl ℝ).prod φ.toHomeomorph.toOpenPartialHomeomorph

/-- The product of the line and a slice as a bordism. -/
def ofLine (φ : Y'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y.Slice)
    (T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y.Slice) 4)
    (h : Y.metric.cylinder.IsIdentification T Y.past)
    (h' : Y'.metric.cylinder.IsIdentification T (Y'.future.trans (lift φ))) :
    Bordism (fun _ : Fin 1 => Y) fun _ : Fin 1 => Y' where
  Space := ℝ × Y.Slice
  frame := T
  incoming _ := ⟨Y.past, (Y.metric.cylinderEnd (-1) (by norm_num)).mem_source_map, h⟩
  outgoing _ := ⟨Y'.future.trans (lift φ), fun p => (and_iff_left ⟨trivial, trivial⟩).trans
    ((Y'.metric.cylinderEnd 1 (by norm_num)).mem_source_map p), h'⟩
  time := Y.metric.exists_isEndSystem_cylinder.choose
  isEndSystem := by
    have hτ := Y.metric.exists_isEndSystem_cylinder.choose_spec
    have h1 (p : ℝ × Y.Slice) : p ∈ (Y'.future.trans (lift φ)).target ↔
        p ∈ (Y.metric.cylinderEnd 1 (by norm_num)).map.target := by
      rw [MetricFrame.mem_target_cylinderEnd]
      exact (and_iff_right ⟨trivial, trivial⟩).trans
        (Y'.metric.mem_target_cylinderEnd (by norm_num) _)
    refine ⟨hτ.contMDiff, hτ.isCompact_le, ?_, ?_, ?_⟩
    · rintro (k | k) p hp
      · exact hτ.apply_map false p hp
      · exact hτ.apply_map true (p.1, φ p.2) ⟨trivial, hp.1.2⟩
    · refine Eq.trans (Set.ext fun p => ?_) hτ.iUnion_target
      simp only [mem_iUnion, Sum.exists, Bool.exists_bool]
      exact or_congr (exists_const _) ((exists_const _).trans (h1 p))
    · have h2 := disjoint_left.1 (hτ.disjoint Bool.false_ne_true)
      rintro (k | k) (l | l) hkl
      · exact absurd (congrArg Sum.inl (Subsingleton.elim k l)) hkl
      · exact disjoint_left.2 fun p hp hp' => h2 hp ((h1 p).1 hp')
      · exact disjoint_left.2 fun p hp hp' => h2 hp' ((h1 p).1 hp)
      · exact absurd (congrArg Sum.inr (Subsingleton.elim k l)) hkl
  exists_pos x := by
    have hτ := Y.metric.exists_isEndSystem_cylinder.choose_spec
    have h1 : IsPreconnected (range fun t : ℝ => (t, x.2)) := isPreconnected_range (by fun_prop)
    refine ⟨(1 + 1, x.2), h1.subset_connectedComponent ⟨x.1, rfl⟩ ⟨_, rfl⟩, ?_⟩
    exact (zero_lt_one.trans_eq (one_mul (1 : ℝ)).symm).trans_eq
      (hτ.apply_map true (1, x.2) ⟨trivial, show (0 : ℝ) < 1 * 1 by norm_num⟩).symm

theorem isLine_ofLine {φ : Y'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y.Slice}
    {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y.Slice) 4}
    (h : Y.metric.cylinder.IsIdentification T Y.past)
    (h' : Y'.metric.cylinder.IsIdentification T (Y'.future.trans (lift φ))) :
    (ofLine φ T h h').IsLine φ (.refl (ℝ × Y.Slice)) where
  toIsPositive := by
    refine MetricFrame.isPositive_of_connectedComponentIn contMDiffOn_id contMDiffOn_id
      fun x _ => ⟨(-2, x.2), ?_, (translate Y.Slice 1).trans Y.past, ⟨trivial, trivial, ?_⟩,
        .of_forall fun p => Prod.ext (add_neg_cancel_right _ _) rfl,
        (Y.metric.isIdentification_translate 1).isPositive.trans h.isPositive⟩
    · have h1 : IsPreconnected (range fun t : ℝ => (t, x.2)) := isPreconnected_range (by fun_prop)
      exact h1.subset_connectedComponentIn ⟨x.1, rfl⟩ (subset_univ _) ⟨_, rfl⟩
    · show (0 : ℝ) < -1 * (-2 + 1)
      norm_num
  source_eq := rfl
  target_eq := rfl
  incoming _ _ := rfl
  outgoing _ _ := rfl

/-- The product of the line and a slice, with the product metric. -/
def line (Y : FramedSlice) : Bordism (fun _ : Fin 1 => Y) fun _ : Fin 1 => Y :=
  ofLine (.refl (𝓡 3) Y.Slice ∞) Y.metric.cylinder
    (Y.metric.cylinderEnd (-1) (by norm_num)).isIdentification <| by
      have h1 : Y.future.trans (lift (.refl (𝓡 3) Y.Slice ∞)) ≈ Y.future :=
        ⟨inter_eq_left.2 fun _ _ => ⟨trivial, trivial⟩, fun _ _ => rfl⟩
      exact ((Y.metric.cylinderEnd 1 (by norm_num)).isIdentification.trivial (V := ℝ)
        |>.of_eqOnSource h1).toIsIdentification

theorem isCylinder_line (Y : FramedSlice) : (line Y).IsCylinder fun _ => .refl (ℝ × Y.Slice) where
  source_eq _ := rfl
  isIdentification _ := MetricFrame.isIdentification_refl_iff.2 rfl
  disjoint i j hij := absurd (Subsingleton.elim i j) hij
  iUnion_target := iUnion_const _
  exists_shift := ⟨1, fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩

/-- **Two data of one class are joined by a line.** -/
theorem exists_isLine {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
    [IsManifold (𝓡 3) ∞ Z] {o : Manifold.Orientation (𝓡 3) Z}
    {s : Manifold.VectorFieldClass (𝓡 3) Z} {N : Y.FloerData} {N' : Y'.FloerData}
    {f : Y.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Z} {f' : Y'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Z}
    (hf : N.toSliceDatum.IsOver o s f) (hf' : N'.toSliceDatum.IsOver o s f') :
    ∃ (X : Bordism (fun _ : Fin 1 => Y) fun _ : Fin 1 => Y') (c : _),
      X.IsLine (f'.trans f.symm) c ∧ Nonempty (X.Structure (fun _ => N) fun _ => N') := by
  set φ := f'.trans f.symm
  have hφ (y : Y'.Slice) : mfderiv (𝓡 3) (𝓡 3) φ y (N'.field y) =
      pushFrame φ (fun _ : Unit => N'.field) () (φ y) :=
    (pushFrame_apply φ (fun _ : Unit => N'.field) () y).symm
  have hφ' (i : Fin 3) (y : Y'.Slice) := (pushFrame_apply φ Y'.frame i y).symm
  obtain ⟨hv, hv0⟩ := (SeibergWitten.contMDiff_ne_zero_iff_of_diffeomorph
    (fun y i => hφ' i y) hφ).1 ⟨N'.contMDiff_field, N'.field_ne_zero⟩
  obtain ⟨T, S, h1, -, h2, -⟩ := exists_spincBundle_between Y.isLocalFrameOn
    (isLocalFrameOn_pushFrame φ Y'.isLocalFrameOn) N.contMDiff_field N.field_ne_zero hv hv0
      (orientation_eq hf hf') (homologous hf hf')
  obtain ⟨g, hg⟩ := exists_isIso_cylinderSpinors_of_diffeomorph
    (isLocalFrameOn_pushFrame φ Y'.isLocalFrameOn) Y'.isLocalFrameOn hv hv0 N'.contMDiff_field
      N'.field_ne_zero φ hφ' hφ
  have h3 : (cylinderSpinors Y.isLocalFrameOn N.contMDiff_field N.field_ne_zero).IsIso S
      Y.past 1 := by
    refine (SpincBundle.IsIso.of_isIdentification (S' := cylinderSpinors _ _ _)
      ((MetricBundle.isIdentification_translate _ (-1)).trans h1)).mono
        (fun p hp => ⟨trivial, ?_⟩) fun _ _ => rfl
    have h4 : 0 < -1 * p.1 := hp.2
    show p.1 + -1 < 0
    linarith
  have h4 := (hg.trans ((SpincBundle.IsIso.of_isIdentification (S' := cylinderSpinors _ _ _)
    ((MetricBundle.isIdentification_translate _ 1).trans h2)))).mono (i := Y'.future.trans (lift φ))
      (fun p hp => ⟨⟨trivial, trivial⟩, trivial, ?_⟩) fun _ _ => rfl
  · exact ⟨ofLine φ T ⟨h3.1.1, h3.1.2, h3.1.3⟩ ⟨h4.1.1, h4.1.2, h4.1.3⟩, .refl _, isLine_ofLine _ _,
      ⟨⟨T, MetricFrame.isIdentification_refl_iff.2 rfl, S⟩, fun _ => ⟨_, _, _, h3⟩,
        fun _ => ⟨_, _, _, h4⟩⟩⟩
  · have h4 : 0 < 1 * p.1 := hp.1.2
    show 1 < p.1 + 1
    linarith

namespace IsLine

variable {X : Bordism (fun _ : Fin 1 => Y) fun _ : Fin 1 => Y'}
  {f : Y'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y.Slice} {c : OpenPartialHomeomorph (ℝ × Y.Slice) X.Space}

variable {N : Y.FloerData} {N' : Y'.FloerData}

/-- The metric of a line is changed to that of a product.  On the incoming end nothing changes. -/
private theorem exists_stretch (h : X.IsLine f c) {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) X.Space 4}
    (hT : T.frame = X.frame.frame) : ∃ (G : T.Stretch) (A : SpinTurn X.Space),
      (∀ x, (G.toFun x).PosDef) ∧ Y.metric.cylinder.IsIdentification
        ((T.stretch G).regauge A.matrix A.mem A.measurable_matrix) c ∧
      ∀ x ∈ (X.incoming 0).map.target,
        G.toFun x = 1 ∧ A.matrix x = 1 ∧ A.left x = 1 ∧ A.right x = 1 := by
  have hs (p : ℝ × Y.Slice) : p ∈ c.source := h.source_eq ▸ mem_univ p
  have ht (x : X.Space) : x ∈ c.target := h.target_eq ▸ mem_univ x
  have hc : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ c.symm := fun x =>
    ⟨⟨c.symm.toPartialEquiv, c.open_target, c.open_source, h.contMDiffOn_symm, h.contMDiffOn⟩,
      ht x, fun _ _ => rfl⟩
  have h1 := Y.metric.cylinder.isIdentification_pull hc (e := c.symm) fun _ _ => rfl
  have h2 : X.frame.IsPositive T (.refl X.Space) :=
    (MetricFrame.isIdentification_refl_iff.2 hT.symm).isPositive
  have h3 : (Y.metric.cylinder.pull hc).IsPositive T (.refl X.Space) :=
    ((h1.isPositive.trans h.toIsPositive).trans h2).of_eqOnSource
      ⟨.symm (Set.eq_univ_of_forall fun x => ⟨⟨ht x, hs _⟩, trivial⟩), fun x _ =>
        (c.right_inv (ht x)).symm⟩
  obtain ⟨G, A, hG, hA, h4⟩ := exists_stretch_regauge h3
  refine ⟨G, A, hG, ?_, fun x hx => h4 x fun i => ?_⟩
  · have h5 := (h1.symm.trivial (V := ℝ)).trans hA.trivial
    rw [OpenPartialHomeomorph.trans_refl] at h5
    exact h5.toIsIdentification
  · have h5 := (h1.trivial (V := ℝ)).trans ((Y.metric.isIdentification_translate 1).trivial.trans
      (X.incoming 0).isIdentification.trivial)
    have h6 {p : ℝ × Y.Slice} (hp : p.1 < 0) : translate Y.Slice 1 (c.symm ((X.incoming 0).map p)) =
        p := by
      rw [h.incoming p hp, c.left_inv (hs _)]
      exact Prod.ext (sub_add_cancel _ _) rfl
    obtain ⟨p, hp, rfl⟩ : ∃ p ∈ (X.incoming 0).map.source, (X.incoming 0).map p = x :=
      ⟨_, (X.incoming 0).map.map_target hx, (X.incoming 0).map.right_inv hx⟩
    have hp0 : p.1 < 0 := by linarith [((X.incoming 0).mem_source_map p).1 hp]
    refine ((MetricFrame.isIdentification_iff_of_eqOn fun y hy => ?_).1 h5.toIsIdentification i _
      ⟨ht _, trivial, (congrArg (· ∈ (X.incoming 0).map.source) (h6 hp0)).mpr hp⟩).trans
        (by rw [hT])
    have h7 : 0 < -1 * (translate Y.Slice 1 (c.symm y)).1 :=
      ((X.incoming 0).mem_source_map _).1 hy.2.2
    refine (h.incoming (translate Y.Slice 1 (c.symm y)) (by linarith)).trans
      (Eq.trans (congrArg c ?_) (c.right_inv (ht y)))
    exact Prod.ext (add_sub_cancel_right _ _) rfl

/-- A line has the spin-c structure of its incoming end. -/
private theorem exists_isIso (h : X.IsLine f c) (S : X.Structure (fun _ => N) fun _ => N')
    {G : S.frame.Stretch} {A : SpinTurn X.Space} (hA : Y.metric.cylinder.IsIdentification
      ((S.frame.stretch G).regauge A.matrix A.mem A.measurable_matrix) c)
    (h1 : ∀ x ∈ (X.incoming 0).map.target,
      G.toFun x = 1 ∧ A.matrix x = 1 ∧ A.left x = 1 ∧ A.right x = 1) :
    ∃ g, N.toSliceDatum.spinc.IsIso ((S.bundle.stretch G).regauge A) c g := by
  obtain ⟨_, _, g, hg⟩ := S.incoming 0
  have h2 := isIdentification_stretch_regauge (S := S.bundle) (X.incoming 0).map.open_target h1
  have h3 := (SpincBundle.IsIso.of_isIdentification (S' := N.toSliceDatum.spinc)
    (S := N.toSliceDatum.spinc) ((sliceSpinors Y.isLocalFrameOn N.contMDiff_field
      N.field_ne_zero).toMetricBundle.isIdentification_translate 1)).trans
        (hg.trans (.of_isIdentification h2.1))
  have h0 {p : ℝ × Y.Slice} (hp : p ∈ c.source ∩ Prod.fst ⁻¹' Iio (-1)) :
      (translate Y.Slice 1 p).1 < 0 := lt_neg_iff_add_neg.1 hp.2
  refine SpincBundle.exists_isIso_cylinder (T := N.toSliceDatum.metric) ⟨hA.1, hA.2, hA.3⟩
    ordConnected_univ (h.source_eq.trans univ_prod_univ.symm) (isOpen_Iio (a := (-1 : ℝ)))
    ⟨-2, by norm_num⟩ (h3.mono (fun p hp => ?_) fun p hp => ?_)
  · have h4 : translate Y.Slice 1 p ∈ (X.incoming 0).map.source :=
      ((X.incoming 0).mem_source_map _).2 (mul_pos_of_neg_of_neg (by norm_num) (h0 hp))
    exact ⟨trivial, h4, (X.incoming 0).map.map_source h4⟩
  · refine Eq.trans (congrArg c ?_) (h.incoming (translate Y.Slice 1 p) (h0 hp)).symm
    exact Prod.ext (add_sub_cancel_right _ _).symm rfl

/-- A line has the spin-c structure of its incoming end, for the metric of a product. -/
theorem agreesAlong (h : X.IsLine f c) (S : X.Structure (fun _ => N) fun _ => N') :
    N.toSliceDatum.spinc.AgreesAlong S.bundle c := by
  obtain ⟨G, A, hG, hA, h1⟩ :=
    h.exists_stretch (MetricFrame.isIdentification_refl_iff.1 S.isIdentification)
  obtain ⟨g, hg⟩ := h.exists_isIso S hA h1
  exact ⟨G, A, g, hG, hg⟩

/-- **A line has one structure** between two data. -/
theorem isEquiv (h : X.IsLine f c) (S S' : X.Structure (fun _ => N) fun _ => N') :
    S.IsEquiv S' := by
  have hf (S : X.Structure (fun _ => N) fun _ => N') :=
    MetricFrame.isIdentification_refl_iff.1 S.isIdentification
  obtain ⟨G, A, -, hA, h1⟩ := h.exists_stretch (hf S)
  have hS := (hf S').trans (hf S).symm
  obtain ⟨G', hG⟩ := MetricFrame.exists_stretch_eq hS G
  obtain ⟨g, hg⟩ := h.exists_isIso S hA h1
  have hA' : Y.metric.cylinder.IsIdentification
      ((S'.frame.stretch G').regauge A.matrix A.mem A.measurable_matrix) c := by
    refine ⟨hA.1, hA.2, fun i x hx => (hA.3 i x hx).trans ?_⟩
    show _ = ∑ l, A.matrix (c x) i l • ∑ q, G'.toFun (c x) l q • S'.frame.frame q (c x)
    rw [hG, hS]
    rfl
  obtain ⟨g', hg'⟩ := h.exists_isIso S' hA' (by rwa [hG])
  have ht (x : X.Space) : x ∈ c.target := h.target_eq ▸ mem_univ x
  have hs (p : ℝ × Y.Slice) : p ∈ c.source := h.source_eq ▸ mem_univ p
  have h2 := (isIso_stretch_regauge_iff isOpen_univ hS hG).1 ((hg'.symm.trans hg).mono
    (fun x _ => ⟨ht x, hs _⟩) fun x _ => (c.right_inv (ht x)).symm)
  rw [OpenPartialHomeomorph.ofSet_univ_eq_refl] at h2
  exact ⟨_, h2.symm⟩

end IsLine

end Bordism

end FurtherProofs.MonopoleKnot
