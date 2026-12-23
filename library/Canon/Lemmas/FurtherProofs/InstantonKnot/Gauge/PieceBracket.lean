/-
The structure functions of the domain of a gauge.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LeviCivita
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Piece

/-!
# Brackets on the domain of a gauge

The frame of a gauge is a family of vector fields on the whole manifold, smooth on the domain of the
gauge, and a global frame of this domain.  Both have the same structure functions.

## Main result

* `FurtherProofs.InstantonKnot.MetricFrame.structureFunction_gaugeFrame`
-/

open scoped Manifold ContDiff Topology
open Set Manifold TopologicalSpace

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} (T : MetricFrame I M n) (k : T.Index)

omit [FiniteDimensional ℝ E] in
/-- The pullback of a vector field to an open set is its restriction. -/
theorem mpullback_subtype_val (v : (x : M) → TangentSpace I x) (x : T.piece k) :
    VectorField.mpullback I I (Subtype.val : T.piece k → M) v x = v (x : M) := by
  rw [VectorField.mpullback_apply, mfderiv_opens_subtype_val]
  exact congrFun (congrArg DFunLike.coe ContinuousLinearMap.inverse_id) (v (x : M))

/-- **The structure functions of the domain of a gauge.** -/
theorem structureFunction_gaugeFrame (i j m : Fin n) (x : T.piece k) :
    structureFunction (T.isLocalFrameOn_gaugeFrame k) i j m x = T.bracket k i j m x := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h2 : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le h2
  have hd (i : Fin n) : MDifferentiableAt I I.tangent
      (fun y => (⟨y, T.gauge k i y⟩ : TangentBundle I M)) (x : M) :=
    ((T.isLocalFrameOn_gauge k).contMDiffAt (T.isOpen_source k) x.2 i).mdifferentiableAt (by simp)
  have h1 := VectorField.mpullback_mlieBracket (I := I) (I' := I)
    (f := (Subtype.val : T.piece k → M)) (V := T.gauge k i) (W := T.gauge k j) (x₀ := x) (n := ∞)
    (hd i) (hd j) (contMDiff_subtype_val x) h2
  rw [mpullback_subtype_val] at h1
  have h3 (i : Fin n) : VectorField.mpullback I I (Subtype.val : T.piece k → M) (T.gauge k i) =
      T.gaugeFrame k i := funext fun y => T.mpullback_subtype_val k _ y
  rw [h3, h3] at h1
  let b : Module.Basis (Fin n) ℝ E := (T.isLocalFrameOn_gauge k).toBasisAt x.2
  let b' : Module.Basis (Fin n) ℝ E := (T.isLocalFrameOn_gaugeFrame k).toBasisAt (mem_univ x)
  have hb : b = b' := Module.Basis.eq_of_apply_eq fun i =>
    ((T.isLocalFrameOn_gauge k).toBasisAt_coe x.2 i).trans
      ((T.isLocalFrameOn_gaugeFrame k).toBasisAt_coe (mem_univ x) i).symm
  have h4 : T.bracket k i j m x =
      b.coord m (VectorField.mlieBracket I (T.gauge k i) (T.gauge k j) (x : M)) :=
    (T.isLocalFrameOn_gauge k).coeff_apply_of_mem x.2
      (VectorField.mlieBracket I (T.gauge k i) (T.gauge k j)) m
  have h5 : structureFunction (T.isLocalFrameOn_gaugeFrame k) i j m x =
      b'.coord m (VectorField.mlieBracket I (T.gaugeFrame k i) (T.gaugeFrame k j) x) :=
    (T.isLocalFrameOn_gaugeFrame k).coeff_apply_of_mem (mem_univ x)
      (VectorField.mlieBracket I (T.gaugeFrame k i) (T.gaugeFrame k j)) m
  rw [h4, h5, hb]
  exact congrArg (b'.coord m) h1.symm

end FurtherProofs.InstantonKnot.MetricFrame
