/-
The partition function of the planar algebra of tensors and its annular tangles.
-/
import Canon.Lemmas.Links.Proofs.PlanarAlgebra.TangleTensor
import Canon.Lemmas.PlanarAlgebra.Relabel
import Canon.Lemmas.PlanarAlgebra.TensorOperations
import Canon.Published.PlanarAlgebra.Tensor

/-!
# The partition function of the planar algebra of tensors

A family of tensors `τ` turns tangles with labels in `L` into tangles labelled by tensors.  The
partition function of the planar algebra of tensors, evaluated on the relabelled closed tangles, is
the algebra map to the scalars that contracts the tensors `τ` along the strings.  An annular tangle
acts on the tensor in its hole in the same way for both definitions of the tensor of a tangle.
-/

namespace Published.Links.TensorPartition

open PlanarAlgebraB PlanarAlgebra

universe u v w

variable {L : ℕ → Type u} {L' : ℕ → Type*} {K : Type v} {I : Type w} [CommRing K]

/-- The tensors of the labels, together with the tensor `M` in the hole, are the same for both. -/
theorem holeExt_eq (τ : ∀ k, L k → Matrix (Fin k → I) (Fin k → I) K) {j : ℕ}
    (M : Matrix (Fin j → I) (Fin j → I) K) : Tensor.holeExt τ j M = holeTensor τ M := by
  funext k l
  cases l with
  | some l => rfl
  | none =>
    ext x y
    by_cases h : k = j
    · subst h
      simp [Tensor.holeExt, holeTensor]
    · simp [Tensor.holeExt, holeTensor, h, Ne.symm h]

/-- A string added on the left of a tangle has no labels. -/
theorem relabel_addStrandLeft (f : ∀ k, L k → L' k) {s : Bool} {a b : ℕ} (T : TangleB L s a b) :
    T.addStrandLeft.relabel f = (T.relabel f).addStrandLeft := by
  obtain ⟨w, hw⟩ := T
  refine congrArg (Quot.mk _) (Subtype.ext ?_)
  change (w.map (Slice.shift 1)).map (Slice.relabel f) =
    (w.map (Slice.relabel f)).map (Slice.shift 1)
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun g _ => ?_
  rcases g with ⟨i, c | x⟩ <;> rfl

/-- Adding a string on the left of linear combinations of tangles commutes with a change of
labels. -/
theorem mapDomain_relabel_addStrandLeft (f : ∀ k, L k → L' k) {s : Bool} {k : ℕ}
    (x : MonoidAlgebra K (TangleB L s k k)) :
    MonoidAlgebra.mapDomain (TangleB.relabel f) (MonoidAlgebra.mapDomain TangleB.addStrandLeft x) =
      MonoidAlgebra.mapDomain TangleB.addStrandLeft
        (MonoidAlgebra.mapDomain (TangleB.relabel f) x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp only [MonoidAlgebra.mapDomain_zero]
  | add x y hx hy => simp only [MonoidAlgebra.mapDomain_add, hx, hy]
  | single T c => simp only [MonoidAlgebra.mapDomain_single, relabel_addStrandLeft]

variable [Fintype I] [DecidableEq I]

/-- The tensor by which an annular tangle acts on the tensor in its hole: the linear maps
`PlanarAlgebraB.Tensor.annular` and `Published.PlanarAlgebra.annularTensor` are equal. -/
theorem annular_eq (τ : ∀ k, L k → Matrix (Fin k → I) (Fin k → I) K) {j k : ℕ}
    (A : AnnularTangle L j k) : Tensor.annular τ A = annularTensor τ A := by
  obtain ⟨w, hw⟩ := A
  refine LinearMap.ext fun M => ?_
  have h := TangleTensor.eval_eq (Tensor.holeExt τ j M) (TangleB.ofWord w hw.1)
  rw [holeExt_eq] at h
  change WordCalc.toMat k k (WordCalc.wordOp (Tensor.holeExt τ j M) w) = _
  rw [holeExt_eq]
  exact h

/-- The state sums of a relabelled list of slices use the tensors of the new labels. -/
theorem stateSum_relabel (A : ∀ k, L' k → Matrix (Fin k → I) (Fin k → I) K) (f : ∀ k, L k → L' k)
    (w : List (Slice L)) (r r' : List I) :
    stateSum A (w.map (Slice.relabel f)) r r' = stateSum (fun k l => A k (f k l)) w r r' := by
  induction w generalizing r with
  | nil => rfl
  | cons g w ih =>
    rcases g with ⟨i, (_ | _) | ⟨k, l⟩⟩ <;>
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
        rw [ih]; rfl

/-- The tensor of a relabelled tangle is that of the tangle for the tensors of the new labels. -/
theorem tangleTensor_relabel (A : ∀ k, L' k → Matrix (Fin k → I) (Fin k → I) K)
    (f : ∀ k, L k → L' k) {s : Bool} {a b : ℕ} (T : TangleB L s a b) :
    tangleTensor A (T.relabel f) = tangleTensor (fun k l => A k (f k l)) T := by
  obtain ⟨w, hw⟩ := T
  ext x y
  exact stateSum_relabel A f w _ _

variable [Nonempty I]

/-- The planar algebra of tensors presents the tangles with labels in `L`, relabelled by their
tensors, as the tensor evaluation does. -/
theorem toFun_relabel (τ : ∀ k, L k → Matrix (Fin k → I) (Fin k → I) K) (k : ℕ)
    (x : MonoidAlgebra K (TangleB L false k k)) :
    (tensorPlanarAlgebra K I).toFun k (MonoidAlgebra.mapDomain (TangleB.relabel τ) x) =
      Tensor.toFun τ k x := by
  change tensorHom _ k _ = _
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [MonoidAlgebra.mapDomain_zero]
  | add f g hf hg => rw [MonoidAlgebra.mapDomain_add, map_add, map_add, hf, hg]
  | single T c =>
    have h : tensorHom (fun _ x => x) k (MonoidAlgebra.single (T.relabel τ) c) =
        c • tangleTensor (fun _ x => x) (T.relabel τ) := MonoidAlgebra.lift_single _ _ _
    rw [MonoidAlgebra.mapDomain_single, Tensor.toFun_single, TangleTensor.eval_eq, h,
      tangleTensor_relabel]

/-- Scalars are determined by the tensors that they give, as there is at least one index. -/
theorem algebraMap_injective (k : ℕ) :
    Function.Injective (algebraMap K (Matrix (Fin k → I) (Fin k → I) K)) := fun c d h => by
  have α : Fin k → I := fun _ => Classical.arbitrary I
  simpa [Matrix.algebraMap_matrix_apply] using congrFun (congrFun h α) α

/-- The map `PlanarAlgebraB.Tensor.Z` from the combinations of closed tangles with labels in `L` to
the scalars is the partition function of the planar algebra
`Published.PlanarAlgebra.tensorPlanarAlgebra`, after every label has been replaced by its tensor. -/
theorem partitionFunction_eq (τ : ∀ k, L k → Matrix (Fin k → I) (Fin k → I) K) (s : Bool)
    (x : MonoidAlgebra K (TangleB L s 0 0)) :
    (tensorPlanarAlgebra K I).partitionFunction s (MonoidAlgebra.mapDomain (TangleB.relabel τ) x) =
      Tensor.Z τ s x := by
  cases s with
  | false =>
    have h : algebraMap K (Matrix (Fin 0 → I) (Fin 0 → I) K) (Tensor.Z τ false x) =
        (tensorPlanarAlgebra K I).toFun 0 (MonoidAlgebra.mapDomain (TangleB.relabel τ) x) := by
      rw [toFun_relabel, Tensor.toFun_zero]
    have h' : ∃! c : K, algebraMap K (Matrix (Fin 0 → I) (Fin 0 → I) K) c =
        (tensorPlanarAlgebra K I).toFun 0 (MonoidAlgebra.mapDomain (TangleB.relabel τ) x) :=
      ⟨_, h, fun c hc => algebraMap_injective 0 (hc.trans h.symm)⟩
    rw [Presentation.partitionFunction, dif_pos h']
    exact algebraMap_injective 0 (h'.exists.choose_spec.trans h.symm)
  | true =>
    have h : algebraMap K (Matrix (Fin 1 → I) (Fin 1 → I) K) (Tensor.Z τ true x) =
        (tensorPlanarAlgebra K I).toFun 1 (MonoidAlgebra.mapDomain TangleB.addStrandLeft
          (MonoidAlgebra.mapDomain (TangleB.relabel τ) x)) := by
      rw [← mapDomain_relabel_addStrandLeft, toFun_relabel,
        Tensor.toFun_one_mapDomain_addStrandLeft]
    have h' : ∃! c : K, algebraMap K (Matrix (Fin 1 → I) (Fin 1 → I) K) c =
        (tensorPlanarAlgebra K I).toFun 1 (MonoidAlgebra.mapDomain TangleB.addStrandLeft
          (MonoidAlgebra.mapDomain (TangleB.relabel τ) x)) :=
      ⟨_, h, fun c hc => algebraMap_injective 1 (hc.trans h.symm)⟩
    rw [Presentation.partitionFunction, dif_pos h']
    exact algebraMap_injective 1 (h'.exists.choose_spec.trans h.symm)

end Published.Links.TensorPartition
