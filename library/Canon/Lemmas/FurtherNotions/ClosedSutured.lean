/-
Closed 3-manifolds as sutured manifolds.
-/
import Canon.Sutured.Basic

/-!
# Closed 3-manifolds as sutured manifolds

A compact oriented 3-manifold without boundary is a sutured manifold without sutures, and has no
other structure of a sutured manifold.

## Main definitions

* `FurtherNotions.ClosedSutured.noSutures`: the sutured manifold without sutures.

## Main results

* `FurtherNotions.ClosedSutured.eq_empty`: without boundary there are no annuli, no tori and no `R±`.
* `FurtherNotions.ClosedSutured.preservesAt_of_frames`: a map that carries positive frames at a point to
  positive frames preserves the orientation there.
-/

open Module Set Sutured
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.ClosedSutured

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
  [IsManifold (𝓡∂ 3) ∞ X] {o : Manifold.Orientation (𝓡∂ 3) X}

/-- A map that carries positive frames at a point to positive frames preserves the orientation
there. -/
theorem preservesAt_of_frames {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y]
    {o' : Manifold.Orientation (𝓡∂ 3) Y} {f : X → Y} {p : X} (h : ∀ v, IsPositiveFrame o p v →
      IsPositiveFrame o' (f p) fun k => mfderiv (𝓡∂ 3) (𝓡∂ 3) f p (v k)) :
    o.PreservesAt o' f p := by
  have : FiniteDimensional ℝ (TangentSpace (𝓡∂ 3) p) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3)))
  have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) :=
    ⟨Fin.cast finrank_euclideanSpace_fin.symm 0⟩
  let b := (o.toFun p).someBasis (Fintype.card_fin _)
  obtain ⟨b', hb', ho⟩ := h (fun k => b (Fin.cast finrank_euclideanSpace_fin.symm k))
    ⟨b, fun _ => rfl, Orientation.someBasis_orientation _ _⟩
  let A := b.equiv b' (Equiv.refl _)
  refine ⟨A, fun v => ?_, ?_⟩
  · exact LinearMap.congr_fun (b.ext (f₁ := A.toLinearMap)
      (f₂ := (mfderiv (𝓡∂ 3) (𝓡∂ 3) f p).toLinearMap) fun i => by simpa [A] using hb' i) v
  · have hA : b.map A = b' := Basis.eq_of_apply_eq fun i => by simp [A]
    rw [← ho, ← hA, Basis.orientation_map]
    refine (DFunLike.congr_fun (_root_.Orientation.reindex_refl ℝ _) _).trans ?_
    exact congrArg (_root_.Orientation.map _ A) (Orientation.someBasis_orientation _ _).symm

variable [CompactSpace X] [T2Space X]

/-- A 3-manifold without boundary, as a sutured manifold without sutures. -/
def noSutures (hX : (𝓡∂ 3).boundary X = ∅) (o : Manifold.Orientation (𝓡∂ 3) X) :
    SuturedManifold o where
  numAnnuli := 0
  collar i := i.elim0
  collar_isEmbedding i := i.elim0
  collar_subset i := i.elim0
  collar_disjoint i := i.elim0
  tori := ∅
  rPlus := ∅
  rMinus := ∅
  isClosed_tori := isClosed_empty
  isClosed_rPlus := isClosed_empty
  isClosed_rMinus := isClosed_empty
  disjoint_rPlus_rMinus := disjoint_empty _
  disjoint_tori := empty_disjoint _
  disjoint_tori_collar i := i.elim0
  tori_torus _ h := h.elim
  boundary_eq := by simp [hX]
  mem_rPlus_iff i := i.elim0
  mem_rMinus_iff i := i.elim0
  positive i := i.elim0

/-- Without boundary there are no annuli, no tori and no `R₊` and `R₋`. -/
theorem eq_empty (hX : (𝓡∂ 3).boundary X = ∅) (γ : SuturedManifold o) :
    γ.annuli = ∅ ∧ γ.tori = ∅ ∧ γ.rPlus = ∅ ∧ γ.rMinus = ∅ := by
  have h := hX.symm.trans γ.boundary_eq
  have h' : γ.annuli ⊆ (𝓡∂ 3).boundary X := iUnion_subset fun i =>
    (image_subset_range _ _).trans (γ.collar_subset i)
  refine ⟨subset_empty_iff.1 (hX ▸ h'), ?_, ?_, ?_⟩ <;> refine subset_empty_iff.1 fun x hx => ?_ <;>
    rw [h] <;> simp [hx]

end FurtherNotions.ClosedSutured
