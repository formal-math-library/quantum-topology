/-
The flat torus with the frame of its coordinates.
-/
import Canon.Lemmas.Manifold.TorusFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.TorusFlow

/-!
# The flat torus

The coordinate fields are a parallel frame of the flat torus.  Its translations along two of them
are the flow of a torus of dimension two.

## Main definition

* `FurtherProofs.InstantonKnot.flatTorus d`: the flat torus with this frame.

## Main results

* `FurtherProofs.InstantonKnot.isParallel_flatTorus`: the frame is parallel.
* `FurtherProofs.InstantonKnot.isTorusFlow_flatTorus`: the flow along two fields.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **Frames whose fields commute** are parallel. -/
theorem MetricFrame.isParallel_ofFrame {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {e : Fin n → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ)
    (hc : ∀ i j x, VectorField.mlieBracket I (e i) (e j) x = 0) : (ofFrame he).IsParallel where
  turn _ := rfl
  connection {k x} _ i := by
    have h1 (i : Fin n) : (ofFrame he).gauge k i = e i := funext fun y => by
      simp [gauge, ofFrame, Matrix.one_apply]
    have h2 (a j m : Fin n) : (ofFrame he).bracket k a j m x = 0 := by
      rw [bracket, (Filter.EventuallyEq.of_eq (h1 a)).mlieBracket_vectorField_eq (.of_eq (h1 j)),
        hc, map_zero]
    ext j m
    simp [connection, leviCivita, h2]

/-- **The flat torus** with the frame of its coordinate fields. -/
def flatTorus (d : ℕ) : MetricFrame (𝓡 d) (FlatTorus d) d :=
  .ofFrame FlatTorus.isLocalFrameOn_torusFrame

theorem isParallel_flatTorus (d : ℕ) : (flatTorus d).IsParallel :=
  MetricFrame.isParallel_ofFrame _ FlatTorus.mlieBracket_torusFrame

theorem isTorusFlow_flatTorus {d : ℕ} (i j : Fin d) : (flatTorus d).IsTorusFlow i j 1 1
    fun z x => FlatTorus.proj (z.1 • EuclideanSpace.single i 1 + z.2 • EuclideanSpace.single j 1) +
      x where
  continuous := by
    refine (FlatTorus.continuous_proj.comp ?_).add continuous_snd
    fun_prop
  measurePreserving z := by
    have h1 : (flatTorus d).volume = FlatTorus.haar d := FlatTorus.frameVolume_torusFrame_eq_haar
    rw [h1]
    exact measurePreserving_add_left (Measure.pi fun _ : Fin d =>
      (AddCircle.haarAddCircle : Measure UnitAddCircle)) (FlatTorus.proj _ : UnitAddTorus (Fin d))
  mfderiv_apply x z v := by
    obtain ⟨y, rfl⟩ := FlatTorus.proj_surjective x
    let L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single i 1) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single j 1)
    have h1 : (fun z : ℝ × ℝ => FlatTorus.proj (z.1 • EuclideanSpace.single i 1 +
        z.2 • EuclideanSpace.single j 1) + FlatTorus.proj y) = FlatTorus.proj ∘ fun z => L z + y :=
      funext fun z => (FlatTorus.proj_add _ _).symm
    have h2 : HasFDerivAt (fun z => L z + y) L z := L.hasFDerivAt.add_const y
    rw [h1, mfderiv_comp z ((FlatTorus.contMDiff_proj 1 _).mdifferentiableAt one_ne_zero)
      h2.differentiableAt.mdifferentiableAt, FlatTorus.mfderiv_proj, mfderiv_eq_fderiv, h2.fderiv]
    rw [mul_one, mul_one]
    rfl

end FurtherProofs.InstantonKnot
