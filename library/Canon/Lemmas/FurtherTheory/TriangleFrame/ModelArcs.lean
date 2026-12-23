/-
Corner arcs of the model triangle.
-/
import Canon.Lemmas.QuantumTrace.SLn.CornerWeb
import Canon.Lemmas.Surface.ModelTriangle
import Canon.QuantumGroup.QuantumDeterminant

/-!
# Corner arcs of the model triangle

Around every corner of the model triangle there is a vertically framed arc of either direction, with
any states, which is a web.

## Main results

* `FurtherTheory.TriangleFrame.exists_modelArc`: the arcs.
-/

open scoped Manifold ContDiff
open Set Skein Surface

noncomputable section

namespace FurtherTheory.TriangleFrame

/-- The quantum determinant of the empty matrix. -/
theorem qdet_fin_zero {R : Type*} [CommRing R] {B : Type*} [Ring B] [Algebra R B] (q : Rˣ)
    (X : Fin 0 → Fin 0 → B) : QuantumGroup.qdet q X = 1 := by
  simp [QuantumGroup.qdet, QuantumGroup.inversions]

/-- The quantum determinant of a matrix with one entry. -/
theorem qdet_fin_one {R : Type*} [CommRing R] {B : Type*} [Ring B] [Algebra R B] (q : Rˣ)
    (X : Fin 1 → Fin 1 → B) : QuantumGroup.qdet q X = X 0 0 := by
  simp [QuantumGroup.qdet, QuantumGroup.inversions, Fin.fin_one_eq_zero]

/-- **An arc around the corner `a` of the model triangle**, from the side `a` to the side `a + 2` or
back, with the state `s` at the tail and `t` at the head. -/
theorem exists_modelArc (n : ℕ) (a : Fin 3) (back : Bool) (s t : Fin n) :
    ∃ (W : FramedWeb (𝓡∂ 2) ModelTriangle.{0} n)
      (γ : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (ModelTriangle.{0} × ℝ)),
      IsWebParam n (Fin.elim0 : Fin 0 → _) (fun _ : Fin 1 => γ) ∧
      W.frames = webFrames (Fin.elim0 : Fin 0 → _) (fun _ : Fin 1 => γ) ∧
      W.vertices = webVertices (fun _ : Fin 1 => γ) ∧
      W.states = webStates (fun _ : Fin 1 => γ) (fun _ b => bif b then t else s) ∧
      (γ 0).proj.1 ∈ ModelTriangle.triangulation.{0}.edgeSet
        (ModelTriangle.triangulation.{0}.side () (bif back then a + 2 else a)) ∧
      (γ 1).proj.1 ∈ ModelTriangle.triangulation.{0}.edgeSet
        (ModelTriangle.triangulation.{0}.side () (bif back then a else a + 2)) ∧
      InjOn (fun r => (γ r).proj.1) (Icc 0 1) ∧
      ∀ r ∈ Icc (0 : ℝ) 1, ∃ c : ℝ, 0 < c ∧
        (γ r).2 = ((0, c) : EuclideanSpace ℝ (Fin 2) × ℝ) := by
  have hinj : Function.Injective fun p : PUnit.{1} × Fin 3 => modelTriangleSide.{0} p.1 p.2 :=
    fun p q h => Prod.ext (Subsingleton.elim _ _) h
  have hk : a + 2 + 1 = a := by revert a; decide
  obtain ⟨γ, hγ, h0, h1, hi, hv⟩ := exists_isWebParam_corner hinj PUnit.unit (a + 2) n back
  have hmem : ∀ (k : Fin 3) (h : sideAt k (1 / 2) ∈ idealTriangle),
      IdealRealization.mk modelTriangleSide PUnit.unit ⟨sideAt k (1 / 2), h⟩ ∈
        ModelTriangle.triangulation.{0}.edgeSet (ModelTriangle.triangulation.{0}.side () k) :=
    fun k h => ⟨(), k, ⟨sideAt k (1 / 2), h⟩, rfl, sideAt_add_two k _,
      ModelTriangle.triangulation_faceMap _⟩
  rw [hk] at h0 h1
  exact ⟨⟨_, _, _, 0, 1, _, _, fun _ b => bif b then t else s, hγ, rfl, rfl, rfl⟩, γ, hγ, rfl, rfl,
    rfl, h0 ▸ hmem _ _, h1 ▸ hmem _ _, hi, hv⟩

end FurtherTheory.TriangleFrame
