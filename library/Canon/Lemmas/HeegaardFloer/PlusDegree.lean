/-
Degrees of classes of the plus homology read from one lift of the grading.
-/
import Canon.HeegaardFloer.CorrectionTerm
import Canon.Lemmas.HeegaardFloer.DiagramTower

/-!
# Degrees of classes and lifts of the grading

Two lifts of one family of rational degrees differ by an integer.  So, without indeterminacy, the
homogeneous classes of `HF⁺` of a given rational degree are those of one piece for any one lift.

## Main results

* `FloerAnalysis.hasPlusDegree_iff`: the degree in one lift.
-/

open scoped Manifold ContDiff Polynomial
open Set HeegaardFloer HeegaardFloer.PolynomialHomology

noncomputable section

namespace FloerAnalysis

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- The three parts of a lift of the grading. -/
theorem isLiftedGrading_iff {D : AnalyticDiagram o} {deg : DegreeFamily}
    {s : Manifold.VectorFieldClass (𝓡 3) Y} {M : D.Generator → ℤ} {a : ℚ} :
    IsLiftedGrading deg D s M a ↔ D.IsRelativeGrading (D.spinGenerators s) M ∧
      (∀ x ∈ D.spinGenerators s, deg D x = M x + a) ∧ HasTorsionChernClass o s :=
  ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

/-- **The degree of a class in one lift of the grading.**  For generators with an integral relative
grading and a lift `deg x = M x + a`, the classes of degree `q` are those of the pieces `k` with
`q = k + a`. -/
theorem hasPlusDegree_iff {D : AnalyticDiagram o} {deg : DegreeFamily}
    {s : Manifold.VectorFieldClass (𝓡 3) Y} (h0 : D.gradingIndeterminacy (D.spinGenerators s) = 0)
    {x₀ : D.Generator} (hx₀ : x₀ ∈ D.spinGenerators s) {J : D.StructurePath}
    {M : D.Generator → ℤ} {a : ℚ} (hM : IsLiftedGrading deg D s M a) (q : ℚ)
    (h : D.homology J .plus (D.spinGenerators s)) :
    HasPlusDegree deg D s J q h ↔ ∃ k : ℤ, h ∈ levelPlusPiece
      (fun x y : D.spinGenerators s => levelCount SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct) (y.1 : D.SymProduct))
      (fun x => M x) k ∧ q = k + a := by
  have key : ∀ (M' : {M : D.Generator → ℤ // D.IsRelativeGrading (D.spinGenerators s) M})
      (t : ℤ), (∀ x ∈ D.spinGenerators s, M x = M'.1 x + t) → ∀ k,
      D.homologyDegree J .plus (D.spinGenerators s) M' k = levelPlusPiece
        (fun x y : D.spinGenerators s => levelCount SymmetricProductSpace.mk (range ∘ D.lower)
          (range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct) (y.1 : D.SymProduct))
        (fun x => M x) (k + t) := by
    intro M' t ht k
    have hset : {b : (D.spinGenerators s) × Flavour.plus.levels | levelResidue
          (D.gradingIndeterminacy (D.spinGenerators s)) (fun x => M'.1 x.1) b =
          k % D.gradingIndeterminacy (D.spinGenerators s)} =
        {b | levelDegree (fun x : D.spinGenerators s => M x.1) b = k + t} := by
      ext b
      simp only [h0, levelResidue, levelDegree, Nat.cast_zero, Int.emod_zero, mem_ofPred_eq,
        ht _ b.1.2]
      omega
    unfold AnalyticDiagram.homologyDegree levelPlusPiece homologyPiece
    rw [hset]
  constructor
  · rintro ⟨M', a', k, hM', hk, rfl⟩
    have h₁ := hM.2 x₀ hx₀
    have h₂ := hM'.2 x₀ hx₀
    rw [key ⟨M', hM'.1⟩ (M x₀ - M' x₀) (fun x hx => by
      have h₃ := hM.2 x hx
      have h₄ := hM'.2 x hx
      have : (M x : ℚ) = (M' x : ℚ) + ((M x₀ - M' x₀ : ℤ) : ℚ) := by push_cast; linarith
      exact_mod_cast this) k] at hk
    exact ⟨_, hk, by push_cast; linarith⟩
  · rintro ⟨k, hk, rfl⟩
    refine ⟨M, a, k, hM, ?_, rfl⟩
    rw [key ⟨M, hM.1⟩ 0 (fun x _ => (add_zero _).symm) k, add_zero]
    exact hk

end FloerAnalysis
