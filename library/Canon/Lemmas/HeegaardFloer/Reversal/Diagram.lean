/-
The diagram of a three-manifold with reversed orientation.
-/
import Canon.Lemmas.FloerAnalysis.ISO.DualPath
import Canon.Lemmas.HeegaardFloer.Conjugation.Diagram
import Canon.Lemmas.HeegaardFloer.DiagramClasses
import Canon.Lemmas.HeegaardFloer.Reversal.Diagram.Basic

/-!
# Generators and coefficients of the diagram of the reversed manifold

A pointed diagram `(Σ, α, β, z)` of `(Y, o)` gives the diagram `(Σ, β, α, z)` of `(Y, -o)` on the
same Riemann surface, `HeegaardFloer.Reversal.reversedDiagram`.  Its generators are those of the
diagram, generic properties of paths are carried by the reversal `J_s ↦ J_{1 - s}`, and for the
reversed path the coefficient from `x` to `y` is that from `y` to `x`.

## Main definitions

* `HeegaardFloer.Reversal.reversedDiagram D`: the diagram `(Σ, β, α, z)` of the reversed manifold.
* `HeegaardFloer.Reversal.reversedGenerator D`: its generators as those of the diagram.

## Main results

* `HeegaardFloer.Reversal.holdsForGenericPath_reversed`: generic properties of paths pass to it.
* `HeegaardFloer.Reversal.levelCount_reversed`: its coefficients are the transposed ones.
-/

noncomputable section

open Set FloerAnalysis
open scoped Manifold ContDiff

namespace HeegaardFloer
namespace Reversal

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

variable (D : AnalyticDiagram o)

/-- A generator of the reversed diagram as a generator of the diagram. -/
def reversedGenerator : (reversedDiagram D).Generator ≃ D.Generator :=
  Equiv.setCongr (inter_comm _ _)

/-- A generator of the reversed diagram is the same point. -/
@[simp]
theorem coe_reversedGenerator (x : (reversedDiagram D).Generator) :
    (reversedGenerator D x).1 = x.1 := rfl

/-- The point of a generator read on the reversed diagram. -/
@[simp]
theorem coe_reversedGenerator_symm (x : D.Generator) :
    ((reversedGenerator D).symm x).1 = x.1 := rfl

/-- **Generic properties of paths pass to the reversed diagram** by reversing the paths. -/
theorem holdsForGenericPath_reversed {P : D.StructurePath → Prop}
    {P' : (reversedDiagram D).StructurePath → Prop}
    (hP : ∀ J, P J → P' (Duality.reversePath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J))
    (hgen : D.HoldsForGenericPath P) : (reversedDiagram D).HoldsForGenericPath P' := by
  obtain ⟨U, hU, hi, G, hG, hd, hGP⟩ := hgen
  refine ⟨U, hU, hi, ?_⟩
  let r := Duality.reversePath (X := D.SymProduct) 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
  have hmem : ∀ {a b : Fin (D.genus + 1 - 1) → Set D.Surface} {J},
      J ∈ nearlySymmetricPaths SymmetricProductSpace.mk D.nearDiagonal D.metric
          ({F | IsNearlySymmetric a b D.marked D.nearDiagonal D.metric F} ∩ U) →
        (r J : EndomorphismPath _ D.SymProduct) ∈
          nearlySymmetricPaths SymmetricProductSpace.mk D.nearDiagonal D.metric
            ({F | IsNearlySymmetric b a D.marked D.nearDiagonal D.metric F} ∩ U) := fun hJ =>
    ⟨(Duality.reversePath_mem ⟨hJ.1, fun s hs => (hJ.2 s hs).1⟩).1, fun s hs =>
      ⟨Duality.isNearlySymmetric_swap.2 (hJ.2 (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).1,
        (hJ.2 (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).2⟩⟩
  let e : nearlySymmetricPaths SymmetricProductSpace.mk D.nearDiagonal D.metric
        ({F | IsNearlySymmetric (range ∘ D.upper) (range ∘ D.lower) D.marked D.nearDiagonal
          D.metric F} ∩ U) ≃ₜ
      nearlySymmetricPaths SymmetricProductSpace.mk D.nearDiagonal D.metric
        ({F | IsNearlySymmetric (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal
          D.metric F} ∩ U) :=
    { toFun := fun J => ⟨_, hmem J.2⟩
      invFun := fun J => ⟨_, hmem J.2⟩
      left_inv := fun J => Subtype.ext (Duality.reversePath_reversePath _ _)
      right_inv := fun J => Subtype.ext (Duality.reversePath_reversePath _ _)
      continuous_toFun := Continuous.subtype_mk
        (Continuous.comp (Y := EndomorphismPath _ D.SymProduct)
          (Z := EndomorphismPath _ D.SymProduct)
          (Duality.continuous_reversePath _) continuous_subtype_val) _
      continuous_invFun := Continuous.subtype_mk
        (Continuous.comp (Y := EndomorphismPath _ D.SymProduct)
          (Z := EndomorphismPath _ D.SymProduct)
          (Duality.continuous_reversePath _) continuous_subtype_val) _ }
  refine ⟨e ⁻¹' G, hG.preimage e.continuous, hd.preimage e.isOpenMap, fun J hJ => ?_⟩
  have h := hP _ (hGP (e J) hJ)
  rwa [show Duality.reversePath _ (e J).1 = J.1 from Duality.reversePath_reversePath _ _] at h

/-- The circles over a diagram are two crossing families of curves. -/
theorem isCurveFamily_and_crosses :
    CurveFamily.IsCurveFamily D.lower ∧ CurveFamily.IsCurveFamily D.upper ∧
      CurveFamily.Crosses D.lower D.upper :=
  DiagramClasses.isCurveFamily_and_crosses D.isDiagram fun _ _ => ⟨rfl, rfl⟩

/-- A class and the turned class have the same Maslov indices on the two diagrams. -/
theorem hasClassMaslovIndex_reversed {x y : D.SymProduct}
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y) (μ : ℤ) :
    HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.upper) (range ∘ D.lower)
        (Duality.classEquiv φ) μ ↔
      HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) φ μ :=
  Duality.hasClassMaslovIndex_classEquiv_iff
    (fun p p' => SymmetricProductSpace.mk_eq_mk_iff p p') (isCurveFamily_and_crosses D).1
    (isCurveFamily_and_crosses D).2.1 (isCurveFamily_and_crosses D).2.2 φ μ

/-- **The coefficients of the reversed diagram are transposed**: for the reversed path the
coefficient from `y` to `x` is that of the diagram from `x` to `y`. -/
theorem levelCount_reversed (J : D.StructurePath) (x y : D.SymProduct) (n : ℤ) :
    levelCount SymmetricProductSpace.mk (range ∘ D.upper) (range ∘ D.lower) D.basepoint
        (Duality.reversePath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J) y x n =
      levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint J
        x y n := by
  unfold levelCount
  refine if_congr Iff.rfl rfl ?_
  refine Duality.diskCount_reverse (fun p p' => SymmetricProductSpace.mk_eq_mk_iff p p')
    (isCurveFamily_and_crosses D).1 (isCurveFamily_and_crosses D).2.1
    (isCurveFamily_and_crosses D).2.2 fun φ => ?_
  refine and_congr (forall_congr' fun μ =>
    imp_congr (hasClassMaslovIndex_reversed D φ μ) Iff.rfl) ?_
  exact forall_congr' fun k =>
    iff_congr (Duality.hasClassMultiplicity_classEquiv_iff φ k) Iff.rfl

end Reversal
end HeegaardFloer
