/-
The grading of the minus complex at a vertex of a torsion Spin^c structure.
-/
import Canon.HeegaardFloer.MinusGrading
import Canon.Lemmas.FloerTheory.InvolutiveCobordism.Proofs.Normalised
import Canon.Lemmas.FloerTheory.TorsionGrading.Proofs.Indeterminacy
import Canon.Lemmas.HeegaardFloer.DiagramTower
import Canon.Lemmas.HeegaardFloer.MinusGrading

/-!
# The grading of the minus complex

In a structure with torsion first Chern class a lift of the relative grading grades the complex at
every vertex, the differential lowering the degree by one.  An absolute grading may be given the
degree zero on the diagrams of genus zero, where its laws leave it free; it then grades the minus
complexes at all vertices of torsion structures.

## Main results

* `FloerTheory.TorsionGrading.hasDegree_chainDifferential`: the differential has degree `-1`.
* `FloerTheory.TorsionGrading.exists_isAbsoluteGrading_isMinusGrading`: some absolute grading grades
  every vertex.
-/

open scoped Manifold ContDiff
open Set FloerAnalysis HeegaardFloer
open FloerTheory.InvolutiveCobordism
  (normalised isAbsoluteGrading_normalised exists_isMinusGrading_normalised)

noncomputable section

namespace FloerTheory.TorsionGrading

section Degree

variable {X : BasedThreeManifold} {f : Flavour}
  {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}

/-- **The differential has degree `-1`** in any lift of the relative grading of a torsion
structure. -/
theorem hasDegree_chainDifferential (ht : HasTorsionChernClass X.orientation s) {deg : DegreeFamily}
    (n : FloerVertex X f s) {M : n.diagram.Generator → ℤ} {a : ℚ}
    (hM : IsLiftedGrading deg n.diagram s M a) :
    n.HasDegree deg n (-1) n.chainDifferential := by
  have : Finite n.diagram.Generator := AnalyticBridge.finite_generator n.diagram
  have H := GradedTower.isGradedBy_levelCount n.path hM.1
    (gradingIndeterminacy_eq_zero ht n.diagram subset_rfl)
  intro p q hq
  have h : ((M q.1.1 + 2 * (q.2 : ℤ) : ℤ) : ℚ) = ((M p.1.1 + 2 * (p.2 : ℤ) - 1 : ℤ) : ℚ) := by
    have := H.lowersByOne f.levels p q (Finsupp.mem_support_iff.1 hq)
    simp only [levelDegree] at this ⊢
    exact_mod_cast (by omega : M q.1.1 + 2 * (q.2 : ℤ) = M p.1.1 + 2 * (p.2 : ℤ) - 1)
  rw [hM.2 _ p.1.2, hM.2 _ q.1.2]
  push_cast at h
  linarith

/-- In the grading of the minus complex the differential has degree `-1`. -/
theorem hasDegree_chainDifferential_of_isMinusGrading {deg : DegreeFamily} (n : FloerVertex X f s)
    {gr : n.diagram.spinGenerators s × f.levels → ℤ} {c : ℚ}
    (h : n.IsMinusGrading deg gr c) : n.HasDegree deg n (-1) n.chainDifferential :=
  let ⟨_, hM, _⟩ := h.exists_isLiftedGrading
  hasDegree_chainDifferential h.2.1 n hM

end Degree

/-- An absolute grading gives one that grades the minus complex at every vertex of a torsion
structure. -/
theorem exists_isAbsoluteGrading_isMinusGrading (h : ∃ deg : DegreeFamily, IsAbsoluteGrading deg) :
    ∃ deg : DegreeFamily, IsAbsoluteGrading deg ∧
      ∀ (X : BasedThreeManifold) (s : Manifold.VectorFieldClass (𝓡 3) X.carrier),
        HasTorsionChernClass X.orientation s →
          ∀ n : FloerVertex X Flavour.minus s, ∃ gr c, n.IsMinusGrading deg gr c :=
  let ⟨deg, hdeg⟩ := h
  ⟨normalised deg, isAbsoluteGrading_normalised hdeg,
    fun _ _ ht n => exists_isMinusGrading_normalised hdeg ht n⟩

end FloerTheory.TorsionGrading
