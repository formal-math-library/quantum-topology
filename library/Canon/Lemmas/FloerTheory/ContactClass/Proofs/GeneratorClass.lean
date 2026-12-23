/-
The class of the distinguished generator at a vertex with a contact diagram.
-/
import Canon.HeegaardFloer.ContactClass
import Canon.HeegaardFloer.IntegralHomology
import Canon.Lemmas.FloerTheory.ContactClass.GeneratorClass
import Canon.Lemmas.FloerAnalysis.Contact.Proofs.Cycle

/-!
# The class of the contact generator at a vertex

At a vertex of `(-Y, w)` whose admissible diagram comes from an open book and a basis of arcs the
distinguished generator is a cycle of the hat complex, over the field with two elements and over
the integers for every system of orientations, so it has one class there.

## Main results

* `FloerTheory.ContactClass.existsUnique_isGeneratorClass`: the class over the field with two
  elements.
* `FloerTheory.ContactClass.existsUnique_isGeneratorClass_integral`: the class over the integers.
-/

open Set Metric HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Polynomial

noncomputable section

namespace FloerTheory.ContactClass

section Diagram

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {D : AnalyticDiagram (-o)}
  {x : D.Generator}

/-- No class that is counted in the hat complex has a disc from the contact generator. -/
theorem moduliSpace_eq_empty (hx : IsContactDiagram o α D x) (hadm : D.IsAdmissible)
    {J : D.StructurePath}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J)
    {y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    (hφ : AnalyticDiagram.integralHomology.IsCounted SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) D.basepoint φ 0) :
    moduliSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ = ∅ := by
  refine eq_empty_of_forall_notMem fun u hu => ?_
  obtain ⟨-, hw, hu', -⟩ := id hu
  have hconst := hx.forall_eq_of_mem_moduliSpace hadm hJ hφ.2 hu
  obtain rfl : y = x :=
    Subtype.ext ((hw.2.1 ⟨Complex.I, by simp⟩ rfl).symm.trans (hconst _))
  obtain ⟨ha, hb, hab⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram
    (a := D.lower) (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  refine zero_ne_one ((hφ.1 0).1 ?_)
  rw [← hu', ← (WhitneyPath.classEquiv y.2 y.2).symm_apply_apply (Quot.mk _ ⟨u, hw⟩),
    CPT.classEquiv_mk_of_forall_eq y.2 hw hconst]
  exact MaslovSplice.maslovIndex_refl ha hb hab y.2

/-- The signed count out of the contact generator at multiplicity zero vanishes, whatever the
signs of the discs. -/
theorem integralCount_zero_eq_zero (hx : IsContactDiagram o α D x) (hadm : D.IsAdmissible)
    {J : D.StructurePath}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J)
    (y : D.Generator)
    (w : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 →
      Set C(closedBall (0 : ℂ) 1, D.SymProduct) → ℤ) :
    AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
      D.basepoint J x.1 y.1 w 0 = 0 := by
  unfold AnalyticDiagram.integralHomology.count
  rw [if_neg (lt_irrefl 0)]
  refine finsum_eq_zero_of_forall_eq_zero fun φ => ?_
  split_ifs with h
  · refine finsum_mem_eq_zero_of_forall_eq_zero fun O hO => ?_
    obtain ⟨u, hu, -⟩ := hO
    exact absurd hu (eq_empty_iff_forall_notMem.1 (moduliSpace_eq_empty hx hadm hJ h) u)
  · rfl

end Diagram

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {w : Y}
  {α : (x : Y) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {s : (reversedBased o w).SpinClass}

/-- **The class of the contact generator.**  At an admissible vertex with a contact diagram whose
generator belongs to the structure of the vertex, the generator has exactly one class modulo two,
so the condition of the contact class at the vertex has exactly one solution. -/
theorem existsUnique_isGeneratorClass (n : FloerVertex (reversedBased o w) Flavour.hat s)
    (x : n.diagram.Generator) (hx : IsContactDiagram o α n.diagram x)
    (hadm : n.diagram.IsAdmissible) (hs : x ∈ n.diagram.spinGenerators s) :
    ∃! e, IsGeneratorClass (R := ZMod 2) (G := ↥(n.diagram.spinGenerators s))
      (c := fun u v => levelCount SymmetricProductSpace.mk (range ∘ n.diagram.lower)
        (range ∘ n.diagram.upper) n.diagram.basepoint n.path u.1.1 v.1.1) ⟨x, hs⟩ e :=
  existsUnique_isGeneratorClass_of_coefficient _
    fun y => hx.levelCount_zero_eq_zero hadm n.mem_generic.1 y.1

/-- **The class of the contact generator over the integers**, for every system of orientations. -/
theorem existsUnique_isGeneratorClass_integral (n : FloerVertex (reversedBased o w) Flavour.hat s)
    (x : n.diagram.Generator) (hx : IsContactDiagram o α n.diagram x)
    (hadm : n.diagram.IsAdmissible) (hs : x ∈ n.diagram.spinGenerators s)
    (or : n.diagram.Orientations) :
    ∃! e, IsGeneratorClass (R := ℤ) (G := ↥(n.diagram.spinGenerators s))
      (c := fun u v => AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk (range ∘ n.diagram.lower)
        (range ∘ n.diagram.upper) n.diagram.basepoint n.path u.1.1 v.1.1
        fun φ O => CoherentOrientation.diskSign or n.path φ O) ⟨x, hs⟩ e :=
  existsUnique_isGeneratorClass_of_coefficient _
    fun y => integralCount_zero_eq_zero hx hadm n.mem_generic.1 y.1 _

end FloerTheory.ContactClass

end
