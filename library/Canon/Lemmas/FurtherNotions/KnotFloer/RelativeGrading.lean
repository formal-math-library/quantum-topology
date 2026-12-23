/-
The gradings of the generators of a diagram up to constants.
-/
import Canon.Lemmas.FurtherTheory.OrientationSystems.Ratio
import Canon.Lemmas.FloerAnalysis.CLS.MultiplicityExistence
import Canon.Lemmas.FurtherNotions.KnotFloer.HatGroup

/-!
# Gradings up to constants

A Whitney disk from one generator to another determines the differences of their gradings.  The
disks that the hat differential counts lower the Maslov grading by one.

## Main results

* `FurtherNotions.KnotFloer.sub_eq_sub_of_isRelativeGrading`: the differences of the gradings.
* `FurtherNotions.KnotFloer.hatDifferential_mem_supported`: the degree of the differential.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace FurtherNotions.KnotFloer

section Diagram

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o} {z : D.Surface}

/-- A diagram without circles has at most one generator. -/
theorem subsingleton_generator (h : D.genus + 1 - 1 = 0) : Subsingleton D.Generator := by
  have : Subsingleton D.SymProduct := by
    show Subsingleton (Sym D.Surface (D.genus + 1 - 1))
    rw [h]
    infer_instance
  exact Subtype.val_injective.subsingleton

/-- **Gradings up to constants** agree on the difference of two generators that a Whitney disk
joins. -/
theorem sub_eq_sub_of_isRelativeGrading (hz : z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    {x y : D.Generator}
    (h : Nonempty (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1))
    {M A M' A' : D.Generator → ℤ}
    (hMA : IsKnotFilteredComplex.IsRelativeGrading SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) D.basepoint z M A)
    (hMA' : IsKnotFilteredComplex.IsRelativeGrading SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) D.basepoint z M' A') :
    M x - M y = M' x - M' y ∧ A x - A y = A' x - A' y := by
  obtain ⟨φ⟩ := h
  by_cases hd : 0 < D.genus + 1 - 1
  · obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex
      (hatDiagram D hd).isCurveFamily_lower (hatDiagram D hd).isCurveFamily_upper
      (hatDiagram D hd).crosses φ
    have hoff : ∀ {p : D.Surface}, p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) →
        ∃ n, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) p φ
          n := fun hp => CLS.exists_hasClassMultiplicity
            (fun k hk => hp (Or.inl (mem_iUnion.2 ⟨k, hk⟩)))
            (fun k hk => hp (Or.inr (mem_iUnion.2 ⟨k, hk⟩))) φ
    obtain ⟨m, hm⟩ := hoff FurtherTheory.OrientationSystems.basepoint_mem
    obtain ⟨n, hn⟩ := hoff hz
    exact ⟨(hMA.1 x y φ μ m hμ hm).trans (hMA'.1 x y φ μ m hμ hm).symm,
      (hMA.2 x y φ m n hm hn).trans (hMA'.2 x y φ m n hm hn).symm⟩
  · have := subsingleton_generator (D := D) (by omega)
    obtain rfl := Subsingleton.elim x y
    simp

end Diagram

/-- **The hat differential lowers the Maslov grading by one.** -/
theorem hatDifferential_mem_supported {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
    {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {q : (Fin d → S) → X} {a b : Fin d → Set S} {w z : S}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {M A : ↥(torus.model q a ∩ torus.model q b) → ℤ}
    (h : IsKnotFilteredComplex.IsRelativeGrading q a b w z M A) {e : ℤ}
    {c : ↥(torus.model q a ∩ torus.model q b) →₀ ZMod 2}
    (hc : c ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | M x = e}) :
    IsKnotFilteredComplex.hatDifferential q a b w J c ∈
      Finsupp.supported (ZMod 2) (ZMod 2) {x | M x = e - 1} := by
  refine Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _ (finsum_induction _ (zero_mem _)
    (fun _ _ => add_mem) fun y => ?_)
  by_cases hy : diskCount q a b J (x : X) (y : X) (fun φ => HasClassMultiplicity q a b w φ 0) = 0
  · rw [hy, Finsupp.single_zero]
    exact zero_mem _
  refine Finsupp.single_mem_supported _ _ ?_
  obtain ⟨φ, hφ⟩ : ∃ φ, HasClassMaslovIndex q a b φ 1 ∧
      HasClassMultiplicity q a b (x := (x : X)) (y := (y : X)) w φ 0 := by
    by_contra! hn
    exact hy (finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun h => hn φ h.1 h.2)
  have h1 := h.1 x y φ 1 0 hφ.1 hφ.2
  have h2 : M x = e := hc hx
  show M y = e - 1
  omega

end FurtherNotions.KnotFloer
