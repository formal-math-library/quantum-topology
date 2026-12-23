/-
Lemmas only: the hat differentials of a diagram at its two basepoints.
-/
import Canon.Lemmas.FloerAnalysis.Grid.Proofs.KnotComplexOfCopy
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.LevelEquivalence
import Canon.Lemmas.HeegaardFloer.Conjugation.ConjugateGenerator
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.LevelPart
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.Proofs.ExchangedDiagram

/-!
# The hat differentials at the two basepoints

The disks of a diagram of a knot that avoid the first basepoint give the hat differential of its
pointed diagram, those that avoid the second basepoint the hat differential of the exchanged diagram
for the conjugate path.  The two differentials have the same part between generators of one
Alexander grading, which counts the disks that avoid both basepoints.

## Main results

* `FurtherNotions.LinkKnotFloer.hatAt`: the differential at a point.
* `FurtherNotions.LinkKnotFloer.hatDifferential_exchanged`: that of the exchanged diagram.
* `FurtherNotions.LinkKnotFloer.levelPart_hatAt`: the common part.
-/

open Set Finsupp HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.LinkKnotFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o} {z : D.Surface}
  {K : Knot.Link (𝓡 3) Y 1} {J : D.StructurePath}

/-- The differential of the hat complex that counts the disks which avoid the point `p`. -/
abbrev hatAt (D : AnalyticDiagram o) (J : D.StructurePath) (p : D.Surface) :
    (D.Generator →₀ ZMod 2) →ₗ[ZMod 2] (D.Generator →₀ ZMod 2) :=
  IsKnotFilteredComplex.hatDifferential SymmetricProductSpace.mk (range ∘ D.lower)
    (range ∘ D.upper) p J

/-- At the basepoint it is the differential of the pointed diagram. -/
theorem hatDifferential_pointed (hd : 0 < D.genus + 1 - 1) :
    (AnalyticBridge.pointed D hd).hatDifferential J = hatAt D J D.basepoint :=
  (Grid.hatDifferential_eq_one (D := AnalyticBridge.pointed D hd) (0 : Fin 1)).trans
    (Grid.knotHatDifferential_eq (D := AnalyticBridge.pointed D hd) (0 : Fin 1)).symm

/-- Its coefficients at a point off the circles. -/
theorem hatAt_single_apply {p : D.Surface}
    (hp : ∀ j, p ∉ range (D.lower j) ∧ p ∉ range (D.upper j)) (x y : D.Generator) :
    hatAt D J p (single x 1) y = levelCount SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) p J x.1 y.1 0 := by
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  obtain ⟨ha, hb, hab⟩ :=
    DiagramClasses.isCurveFamily_and_crosses D.isDiagram (a := D.lower) (b := D.upper)
      fun _ _ => ⟨rfl, rfl⟩
  refine (BrokenCount.linearCombination_single_apply _ x y).trans ?_
  rw [levelCount, if_neg (lt_irrefl 0)]
  refine HatDifferential.diskCount_congr fun φ h1 => ⟨fun h0 => ⟨fun μ hμ => ?_, fun n => ?_⟩,
    fun h => (h.2 0).2 rfl⟩
  · exact (DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab φ).unique hμ h1
  · exact ⟨fun hn => DiagramClasses.hasClassMultiplicity_unique (fun j => (hp j).1)
      (fun j => (hp j).2) hn h0, fun hn => hn ▸ h0⟩

/-- The hat differential of a pointed diagram with one basepoint has the same coefficients. -/
theorem hatDifferential_single_apply {E : PointedDiagram} [Subsingleton (Fin E.k)] (i₀ : Fin E.k)
    {J : ℝ → ∀ x : SymmetricProductSpace E.Surface E.d,
      TangentSpace 𝓘(ℝ, Fin E.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin E.d → ℂ) x}
    (x y : E.Generator) :
    E.hatDifferential J (single x 1) y = levelCount SymmetricProductSpace.mk (range ∘ E.lower)
      (range ∘ E.upper) (E.w i₀) J x.1 y.1 0 :=
  have : Finite E.Generator := E.finite_generator
  MinusTriangle.levelCount_zero E.w i₀ J x y

variable (hK : Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody
    (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
    (fun _ => D.inclusion D.basepoint) (fun _ => D.inclusion z) K)

include hK in
/-- The second basepoint lies off the circles. -/
theorem notMem_of_isKnotDiagram (j : Fin (D.genus + 1 - 1)) :
    z ∉ range (D.lower j) ∧ z ∉ range (D.upper j) := by
  have h := (hK.isPointed.2.basepoint_mem 0).2
  rw [mem_union, not_or] at h
  exact ⟨fun ⟨s, hs⟩ => h.1 (mem_iUnion.2 ⟨j, s, congrArg D.inclusion hs⟩),
    fun ⟨s, hs⟩ => h.2 (mem_iUnion.2 ⟨j, s, congrArg D.inclusion hs⟩)⟩

/-- **The differential at the second basepoint** is that of the exchanged diagram. -/
theorem hatDifferential_exchanged (hd : 0 < D.genus + 1 - 1)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J) (x y : D.Generator) :
    (exchanged hK hd).hatDifferential (conjPath (isAntiBiholomorphic_conjugateHomeomorph D) J)
        (single (conjugateGenerator D x) 1) (conjugateGenerator D y) =
      hatAt D J z (single x 1) y := by
  have hh := isAntiBiholomorphic_conjugateHomeomorph D
  rw [hatAt_single_apply (notMem_of_isKnotDiagram hK)]
  refine (hatDifferential_single_apply (E := exchanged hK hd) (0 : Fin 1) (conjugateGenerator D x)
    (conjugateGenerator D y)).trans
    (levelCount_symHomeomorph (isConjugateCurves_conjugateDiagram D) z hJ
      (isAlmostComplexPath_conjPath hh hJ) (fun r _ u v => ?_) x.1 y.1 0)
  show symDeriv (conjugateHomeomorph D) u (J r u v) =
    -(conjPath hh J (1 - r) (symHomeomorph (conjugateHomeomorph D) (D.genus + 1 - 1) u)
      (symDeriv (conjugateHomeomorph D) u v) : Fin (D.genus + 1 - 1) → ℂ)
  refine ((congrArg Neg.neg (conjPath_symDeriv hh J (1 - r) u v)).trans ?_).symm
  rw [sub_sub_cancel]
  exact neg_neg _

include hK in
/-- **The common part.**  The two differentials count the same disks between generators for which
all disks meet the two basepoints equally often. -/
theorem hatAt_single_apply_eq {x y : D.Generator}
    (h : ∀ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) (m n : ℤ),
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint
        φ m →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) z φ n →
        n = m) :
    hatAt D J z (single x 1) y = hatAt D J D.basepoint (single x 1) y := by
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have hw := DiagramClasses.basepoint_notMem D.isDiagram (a := D.lower) (b := D.upper)
    (fun _ _ => ⟨rfl, rfl⟩) (w' := fun _ => D.basepoint) (fun _ => rfl) 0
  have hz := notMem_of_isKnotDiagram hK
  refine (BrokenCount.linearCombination_single_apply _ x y).trans
    (Eq.trans ?_ (BrokenCount.linearCombination_single_apply _ x y).symm)
  refine HatDifferential.diskCount_congr fun φ _ => ?_
  obtain ⟨m, hm⟩ := CLS.exists_hasClassMultiplicity (fun k => (hw k).1) (fun k => (hw k).2) φ
  obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity (fun k => (hz k).1) (fun k => (hz k).2) φ
  obtain rfl := h φ m n hm hn
  constructor <;> intro h0
  · obtain rfl := DiagramClasses.hasClassMultiplicity_unique (fun k => (hz k).1)
      (fun k => (hz k).2) hn h0
    exact hm
  · obtain rfl := DiagramClasses.hasClassMultiplicity_unique (fun k => (hw k).1)
      (fun k => (hw k).2) hm h0
    exact hn

include hK in
/-- Between generators of one Alexander grading they count the same disks. -/
theorem levelPart_hatAt {M A : D.Generator → ℤ}
    (h : IsKnotFilteredComplex.IsRelativeGrading SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) D.basepoint z M A) :
    levelPart (fun x => -A x) (fun x => -A x) (hatAt D J z) =
      levelPart A A (hatAt D J D.basepoint) := by
  refine lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => ?_)
  change levelPart _ _ _ (single x 1) y = levelPart _ _ _ (single x 1) y
  by_cases hl : A y = A x
  · have hl' : -A y = -A x := by rw [hl]
    rw [levelPart_single_apply_of_eq (A := fun x => -A x) (B := fun x => -A x) hl',
      levelPart_single_apply_of_eq hl]
    exact hatAt_single_apply_eq hK fun φ m n hm hn => by
      have e := h.2 x y φ m n hm hn
      omega
  · have hl' : -A y ≠ -A x := fun h => hl (neg_injective h)
    rw [levelPart_single_apply_of_ne (A := fun x => -A x) (B := fun x => -A x) hl',
      levelPart_single_apply_of_ne hl]

end FurtherNotions.LinkKnotFloer

end
