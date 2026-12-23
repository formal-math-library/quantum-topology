/-
The plus homology of a manifold with a diagram without circles.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.GenericPair
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.SpinChain
import Canon.Lemmas.FloerAnalysis.INV.Proofs.GenusOneDiagram
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.SystemInputs
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.GeneratorClasses
import Canon.Lemmas.HeegaardFloer.GenusZeroPlusDegree
import Canon.Lemmas.HeegaardFloer.GradedEquivUpTo
import Canon.Lemmas.HeegaardFloer.Invariance.Proofs.GenusZeroSphere
import Canon.Lemmas.HeegaardFloer.Invariance.Proofs.SpinGeneratorsClosed
import Canon.Lemmas.HeegaardFloer.Invariance.Proofs.StageSurface
import Canon.Lemmas.HeegaardFloer.Proofs.RationalAdmissible
import Canon.Lemmas.KnotFloer.SurgeryFormula.DeltaLevels.Core

/-!
# Diagrams without circles

A diagram without circles has one generator, as has one of genus one of the same manifold, and both
count nothing.  So both have the same plus homology.

## Main results

* `HeegaardFloer.exists_genus_one_of_genus_zero`: a diagram without circles has beside it one of
  genus one with one generator at most.
* `HeegaardFloer.homologyDegree_eq_piece`: without indeterminacy the pieces of the homology of `+`
  are those of one degree.
* `HeegaardFloer.holdsForGenericPath_isRegular_and_sq`: at a generic path of a diagram the discs are
  regular and the differential of `+` squares to zero on the generators of a structure.
* `HeegaardFloer.levelCount_eq_zero_of_genus_eq_zero`: without circles nothing is counted.
* `HeegaardFloer.gradingIndeterminacy_eq_zero_of_genus_eq_zero`: without circles the grading has no
  indeterminacy, and there is one generator.
* `HeegaardFloer.hasRelativelyGradedEquiv_homologyDegree_of_genus_eq_zero`: without circles the plus
  homology is that of a diagram of genus one with one generator at most, as a relatively graded
  module.
-/

open scoped Manifold ContDiff
open Set Function FloerAnalysis FloerAnalysis.FlavourLevels
open KnotFloer.SurgeryFormula

namespace HeegaardFloer

open AnalyticBridge (pointed data IsRegular)

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- **A diagram without circles has beside it one of genus one with one generator at most.** -/
theorem exists_genus_one_of_genus_zero {D : AnalyticDiagram o} (hD : D.genus = 0) :
    ∃ E : AnalyticDiagram o, E.genus = 1 ∧ Subsingleton E.Generator :=
  exists_genus_one_of_isHeegaardSplitting_zero
    (hD ▸ D.isDiagram.complexStructure.isHeegaardSplitting)

variable (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)

include hY

omit hY [CompactSpace Y] in
/-- Without indeterminacy the pieces of the homology of `+` are those of one degree. -/
theorem homologyDegree_eq_piece {D : AnalyticDiagram o} {G : Set D.Generator}
    (h0 : D.gradingIndeterminacy G = 0) (J : D.StructurePath)
    (M : {M : D.Generator → ℤ // D.IsRelativeGrading G M}) :
    D.homologyDegree J .plus G M = homologyPiece (lowerLevel (ZMod 2) G Flavour.plus.levels)
      (levelDifferential (fun x y : G => levelCount SymmetricProductSpace.mk
        (range ∘ D.lower) (range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct)
        (y.1 : D.SymProduct)) Flavour.plus.levels) (levelDegree fun x : G => M.1 x) := by
  funext k
  rw [AnalyticDiagram.homologyDegree, h0]
  exact homologyPiece_levelResidue_zero _ k

/-- At a generic path of a diagram the discs are regular and the differential of `+` squares to
zero on the generators of a structure. -/
theorem holdsForGenericPath_isRegular_and_sq (D : AnalyticDiagram o) (hd : 0 < D.genus + 1 - 1)
    (s : Manifold.VectorFieldClass (𝓡 3) Y) :
    D.HoldsForGenericPath fun J => IsRegular D hd J ∧
      ∀ v, levelMap (setCount (pointed D hd) (0 : Fin 1) J (D.spinGenerators s))
        Flavour.plus.levels (levelMap (setCount (pointed D hd) (0 : Fin 1) J (D.spinGenerators s))
          Flavour.plus.levels v) = 0 :=
  holdsForGenericPath_and D (AnalyticBridge.holdsForGenericPath_isRegular D hd)
    (AnalyticBridge.holdsForGenericPath_of_data D hd
      (hasSquareZeroOn_of_isAdmissible MinusParity.systemInputs rfl
        (RationalGrading.isAdmissible_pointed hY D hd) (isClassClosed_spinGenerators hd s)
        (data D hd) (0 : Fin 1)))

omit hY [CompactSpace Y] in
/-- Without circles nothing is counted. -/
theorem levelCount_eq_zero_of_genus_eq_zero {D : AnalyticDiagram o} (hD : D.genus = 0)
    (J : D.StructurePath) (x y : D.Generator) (n : ℤ) :
    levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint J
      (x.1 : D.SymProduct) (y.1 : D.SymProduct) n = 0 := by
  obtain ⟨g, H₁, H₂, S, ι, α, β, z, hdg, B, V, η, h₁, h₂, h₃, h₄, h₅⟩ := D
  dsimp only at hD
  subst hD
  unfold levelCount
  split_ifs
  · rfl
  · exact finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun h =>
      one_ne_zero ((SphereDiagram.index_eq_zero_and_multiplicity_eq_zero (S := S)
        _ _ z φ).1 1 h.1)

omit hY [CompactSpace Y] in
/-- Without circles the grading has no indeterminacy, and there is one generator. -/
theorem gradingIndeterminacy_eq_zero_of_genus_eq_zero {D : AnalyticDiagram o} (hD : D.genus = 0)
    (G : Set D.Generator) :
    D.gradingIndeterminacy G = 0 ∧ Nonempty (Unique D.Generator) := by
  obtain ⟨g, H₁, H₂, S, ι, α, β, z, hdg, B, V, η, h₁, h₂, h₃, h₄, h₅⟩ := D
  dsimp only at hD
  subst hD
  refine ⟨?_, PointModel.nonempty_unique_torus_inter _ _⟩
  unfold AnalyticDiagram.gradingIndeterminacy gradingIndeterminacyModel
  rw [Int.natAbs_eq_zero, ← Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero, eq_bot_iff,
    Ideal.span_le]
  rintro k ⟨x, -, ψ, μ, n, hμ, hn, rfl⟩
  have key := SphereDiagram.index_eq_zero_and_multiplicity_eq_zero (S := S) _ _ z ψ
  simp [key.1 μ hμ, key.2 n hn]

/-- **Without circles** the plus homology is that of a diagram of genus one with one generator at
most, as a relatively graded module. -/
theorem hasRelativelyGradedEquiv_homologyDegree_of_genus_eq_zero [ConnectedSpace Y]
    {D E : AnalyticDiagram o} (hD0 : D.genus = 0) (hdE : 0 < E.genus + 1 - 1)
    [Subsingleton E.Generator]
    {s : Manifold.VectorFieldClass (𝓡 3) Y} (J : D.StructurePath) (K : E.StructurePath)
    (hsq : ∀ v, levelMap (setCount (pointed E hdE) (0 : Fin 1) K (E.spinGenerators s))
      Flavour.plus.levels (levelMap (setCount (pointed E hdE) (0 : Fin 1) K (E.spinGenerators s))
        Flavour.plus.levels v) = 0)
    (M : {M : D.Generator → ℤ // D.IsRelativeGrading (D.spinGenerators s) M})
    (M' : {M : E.Generator → ℤ // E.IsRelativeGrading (E.spinGenerators s) M}) :
    HasRelativelyGradedEquiv (R := ZMod 2) (D.homologyDegree J .plus (D.spinGenerators s) M)
      (E.homologyDegree K .plus (E.spinGenerators s) M') := by
  have hgE : 0 < E.genus := by omega
  obtain ⟨h0, ⟨hU⟩⟩ := gradingIndeterminacy_eq_zero_of_genus_eq_zero hD0 (D.spinGenerators s)
  have h0E := RationalGrading.gradingIndeterminacy_eq_zero hY E hgE (E.spinGenerators s)
  have : Subsingleton D.Generator := @Unique.instSubsingleton _ hU
  let x₀ : D.Generator := hU.default
  obtain ⟨y, hy⟩ := SpinClass.spinGenerators_nonempty E hY hgE s
  have hsD : x₀ ∈ D.spinGenerators s := by
    obtain ⟨t, ht, -⟩ := SpinClass.existsUnique_mem_spinGenerators D x₀
    obtain ⟨y', hy'⟩ := SpinClass.spinGenerators_nonempty E hY hgE t
    rw [@Subsingleton.elim E.Generator _ y' y] at hy'
    rwa [(SpinClass.existsUnique_mem_spinGenerators E y).unique hy hy']
  let e : D.spinGenerators s ≃ E.spinGenerators s :=
    ⟨fun _ => ⟨y, hy⟩, fun _ => ⟨x₀, hsD⟩,
      fun _ => Subtype.ext (@Subsingleton.elim D.Generator _ _ _),
      fun _ => Subtype.ext (@Subsingleton.elim E.Generator _ _ _)⟩
  have : Finite (E.spinGenerators s) := Finite.of_subsingleton
  have : Finite (D.spinGenerators s) := Finite.of_equiv _ e.symm
  have : Subsingleton (E.spinGenerators s) :=
    ⟨fun u v => Subtype.ext (@Subsingleton.elim E.Generator _ _ _)⟩
  have hzero : ∀ u v n, setCount (pointed E hdE) (0 : Fin 1) K (E.spinGenerators s) u v n = 0 :=
    @eq_zero_of_unique (ZMod 2) _ (E.spinGenerators s) this inferInstance
      (setCount (pointed E hdE) (0 : Fin 1) K (E.spinGenerators s))
      (setCount_of_neg (D := pointed E hdE) (0 : Fin 1) K (E.spinGenerators s)) hsq
  have key := hasRelativelyGradedEquiv_plus (GradedTower.isGradedBy_levelCount J M.2 h0)
    (GradedTower.isGradedBy_levelCount K M'.2 h0E)
    (fun v => LinearMap.congr_fun
      (SphereDiagram.levelDifferential_levelCount_eq_zero D hD0 J _ Flavour.plus.levels) _)
    hsq fun N => AreGradedEquivalentUpTo.of_eq e
      (fun x x' n _ _ => (hzero _ _ n).trans
        (levelCount_eq_zero_of_genus_eq_zero hD0 J x.1 x'.1 n).symm)
      (k := M'.1 y - M.1 x₀) fun x => by
        rw [@Subsingleton.elim D.Generator _ x.1 x₀]
        exact (add_sub_cancel _ _).symm
  rw [homologyDegree_eq_piece h0, homologyDegree_eq_piece h0E]
  exact key

end HeegaardFloer
