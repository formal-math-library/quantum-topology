/-
Relations between the counts of two diagrams at regular paths.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Flavours.Proofs.SpinChain

/-!
# Relations of counts

Counts on sets of generators with relative degrees are compared in several ways: equivalence up
to a multiplicity by maps that pass degrees, isomorphic homology in a flavour.  The invariance
arguments only use that such a relation is symmetric and transitive and that it holds between
counts that agree, so we state them for any such relation, at all regular paths of all data.

## Main definitions

* `FloerAnalysis.FlavourLevels.IsCountRelation ρ`: a symmetric and transitive relation of counts.
* `FloerAnalysis.FlavourLevels.HoldsAtRegularPaths ρ D S D' S'`: it holds at all regular paths.

## Main results

* `FloerAnalysis.FlavourLevels.isCountRelation_areDegreeEquivalentUpTo`: equivalence up to
  `N`.
* `FloerAnalysis.FlavourLevels.HoldsAtRegularPaths.of_paths`: from one pair of paths.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.FlavourLevels

open _root_.FloerAnalysis _root_.FloerAnalysis.FlavourLevels
open FurtherProofs.RationalSurgery

/-- A relation of coefficients of two differentials modulo two, between generators with relative
degrees. -/
@[reducible] def CountRelation : Type 1 :=
  ∀ G G' : Type, (G → G → ℤ → Prop) → (G' → G' → ℤ → Prop) → (G → G → ℤ → ZMod 2) →
    (G' → G' → ℤ → ZMod 2) → Prop

/-- The relation is symmetric, and transitive for coefficients of finitely many generators
without negative multiplicities. -/
structure IsCountRelation (ρ : CountRelation) : Prop where
  /-- Symmetry. -/
  symm : ∀ {G G' : Type} {P : G → G → ℤ → Prop} {P' : G' → G' → ℤ → Prop}
    {c : G → G → ℤ → ZMod 2} {c' : G' → G' → ℤ → ZMod 2},
    ρ G G' P P' c c' → ρ G' G P' P c' c
  /-- Transitivity. -/
  trans : ∀ {G G' G'' : Type} [Finite G] [Finite G'] [Finite G''] {P : G → G → ℤ → Prop}
    {P' : G' → G' → ℤ → Prop} {P'' : G'' → G'' → ℤ → Prop} {c : G → G → ℤ → ZMod 2}
    {c' : G' → G' → ℤ → ZMod 2} {c'' : G'' → G'' → ℤ → ZMod 2},
    (∀ x y n, n < 0 → c x y n = 0) → (∀ x y n, n < 0 → c' x y n = 0) →
    (∀ x y n, n < 0 → c'' x y n = 0) → ρ G G' P P' c c' → ρ G' G'' P' P'' c' c'' →
      ρ G G'' P P'' c c''

/-- At regular paths of any data the counts on the two sets are related. -/
def HoldsAtRegularPaths (ρ : CountRelation) (D : PointedDiagram) (S : Set D.Generator)
    (D' : PointedDiagram) (S' : Set D'.Generator) : Prop :=
  ∀ (A : AnalyticData D) (A' : AnalyticData D') (J : PlusPath D) (J' : PlusPath D'),
    IsPlusRegular A J → IsPlusRegular A' J' → ∀ (m : Fin D.k) (m' : Fin D'.k),
      ρ S S' (setDegree D S) (setDegree D' S') (setCount D m J S) (setCount D' m' J' S')

/-- Equivalence up to `N` by maps that pass degrees is such a relation. -/
theorem isCountRelation_areDegreeEquivalentUpTo (N : ℕ) :
    IsCountRelation fun _ _ => AreDegreeEquivalentUpTo N where
  symm h := h.symm
  trans hc hc' hc'' h h' := h.trans h' hc hc' hc''

variable {ρ : CountRelation} {D D' D'' : PointedDiagram} {S : Set D.Generator}
  {S' : Set D'.Generator} {S'' : Set D''.Generator}

/-- Plus equivalence on sets is equivalence up to every multiplicity at all regular paths. -/
theorem arePlusEquivalentOn_iff_holdsAtRegularPaths :
    ArePlusEquivalentOn D S D' S' ↔
      ∀ N, HoldsAtRegularPaths (fun _ _ => AreDegreeEquivalentUpTo N) D S D' S' :=
  ⟨fun h N A A' J J' hJ hJ' m m' => h A A' J J' hJ hJ' m m' N,
    fun h A A' J J' hJ hJ' m m' N => h N A A' J J' hJ hJ' m m'⟩

/-- The relation at regular paths is symmetric. -/
theorem HoldsAtRegularPaths.symm (hρ : IsCountRelation ρ) (h : HoldsAtRegularPaths ρ D S D' S') :
    HoldsAtRegularPaths ρ D' S' D S :=
  fun A' A J' J hJ' hJ m' m => hρ.symm (h A A' J J' hJ hJ' m m')

/-- The relation at regular paths is transitive. -/
theorem HoldsAtRegularPaths.trans (hρ : IsCountRelation ρ) (hk : 0 < D'.k)
    (h : HoldsAtRegularPaths ρ D S D' S') (h' : HoldsAtRegularPaths ρ D' S' D'' S'') :
    HoldsAtRegularPaths ρ D S D'' S'' := by
  intro A A'' J J'' hJ hJ'' m m''
  have := D.finite_generator
  have := D'.finite_generator
  have := D''.finite_generator
  obtain ⟨A'⟩ := Diag.nonempty_analyticData D'
  obtain ⟨J', hJ'⟩ := exists_isPlusRegular A'
  exact hρ.trans (setCount_of_neg m J S) (setCount_of_neg _ J' S') (setCount_of_neg m'' J'' S'')
    (h A A' J J' hJ hJ' m ⟨0, hk⟩) (h' A' A'' J' J'' hJ' hJ'' ⟨0, hk⟩ m'')

/-- **One pair of regular paths is enough**, the relation holding between any two regular paths
of each diagram. -/
theorem HoldsAtRegularPaths.of_paths (hρ : IsCountRelation ρ) {A : AnalyticData D}
    {A' : AnalyticData D'} {J : PlusPath D} {J' : PlusPath D'} (hJ : IsPlusRegular A J)
    (hJ' : IsPlusRegular A' J') {m : Fin D.k} {m' : Fin D'.k}
    (hrefl : HoldsAtRegularPaths ρ D S D S) (hrefl' : HoldsAtRegularPaths ρ D' S' D' S')
    (h : ρ S S' (setDegree D S) (setDegree D' S') (setCount D m J S)
      (setCount D' m' J' S')) :
    HoldsAtRegularPaths ρ D S D' S' := by
  intro A₁ A₂ J₁ J₂ h₁ h₂ i i'
  have := D.finite_generator
  have := D'.finite_generator
  exact hρ.trans (setCount_of_neg i J₁ S) (setCount_of_neg m' J' S') (setCount_of_neg i' J₂ S')
    (hρ.trans (setCount_of_neg i J₁ S) (setCount_of_neg m J S) (setCount_of_neg m' J' S')
      (hrefl A₁ A J₁ J h₁ hJ i m) h)
    (hrefl' A' A₂ J' J₂ hJ' h₂ m' i')

end FurtherProofs.RationalSurgery.FloerAnalysis.FlavourLevels

end
