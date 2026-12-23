/-
Over the integers the subcomplexes on sets of generators do not depend on the path.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.LowContinuation.Proofs.StripFamilies
import Canon.Lemmas.FurtherTheory.FloerNaturality.LowContinuation.Proofs.TransverseStrip
import Canon.Lemmas.Supplements.StructureJoinings.Proofs.RegularInside
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.MatchingMap
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.SignedContinuation
import Canon.StatementNotions.SignedPerturbation

/-!
# Changing the path over the integers

Between two regular paths of an admissible diagram the signed count of the strips of some regular
family is an isomorphism of the groups over the integers, for every system of orientations.  It
restricts to the subcomplexes on sets of generators that no domain leaves.  For two generic paths in
one neighbourhood of the complex structure there is such a family inside that neighbourhood.

## Main definition

* `FurtherProofs.ContactClass.IsAbsorbing D T`: no domain off the basepoint leaves the set `T`.

## Main results

* `FurtherProofs.ContactClass.exists_isSignedStripCount`: two paths of one diagram.
* `FurtherProofs.ContactClass.exists_isSignedStripCount_mem`: two paths in one neighbourhood.
-/

open FurtherTheory.FloerNaturality FloerAnalysis HeegaardFloer Set
open StatementNotions (IsSignedStripCount)
open FloerAnalysis.AnalyticBridge (pointed data IsRegular)
open FloerAnalysis.Continuation (IsPathJoining IsRegularMember)
open scoped Manifold ContDiff Polynomial

noncomputable section

namespace FurtherProofs.ContactClass

/-- The set `T` of generators is *absorbing*: no domain that is not negative and vanishes at the
basepoint leads out of it. -/
def IsAbsorbing {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} (D : AnalyticDiagram o) (T : Set D.Generator) : Prop :=
  ∀ (x y : D.Generator) (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
    x.1 y.1) (f : D.Surface → ℤ), IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
      (∀ u ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f u) → f D.basepoint = 0 →
        x ∈ T → y ∈ T

variable {X : BasedThreeManifold} {s : X.SpinClass} {D : AnalyticDiagram X.orientation}

/-- The signed count of the strips of a regular family between two regular paths of an admissible
diagram is an isomorphism that restricts to the subcomplexes on absorbing sets. -/
theorem exists_isSignedStripCount_of_joining [Fact (1 ≤ (3 : ENNReal))] (hd : 0 < D.genus + 1 - 1)
    (hadm : D.IsAdmissibleFor Flavour.hat s) {J J' : D.StructurePath} (hJ : IsRegular D hd J)
    (hJ' : IsRegular D hd J')
    {U : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)}
    (h : ∃ K : ℝ → D.StructurePath, IsPathJoining K J J' 1 ∧ (∀ t, (data D hd).IsPath (K t)) ∧
      (∀ t, ∀ s ∈ Icc (0 : ℝ) 1, K t s ∈ U) ∧
      (∀ (x y : (pointed D hd).Generator)
        (φ : Degeneration.Cls (pointed D hd).lower (pointed D hd).upper x y),
          ∀ u ∈ Degeneration.familyPoints (D := pointed D hd) K x y φ, (∃ z z', u z ≠ u z') →
            IsRegularMember 3 K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 u) ∧
      IsRegularStripFamily (range ∘ D.lower) (range ∘ D.upper) fun s t => K t s)
    (o : D.Orientations) :
    ∃ e : D.integralHomology o J Flavour.hat (D.spinGenerators s) ≃ₗ[ℤ[X]]
        D.integralHomology o J' Flavour.hat (D.spinGenerators s),
      IsSignedStripCount o J J' e.toLinearMap U ∧
        ∀ {ι : Type*} [Preorder ι] {T : ι → Set D.Generator}, Monotone T →
          (∀ i, IsAbsorbing D (T i)) →
            RestrictsTo (fun i => {x : D.spinGenerators s | x.1 ∈ T i})
              (fun i => {x : D.spinGenerators s | x.1 ∈ T i}) e := by
  obtain ⟨K, hjoin, hK, hU, hreg, hR⟩ := h
  obtain ⟨m, -, h⟩ := exists_signedContinuation hd hadm hJ hJ' hjoin hK hreg
  obtain ⟨F, e, rfl, hneg, -, -, hne, hdiag, ⟨wt, hwt⟩, he⟩ := h o
  have hfam := FloerTheory.ContinuationEdge.isStripFamily_of_isPathJoining' D hd hjoin hK
  have := (pointed D hd).finite_generator
  have : Finite (D.spinGenerators s) := Subtype.finite
  refine ⟨e, ⟨1, fun s t => K t s, ⟨hfam.1, fun s hs t => ⟨⟨(hfam.2 s hs t).1.1, hU t s hs⟩,
    (hfam.2 s hs t).2⟩⟩, hR, he⟩, fun {ι} _ {S} hS hT => ?_⟩
  have hS' : Monotone fun i => {x : D.spinGenerators s | x.1 ∈ S i} := fun _ _ hij _ hx => hS hij hx
  refine restrictsTo_of_triangular he (e := .refl _) hneg hdiag hwt hS' hS' (fun i x hx y hy => ?_)
    fun _ _ => id
  by_contra h0
  obtain ⟨φ, hφ, u, hu⟩ := hne x y 0 h0
  obtain ⟨f, hf, hf0⟩ := Continuation.exists_nonneg_isDomain (data D hd) hK hu
  exact hy (hT i _ _ _ f hf hf0 ((hf _ ((pointed D hd).w_notMem (0 : Fin 1)) 0).1 hφ).symm hx)

/-- **Changing the path over the integers.**  Between two regular paths of an admissible diagram
some signed count of strips is an isomorphism that restricts to the subcomplexes on absorbing
sets. -/
theorem exists_isSignedStripCount (hd : 0 < D.genus + 1 - 1)
    (hadm : D.IsAdmissibleFor Flavour.hat s) {J J' : D.StructurePath} (hJ : IsRegular D hd J)
    (hJ' : IsRegular D hd J') (o : D.Orientations) :
    ∃ e : D.integralHomology o J Flavour.hat (D.spinGenerators s) ≃ₗ[ℤ[X]]
        D.integralHomology o J' Flavour.hat (D.spinGenerators s),
      IsSignedStripCount o J J' e.toLinearMap ∧
        ∀ {ι : Type*} [Preorder ι] {T : ι → Set D.Generator}, Monotone T →
          (∀ i, IsAbsorbing D (T i)) →
            RestrictsTo (fun i => {x : D.spinGenerators s | x.1 ∈ T i})
              (fun i => {x : D.spinGenerators s | x.1 ∈ T i}) e :=
  have : Fact (1 ≤ (3 : ENNReal)) := ⟨by norm_num⟩
  exists_isSignedStripCount_of_joining hd hadm hJ hJ'
    (let ⟨K, hjoin, hK, h⟩ := FloerTheory.ContinuationEdge.exists_regular_joining' D hd hJ.1 hJ.2
      hJ'.1 hJ'.2
    ⟨K, hjoin, hK, fun _ _ _ => mem_univ _, h⟩) o

/-- **Changing the path in a neighbourhood of the complex structure.**  Between two generic paths in
`U` some signed count of the strips of a family in `U` is an isomorphism that restricts to the
subcomplexes on absorbing sets. -/
theorem exists_isSignedStripCount_mem (hd : 0 < D.genus + 1 - 1)
    (hadm : D.IsAdmissibleFor Flavour.hat s)
    {U : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)}
    (hU : GenericPaths.IsNeighbourhoodFor D U) {J J' : D.StructurePath} (hJ : J ∈ GenericPaths D)
    (hJU : ∀ r ∈ Icc (0 : ℝ) 1, J r ∈ U) (hJ' : J' ∈ GenericPaths D)
    (hJU' : ∀ r ∈ Icc (0 : ℝ) 1, J' r ∈ U) (o : D.Orientations) :
    ∃ e : D.integralHomology o J Flavour.hat (D.spinGenerators s) ≃ₗ[ℤ[X]]
        D.integralHomology o J' Flavour.hat (D.spinGenerators s),
      IsSignedStripCount o J J' e.toLinearMap U ∧
        ∀ {ι : Type*} [Preorder ι] {T : ι → Set D.Generator}, Monotone T →
          (∀ i, IsAbsorbing D (T i)) →
            RestrictsTo (fun i => {x : D.spinGenerators s | x.1 ∈ T i})
              (fun i => {x : D.spinGenerators s | x.1 ∈ T i}) e :=
  have : Fact (1 ≤ (3 : ENNReal)) := ⟨by norm_num⟩
  exists_isSignedStripCount_of_joining hd hadm (FloerTheory.GenericPaths.isRegular_of_mem hd hJ)
    (FloerTheory.GenericPaths.isRegular_of_mem hd hJ')
    (Supplements.StructureJoinings.exists_regular_joining_mem hd hU hJ hJU hJ' hJU') o

end FurtherProofs.ContactClass

end
