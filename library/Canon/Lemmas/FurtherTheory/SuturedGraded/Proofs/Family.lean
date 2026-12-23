/-
Lemmas only: systems on all diagrams with one graded group.
-/
import Canon.Lemmas.FloerApplications.Sutured.GenericPathsAnd
import Canon.Lemmas.FurtherTheory.SuturedGraded.Gluing
import Canon.Lemmas.FurtherTheory.SuturedGraded.Proofs.Groups
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Splitting
import Canon.Lemmas.FloerTheory.SuturedFamily.LinkedCapping
import Canon.Lemmas.FloerTheory.SuturedFamily.Proofs.Family

/-!
# One graded group on all diagrams

Groups of the single structures on one admissible diagram are, on every admissible diagram and
for all data, the summands of one system for generic paths.  A system of a diagram with connected
surface, or with two circles in each component that has one, has such groups.

## Main results

* `FurtherTheory.SuturedGraded.exists_orientations_of_groups`: one system with given summands.
* `FurtherTheory.SuturedGraded.exists_groups_of_orientations`: the groups of a system.
-/

open scoped Manifold ContDiff DirectSum
open Set HeegaardFloer Sutured FarFloer.Sutured

noncomputable section

namespace FurtherTheory.SuturedGraded

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {O : Set γ.Spinc} {D D₀ : BalancedDiagram γ}
  {H : γ.Spinc → ModuleCat.{0} ℤ}

section Summands

variable [Nonempty D.Surface] {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}
  {or : T.Orientations}

/-- Summands that are given groups for generic paths are so together. -/
theorem holdsForGenericPath_forall_spinc
    (h : ∀ s, T.HoldsForGenericPath fun J => Nonempty (T.spincHomology J or s ≃+ H s)) :
    T.HoldsForGenericPath fun J => ∀ s, Nonempty (T.spincHomology J or s ≃+ H s) := by
  classical
  have := finite_generator (D := D)
  have := Fintype.ofFinite D.Generator
  choose cls hcls using fun x : D.Generator => (D.existsUnique_isGeneratorSpinc x).exists
  have hfin : ∀ F : Finset D.Generator, T.HoldsForGenericPath fun J =>
      ∀ x ∈ F, Nonempty (T.spincHomology J or (cls x) ≃+ H (cls x)) := fun F => by
    induction F using Finset.induction with
    | empty => exact SurfaceFloerData.holdsForGenericPath_of_forall fun _ _ hx => by simp at hx
    | insert x F _ ih =>
      exact ((h (cls x)).and ih).mono fun J hJ y hy =>
        (Finset.mem_insert.1 hy).elim (fun e => e ▸ hJ.1) (hJ.2 y)
  refine (hfin Finset.univ).mono fun J hJ s => ?_
  by_cases hx : ∃ x, cls x = s
  · obtain ⟨x, rfl⟩ := hx
    exact hJ x (Finset.mem_univ x)
  · have : IsEmpty ↥{x : D.Generator | D.IsGeneratorSpinc x s} :=
      ⟨fun x => hx ⟨x.1, (D.existsUnique_isGeneratorSpinc x.1).unique (hcls x.1) x.2⟩⟩
    have htriv : ∀ J, Subsingleton (T.spincHomology J or s) := fun J => by
      unfold SurfaceFloerData.spincHomology SurfaceFloerData.homology
        CoherentOrientation.signedHomology
      exact Submodule.Quotient.instSubsingletonQuotient
    obtain ⟨J', ⟨e⟩, -⟩ := (h s).exists_and (h s)
    have := htriv J
    have := htriv J'
    have : Subsingleton (H s) := e.symm.toEquiv.subsingleton
    exact nonempty_addEquiv_of_subsingleton _ _

/-- **The group of a set of structures** is the sum of the groups of its structures. -/
theorem nonempty_homology_equiv_directSum_groups (O : Set γ.Spinc)
    (h : ∀ s, T.HoldsForGenericPath fun J => Nonempty (T.spincHomology J or s ≃+ H s)) :
    T.HoldsForGenericPath fun J =>
      Nonempty (T.homology J or (generatorsIn O D) ≃+ ⨁ s : ↥O, H s) :=
  (holdsForGenericPath_forall_spinc h).mono fun J hJ => by
    obtain ⟨e⟩ := nonempty_homology_equiv_directSum_spincHomology J or (generatorsIn O D) (· ∈ O)
      fun x s hs => mem_generatorsIn_iff hs
    exact ⟨e.trans (DFinsupp.mapRange.addEquiv fun s => (hJ s.1).some)⟩

end Summands

section Balanced

variable (hγ : γ.IsBalanced)

include hγ

/-- **One system with given summands.**  Groups of the single structures on one admissible diagram
are, for all data of every admissible diagram, the summands of one system for generic paths. -/
theorem exists_orientations_of_groups (h₀ : D₀.IsAdmissible)
    (hH : ∀ s, HasGroupIn {s} (H s) D₀) [Nonempty D.Surface] (hD : D.IsAdmissible)
    (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) : ∃ or : T.Orientations,
      ∀ s, T.HoldsForGenericPath fun J => Nonempty (T.spincHomology J or s ≃+ H s) := by
  choose ors _ hors using fun s => ((hH s).transfer hγ h₀ hD).exists_orientations hD T
  obtain ⟨or, hor⟩ := exists_spincHomology_eq ors
  refine ⟨or, fun s => (hors s).mono fun J hJ => ?_⟩
  rw [hor J s]
  rwa [generatorsIn_singleton] at hJ

/-- **The groups of a system** of a diagram with cappings that link only linked generators. -/
theorem exists_groups_of_orientations [Nonempty D₀.Surface] (h₀ : D₀.IsAdmissible)
    (hlink : ∀ {K : Set D₀.Surface}, IsCompact K → ∃ C : D₀.Capping K, IsLinkedCapping C)
    (T₀ : SurfaceFloerData (range ∘ D₀.lower) (range ∘ D₀.upper)) (or₀ : T₀.Orientations) :
    ∃ H : γ.Spinc → ModuleCat.{0} ℤ, (∀ s, HasGroupIn {s} (H s) D₀) ∧
      ∀ s, T₀.HoldsForGenericPath fun J => Nonempty (T₀.spincHomology J or₀ s ≃+ H s) := by
  choose H hH hgen hgroup using fun s : γ.Spinc => exists_hasGroupIn_of_orientations (O := {s}) h₀
    (hasCoreIn hγ h₀) hlink T₀ or₀
  refine ⟨fun s => ModuleCat.of ℤ (H s), hgroup, fun s => (hgen s).mono fun J hJ => ?_⟩
  rwa [generatorsIn_singleton] at hJ

end Balanced

end FurtherTheory.SuturedGraded

end
