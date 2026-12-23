/-
Lemmas only: the sutured Floer homology of the systems of all diagrams.
-/
import Canon.Lemmas.FurtherTheory.SuturedGraded.Proofs.Family
import Canon.StatementNotions.SuturedFloerHomology

/-!
# Sutured Floer homology on all diagrams

The homology of a system of a balanced diagram is the sum of its groups for the single structures.
Groups that belong to the structures on one admissible diagram are, for all data of every admissible
diagram, those of a system.

## Main results

* `FurtherTheory.SuturedGraded.exists_linkedCappings`: diagrams with cappings that link only linked
  generators.
* `FurtherTheory.SuturedGraded.exists_isSuturedFloerHomology`: a system with given groups.
-/

open scoped Manifold ContDiff DirectSum
open Set HeegaardFloer Sutured FarFloer.Sutured
open StatementNotions (IsSuturedFloerHomology)

noncomputable section

namespace FurtherTheory.SuturedGraded

/-- The summands of a subset of the indices split off from a direct sum. -/
theorem exists_directSum_equiv_prod {ι : Type} (P : ι → Prop) (G : ι → ModuleCat.{0} ℤ) :
    ∃ C : ModuleCat.{0} ℤ, Nonempty ((⨁ i, G i) ≃+ (⨁ i : {i // P i}, G i) × C) := by
  classical
  let f : ι → Fin 2 := fun i => if P i then 0 else 1
  let X : Fin 2 → Type := fun j => ⨁ i : {i // f i = j}, G i
  have e : (⨁ i : {i // f i = 0}, G i) ≃+ ⨁ i : {i // P i}, G i :=
    DirectSum.equivCongrLeft (Equiv.subtypeEquivRight fun i => by simp [f])
  exact ⟨ModuleCat.of ℤ (X 1), ⟨((DirectSum.sigmaFiberAddEquiv f).trans
    ((DirectSum.addEquivProd X).trans (LinearEquiv.piFinTwo ℤ X).toAddEquiv)).trans
      (e.prodCongr (AddEquiv.refl _))⟩⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D D₀ : BalancedDiagram γ} {H : γ.Spinc → ModuleCat.{0} ℤ}

/-- All generators have structures in the full set. -/
theorem generatorsIn_univ : generatorsIn (univ : Set γ.Spinc) D = univ :=
  eq_univ_of_forall fun _ s _ => mem_univ s

/-- A capping links only generators of one structure. -/
theorem isLinkedCapping_of_joined [Nonempty D.Surface] {K : Set D.Surface} (C : D.Capping K)
    (h : ∀ (x y : D.Generator) (s : γ.Spinc), D.IsGeneratorSpinc x s → D.IsGeneratorSpinc y s →
      Nonempty (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)) :
    IsLinkedCapping C := fun x y ⟨φ⟩ => by
  obtain ⟨s, hx, hy⟩ := exists_isGeneratorSpinc_of_capped_class C φ
  exact h x y s hx hy

/-- **Diagrams with cappings that link only linked generators**: those with connected surface, those
with two circles in each component that has one, and those on which disks join any two generators of
one structure. -/
theorem exists_linkedCappings [Nonempty D.Surface]
    (hlink : ConnectedSpace D.Surface ∨
      (∀ i, ∃ j, j ≠ i ∧ D.lower j 1 ∈ connectedComponent (D.lower i 1)) ∨
      ∀ (x y : D.Generator) (s : γ.Spinc), D.IsGeneratorSpinc x s → D.IsGeneratorSpinc y s →
        Nonempty (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1))
    {K : Set D.Surface} (hK : IsCompact K) : ∃ C : D.Capping K, IsLinkedCapping C := by
  rcases hlink with hc | hp | hj
  · exact exists_isLinkedCapping D (Or.inl hc) hK
  · exact exists_isLinkedCapping D (Or.inr hp) hK
  · obtain ⟨C⟩ := D.exists_capping hK
    exact ⟨C, isLinkedCapping_of_joined C hj⟩

/-- **The homology of a system** with given summands for the single structures is their sum. -/
theorem isSuturedFloerHomology_directSum [Nonempty D.Surface] (hD : D.IsAdmissible)
    {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)} {or : T.Orientations}
    (h : ∀ s, T.HoldsForGenericPath fun J => Nonempty (T.spincHomology J or s ≃+ H s)) :
    IsSuturedFloerHomology or (ModuleCat.of ℤ (⨁ s, H s)) H := by
  refine ⟨hD, ((nonempty_homology_equiv_directSum_groups univ h).and
    (holdsForGenericPath_forall_spinc h)).mono fun J ⟨⟨e⟩, hJ⟩ => ⟨?_, hJ⟩⟩
  rw [generatorsIn_univ] at e
  exact ⟨e.trans (DirectSum.equivCongrLeft (Equiv.subtypeUnivEquiv fun _ => mem_univ _))⟩

/-- **A system with given groups** exists for all data of every admissible diagram, if the groups
belong to the single structures on one admissible diagram. -/
theorem exists_isSuturedFloerHomology (hγ : γ.IsBalanced) (h₀ : D₀.IsAdmissible)
    (hH : ∀ s, HasGroupIn {s} (H s) D₀) [Nonempty D.Surface] (hD : D.IsAdmissible)
    (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) :
    ∃ or : T.Orientations, IsSuturedFloerHomology or (ModuleCat.of ℤ (⨁ s, H s)) H :=
  have ⟨or, hor⟩ := exists_orientations_of_groups hγ h₀ hH hD T
  ⟨or, isSuturedFloerHomology_directSum hD hor⟩

end FurtherTheory.SuturedGraded

end
