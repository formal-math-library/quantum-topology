/-
Lemmas only: the groups of a system of a capping for the single Spin^c structures.
-/
import Canon.Lemmas.FurtherTheory.SuturedGraded.Proofs.Systems
import Canon.Lemmas.FurtherTheory.SuturedGraded.Proofs.Transfer

/-!
# The groups of a capped system

A class of disks joins generators of one structure.  So a system of a capping of a diagram has
groups for the single structures, and if the capping surrounds a large compact set, these groups
belong to the structures.

## Main results

* `FurtherTheory.SuturedGraded.exists_groups_of_cappedSystem`: the groups.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis Sutured FarFloer FarFloer.Sutured
open FarFloer.Based (AnalyticData Systems cappedDiagram)

noncomputable section

namespace FurtherTheory.SuturedGraded

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {O : Set γ.Spinc} {D : BalancedDiagram γ}

/-- Trivial groups are isomorphic. -/
theorem nonempty_addEquiv_of_subsingleton (G H : Type) [AddCommGroup G] [AddCommGroup H]
    [Subsingleton G] [Subsingleton H] : Nonempty (G ≃+ H) :=
  ⟨AddEquiv.ofBijective (0 : G →+ H) ⟨fun _ _ _ => Subsingleton.elim _ _,
    fun _ => ⟨0, Subsingleton.elim _ _⟩⟩⟩

/-- Without generators the trivial groups belong to a set of structures. -/
theorem hasGroupIn_of_isEmpty [IsEmpty ↥(generatorsIn O D)] (hs : 0 < D.size) {G : Type}
    [AddCommGroup G] [Subsingleton G] : HasGroupIn O G D := by
  refine ⟨fun h => absurd h hs.ne', fun h => ⟨∅, isCompact_empty, fun C _ _ A => ?_⟩⟩
  obtain ⟨oC⟩ := Based.nonempty_systems A
  have : IsEmpty ↥(cappedIn O C h) :=
    ⟨fun ⟨_, x, hx, _⟩ => IsEmpty.false (α := ↥(generatorsIn O D)) ⟨x, hx⟩⟩
  refine ⟨oC, Based.NearlySymmetricData.HoldsForGenericPath.mono
    (A.holdsForGenericPath_forall (P := fun _ _ => True) fun i : Empty => i.elim) fun J _ => ?_⟩
  have := subsingleton_hatGroupOn_of_isEmpty oC J (cappedIn O C h)
  exact nonempty_addEquiv_of_subsingleton _ _

/-- The groups that belong to a structure without generators are trivial. -/
theorem HasGroupIn.subsingleton_of_isEmpty {G : Type} [AddCommGroup G]
    (hG : HasGroupIn O G D) [IsEmpty ↥(generatorsIn O D)] [Nonempty D.Surface] (h : 0 < D.size) :
    Subsingleton G := by
  obtain ⟨K₀, hK₀, hcap⟩ := hG.2 h
  obtain ⟨C⟩ := D.exists_capping hK₀
  obtain ⟨A⟩ := Based.nonempty_analyticData (cappedDiagram C h)
  obtain ⟨oC, hoC⟩ := hcap C hK₀ Subset.rfl A
  obtain ⟨J, ⟨e⟩, -⟩ := A.exists_of_holdsForGenericPath hoC hoC
  have : IsEmpty ↥(cappedIn O C h) :=
    ⟨fun ⟨_, x, hx, _⟩ => IsEmpty.false (α := ↥(generatorsIn O D)) ⟨x, hx⟩⟩
  have := subsingleton_hatGroupOn_of_isEmpty oC J (cappedIn O C h)
  exact e.symm.toEquiv.subsingleton

/-- **The groups of a capped system.**  Every system of a capping around a large compact set has
groups that belong to the single structures. -/
theorem exists_groups_of_cappedSystem [Nonempty D.Surface] (hγ : γ.IsBalanced) (hD : D.IsAdmissible)
    (h : 0 < D.size) : ∃ K₀ : Set D.Surface, IsCompact K₀ ∧
      ∀ {K : Set D.Surface} (C : D.Capping K), K₀ ⊆ K →
        ∀ {A : AnalyticData (cappedDiagram C h)} (oC : Systems A), ∃ H : γ.Spinc → ModuleCat.{0} ℤ,
          (∀ s, HasGroupIn {s} (H s) D) ∧ A.HoldsForGenericPath fun J => ∀ s,
            Nonempty (hatGroupOn oC J (cappedIn {s} C h) ≃+ H s) := by
  have := finite_generator (D := D)
  choose cls hcls using fun x : D.Generator => (D.existsUnique_isGeneratorSpinc x).exists
  choose Kc hKc hsame using fun x : D.Generator => hasCoreIn (O := {cls x}) hγ hD h
  refine ⟨⋃ x, Kc x, isCompact_iUnion hKc, fun {K} C hsub {A} oC => ?_⟩
  have hempty : ∀ s, (¬ ∃ x, cls x = s) → IsEmpty ↥(generatorsIn {s} D) := fun s hx =>
    ⟨fun x => hx ⟨x.1, (mem_generatorsIn_iff (hcls x.1)).1 x.2⟩⟩
  have hempty' : ∀ s, (¬ ∃ x, cls x = s) → ∀ J,
      Subsingleton (hatGroupOn oC J (cappedIn {s} C h)) := fun s hx J =>
    have := hempty s hx
    have : IsEmpty ↥(cappedIn {s} C h) :=
      ⟨fun ⟨_, x, hx, _⟩ => IsEmpty.false (α := ↥(generatorsIn {s} D)) ⟨x, hx⟩⟩
    subsingleton_hatGroupOn_of_isEmpty oC J (cappedIn {s} C h)
  have key : ∀ s : γ.Spinc, ∃ H : ModuleCat.{0} ℤ, HasGroupIn {s} H D ∧
      A.HoldsForGenericPath fun J => Nonempty (hatGroupOn oC J (cappedIn {s} C h) ≃+ H) := by
    intro s
    obtain ⟨H, hH, hgroup⟩ := exists_group_of_system_on (Based.isAdmissible_cappedDiagram C h hD)
      (isClassClosed_cappedIn (O := {s}) C h) oC
    refine ⟨ModuleCat.of ℤ H, ?_, hgroup⟩
    by_cases hx : ∃ x, cls x = s
    · obtain ⟨x, rfl⟩ := hx
      refine ⟨fun h0 => absurd h0 h.ne', fun h => ⟨Kc x, hKc x, fun {K'} C' _ hK' A' => ?_⟩⟩
      exact exists_systems_of_selectedPartners (hsame x C' C (hK'.trans C'.subset_source)
        (((subset_iUnion Kc x).trans hsub).trans C.subset_source)) oC hgroup A'
    · obtain ⟨J, ⟨e⟩, -⟩ := A.exists_of_holdsForGenericPath hgroup hgroup
      have := hempty s hx
      have := hempty' s hx J
      have : Subsingleton H := e.symm.toEquiv.subsingleton
      exact hasGroupIn_of_isEmpty h
  choose H hH hgen using key
  refine ⟨H, hH, Based.NearlySymmetricData.HoldsForGenericPath.mono
    (A.holdsForGenericPath_forall fun x : D.Generator => hgen (cls x)) fun J hJ s => ?_⟩
  by_cases hx : ∃ x, cls x = s
  · obtain ⟨x, rfl⟩ := hx
    exact hJ x
  · have := hempty s hx
    have := hempty' s hx J
    have := (hH s).subsingleton_of_isEmpty h
    exact nonempty_addEquiv_of_subsingleton _ _

end FurtherTheory.SuturedGraded

end
