import Canon.Lemmas.InfinityCat.CompactObjects.SuspensionCompact
import Canon.Lemmas.InfinityCat.Proofs.CompactPointFiltered
import Canon.Lemmas.InfinityCat.Proofs.TensorClosure

/-!
# Desuspensions of a free generator generate

Let `U` be presentable stable and `S` a compact object at which evaluation is an equivalence from
the colimit-preserving functors to every presentable stable category, as for spectra and the
sphere.  The iterated desuspensions of `S` generate `U` under small colimits, so they detect
invertible edges; no triangulation of the homotopy category is chosen.

See more: Lurie, *Higher algebra*, Corollary 1.4.4.6 and Proposition 1.4.4.2.

## Main results

* `InfinityCat.exists_detecting_of_evalAt`: the detecting set.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {U : SSet.{u}} {S : U _⦋0⦌}

/-- **Desuspensions of a compact free generator detect invertible edges.**  They lie in every set
that contains `S` and is closed under desuspension. -/
theorem exists_detecting_of_evalAt [Quasicategory U] (hU : IsPresentable.{w} U)
    (hUs : SSet.IsStableCategory U) (hS : SSet.IsCardinalCompact.{w} Cardinal.aleph0 S)
    (hev : ∀ (E : SSet.{u}) (_ : E.Quasicategory), IsPresentable.{w} E → SSet.IsStableCategory E →
      IsEquivalence ((cocontinuousFunctors.{w} U E).ι ≫ SSet.evalAt E S)) :
    ∃ G : Set (U _⦋0⦌), Small.{w} G ∧
      (∀ g ∈ G, SSet.IsCardinalCompact.{w} Cardinal.aleph0 g) ∧ DetectsInvertible G ∧
      ∀ P : Set (U _⦋0⦌), S ∈ P →
        (∀ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ U,
          diagramVertex z ∈ (suspensionDiagrams U).obj (op ⦋0⦌) →
            z.app _ (unitSquareVertex 1 1) ∈ P → z.app _ (unitSquareVertex 0 0) ∈ P) →
          G ⊆ P := by
  choose s hs hs₁ using fun x => (exists_suspensionSquare_corner hUs x).2
  let Ω : U _⦋0⦌ → U _⦋0⦌ := fun x => (s x).app _ (unitSquareVertex 0 0)
  let G : Set (U _⦋0⦌) := Set.range fun n : ℕ => Ω^[n] S
  have hmin : ∀ P : Set (U _⦋0⦌), S ∈ P →
      (∀ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ U,
        diagramVertex z ∈ (suspensionDiagrams U).obj (op ⦋0⦌) →
          z.app _ (unitSquareVertex 1 1) ∈ P → z.app _ (unitSquareVertex 0 0) ∈ P) → G ⊆ P := by
    rintro P hSP hP _ ⟨n, rfl⟩
    induction n with
    | zero => exact hSP
    | succ n ih =>
      change Ω^[n + 1] S ∈ P
      rw [Function.iterate_succ_apply']
      exact hP _ (hs _) ((hs₁ _).symm ▸ ih)
  have hGc : ∀ g ∈ G, SSet.IsCardinalCompact.{w} Cardinal.aleph0 g :=
    hmin {x | SSet.IsCardinalCompact.{w} Cardinal.aleph0 x} hS fun z hz h =>
      (isCardinalCompact_suspension_iff hUs Cardinal.aleph0 hz).2 h
  refine ⟨G, small_range _, hGc, ?_, hmin⟩
  refine DetectsInvertible.of_smallColimitClosure
    (Generation.mem_smallColimitClosure_of_isEquivalence_evalAt hU hUs hev G ⟨0, rfl⟩ ?_)
  rintro _ ⟨n, rfl⟩
  exact ⟨s (Ω^[n] S), hs _,
    Generation.subset_smallColimitClosure ⟨n + 1, Function.iterate_succ_apply' Ω n S⟩,
    ⟨eqToIso (congrArg hoObj (hs₁ _))⟩⟩

end InfinityCat
