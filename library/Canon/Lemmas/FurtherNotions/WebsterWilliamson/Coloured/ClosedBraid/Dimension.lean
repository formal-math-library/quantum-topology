import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.KernelStack
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WebAtlas
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DiagramQuotient

/-!
# The dimensions of closed substacks for labelled diagrams and webs

The quotient stacks of a labelled diagram and of a web are quotients of affine varieties. If they
are equivalent, then the dimensions of corresponding closed substacks in these varieties differ by a
constant.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_hasRelativeDim_toWeb`,
  `FurtherNotions.WebsterWilliamson.exists_hasRelativeDim_ofWeb`
-/

open CategoryTheory WebsterWilliamson QuotientStack

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k]

theorem existsUnique_of_corepresentableBy {X : CommAlgCat.{0} k ⥤ Type} {A : CommAlgCat.{0} k}
    (h : X.CorepresentableBy A) (C : Type) [CommRing C] [Algebra k C] (z : X.obj (.of k C)) :
    ∃! f : A →ₐ[k] C, X.map (CommAlgCat.ofHom f) (h.homEquiv (𝟙 A)) = z := by
  obtain ⟨f, hf, hf'⟩ := h.homEquiv.bijective.existsUnique z
  exact ⟨f.hom, (h.homEquiv_eq f).symm.trans hf, fun g hg ↦
    congrArg (·.hom) (hf' (CommAlgCat.ofHom g) ((h.homEquiv_eq _).trans hg))⟩

variable {D : LabelledDiagram} {N : ℕ} {W : Web N} [Fintype W.Vertex] [Fintype W.Edge]

/-- The dimensions for an equivalence from the quotient stack of a diagram to that of a web, with a
left inverse on the groups: they are those of the closed subvarieties of the two varieties. -/
theorem exists_hasRelativeDim_toWeb {φ : Map (diagramStack D k) (W.stack k)}
    {ψ : Map (W.stack k) (diagramStack D k)} (hφ : φ.IsEquivalence)
    (h : ∀ (A : Type) [CommRing A] [Algebra k A] (g : (diagramStack D k).Group A),
      ψ.onGroup A (φ.onGroup A g) = g) : ∃ c : ℤ, HasRelativeDim (ψ.toKernelStack φ) c := by
  obtain ⟨_, _, -, -, _, -, ⟨h'⟩⟩ := diagramStack.exists_corepresentableBy k D
  exact Map.exists_hasRelativeDim_toKernelStack h hφ (existsUnique_of_corepresentableBy h')
    fun _ _ _ ↦ W.existsUnique_mapPoint

/-- The dimensions for an equivalence from the quotient stack of a web to that of a diagram. -/
theorem exists_hasRelativeDim_ofWeb {φ : Map (W.stack k) (diagramStack D k)}
    (hφ : φ.IsEquivalence) : ∃ c : ℤ, HasRelativeDim φ c := by
  obtain ⟨H, A, -, _, _, ⟨h⟩, ⟨h'⟩⟩ := diagramStack.exists_corepresentableBy k D
  obtain ⟨_, _, -, -, hc⟩ := exists_hasRelativeDim hφ (fun _ _ _ ↦ W.existsUnique_mapPoint)
    (existsUnique_of_corepresentableBy h') (G := blockSubgroup.CoordinateRing W.edge k)
      (g := blockSubgroup.universal W.edge k)
        (fun _ _ _ ↦ blockSubgroup.existsUnique_map_universal W.edge)
          (existsUnique_of_corepresentableBy h)
  exact ⟨_, hc⟩

end FurtherNotions.WebsterWilliamson
