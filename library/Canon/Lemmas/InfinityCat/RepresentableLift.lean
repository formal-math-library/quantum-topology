import Canon.AlgebraicTopology.Quasicategory.GeometricRealization
import Canon.AlgebraicTopology.SimplicialCategory.CoherentDiagram
import Canon.Lemmas.InfinityCat.UniversalArrowIsomorphism

/-!
# Universal arrows along an isomorphism of the target

Composing with an isomorphism of the target carries universal arrows to universal arrows, with
no hypothesis on the simplicial sets.  This applies to a presheaf with values in small spaces and
the isomorphism of spaces with their trivial lift.

## Main results

* `InfinityCat.IsComparisonMap.comp_iso`, `InfinityCat.IsUniversalArrow.comp_iso`
* `InfinityCat.RepresentableLift.liftPresheaf`: the presheaf with values in the trivial lift.
-/

universe w v

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

variable {C C' D : SSet.{v}} {G : D ⟶ C}

/-- Comparison maps compose with an isomorphism of the target. -/
theorem IsComparisonMap.comp_iso {c : C _⦋0⦌} {d : D _⦋0⦌} {e : Edge c (G.app _ d)}
    {y : D _⦋0⦌} {φ : SSet.mapSpace D d y ⟶ SSet.mapSpace C c (G.app _ y)}
    (h : IsComparisonMap G e y φ) (b : C ≅ C')
    {Q : SSet.mapSpace C c (G.app _ y) ⟶
      SSet.mapSpace C' (b.hom.app _ c) ((G ≫ b.hom).app _ y)}
    (hQ : (Q ▷ Δ[1]) ≫ mapSpaceEval C' (b.hom.app _ c) ((G ≫ b.hom).app _ y) =
      mapSpaceEval C c (G.app _ y) ≫ b.hom) :
    IsComparisonMap (G ≫ b.hom) (e.map b.hom) y (φ ≫ Q) := by
  obtain ⟨σ, h₂, h₀, h₁⟩ := h
  refine ⟨σ ≫ b.hom, ?_, ?_, ?_⟩
  · rw [reassoc_of% h₂, SSet.yonedaEquiv_symm_comp]
    rfl
  · rw [reassoc_of% h₀]
  · rw [reassoc_of% h₁, comp_whiskerRight, Category.assoc, hQ]

/-- Composing with an isomorphism keeps a homotopy equivalence. -/
theorem RepresentableLift.isHomotopyEquivalence_comp_iso {A B B' : SSet.{v}} {φ : A ⟶ B}
    (h : InfinityFoundations.IsHomotopyEquivalence φ) (Q : B ≅ B') :
    InfinityFoundations.IsHomotopyEquivalence (φ ≫ Q.hom) := by
  obtain ⟨g, ⟨H⟩, ⟨H'⟩⟩ := h
  refine ⟨Q.inv ≫ g, ⟨{ H with h₀ := ?_ }⟩, ⟨{
    h := Q.inv ▷ _ ≫ H'.h ≫ Q.hom
    h₀ := by rw [ι₀_comp_assoc, SSet.Homotopy.h₀_assoc]; simp
    h₁ := by rw [ι₁_comp_assoc, SSet.Homotopy.h₁_assoc]; simp
    rel := by ext _ ⟨⟨_, h⟩, _⟩; simp at h }⟩⟩
  simp

/-- Universal arrows compose with an isomorphism of the target. -/
theorem IsUniversalArrow.comp_iso {c : C _⦋0⦌} {d : D _⦋0⦌} {e : Edge c (G.app _ d)}
    (he : IsUniversalArrow G e) (b : C ≅ C') :
    IsUniversalArrow (G ≫ b.hom) (e.map b.hom) := fun y => by
  obtain ⟨φ, hφ, hh⟩ := he y
  obtain ⟨Q, hQ⟩ := MapSpace.exists_iso_of_iso b (x := c) (y := G.app _ y)
    (y' := (G ≫ b.hom).app _ y) rfl rfl
  exact ⟨φ ≫ Q.hom, hφ.comp_iso b hQ, RepresentableLift.isHomotopyEquivalence_comp_iso hh Q⟩

namespace RepresentableLift

/-- A simplicial set and its trivial lift. -/
def selfIso (X : SSet.{v}) : X ≅ SSet.uliftFunctor.{0, v}.obj X :=
  NatIso.ofComponents (fun _ => Equiv.ulift.symm.toIso) fun _ => rfl

variable {C : SSet.{w + 1}}

/-- The presheaf with values in the trivial lift of spaces. -/
abbrev liftPresheaf (F : C.op ⟶ SSet.infinityCategoryOfSpaces.{w}) :
    C.op ⟶ SSet.uliftFunctor.{0, w + 1}.obj SSet.infinityCategoryOfSpaces.{w} :=
  F ≫ (selfIso _).hom

end RepresentableLift

end InfinityCat
