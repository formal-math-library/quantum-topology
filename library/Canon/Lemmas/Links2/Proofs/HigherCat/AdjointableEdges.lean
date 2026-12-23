/-
Morphisms with iterated adjoints and the official adjoints given by cells.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Edges
import Canon.CobordismLurie.AdjointCells

/-!
# Morphisms with iterated adjoints

In the proofs a 1-morphism of a bisimplicial space is adjointable when all its iterated left and
right adjoints exist, and a point of a level of a symmetric monoidal `(∞, 2)`-category has
adjointable edges when all the 1-morphisms that it defines are adjointable.  The adjoints are the
official ones, `CobordismLurie.HasLeftAdjointCell` and `CobordismLurie.HasRightAdjointCell`.

## Main results

* `Published2.Links.AdjointableEdges.isAdjointable_iff`: adjointable 1-morphisms lie in a set of
  1-morphisms which is closed under official adjoints.
* `Published2.Links.AdjointableEdges.hasAdjointableEdges_iff`: the same for the edges of a point.
* `Published2.Links.AdjointableEdges.hasAdjointCells`: each edge has both official adjoints.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

namespace Published2.Links.AdjointableEdges

variable {Y : SimplicialObject (SimplicialObject SSet.{u})}

/-- If the 2-morphisms of `Y` form a complete Segal space, a 1-morphism is adjointable exactly when
it lies in a set of 1-morphisms each of which has an official left adjoint and an official right
adjoint in the set. -/
theorem isAdjointable_iff (hc : IsCompleteSegalSpace (Y _⦋1⦌)) (f : levelPoint Y 1) :
    IsAdjointable Y f ↔ ∃ S : Set (levelPoint Y 1), f ∈ S ∧ ∀ g ∈ S,
      (∃ l ∈ S, AdmitsAdjoints.IsAdjointPair Y l g) ∧
        ∃ r ∈ S, AdmitsAdjoints.IsAdjointPair Y g r := by
  have := hc.1.kanComplex_obj (op ⦋0⦌)
  constructor
  · rintro ⟨S, hf, hS⟩
    refine ⟨S, hf, fun g hg => ?_⟩
    obtain ⟨⟨ω, hω, e, hr⟩, ω', hω', e', hl⟩ := hS g hg
    exact ⟨⟨_, hl, ω', hω', exists_isIso_of_π₀_eq rfl, exists_isIso_of_π₀_eq e'.symm⟩,
      _, hr, ω, hω, exists_isIso_of_π₀_eq e.symm, exists_isIso_of_π₀_eq rfl⟩
  · rintro ⟨S, hf, hS⟩
    refine ⟨{x | ∃ y ∈ S, SSet.π₀.mk y = SSet.π₀.mk x}, ⟨f, hf, rfl⟩, ?_⟩
    rintro x ⟨y, hy, hyx⟩
    have key : ∀ {a b : levelPoint Y 1},
        (∃ e : HoArrow (Y _⦋1⦌), e.IsIso ∧ e.src = a ∧ e.tgt = b) →
          SSet.π₀.mk a = SSet.π₀.mk b := by
      rintro _ _ ⟨e, he, rfl, rfl⟩
      exact π₀_eq_of_isIso_arrow hc e he
    obtain ⟨⟨l, hl, ω, hω, h₁, h₂⟩, r, hr, ω', hω', h₁', h₂'⟩ := hS y hy
    exact ⟨⟨ω', hω', (key h₁').symm.trans hyx, r, hr, key h₂'⟩,
      ω, hω, (key h₂).symm.trans hyx, l, hl, key h₁⟩

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} (hC : IsSymmetricMonoidalComplete C)
  {m : SegalGamma} {K : (Fin 2 → SimplexCategory)ᵒᵖ} (z : ((C.obj m).obj K) _⦋0⦌)

include hC

/-- A point of a level of a complete symmetric monoidal 2-fold Segal space has adjointable edges
exactly when each of its 1-morphisms lies in a set of 1-morphisms of the underlying 2-fold Segal
space in which every member has an official left adjoint and an official right adjoint. -/
theorem hasAdjointableEdges_iff :
    HasAdjointableEdges C m K z ↔ ∀ (g : m ⟶ (1 : ℕ)) (v : cellIndex 1 0 ⟶ K.unop),
      ∃ S : Set (CobordismLurie.OneMorphism (C.obj (1 : ℕ))), edgeImage g v z ∈ S ∧ ∀ h ∈ S,
        (∃ l ∈ S, AdmitsAdjoints.IsAdjointPair ((C.obj (1 : ℕ)).cells 1) l h) ∧
          ∃ r ∈ S, AdmitsAdjoints.IsAdjointPair ((C.obj (1 : ℕ)).cells 1) h r :=
  forall₂_congr fun _ _ => isAdjointable_iff (isCompleteSegalSpace_cells_row hC _ _) _

/-- The 1-morphisms of a point with adjointable edges have official left and right adjoints. -/
theorem hasAdjointCells (h : HasAdjointableEdges C m K z) (g : m ⟶ (1 : ℕ))
    (v : cellIndex 1 0 ⟶ K.unop) :
    CobordismLurie.HasLeftAdjointCell (C.obj (1 : ℕ)) (edgeImage g v z) ∧
      CobordismLurie.HasRightAdjointCell (C.obj (1 : ℕ)) (edgeImage g v z) := by
  obtain ⟨S, hz, hS⟩ := (hasAdjointableEdges_iff hC z).1 h g v
  obtain ⟨⟨l, -, hl⟩, r, -, hr⟩ := hS _ hz
  exact ⟨⟨l, hl⟩, r, hr⟩

end Published2.Links.AdjointableEdges
