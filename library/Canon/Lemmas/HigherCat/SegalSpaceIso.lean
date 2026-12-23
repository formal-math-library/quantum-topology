import Canon.HigherCat.NFold
import Canon.Lemmas.HigherCat.PathArrow

/-!
# Invariance of the Segal condition under isomorphism

Homotopy pullback squares of simplicial sets are invariant under isomorphisms of squares, so a
simplicial space isomorphic to a Segal space is a Segal space, and an n-uple simplicial space
isomorphic to an n-uple or an n-fold Segal space is one.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-- Homotopy pullback squares are invariant under isomorphisms of squares: if four isomorphisms
take the sides of a homotopy pullback square to the sides of a second square, the second square
is a homotopy pullback square. -/
theorem IsHomotopyPullback.of_isIso {W X Y Z W' X' Y' Z' : SSet.{u}} {a : W ⟶ X} {b : W ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} {a' : W' ⟶ X'} {b' : W' ⟶ Y'} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
    (h : IsHomotopyPullback a b f g) (ω : W ⟶ W') (α : X ⟶ X') (β : Y ⟶ Y') (γ : Z ⟶ Z')
    [IsIso ω] [IsIso α] [IsIso β] [IsIso γ] (ha : a ≫ α = ω ≫ a') (hb : b ≫ β = ω ≫ b')
    (hf : f ≫ γ = α ≫ f') (hg : g ≫ γ = β ≫ g') : IsHomotopyPullback a' b' f' g' := by
  have w' : a' ≫ f' = b' ≫ g' := by
    rw [← cancel_epi ω, ← reassoc_of% ha, ← hf, ← reassoc_of% hb, ← hg, reassoc_of% h.w]
  exact (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_of_isIso ω)
    (isWeakEquivalence_of_isIso α) (isWeakEquivalence_of_isIso β) (isWeakEquivalence_of_isIso γ)
    ha hb hf hg h.w w').1 h

/-- A simplicial space isomorphic to a Segal space is a Segal space. -/
theorem IsSegalSpace.of_iso {X Y : SimplicialObject SSet.{u}} (e : X ≅ Y) (h : IsSegalSpace X) :
    IsSegalSpace Y :=
  ⟨fun n => have := h.1 n; kanComplex_of_isIso (e.inv.app (op ⦋n⦌)), fun m n =>
    (h.2 m n).of_isIso (e.hom.app _) (e.hom.app _) (e.hom.app _) (e.hom.app _)
      (e.hom.naturality _) (e.hom.naturality _) (e.hom.naturality _) (e.hom.naturality _)⟩

/-- An n-uple simplicial space isomorphic to an n-uple Segal space is an n-uple Segal space. -/
theorem IsNUpleSegal.of_iso {n : ℕ} {X Y : NUpleSimplicialSpace.{u} n} (e : X ≅ Y)
    (h : IsNUpleSegal X) : IsNUpleSegal Y :=
  fun i m => (h i m).of_iso (Functor.isoWhiskerLeft (sliceFunctor i m).op e)

/-- An n-uple simplicial space isomorphic to an n-fold Segal space is an n-fold Segal space. -/
theorem IsNFoldSegal.of_iso {n : ℕ} {X Y : NUpleSimplicialSpace.{u} n} (e : X ≅ Y)
    (h : IsNFoldSegal X) : IsNFoldSegal Y := by
  refine ⟨h.1.of_iso e, fun i m k => ?_⟩
  have e' : ((freezeFunctor i m).op ⋙ Y).map (toZero k).op =
      e.inv.app _ ≫ ((freezeFunctor i m).op ⋙ X).map (toZero k).op ≫ e.hom.app _ := by
    simp
  rw [e']
  exact (isWeakEquivalence_of_isIso _).comp ((h.2 i m k).comp (isWeakEquivalence_of_isIso _))

end HigherCat
