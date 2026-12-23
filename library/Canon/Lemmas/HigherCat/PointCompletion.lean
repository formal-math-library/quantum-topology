import Canon.Lemmas.HigherCat.ConstantSegal
import Canon.Lemmas.HigherCat.SegalComposition
import Canon.Lemmas.HigherCat.TerminalLevels

/-!
# Completions of diagrams of points

A map between n-uple simplicial spaces all of whose levels are terminal simplicial sets is a
Dwyer–Kan equivalence.  The constant diagram at the point is a complete n-fold Segal space,
and the natural map from its underlying n-fold Segal space exhibits it as a completion.
-/

universe u

open CategoryTheory Simplicial Opposite Limits

namespace HigherCat

open NUpleSimplicialSpace

/-- A map between n-uple simplicial spaces all of whose levels are terminal is a Dwyer–Kan
equivalence: any two objects are equivalent, and the spaces of arrows are again diagrams of
points. -/
theorem isDwyerKanEquivalence_of_forall_isTerminal :
    ∀ {n : ℕ} {X Y : NUpleSimplicialSpace.{u} n} (f : X ⟶ Y),
      (∀ K, Nonempty (IsTerminal (X.obj K))) → (∀ K, Nonempty (IsTerminal (Y.obj K))) →
        IsDwyerKanEquivalence f
  | 0, X, Y, f, hX, hY => by
    obtain ⟨hx⟩ := hX (op (zeroIndex 0))
    obtain ⟨hy⟩ := hY (op (zeroIndex 0))
    have : IsIso (f.app (op (zeroIndex 0))) := ⟨hx.from _, hx.hom_ext _ _, hy.hom_ext _ _⟩
    exact isWeakEquivalence_of_isIso _
  | n + 1, X, Y, f, hX, hY => by
    refine ⟨fun y => ?_, fun x x' => isDwyerKanEquivalence_of_forall_isTerminal _
      (nonempty_isTerminal_homSpace_obj X hX x x')
      (nonempty_isTerminal_homSpace_obj Y hY _ _)⟩
    obtain ⟨hx⟩ := hX (op (zeroIndex (n + 1)))
    obtain ⟨x⟩ := nonempty_vertices_of_isTerminal hx
    exact ⟨x, isEquivalentObj_of_isTerminal Y hY _ _⟩

/-- The constant n-uple simplicial space at the point is a complete n-fold Segal space. -/
theorem isCompleteNFoldSegal_const_point (n : ℕ) :
    IsCompleteNFoldSegal (NUpleSimplicialSpace.const n (Δ[0] : SSet.{u})) :=
  ⟨⟨fun _ _ => (isSegalSpace_const_iff _).2 kanComplex_stdSimplex_zero,
      fun _ _ _ => isWeakEquivalence_id _⟩,
    fun _ => kanComplex_stdSimplex_zero,
    fun _ _ => (isCompleteSegalSpace_const_iff _).2 kanComplex_stdSimplex_zero⟩

/-- The natural map from the underlying n-fold Segal space of the constant diagram at the
point exhibits the constant diagram as a completion. -/
theorem isCompletion_underlyingSegalCounit_const_point (n : ℕ) :
    IsCompletion ((underlyingSegalCounit n).app
      (NUpleSimplicialSpace.const n (Δ[0] : SSet.{u}))) :=
  ⟨isNFoldSegal_underlyingSegal_of_isTerminal n _ fun _ => ⟨SSet.stdSimplex.isTerminalObj₀⟩,
    isCompleteNFoldSegal_const_point n,
    isDwyerKanEquivalence_of_forall_isTerminal _
      (nonempty_isTerminal_underlyingSegal_obj_obj n _
        fun _ => ⟨SSet.stdSimplex.isTerminalObj₀⟩)
      fun _ => ⟨SSet.stdSimplex.isTerminalObj₀⟩⟩

end HigherCat
