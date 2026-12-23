import Canon.HigherCat.DwyerKan
import Canon.HigherCat.HomSpace
import Canon.Lemmas.HigherCat.UnderlyingSegalTerminal

/-!
# Multisimplicial spaces with terminal levels

An n-uple simplicial space all of whose levels are terminal simplicial sets has terminal
levels in each of its spaces of arrows and of composition witnesses, it has an object, and
any two of its objects are equivalent.
-/

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

open NUpleSimplicialSpace

/-- The product of two terminal simplicial sets is terminal. -/
noncomputable def isTerminalTensor {X Y : SSet.{u}} (hX : IsTerminal X) (hY : IsTerminal Y) :
    IsTerminal (X ⊗ Y) :=
  IsTerminal.ofUniqueHom (fun W => lift (hX.from W) (hY.from W)) fun _ _ =>
    CartesianMonoidalCategory.hom_ext _ _ (hX.hom_ext _ _) (hY.hom_ext _ _)

/-- A terminal simplicial set has at most one vertex. -/
theorem subsingleton_vertices_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) :
    Subsingleton (X _⦋0⦌) :=
  ⟨fun _ _ => SSet.yonedaEquiv.symm.injective (hX.hom_ext _ _)⟩

/-- A terminal simplicial set has a vertex. -/
theorem nonempty_vertices_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) :
    Nonempty (X _⦋0⦌) :=
  ⟨SSet.yonedaEquiv (hX.from Δ[0])⟩

variable {n : ℕ}

/-- If every level of an (n+1)-uple simplicial space is terminal, so is every level of each
of its n-uple simplicial spaces of arrows. -/
theorem nonempty_isTerminal_homSpace_obj (X : NUpleSimplicialSpace.{u} (n + 1))
    (hX : ∀ K, Nonempty (IsTerminal (X.obj K))) (x y : X.Obj) (K) :
    Nonempty (IsTerminal ((X.homSpace x y).obj K)) := by
  obtain ⟨h1⟩ := hX (op ((consFunctor n).obj (⦋1⦌, K.unop)))
  obtain ⟨h0⟩ := hX (op ((consFunctor n).obj (⦋0⦌, K.unop)))
  exact ⟨hoPullback.isTerminal _ _ h1 SSet.stdSimplex.isTerminalObj₀ (isTerminalTensor h0 h0)⟩

/-- If every level of an (n+1)-uple simplicial space is terminal, so is every level of each
of its n-uple simplicial spaces of composition witnesses. -/
theorem nonempty_isTerminal_compSpace_obj (X : NUpleSimplicialSpace.{u} (n + 1))
    (hX : ∀ K, Nonempty (IsTerminal (X.obj K))) (x y z : X.Obj) (K) :
    Nonempty (IsTerminal ((X.compSpace x y z).obj K)) := by
  obtain ⟨h2⟩ := hX (op ((consFunctor n).obj (⦋2⦌, K.unop)))
  obtain ⟨h0⟩ := hX (op ((consFunctor n).obj (⦋0⦌, K.unop)))
  exact ⟨hoPullback.isTerminal _ _ h2 SSet.stdSimplex.isTerminalObj₀
    (isTerminalTensor h0 (isTerminalTensor h0 h0))⟩

/-- An n-uple simplicial space all of whose levels are terminal has an object. -/
theorem nonempty_obj_of_isTerminal (X : NUpleSimplicialSpace.{u} n)
    (hX : ∀ K, Nonempty (IsTerminal (X.obj K))) : Nonempty X.Obj := by
  obtain ⟨h⟩ := hX (op (zeroIndex n))
  exact nonempty_vertices_of_isTerminal h

/-- If every level of an n-uple simplicial space is terminal, any two of its objects are
equivalent: they are equal, and the identity arrow of an object is its own inverse, as
witnessed by the degenerate composition witness. -/
theorem isEquivalentObj_of_isTerminal (X : NUpleSimplicialSpace.{u} n)
    (hX : ∀ K, Nonempty (IsTerminal (X.obj K))) (x y : X.Obj) : IsEquivalentObj X x y := by
  obtain ⟨h⟩ := hX (op (zeroIndex n))
  have := subsingleton_vertices_of_isTerminal h
  obtain rfl : x = y := Subsingleton.elim _ _
  cases n with
  | zero => rfl
  | succ n =>
    exact ⟨Quot.mk _ (X.idHom x), Quot.mk _ (X.idHom x),
      ⟨X.idComp x, congrArg (Quot.mk _) (compFirst_idComp X x),
        congrArg (Quot.mk _) (compSecond_idComp X x),
        congrArg (Quot.mk _) (compComposite_idComp X x)⟩,
      ⟨X.idComp x, congrArg (Quot.mk _) (compFirst_idComp X x),
        congrArg (Quot.mk _) (compSecond_idComp X x),
        congrArg (Quot.mk _) (compComposite_idComp X x)⟩⟩

end HigherCat
