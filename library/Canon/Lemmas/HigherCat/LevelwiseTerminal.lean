import Canon.Lemmas.HigherCat.TerminalLevels
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.TensorCat.TC.Presentation

/-!
# Diagrams of points

An n-uple simplicial space all of whose levels are terminal simplicial sets is a point in
every respect: so are its spaces of arrows and any two of its objects are equivalent
(`Canon.Lemmas.HigherCat.TerminalLevels`), every arrow from an object to itself is a
composite of any two such arrows, and its levels are homotopy discrete. On a functor from
Segal's category `Γ` with such values every object is a unit object and a monoidal product
of any two objects.
-/

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

open NUpleSimplicialSpace

/-- A terminal simplicial set is homotopy discrete: it is isomorphic to the constant
simplicial set on a one-element set. -/
theorem isHomotopyDiscrete_of_isTerminal {K : SSet.{u}} (hK : IsTerminal K) :
    TensorCat.IsHomotopyDiscrete K := by
  have hT : IsTerminal ((SimplicialObject.const (Type u)).obj PUnit.{u + 1} : SSet.{u}) :=
    IsTerminal.ofUniqueHom (fun W => { app := fun _ => ↾fun _ => PUnit.unit }) fun _ _ => by
      ext
      rfl
  refine ⟨PUnit.{u + 1}, hT.from K, ?_⟩
  have : IsIso (hT.from K) := ⟨hK.from _, hK.hom_ext _ _, hT.hom_ext _ _⟩
  exact isWeakEquivalence_of_isIso _

variable {n : ℕ}

/-- If every level of an (n+1)-uple simplicial space is terminal, so is every level of its
n-uple simplicial space of all arrows. -/
theorem nonempty_isTerminal_arrowsFunctor_obj (X : NUpleSimplicialSpace.{u} (n + 1))
    (hX : ∀ K, Nonempty (IsTerminal (X.obj K))) (K) :
    Nonempty (IsTerminal (((TensorCat.TCPresentation.arrowsFunctor n).obj X).obj K)) :=
  hX (op ((consFunctor n).obj (⦋1⦌, K.unop)))

/-- If every level of an (n+1)-uple simplicial space is terminal, every arrow from an object
to itself is a composite of any two such arrows: the degenerate composition witness has the
right sides, since any two arrows are equivalent. -/
theorem isCompositeArrow_of_isTerminal (X : NUpleSimplicialSpace.{u} (n + 1))
    (hX : ∀ K, Nonempty (IsTerminal (X.obj K))) (x : X.Obj) (f g h : (X.homSpace x x).Obj) :
    TensorCat.IsCompositeArrow X f g h :=
  ⟨X.idComp x,
    isEquivalentObj_of_isTerminal _ (nonempty_isTerminal_homSpace_obj X hX x x) _ _,
    isEquivalentObj_of_isTerminal _ (nonempty_isTerminal_homSpace_obj X hX x x) _ _,
    isEquivalentObj_of_isTerminal _ (nonempty_isTerminal_homSpace_obj X hX x x) _ _⟩

/-- For a functor from Segal's category to n-uple simplicial spaces all of whose levels are
terminal, every object of the value at `⟨1⟩` is a monoidal product of any two objects. -/
theorem isTensorObj_of_isTerminal (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (hA : ∀ m K, Nonempty (IsTerminal ((A.obj m).obj K))) (x y z : (A.obj (1 : ℕ)).Obj) :
    TensorCat.IsTensorObj A x y z := by
  obtain ⟨h⟩ := hA (2 : ℕ) (op (zeroIndex n))
  obtain ⟨p⟩ := nonempty_vertices_of_isTerminal h
  exact ⟨p, isEquivalentObj_of_isTerminal _ (hA (1 : ℕ)) _ _,
    isEquivalentObj_of_isTerminal _ (hA (1 : ℕ)) _ _,
    isEquivalentObj_of_isTerminal _ (hA (1 : ℕ)) _ _⟩

/-- For a symmetric monoidal functor from Segal's category to n-uple simplicial spaces all of
whose levels are terminal, every object of the value at `⟨1⟩` is a unit object. -/
theorem isUnitObj_of_isTerminal (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (hS : IsSymmetricMonoidal A)
    (hA : ∀ m K, Nonempty (IsTerminal ((A.obj m).obj K))) (x : (A.obj (1 : ℕ)).Obj) :
    TensorCat.IsUnitObj A x := by
  obtain ⟨h⟩ := hA (0 : ℕ) (op (zeroIndex n))
  obtain ⟨e⟩ := nonempty_vertices_of_isTerminal h
  exact ⟨hS, e, isEquivalentObj_of_isTerminal _ (hA (1 : ℕ)) _ _⟩

end HigherCat
