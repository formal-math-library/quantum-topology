/-
Natural spans of arrows over diagrams of points.
-/
import Canon.Lemmas.HigherCat.HoCat
import Canon.Lemmas.HigherCat.LevelwiseTerminal

/-!
# Natural spans over diagrams of points

Over n-uple simplicial spaces all of whose levels are terminal every arrow is invertible,
every square of arrows commutes and every family of arrows corresponds to every other
through every span, naturally: the data that `PrTensor.BrTensPresentation.IsNaturalSpan` asks
for exist. Spaces of composition witnesses of such a space are again levelwise terminal, and
its homotopy category has exactly one morphism between any two objects.
-/

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

open NUpleSimplicialSpace TensorCat TensorCat.TCPresentation

variable {n : ℕ}

/-- If every level of an (n+1)-uple simplicial space is terminal, every arrow is a composite
of any two composable arrows. -/
theorem isCompositeArrow_of_isTerminal' (X : NUpleSimplicialSpace.{u} (n + 1))
    (hX : ∀ K, Nonempty (IsTerminal (X.obj K))) {x y z : X.Obj} (f : (X.homSpace x y).Obj)
    (g : (X.homSpace y z).Obj) (h : (X.homSpace x z).Obj) : IsCompositeArrow X f g h := by
  obtain ⟨h0⟩ := hX (op (zeroIndex (n + 1)))
  have := subsingleton_vertices_of_isTerminal h0
  obtain rfl : x = y := Subsingleton.elim _ _
  obtain rfl : x = z := Subsingleton.elim _ _
  exact isCompositeArrow_of_isTerminal X hX x f g h

/-- If every level of an (n+1)-uple simplicial space is terminal, every arrow is
invertible. -/
theorem isInvertibleArrow_of_isTerminal (X : NUpleSimplicialSpace.{u} (n + 1))
    (hX : ∀ K, Nonempty (IsTerminal (X.obj K))) {x y : X.Obj} (f : (X.homSpace x y).Obj) :
    IsInvertibleArrow X f := by
  obtain ⟨g⟩ := nonempty_obj_of_isTerminal _ (nonempty_isTerminal_homSpace_obj X hX y x)
  exact ⟨g, isCompositeArrow_of_isTerminal' X hX _ _ _,
    isCompositeArrow_of_isTerminal' X hX _ _ _⟩

/-- If every level of an (n+1)-uple simplicial space is terminal, every square of arrows
commutes. -/
theorem isCommutingSquare_of_isTerminal (X : NUpleSimplicialSpace.{u} (n + 1))
    (hX : ∀ K, Nonempty (IsTerminal (X.obj K))) {a b c d : X.Obj} (f : (X.homSpace a b).Obj)
    (g : (X.homSpace b d).Obj) (f' : (X.homSpace a c).Obj) (g' : (X.homSpace c d).Obj) :
    IsCommutingSquare X f g f' g' := by
  obtain ⟨h⟩ := nonempty_obj_of_isTerminal _ (nonempty_isTerminal_homSpace_obj X hX a d)
  exact ⟨h, isCompositeArrow_of_isTerminal' X hX _ _ _,
    isCompositeArrow_of_isTerminal' X hX _ _ _⟩

/-- Over (m+1)-uple simplicial spaces `P`, `A`, `B`, `C` all of whose levels are terminal,
any families of triples of objects and of triples of arrows of `A`, `B` and `C` correspond
naturally through any span `α`, `β`, `γ` from `P`: there are objects `t τ` of `P`,
invertible arrows from their images to the given objects and arrows `u` of `P` whose images
are carried to the given arrows. -/
theorem exists_naturalSpan_of_isTerminal {m : ℕ} {P A B C : NUpleSimplicialSpace.{u} (m + 1)}
    (hP : ∀ K, Nonempty (IsTerminal (P.obj K))) (hA : ∀ K, Nonempty (IsTerminal (A.obj K)))
    (hB : ∀ K, Nonempty (IsTerminal (B.obj K))) (hC : ∀ K, Nonempty (IsTerminal (C.obj K)))
    (α : P ⟶ A) (β : P ⟶ B) (γ : P ⟶ C) {T : Type*} {S : T → T → Type*}
    (F : T → A.Obj × B.Obj × C.Obj)
    (Fm : ∀ {τ τ' : T}, S τ τ' → (A.homSpace (F τ).1 (F τ').1).Obj ×
      (B.homSpace (F τ).2.1 (F τ').2.1).Obj × (C.homSpace (F τ).2.2 (F τ').2.2).Obj) :
    ∃ (t : T → P.Obj) (a : ∀ τ, (A.homSpace (objMap α (t τ)) (F τ).1).Obj)
      (b : ∀ τ, (B.homSpace (objMap β (t τ)) (F τ).2.1).Obj)
      (c : ∀ τ, (C.homSpace (objMap γ (t τ)) (F τ).2.2).Obj),
      (∀ τ, IsInvertibleArrow A (a τ) ∧ IsInvertibleArrow B (b τ) ∧
          IsInvertibleArrow C (c τ)) ∧
        ∀ {τ τ' : T} (s : S τ τ'), ∃ u : (P.homSpace (t τ) (t τ')).Obj,
          IsCommutingSquare A (objMap (homSpaceMap α (t τ) (t τ')) u) (a τ') (a τ)
              (Fm s).1 ∧
            IsCommutingSquare B (objMap (homSpaceMap β (t τ) (t τ')) u) (b τ') (b τ)
                (Fm s).2.1 ∧
              IsCommutingSquare C (objMap (homSpaceMap γ (t τ) (t τ')) u) (c τ') (c τ)
                (Fm s).2.2 := by
  obtain ⟨p⟩ := nonempty_obj_of_isTerminal P hP
  have hom : ∀ {X : NUpleSimplicialSpace.{u} (m + 1)}
      (_ : ∀ K, Nonempty (IsTerminal (X.obj K))) (x y : X.Obj), Nonempty (X.homSpace x y).Obj :=
    fun hX x y => nonempty_obj_of_isTerminal _ (nonempty_isTerminal_homSpace_obj _ hX x y)
  refine ⟨fun _ => p, fun τ => (hom hA _ _).some, fun τ => (hom hB _ _).some,
    fun τ => (hom hC _ _).some, fun τ => ⟨isInvertibleArrow_of_isTerminal A hA _,
      isInvertibleArrow_of_isTerminal B hB _, isInvertibleArrow_of_isTerminal C hC _⟩,
    fun s => ⟨(hom hP _ _).some, isCommutingSquare_of_isTerminal A hA _ _ _ _,
      isCommutingSquare_of_isTerminal B hB _ _ _ _,
      isCommutingSquare_of_isTerminal C hC _ _ _ _⟩⟩

/-- If every level of an (n+1)-uple simplicial space is terminal, its homotopy category has
one object up to equality. -/
theorem hoCat.subsingleton_of_isTerminal (X : NUpleSimplicialSpace.{u} (n + 1))
    (hX : ∀ K, Nonempty (IsTerminal (X.obj K))) : Subsingleton (hoCat X) := by
  obtain ⟨h0⟩ := hX (op (zeroIndex (n + 1)))
  have := subsingleton_vertices_of_isTerminal h0
  exact hoCat.mk_bijective.2.subsingleton

/-- If every level of an (n+1)-uple simplicial space is terminal, its homotopy category has
at most one morphism between two objects. -/
theorem hoCat.subsingleton_hom_of_isTerminal (X : NUpleSimplicialSpace.{u} (n + 1))
    (hX : ∀ K, Nonempty (IsTerminal (X.obj K))) (p q : hoCat X) : Subsingleton (p ⟶ q) := by
  obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
  obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
  have h : ∀ {x y : X.Obj} (f : hoCat.mk x ⟶ hoCat.mk y) (e : x = y),
      f = eqToHom (congrArg hoCat.mk e) := by
    obtain ⟨h0⟩ := hX (op (zeroIndex (n + 1)))
    have := subsingleton_vertices_of_isTerminal h0
    intro x y f
    induction f using hoCat.hom_induction with
    | id x => exact fun _ => rfl
    | comp f a ih =>
      intro e
      rename_i x y z
      obtain rfl : x = y := Subsingleton.elim _ _
      obtain rfl : x = z := e
      rw [ih rfl, hoCat.homMk_eq_of_isEquivalentObj (isEquivalentObj_of_isTerminal _
        (nonempty_isTerminal_homSpace_obj X hX x x) a (X.idHom x)), hoCat.homMk_idHom]
      exact Category.comp_id _
  obtain ⟨h0⟩ := hX (op (zeroIndex (n + 1)))
  have := subsingleton_vertices_of_isTerminal h0
  exact ⟨fun f g => (h f (Subsingleton.elim _ _)).trans (h g (Subsingleton.elim _ _)).symm⟩

end HigherCat
