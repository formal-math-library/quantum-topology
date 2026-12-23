import Canon.Lemmas.InfinityCat.Descent.CofaceChains
import Canon.Lemmas.InfinityCat.Descent.TransportCartesian
import Canon.Lemmas.InfinityCat.Descent.TransportComposite

/-!
# Pasting right adjointable squares of first and last cofaces

If the squares of bottom cofaces of a coCartesian fibration over the augmented simplex category
are right adjointable, then transport along `[-1] ⟶ [n]` and along `[0] ⟶ [n + 1]`, `0 ↦ n + 1`,
has a right adjoint, and the squares that the last cofaces form with these maps preserve cartesian
arrows (compare Lurie, *Higher algebra*, proof of Corollary 4.7.5.3).

## Main results

* `InfinityCat.AugDelta.exists_rightAdjoint_fromPoint`,
  `InfinityCat.AugDelta.exists_rightAdjoint_toLast`: the right adjoints.
* `InfinityCat.AugDelta.preservesCartesianAlong_fromPoint`: the pasted squares.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory

namespace InfinityCat

attribute [local instance] TwoCells.homCategoryQCat

namespace Transport

variable {P : Type u} [Category.{v} P] {X : SSet.{max u v}} {p : X ⟶ nerve P} [InnerFibration p]
  {a b c : P} {f : a ⟶ b} {g : b ⟶ c}

/-- Composites of morphisms whose transports have right adjoints have such transports. -/
theorem exists_rightAdjoint_comp (hp : IsCoCartesianFibration p)
    (hf : ∃ (t : Transport p f) (R : fibreQCat p b ⟶ fibreQCat p a),
      Nonempty (Bicategory.Adjunction t.functor R))
    (hg : ∃ (t : Transport p g) (R : fibreQCat p c ⟶ fibreQCat p b),
      Nonempty (Bicategory.Adjunction t.functor R)) :
    ∃ (t : Transport p (f ≫ g)) (R : fibreQCat p c ⟶ fibreQCat p a),
      Nonempty (Bicategory.Adjunction t.functor R) := by
  obtain ⟨t, R, ⟨adj⟩⟩ := hf
  obtain ⟨s, R', ⟨adj'⟩⟩ := hg
  obtain ⟨w⟩ := exists_transport hp (f ≫ g)
  obtain ⟨i⟩ := nonempty_iso_comp hp t s w
  exact ⟨w, R' ≫ R, (adj.comp adj').nonempty_of_isoLeft i⟩

end Transport

namespace AugDelta

variable {X : SSet.{u}} {p : X ⟶ nerve AugDelta.{u}} [InnerFibration p]
  (h : ∀ ⦃m n : AugDelta.{u}⦄ (α : m ⟶ n),
    IsRightAdjointableAlong p (bottomCoface m) α (bottomShift.map α) (bottomCoface n))
include h

/-- The first cofaces have transports with right adjoints. -/
theorem exists_rightAdjoint_δ_zero (n : ℕ) :
    ∃ (t : Transport p (ofHom.{u} (SimplexCategory.δ (0 : Fin (n + 2)))))
      (R : fibreQCat p (ofLen (n + 1)) ⟶ fibreQCat p (ofLen n)),
        Nonempty (Bicategory.Adjunction t.functor R) := by
  obtain ⟨G, -, -, -, -, -, R, -, adj, -, -⟩ :=
    square_of_forall (Q := fun f u v g => IsRightAdjointableAlong p f u v g) h n
  exact ⟨G, R, ⟨adj⟩⟩

/-- Transport along `[-1] ⟶ [n]` has a right adjoint. -/
theorem exists_rightAdjoint_fromPoint (hp : IsCoCartesianFibration p) (n : ℕ) :
    ∃ (t : Transport p (fromPoint n)) (R : fibreQCat p (ofLen n) ⟶ fibreQCat p point),
      Nonempty (Bicategory.Adjunction t.functor R) := by
  induction n with
  | zero =>
    obtain ⟨G, -, -, -, -, -, R, -, adj, -, -⟩ :=
      firstSquare_of_forall (Q := fun f u v g => IsRightAdjointableAlong p f u v g) h
    rw [show fromPoint 0 = bottomCoface point.{u} from point_hom_ext _ _]
    exact ⟨G, R, ⟨adj⟩⟩
  | succ n ih =>
    rw [show fromPoint (n + 1) =
      fromPoint.{u} n ≫ ofHom (SimplexCategory.δ (0 : Fin (n + 2))) from point_hom_ext _ _]
    exact Transport.exists_rightAdjoint_comp hp ih (exists_rightAdjoint_δ_zero h n)

/-- Transport along `[0] ⟶ [n + 1]`, `0 ↦ n + 1`, has a right adjoint. -/
theorem exists_rightAdjoint_toLast (hp : IsCoCartesianFibration p) (n : ℕ) :
    ∃ (t : Transport p (toLast n)) (R : fibreQCat p (ofLen (n + 1)) ⟶ fibreQCat p (ofLen 0)),
      Nonempty (Bicategory.Adjunction t.functor R) := by
  induction n with
  | zero =>
    rw [toLast_zero]
    exact exists_rightAdjoint_δ_zero h 0
  | succ n ih =>
    rw [← toLast_comp]
    exact Transport.exists_rightAdjoint_comp hp ih (exists_rightAdjoint_δ_zero h (n + 1))

/-- **The pasted squares.**  The square on `[-1] ⟶ [n]`, `[-1] ⟶ [0]`, the last coface and
`0 ↦ n + 1` preserves cartesian arrows. -/
theorem preservesCartesianAlong_fromPoint (hp : IsCoCartesianFibration p) (n : ℕ) :
    (indexFunctor p).PreservesCartesianAlong (fromPoint n) (fromPoint 0)
      (ofHom (SimplexCategory.δ (Fin.last (n + 1)))) (toLast n) := by
  induction n with
  | zero =>
    rw [toLast_zero, show fromPoint 0 = bottomCoface point.{u} from point_hom_ext _ _]
    exact (firstSquare_of_forall (Q := fun f u v g => IsRightAdjointableAlong p f u v g)
      h).preservesCartesianAlong
  | succ n ih =>
    obtain ⟨t, R, ⟨adj⟩⟩ := exists_rightAdjoint_fromPoint h hp n
    obtain ⟨s, R', ⟨adj'⟩⟩ := exists_rightAdjoint_δ_zero h n
    have key := ih.comp (hasCocartesianLifts_indexFunctor p hp) (t.hasCartesianAlong adj)
      (s.hasCartesianAlong adj') (point_hom_ext _ _) (δ_zero_comp_δ_last n)
      (square_of_forall (Q := fun f u v g => IsRightAdjointableAlong p f u v g) h
        n).preservesCartesianAlong
    rw [toLast_comp] at key
    rwa [show fromPoint (n + 1) =
      fromPoint.{u} n ≫ ofHom (SimplexCategory.δ (0 : Fin (n + 2))) from point_hom_ext _ _]

end AugDelta

end InfinityCat
