import Canon.HigherCat.PointedEvaluation
import Canon.Lemmas.HigherCat.Pointed
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.HigherCat.CoherentYoneda
import Canon.Lemmas.HigherCat.PointedPair
import Canon.HigherCat.KMonoidal

/-!
# Sources with empty base

When the base of a source is empty, pointed maps out of it are all maps. So evaluation of pointed
maps at a corepresenting point is a weak homotopy equivalence. The example is the point, lifted to
an arbitrary universe.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

namespace EmptyBase

variable {N : ℕ}

/-- When the base of the source is empty, the space of pointed maps is the space of all maps, so
evaluation is a weak homotopy equivalence as soon as evaluation of all maps is one. -/
theorem isWeakEquivalence_evalAt_of_isEmpty {A₀ A : NUpleSimplicialSpace.{u} N}
    (hA₀ : ∀ m l, IsEmpty ((A₀.obj m).obj l)) (j : A₀ ⟶ A) (C : NUpleSimplicialSpace.{u} N)
    (x : C.Obj) (K : (Fin N → SimplexCategory)ᵒᵖ) (a : A.obj K _⦋0⦌)
    (h : IsWeakEquivalence (coherentNat.evalAt (F := A) (G := C) K a)) :
    IsWeakEquivalence (pointedMapSpace.evalAt j C x K a) := by
  have hext : ∀ {K' : SSet.{u}} (φ ψ : K' ⟶ coherentNat A₀ C), φ = ψ := by
    intro K' φ ψ
    ext Δ y
    refine Subtype.ext ?_
    funext n σ
    ext m ⟨p, _⟩
    exact (hA₀ _ _).elim p
  have hB : HasConstantPaths (coherentNat A₀ C) := fun K Φ => hext _ _
  let f := coherentNat.precomp j C
  let g : Δ[0] ⟶ coherentNat A₀ C := SSet.const (coherentNat.ofNatTrans (A₀.constAt x))
  have w : 𝟙 (coherentNat A C) ≫ f =
      SSet.stdSimplex.isTerminalObj₀.from (coherentNat A C) ≫ g := hext _ _
  have hiso : IsIso (Limits.pullback.lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) w) := by
    refine ⟨Limits.pullback.fst f g, Limits.pullback.lift_fst _ _ _, ?_⟩
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Limits.pullback.lift_fst, Category.comp_id, Category.id_comp]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have h1 : IsWeakEquivalence (hoPullback.lift w) :=
    (hB.isWeakEquivalence_hoPullback_lift_iff f g w).2 (isWeakEquivalence_of_isIso _)
  have h2 : IsWeakEquivalence (pointedMapSpace.forget j C x) := by
    refine IsWeakEquivalence.of_comp_left h1 ?_
    have e : hoPullback.lift w ≫ pointedMapSpace.forget j C x = 𝟙 _ := hoPullback.lift_fst w
    rw [e]
    exact isWeakEquivalence_id _
  exact h2.comp h


/-- The one-point multi-simplicial set. -/
abbrev pointPresheaf (N : ℕ) : (Fin N → SimplexCategory)ᵒᵖ ⥤ Type u :=
  (Functor.const _).obj PUnit

/-- The one-point higher category. -/
abbrev pointSpace (N : ℕ) : NUpleSimplicialSpace.{0} N :=
  NUpleSimplicialSpace.const N (discrete.obj PUnit)

/-- The base with no simplices. -/
abbrev noBase (N : ℕ) : NUpleSimplicialSpace.{0} N :=
  NUpleSimplicialSpace.const N (discrete.obj PEmpty)

/-- The map from the empty base to a space. -/
def fromNoBase {N : ℕ} (A : NUpleSimplicialSpace.{0} N) : noBase N ⟶ A where
  app m := { app := fun l => TypeCat.ofHom fun e : PEmpty => e.elim
             naturality := fun l l' f => by ext e; exact (e : PEmpty).elim }
  naturality m m' f := by ext l e; exact (e : PEmpty).elim

/-- The identity of `(0, …, 0)` is a universal element of the lifted one-point set. -/
def pointUniversalElement (N : ℕ) :
    UniversalElement (pointPresheaf.{0} N ⋙ uliftFunctor.{u, 0}) (op (cellIndex N 0)) where
  elt := ULift.up PUnit.unit
  arrow {m} _ := (show m.unop ⟶ cellIndex N 0 from fun i =>
    (SimplexCategory.const (m.unop i) ⦋0⦌ 0 : m.unop i ⟶ cellIndex N 0 i)).op
  map_arrow _ := rfl
  arrow_map f := congrArg Quiver.Hom.op (funext fun i =>
    SimplexCategory.eq_const_to_zero (f.unop i : _ ⟶ ⦋0⦌) |>.symm)

/-- The universal half for a source with empty base that is corepresented by the chosen point:
evaluation is a weak homotopy equivalence onto the level of the point, for every target. -/
theorem isWeakEquivalence_evalAt_fromNoBase {P : (Fin N → SimplexCategory)ᵒᵖ ⥤ Type}
    {c : (Fin N → SimplexCategory)ᵒᵖ} (e : P.obj c)
    (w : UniversalElement (P ⋙ uliftFunctor.{u, 0}) c) (he : w.elt = ULift.up e)
    (X : NUpleSimplicialSpace.{u} N) (x : X.Obj) :
    IsWeakEquivalence (pointedMapSpace.evalAt
      (Functor.whiskerRight (fromNoBase (P ⋙ SimplicialObject.const Type))
        SSet.uliftFunctor.{u, 0}) X x c (ULift.up e)) := by
  refine isWeakEquivalence_evalAt_of_isEmpty (fun m l => ⟨fun p => (p : ULift.{u} PEmpty.{1}).down.elim⟩) _ X x c _ ?_
  have h := w.isWeakEquivalence_evalAt X
  rw [he] at h
  exact h

end EmptyBase

end HigherCat
