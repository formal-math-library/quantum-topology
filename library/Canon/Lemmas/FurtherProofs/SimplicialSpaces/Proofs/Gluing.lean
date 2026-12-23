/-
Values at finite sets that glue: extending maps by a fixed set gives homotopy fibre products, and
the disjoint unions of the simplicial index with the set realise to the value at the set.
-/
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.FurtherProofs.SimplicialSpaces.DisjointUnion
import Canon.Lemmas.FurtherProofs.SimplicialSpaces.HomotopyGluing
import Canon.Lemmas.FurtherProofs.SimplicialSpaces.Proofs.Cartesian

/-!
# Values at finite sets that glue

Let `A` be a functor from finite sets with all maps to simplicial sets whose values at sets with one
common element glue up to homotopy. The simplicial space `m ↦ A (m ⊔ S)` maps to `m ↦ A m`, and this
map is cartesian. It realises to `A S`, because the index moves to an element of `S`.

## Main results

* `FurtherProofs.FiniteSets.GluesUpToHomotopy.isHomotopyPullback_vertexToDiag`: the value at a
  point and `S` is the homotopy fibre product of the value at the point and the realisation of
  `m ↦ A (m ⊔ S)`;
* `FurtherProofs.FiniteSets.isWeakEquivalence_restrictSecond`: this realisation is `A S`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat
open CobordismSingularities.Pullback
open CobordismProgram.Bisimplicial (diag vertexToDiag)

namespace FurtherProofs.FiniteSets

variable {A : FiniteSetsᵒᵖ ⥤ SSet.{u}}

/-- Extending maps by one element gives homotopy fibre products. -/
theorem GluesUpToHomotopy.isHomotopyPullback_zero (hA : GluesUpToHomotopy A) {S T : FiniteSets}
    (f : S ⟶ T) :
    IsHomotopyPullback (A.map (extend ⟨0⟩ f).op) (A.map (first T ⟨0⟩).op) (A.map (first S ⟨0⟩).op)
      (A.map f.op) := by
  have key : ∀ (S : FiniteSets) (i : Fin (S.last + 1)), IsHomotopyPullback
      (A.map (show (⟨1⟩ : FiniteSets) ⟶ S.join ⟨0⟩ from
        ![first S ⟨0⟩ i, second S ⟨0⟩ (0 : Fin 1)]).op)
      (A.map (first S ⟨0⟩).op) (A.map (point (S := ⟨1⟩) 0).op) (A.map (point i).op) := fun S i =>
    (isHomotopyPullback_flip_iff _ _ _ _).1 (hA S.last i)
  refine (isHomotopyPullback_paste_iff (key S 0) ?_).2 ?_
  · rw [← A.map_comp, ← A.map_comp]
    exact congrArg (fun g => A.map (Quiver.Hom.op g)) (funext fun i => desc_first _ _ i)
  · convert key T (f 0) using 1
    · rw [← A.map_comp]
      refine congrArg (fun g => A.map (Quiver.Hom.op g)) (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
      · exact extend_first (T := ⟨0⟩) f (0 : Fin (S.last + 1))
      · exact extend_second (T := ⟨0⟩) f (0 : Fin 1)
    · rw [← A.map_comp]
      rfl

/-- Extending maps by a fixed set gives homotopy fibre products. -/
theorem GluesUpToHomotopy.isHomotopyPullback (hA : GluesUpToHomotopy A) {S T : FiniteSets}
    (f : S ⟶ T) (R : FiniteSets) :
    IsHomotopyPullback (A.map (extend R f).op) (A.map (first T R).op) (A.map (first S R).op)
      (A.map f.op) := by
  obtain ⟨n⟩ := R
  induction n with
  | zero => exact hA.isHomotopyPullback_zero f
  | succ n ih =>
    have h₁ := (isHomotopyPullback_flip_iff _ _ _ _).1 (hA.isHomotopyPullback_zero (extend ⟨n⟩ f))
    have h := (isHomotopyPullback_flip_iff _ _ _ _).1 ((isHomotopyPullback_paste_iff
      ((isHomotopyPullback_flip_iff _ _ _ _).1 ih) h₁.w).1 h₁)
    have e : extend ⟨n + 1⟩ f = (show S.join ⟨n + 1⟩ ⟶ T.join ⟨n + 1⟩ from
      extend ⟨0⟩ (extend ⟨n⟩ f)) := by
      refine join_hom_ext (fun i => ?_) fun i => ?_
      · exact (extend_first f i).trans (((extend_first (T := ⟨0⟩) _ (first S ⟨n⟩ i)).trans
          (congrArg (first _ ⟨0⟩) (extend_first f i))).symm)
      · refine (extend_second f i).trans ?_
        induction i using Fin.lastCases with
        | last =>
          have hl : ∀ X : FiniteSets, second X ⟨n + 1⟩ (Fin.last (n + 1)) =
              second (X.join ⟨n⟩) ⟨0⟩ (0 : Fin 1) := fun X => Fin.ext (by
            change X.last + 1 + (n + 1) = X.last + (n + 1) + 1 + 0
            omega)
          exact (hl T).trans ((congrArg (extend ⟨0⟩ (extend ⟨n⟩ f)) (hl S)).trans
            (extend_second (T := ⟨0⟩) (extend ⟨n⟩ f) (0 : Fin 1))).symm
        | cast i => exact ((extend_first (T := ⟨0⟩) _ (second S ⟨n⟩ i)).trans
            (congrArg (first _ ⟨0⟩) (extend_second f i))).symm
    have e' : ∀ X : FiniteSets, A.map (first X ⟨n + 1⟩).op =
      A.map (first (X.join ⟨n⟩) ⟨0⟩).op ≫ A.map (first X ⟨n⟩).op := fun X =>
      A.map_comp (first (X.join ⟨n⟩) ⟨0⟩).op (first X ⟨n⟩).op
    rw [e, e', e']
    exact h

variable (A) (S : FiniteSets)

/-- The restriction of the values at disjoint unions to the simplicial index. -/
def restrictFirst : (joinFunctor S).op ⋙ A ⟶ ofSimplex.op ⋙ A where
  app m := A.map (first (ofSimplex.obj m.unop) S).op
  naturality m m' θ := by
    change A.map (extend S (ofSimplex.map θ.unop)).op ≫ A.map (first _ S).op =
      A.map (first _ S).op ≫ A.map (ofSimplex.map θ.unop).op
    rw [← A.map_comp, ← A.map_comp]
    exact congrArg (fun g => A.map (Quiver.Hom.op g)) (funext fun i => extend_first _ i)

variable {A} in
/-- The values at a point and `S` as a homotopy fibre product. -/
theorem GluesUpToHomotopy.isHomotopyPullback_vertexToDiag (hA : GluesUpToHomotopy A) :
    IsHomotopyPullback (vertexToDiag ((joinFunctor S).op ⋙ A)) (A.map (first ⟨0⟩ S).op)
      (diag.map (restrictFirst A S)) (ofPoint A) := by
  have e : vertexToDiag (ofSimplex.op ⋙ A) = ofPoint A := by
    ext m x
    exact congrArg (fun g => (A.map (Quiver.Hom.op g)).app m x)
      (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)
  rw [← e]
  exact CobordismProgram.Bisimplicial.isHomotopyPullback_vertexToDiag (restrictFirst A S) fun θ =>
    hA.isHomotopyPullback (ofSimplex.map θ.unop) S

/-- The restriction of the values at disjoint unions to the fixed set. -/
def restrictSecond : diag.obj ((joinFunctor S).op ⋙ A) ⟶ A.obj (op S) where
  app m := ↾fun x => (A.map (second (ofSimplex.obj m.unop) S).op).app m x
  naturality m m' θ := by
    ext x
    refine (NatTrans.naturality_apply (A.map _) θ _).trans (congrArg ((A.obj _).map θ) ?_)
    refine (map_map_apply A _ (extend S (ofSimplex.map θ.unop)) m x).trans ?_
    rw [second_comp_extend]
    rfl

/-- A simplex of values at `S` restricted to disjoint unions, with the index sent to `0`. -/
def collapse : A.obj (op S) ⟶ diag.obj ((joinFunctor S).op ⋙ A) where
  app m := ↾fun x => (A.map (desc (toZero (ofSimplex.obj m.unop) ≫ point 0) (𝟙 S)).op).app m x
  naturality m m' θ := by
    ext x
    refine (NatTrans.naturality_apply (A.map _) θ _).trans (congrArg ((A.obj _).map θ) ?_)
    refine .trans ?_ (map_map_apply A (extend S (ofSimplex.map θ.unop)) _ m x).symm
    rw [extend_comp_desc]
    rfl

/-- The map of a disjoint union that moves the index to `0` where `t` is one. -/
def push {m : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj m) :
    (ofSimplex.obj m.unop).join S ⟶ (ofSimplex.obj m.unop).join S :=
  desc (fun i => if SSet.stdSimplex.asOrderHom t i = 0 then first _ S i else second _ S 0)
    (second _ S)

/-- Moving the index is natural. -/
theorem push_naturality {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m') (t : (Δ[1] : SSet.{u}).obj m) :
    push S ((Δ[1] : SSet.{u}).map θ t) ≫ extend S (ofSimplex.map θ.unop) =
      extend S (ofSimplex.map θ.unop) ≫ push S t := by
  rw [push, desc_comp, push, extend_comp_desc, second_comp_extend]
  refine congrArg (fun f => desc f _) (funext fun i => ?_)
  refine (apply_ite (extend S (ofSimplex.map θ.unop)) _ _ _).trans ?_
  rw [extend_first, extend_second]
  rfl

/-- The restriction to the fixed set is a homotopy equivalence. -/
theorem isWeakEquivalence_restrictSecond : IsWeakEquivalence (restrictSecond A S) := by
  refine isWeakEquivalence_of_homotopyInverse _ (collapse A S)
    (HomotopyClass.mk_eq_of_homotopy (InfinityCat.homotopyMk ?_ ?_ ?_)).symm ?_
  · exact
      { app := fun m => ↾fun z => (A.map (push S z.2).op).app m z.1
        naturality := fun m m' θ => by
          ext ⟨x, t⟩
          refine (NatTrans.naturality_apply (A.map _) θ _).trans (congrArg ((A.obj _).map θ) ?_)
          exact (map_map_apply A _ _ m x).trans
            ((congrArg (fun g => (A.map (Quiver.Hom.op g)).app m x) (push_naturality S θ t)).trans
              (map_map_apply A _ _ m x).symm) }
  · ext m x
    refine (congrArg (fun g => (A.map (Quiver.Hom.op g)).app m x) ?_).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (A.map_id _) m) x)
    exact join_hom_ext (fun i => (desc_first _ _ i).trans (if_pos rfl)) fun i => desc_second _ _ i
  · ext m x
    refine .trans ?_ (map_map_apply A _ _ m x).symm
    refine congrArg (fun g => (A.map (Quiver.Hom.op g)).app m x)
      (.trans ?_ (desc_comp (toZero _ ≫ point 0) (𝟙 S) (second _ S)).symm)
    exact congrArg (fun f => desc f _) (funext fun i => if_neg (show ¬(1 : Fin 2) = 0 by decide))
  · refine congrArg HomotopyClass.mk ?_
    ext m x
    refine (map_map_apply A _ _ m x).trans ((congrArg (fun g => (A.map (Quiver.Hom.op g)).app m x)
      (funext fun i => desc_second _ _ i)).trans ?_)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (A.map_id _) m) x

end FurtherProofs.FiniteSets
