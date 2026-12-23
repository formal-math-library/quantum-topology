/-
A symmetric monoidal 3-fold Segal space with a 3-endomorphism of the unit other than the
identity.
-/
import Canon.Lemmas.HigherCat.BarGammaMonoidal
import Canon.Lemmas.HigherCat.ClosedValueBar
import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Canon.Lemmas.HigherFusion.GappedBoundary.CellSeparation

/-!
# Endomorphisms of the identities of the unit in a bar construction

* `HigherFusion.BarLoops.exists_ne_id`: some symmetric monoidal 3-fold Segal space, the bar
  construction of the natural numbers, has an endomorphism of the identity of the identity of the
  unit other than the identity.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion.BarLoops

/-- The threefold looping at `x` consists of the endomorphisms of the identity of the identity
of `x`. -/
theorem iteratedLooping_three (X : NUpleSimplicialSpace.{0} 3) (x : X.Obj) :
    iteratedLooping 3 (n := 0) X x =
      ((X.homSpace x x).homSpace (X.idHom x) (X.idHom x)).homSpace
        ((X.homSpace x x).idHom (X.idHom x)) ((X.homSpace x x).idHom (X.idHom x)) :=
  rfl

/-- Points in two path components stay so in an equal space. -/
theorem π₀_ne_cast {T T' : NUpleSimplicialSpace.{0} 0} (h : T = T') {a b : T.Obj}
    (hab : SSet.π₀.mk a ≠ SSet.π₀.mk b) :
    SSet.π₀.mk (cast (congrArg NUpleSimplicialSpace.Obj h) a) ≠
      SSet.π₀.mk (cast (congrArg NUpleSimplicialSpace.Obj h) b) := by
  subst h
  exact hab

/-- Loops in two path components give an endomorphism of the identity of the identity other than
the identity. -/
theorem exists_ne_id_of_loops (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3)
    (hD : IsSymmetricMonoidal D) (x : (D.obj (1 : ℕ)).Obj)
    {ℓ ℓ' : (iteratedLooping 3 (n := 0) (D.obj (1 : ℕ)) x).Obj}
    (h : SSet.π₀.mk ℓ ≠ SSet.π₀.mk ℓ') :
    ∃ η : hoCat.mk (((D.obj (1 : ℕ)).homSpace x x).idHom ((D.obj (1 : ℕ)).idHom x)) ⟶
        hoCat.mk (((D.obj (1 : ℕ)).homSpace x x).idHom ((D.obj (1 : ℕ)).idHom x)),
      η ≠ 𝟙 _ := by
  by_contra hcon
  push Not at hcon
  have key : ∀ a b : ((((D.obj (1 : ℕ)).homSpace x x).homSpace ((D.obj (1 : ℕ)).idHom x)
      ((D.obj (1 : ℕ)).idHom x)).homSpace
        (((D.obj (1 : ℕ)).homSpace x x).idHom ((D.obj (1 : ℕ)).idHom x))
        (((D.obj (1 : ℕ)).homSpace x x).idHom ((D.obj (1 : ℕ)).idHom x))).Obj,
      SSet.π₀.mk a = SSet.π₀.mk b := fun a b =>
    hoCat.π₀_mk_eq_of_homMk_eq (CellSeparation.isSegalSpace_zeroSlice
      (((hD.1 (1 : ℕ)).homSpace x x).homSpace _ _))
      ((hcon (hoCat.homMk a)).trans (hcon (hoCat.homMk b)).symm)
  exact π₀_ne_cast (iteratedLooping_three (D.obj (1 : ℕ)) x) h (key _ _)

/-- Some symmetric monoidal 3-fold Segal space has an endomorphism of the identity of the
identity of the unit other than the identity. -/
theorem exists_ne_id :
    ∃ (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) (_ : IsSymmetricMonoidal D)
      (e : (D.obj (0 : ℕ)).Obj) (x : (D.obj (1 : ℕ)).Obj)
      (_ : objMap (D.map (SegalGamma.unitHom (1 : ℕ))) e = x)
      (η : hoCat.mk (((D.obj (1 : ℕ)).homSpace x x).idHom ((D.obj (1 : ℕ)).idHom x)) ⟶
        hoCat.mk (((D.obj (1 : ℕ)).homSpace x x).idHom ((D.obj (1 : ℕ)).idHom x))),
      η ≠ 𝟙 _ := by
  have hS := isSymmetricMonoidal_barGamma (k := 0 + 3) ℕ
  obtain ⟨p, -⟩ := (hS.isWeakEquivalence_toUnit_obj_zero (op (zeroIndex _))).bijective_mapπ₀.2
    (SSet.π₀.mk (PUnit.unit : (MonoidalCategoryStruct.tensorUnit SSet.{0}) _⦋0⦌))
  obtain ⟨e, -⟩ := SSet.π₀.mk_surjective p
  obtain ⟨ℓ, hℓ⟩ := barGamma.exists_closedScalar_ofLoop_eq 3 ℕ e 1
  obtain ⟨ℓ', hℓ'⟩ := barGamma.exists_closedScalar_ofLoop_eq 3 ℕ e 0
  have h : SSet.π₀.mk ℓ ≠ SSet.π₀.mk ℓ' := fun h => by
    rw [barGamma.π₀_mk_loop_eq_iff, hℓ, hℓ'] at h
    exact one_ne_zero h
  exact ⟨_, hS, e, _, rfl, exists_ne_id_of_loops _ hS _ h⟩

end HigherFusion.BarLoops
