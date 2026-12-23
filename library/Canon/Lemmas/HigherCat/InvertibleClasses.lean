/-
The invertible objects of a symmetric monoidal higher category are the units of the commutative
monoid of the classes of its objects.
-/
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.InvertibleObj
import Canon.Lemmas.CobordismGeneral.ClassifyingSpace.GammaSetMonoid
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.CompleteObjects
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.HigherCat.PiComponents

/-!
# Invertible objects as units

The objects of a symmetric monoidal complete n-fold Segal space, up to equivalence, form a
commutative monoid for the monoidal product.  An object is invertible exactly when its class is a
unit of this monoid.

## Main definitions and results

* `HigherCat.bijective_components_π₀`: the path components of a special `Γ`-space are the `Γ`-set of
  a commutative monoid.
* `HigherCat.objectClasses A`: the classes of the objects of the values of `A`.
* `HigherCat.isInvertibleObj_iff_isAddUnit`: the invertible objects are the units.
-/

universe u

open CategoryTheory CobordismGeneral Limits Opposite Simplicial

noncomputable section

namespace HigherCat

open NUpleSimplicialSpace TensorCat

/-- If the Segal maps of a `Γ`-space are weak homotopy equivalences, then those of the `Γ`-set of
its path components are bijective. -/
theorem bijective_components_π₀ {Y : SegalGamma ⥤ SSet.{u}} (hY : ∀ m : ℕ, IsWeakEquivalence
      (Pi.lift fun β : Fin m => Y.map (SegalGamma.segalMorphism m β))) (m : ℕ) :
    Function.Bijective (GammaSetMonoid.components (Y ⋙ SSet.π₀Functor) m) := by
  let F : Fin m → SSet.{u} := fun _ => Y.obj (1 : ℕ)
  let s : Y.obj (m : ℕ) ⟶ ∏ᶜ F := Pi.lift fun β => Y.map (SegalGamma.segalMorphism m β)
  have hs : Function.Bijective (SSet.mapπ₀ s) := (hY m).bijective_mapπ₀
  have hc (x : SSet.π₀ (Y.obj (m : ℕ))) (i : Fin m) :
      GammaSetMonoid.components (Y ⋙ SSet.π₀Functor) m x i =
        SSet.mapπ₀ (Pi.π F i) (SSet.mapπ₀ s x) := by
    rw [← SSet.mapπ₀_comp_apply, Pi.lift_π]
    rfl
  constructor
  · intro x y hxy
    obtain ⟨a, ha⟩ := SSet.π₀.mk_surjective (SSet.mapπ₀ s x)
    obtain ⟨b, hb⟩ := SSet.π₀.mk_surjective (SSet.mapπ₀ s y)
    refine hs.1 (ha.symm.trans (Eq.trans (π₀_mk_eq_of_forall_pi_π fun i => ?_) hb))
    rw [← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk, ha, hb]
    exact (hc x i).symm.trans ((congrFun hxy i).trans (hc y i))
  · intro c
    choose v hv using fun i => SSet.π₀.mk_surjective (c i)
    let t : (∏ᶜ F) _⦋0⦌ := SSet.yonedaEquiv (Pi.lift fun i => SSet.yonedaEquiv.symm (v i))
    have ht (i : Fin m) : (Pi.π F i).app (op ⦋0⦌) t = v i := by
      rw [← SSet.yonedaEquiv_comp, Pi.lift_π]
      exact SSet.yonedaEquiv.apply_symm_apply (v i)
    obtain ⟨x, hx⟩ := hs.2 (SSet.π₀.mk t)
    exact ⟨x, funext fun i => by rw [hc, hx, SSet.mapπ₀_mk, ht, hv]⟩

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- The path components of the spaces of objects of the values of a functor from `Γ` to n-uple
simplicial spaces.  If the values are complete, these are the equivalence classes of objects. -/
abbrev objectClasses (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) : SegalGamma ⥤ Type u :=
  (A ⋙ (evaluation _ _).obj (op (zeroIndex n))) ⋙ SSet.π₀Functor

/-- The class of an object of `A⟨m⟩`. -/
abbrev objectClass {m : SegalGamma} (x : (A.obj m).Obj) : (objectClasses A).obj m :=
  (SSet.π₀.mk x : SSet.π₀ (A.obj m).core)

/-- A class of objects of `A⟨m⟩` is a family of `m` classes of objects of `A⟨1⟩`. -/
theorem bijective_components_objectClasses (hA : IsSymmetricMonoidal A) (m : ℕ) :
    Function.Bijective (GammaSetMonoid.components (objectClasses A) m) :=
  bijective_components_π₀ (fun m => hA.2 m _) m

/-- **An object is invertible if and only if its class is a unit** of the commutative monoid of the
equivalence classes of objects. -/
theorem isInvertibleObj_iff_isAddUnit (hA : IsSymmetricMonoidalComplete A)
    (x : (A.obj (1 : ℕ)).Obj) : IsInvertibleObj A x ↔
      @IsAddUnit ((objectClasses A).obj (1 : ℕ))
        (GammaSetMonoid.addCommMonoid (bijective_components_objectClasses hA.1)).toAddMonoid
        (objectClass x) := by
  have h := bijective_components_objectClasses hA.1
  let _ := GammaSetMonoid.addCommMonoid h
  have hq (a b : (A.obj (1 : ℕ)).Obj) :
      IsEquivalentObj (A.obj (1 : ℕ)) a b ↔ objectClass a = objectClass b :=
    FurtherTheory.FusionLoops.HigherCat.isEquivalentObj_iff_of_isCompleteNFoldSegal (hA.2 _) a b
  have h0 (e : (A.obj (0 : ℕ)).Obj) : objectClass (objMap (A.map unitMorphism) e) = 0 := by
    show (objectClasses A).map SegalGamma.fromZero (objectClass e) = GammaSetMonoid.zero h
    exact congrArg _ ((h 0).1 (funext fun i => i.elim0))
  have h2 (p : (A.obj (2 : ℕ)).Obj) : objectClass (objMap (A.map foldMorphism) p) =
      objectClass (objMap (A.map (SegalGamma.segalMorphism 2 0)) p) +
        objectClass (objMap (A.map (SegalGamma.segalMorphism 2 1)) p) :=
    GammaSetMonoid.map_fold h (objectClass p)
  refine Iff.trans ?_ (isAddUnit_iff_exists_neg (a := objectClass x)).symm
  constructor
  · rintro ⟨y, p, e, hx, hy, he⟩
    rw [hq] at hx hy he
    exact ⟨objectClass y, by rw [← hx, ← hy, ← h2, he, h0]⟩
  · rintro ⟨b, hb⟩
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective b
    obtain ⟨q, hq'⟩ := (h 2).2 ![objectClass x, objectClass y]
    obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective q
    obtain ⟨z, -⟩ := (h 0).2 Fin.elim0
    obtain ⟨e, rfl⟩ := SSet.π₀.mk_surjective z
    have hx : objectClass (objMap (A.map (SegalGamma.segalMorphism 2 0)) p) = objectClass x :=
      congrFun hq' 0
    have hy : objectClass (objMap (A.map (SegalGamma.segalMorphism 2 1)) p) = objectClass y :=
      congrFun hq' 1
    exact ⟨y, p, e, (hq _ _).2 hx, (hq _ _).2 hy,
      (hq _ _).2 (by rw [h2, hx, hy, h0]; exact hb)⟩

end HigherCat

end
