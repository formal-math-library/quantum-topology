import Canon.Lemmas.HigherCat.BarComplete
import Canon.Lemmas.HigherCat.BarGammaMonoidal
import Canon.Lemmas.HigherFusion.GappedBoundary.BarNonzero
import Canon.Lemmas.PrTensor.UnitValue

/-!
# Scalars and the theory constant at the unit

In a target with three directions the value at a closed curve of the theory constant at the unit is
the identity of the identity of the unit.  It is a nonzero 2-morphism as soon as it has an
endomorphism other than the identity, a scalar besides one.  The threefold delooping of a
commutative monoid, a symmetric monoidal target, has the elements of the monoid as scalars.

## Main results

* `FurtherNotions.UnitScalar.isNonzeroTwoMorphism_unitCell`: a scalar besides one makes the value
  nonzero.
* `FurtherNotions.UnitScalar.isNonzeroTwoMorphism_deloopedMonoid_iff`,
  `FurtherNotions.UnitScalar.nontrivial_of_isNonzeroThreeMorphism`: the nonzero morphisms of the
  delooping of a monoid.
-/

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace TensorCat TensorCat.TCPresentation
open HigherFusion HigherFusion.BarNonzero

noncomputable section

namespace FurtherNotions.UnitScalar

/-! ### Any target -/

/-- The identity of the identity of `x`, as a cell, is the degenerate cell on `x`. -/
theorem objMap_doubleArrowMap_idHom (X : NUpleSimplicialSpace.{0} 3) (x : X.Obj) :
    objMap (doubleArrowMap X (X.idHom x) (X.idHom x)) ((X.homSpace x x).idHom (X.idHom x)) =
      (X.curry _⦋1⦌).idArrow (X.idArrow x) :=
  (objMap_arrowsOver_idHom (homSpaceArrow X x x) (X.idHom x)).trans
    (congrArg (X.curry _⦋1⦌).idArrow (objMap_homSpaceArrow_idHom X x))

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) (e : (C.obj (0 : ℕ)).Obj)

/-- The unit cell of the level `(1, 1, 0)` is the identity of the identity of the unit. -/
theorem unitCell_two_eq :
    unitCell C e (1 : ℕ) (op (loopIndex 2 (zeroIndex 1))) =
      ((C.obj (1 : ℕ)).curry _⦋1⦌).idArrow ((C.obj (1 : ℕ)).idArrow (gammaBase C e (1 : ℕ))) := by
  have h : objMap ((unitTransFrom C C e).app (1 : ℕ)) (gammaBase C e (1 : ℕ)) =
      gammaBase C e (1 : ℕ) :=
    (unitTransFrom_app_app C C e (1 : ℕ) _ _).trans (unitCell_zeroIndex C e (1 : ℕ))
  rw [← h, ← objMap_idArrow, ← objMap_idArrow]
  exact (unitTransFrom_app_app C C e (1 : ℕ) _ _).symm

/-- The identity 2-morphism of the unit: the identity of its identity. -/
abbrev unitTwo : (twoHom (C.obj (1 : ℕ)) ((C.obj (1 : ℕ)).idHom (gammaBase C e (1 : ℕ)))
    ((C.obj (1 : ℕ)).idHom (gammaBase C e (1 : ℕ)))).Obj :=
  ((C.obj (1 : ℕ)).homSpace _ _).idHom _

/-- The identity 2-morphism of the unit is nonzero when it has an endomorphism besides the
identity. -/
theorem isNonzeroTwoMorphism_unitCell
    (h : ∃ η, ¬ IsEquivalentObj ((twoHom (C.obj (1 : ℕ)) _ _).homSpace _ _) η
      ((twoHom (C.obj (1 : ℕ)) _ _).idHom (unitTwo C e))) :
    IsNonzeroTwoMorphism (C.obj (1 : ℕ))
      (unitCell C e (1 : ℕ) (op (loopIndex 2 (zeroIndex 1)))) := by
  rw [unitCell_two_eq, ← objMap_doubleArrowMap_idHom]
  exact ⟨_, _, _, _, _, isEquivalentObj_self _ _, h⟩

/-! ### Deloopings of monoids -/

variable {A : Type} [AddCommMonoid A] {X Y : NUpleSimplicialSpace.{0} 3}

/-- Labels of the 3-cells pull back along an isomorphism. -/
theorem hasLabels_of_isIso (φ : X ⟶ Y) [IsIso φ]
    {L : (((Y.curry _⦋1⦌).curry _⦋1⦌).curry _⦋1⦌).Obj → A} (hL : HasLabels Y L) :
    HasLabels X fun p => L (objMap ((curryMap ((curryMap ((curryMap φ).app
      (op ⦋1⦌))).app (op ⦋1⦌))).app (op ⦋1⦌)) p) := by
  let ψ := (curryMap ((curryMap φ).app (op ⦋1⦌))).app (op ⦋1⦌)
  have h2 : ∀ k, IsIso ((curryMap ψ).app k) := fun k => by
    have : ∀ J, IsIso (((curryMap ψ).app k).app J) := fun J => inferInstanceAs (IsIso (φ.app _))
    exact NatIso.isIso_of_isIso_app _
  have hb : ∀ k, Function.Bijective (objMap ((curryMap ψ).app k)) := fun k => bijective_objMap _
  have hδ : ∀ (i : Fin 3) (τ : (((X.curry _⦋1⦌).curry _⦋1⦌).curry _⦋2⦌).Obj),
      objMap ((curryMap ψ).app (op ⦋1⦌)) (objMap (((X.curry _⦋1⦌).curry _⦋1⦌).curry.δ i) τ) =
        objMap (((Y.curry _⦋1⦌).curry _⦋1⦌).curry.δ i) (objMap ((curryMap ψ).app (op ⦋2⦌)) τ) :=
    fun i τ => congrArg (fun ψ => objMap ψ τ) ((curryMap ψ).naturality (SimplexCategory.δ i).op)
  refine ⟨fun m i h l => ?_, hL.bijective.comp (hb _), fun u v h => (hb _).1 ?_, fun τ => ?_,
    fun c d => ?_⟩
  · exact @Equiv.subsingleton _ _ ((asIso (φ.app (op m))).app l).toEquiv (hL.point m i h l)
  · exact hL.eq_of_equiv _ _ (isEquivalentObj_objMap _ h)
  · exact (congrArg L (hδ 1 τ)).trans ((hL.add _).trans
      (congrArg₂ (· + ·) (congrArg L (hδ 2 τ)).symm (congrArg L (hδ 0 τ)).symm))
  · obtain ⟨τ, h1, h0⟩ := hL.triangle c d
    obtain ⟨τ, rfl⟩ := (hb (op ⦋2⦌)).2 τ
    exact ⟨τ, (congrArg L (hδ 2 τ)).trans h1, (congrArg L (hδ 0 τ)).trans h0⟩

variable (A) in
/-- The threefold delooping of a commutative monoid, as a symmetric monoidal target. -/
abbrev deloopedMonoid : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3 :=
  (barGamma 3).obj (AddCommMonCat.of A)

/-- In the threefold delooping of a monoid the only 2-morphism is nonzero exactly when the monoid
is nontrivial. -/
theorem isNonzeroTwoMorphism_deloopedMonoid_iff
    (p : ((((deloopedMonoid A).obj (1 : ℕ)).curry _⦋1⦌).curry _⦋1⦌).Obj) :
    IsNonzeroTwoMorphism ((deloopedMonoid A).obj (1 : ℕ)) p ↔ Nontrivial A :=
  ((hasLabels_of_isIso (barGammaObjIso A 1).hom hasLabels_bar).isNonzeroTwoMorphism_iff
    (fun _ => 0) p).trans ⟨fun _ => (Equiv.funUnique (Fin 1) A).symm.nontrivial,
      fun _ => (Equiv.funUnique (Fin 1) A).nontrivial⟩

/-- Only the delooping of a nontrivial monoid has a nonzero 3-morphism. -/
theorem nontrivial_of_isNonzeroThreeMorphism
    {p : (((((deloopedMonoid A).obj (1 : ℕ)).curry _⦋1⦌).curry _⦋1⦌).curry _⦋1⦌).Obj}
    (h : IsNonzeroThreeMorphism ((deloopedMonoid A).obj (1 : ℕ)) p) : Nontrivial A := by
  obtain ⟨s, hs⟩ := ((hasLabels_of_isIso (barGammaObjIso A 1).hom
    hasLabels_bar).isNonzeroThreeMorphism_iff (fun _ => 0) p).1 h
  have := nontrivial_of_ne _ _ hs
  exact (Equiv.funUnique (Fin 1) A).symm.nontrivial

/-- The threefold delooping of a commutative monoid without units besides zero is a symmetric
monoidal complete 3-fold Segal space. -/
theorem isSymmetricMonoidalComplete_deloopedMonoid (hA : ∀ x y : A, x + y = 0 → x = 0) :
    IsSymmetricMonoidalComplete (deloopedMonoid A) :=
  ⟨isSymmetricMonoidal_barGamma A, fun m =>
    (bar_isCompleteNFoldSegal (k := 3) (A := Fin m → A) fun _ _ h => funext fun i =>
      hA _ _ (congrFun h i)).of_iso (barGammaObjIso A m).symm⟩

end FurtherNotions.UnitScalar
