import Canon.HigherFusion.GappedBoundary.CatCPresentation
import Canon.HigherFusion.GappedBoundary.DiscLoop
import Canon.Lemmas.Bordism.Higher.ConstFunctor
import Canon.Lemmas.HigherCat.ArrowsOverPoint
import Canon.Lemmas.HigherCat.BarGamma
import Canon.Lemmas.HigherCat.ConstDiscreteObj
import Canon.Lemmas.HigherCat.GammaMonoidZero
import Canon.Lemmas.HigherCat.IdentityCompletion

/-!
# Functors labelled by whether they kill everything

The symmetric monoidal 2-category with one object and the natural numbers as 1-morphisms, in
which functors are labelled `1` when they kill all objects and `0` when not.

* `HigherFusion.KillLabel.killOne`: that labelling.
* `HigherFusion.KillLabel.isEquivalentObj_killOne_iff`: a functor labels the disc of the trivial
  theory exactly when it does not kill everything.
-/

noncomputable section

namespace HigherFusion.KillLabel

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace

open TensorCat.TCPresentation (homSpaceArrow)


/-- The natural numbers on the edges in the first direction. -/
abbrev edgeMon : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ AddCommMonCat.{1} :=
  (Functor.pi' (fun _ : Fin 1 => Pi.eval (fun _ : Fin 2 => SimplexCategory) 0)).op ⋙
    (barMon 1).obj (AddCommMonCat.of (ULift.{1} ℕ))

/-- The symmetric monoidal 2-category with one object, the natural numbers as 1-morphisms and only
identity 2-morphisms. -/
abbrev oneNat : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2 :=
  gammaMonoid.obj edgeMon

/-- The labels of 1-morphisms of `oneNat`. -/
abbrev EdgeLabel : Type 1 :=
  Fin 1 → boxSubmonoid (ULift.{1} ℕ) (fun _ : Fin 1 => ⦋1⦌)

/-- Objects of `oneNat` have 1-morphisms with every label between them. -/
theorem exists_homSpaceArrow_eq (x y : (oneNat.obj (1 : ℕ)).Obj) (c : EdgeLabel) :
    ∃ g, objMap (homSpaceArrow (oneNat.obj (1 : ℕ)) x y) g = c := by
  have i := isIso_homSpace_fst (X := oneNat.obj (1 : ℕ)) x y (zeroIndex 1) fun j =>
    ⟨fun p q => funext fun m =>
      (boxSubmonoid.eq_zero_of_len_eq_zero (i := (0 : Fin 1)) rfl (p m)).trans
        (boxSubmonoid.eq_zero_of_len_eq_zero (i := (0 : Fin 1)) rfl (q m)).symm⟩
  exact ⟨(@inv _ _ _ _ _ i).app (op ⦋0⦌) c,
    congrArg (fun t => t.app (op ⦋0⦌) c) (@IsIso.inv_hom_id _ _ _ _ _ i)⟩

/-- Equivalent 1-morphisms of `oneNat` have equal labels. -/
theorem eq_of_isEquivalentObj_oneNat {c d : EdgeLabel}
    (h : IsEquivalentObj ((oneNat.obj (1 : ℕ)).curry _⦋1⦌) c d) : c = d :=
  eq_of_isEquivalentObj_const_discrete (n := 1) (S := EdgeLabel) h

/-- The label `1`. -/
def oneLabel : EdgeLabel :=
  fun _ => ((boxSubmonoid.eval_corner_bijective (A := ULift.{1} ℕ)
    (m := fun _ : Fin 1 => ⦋1⦌) rfl).2 ⟨1⟩).choose

theorem oneLabel_ne_zero : oneLabel ≠ 0 := fun h => by
  have h1 := ((boxSubmonoid.eval_corner_bijective (A := ULift.{1} ℕ)
    (m := fun _ : Fin 1 => ⦋1⦌) rfl).2 ⟨1⟩).choose_spec
  have h2 := congrFun h (0 : Fin 1)
  simp only [oneLabel, Pi.zero_apply] at h2
  rw [h2, map_zero] at h1
  exact absurd (congrArg ULift.down h1) Nat.zero_ne_one

open scoped Classical in
/-- Functors labelled by whether they kill all objects: `1` when they do, `0` when not. -/
def killOne (x : (oneNat.obj (1 : ℕ)).Obj) {A A' : CatCObj} (f : A ⟶ A') :
    ((oneNat.obj (1 : ℕ)).homSpace x x).Obj :=
  (exists_homSpaceArrow_eq x x
    (if ∀ a, IsZero (f.functor.obj a) then oneLabel else 0)).choose

/-- The unit object of `oneNat`. -/
def point : (oneNat.obj (1 : ℕ)).Obj :=
  fun _ => 0

/-- The trivial theory with values in `oneNat`. -/
def trivialTheory : (symmMonoidalFun framedBordLoop.{1} oneNat).Obj :=
  symmMonoidalFun.ofNatTrans (gammaMonoid.zeroTrans _ edgeMon)

/-- A functor labels the disc of the trivial theory exactly when it does not kill everything. -/
theorem isEquivalentObj_killOne_iff {A A' : CatCObj} (f : A ⟶ A') :
    IsEquivalentObj ((oneNat.obj (1 : ℕ)).curry _⦋1⦌)
        (objMap (homSpaceArrow _ point point) (killOne point f))
        ((symmMonoidalFun.evalAt oneNat (op _) boundingDiscLoop.{1}).app (op ⦋0⦌) trivialTheory) ↔
      ¬ ∀ a, IsZero (f.functor.obj a) := by
  have hz : (symmMonoidalFun.evalAt oneNat (op _) boundingDiscLoop.{1}).app (op ⦋0⦌) trivialTheory =
      (0 : EdgeLabel) :=
    symmMonoidalFun.evalAt_ofNatTrans (gammaMonoid.zeroTrans _ edgeMon) _ _
  rw [killOne, (exists_homSpaceArrow_eq point point _).choose_spec, hz]
  refine ⟨fun h hf => ?_, fun hf => ?_⟩
  · have := eq_of_isEquivalentObj_oneNat h
    rw [if_pos hf] at this
    exact oneLabel_ne_zero this
  · rw [if_neg hf]
    exact isEquivalentObj_self _ _

/-- An additive functor from vector spaces that kills the line kills everything. -/
theorem isZero_obj_of_isZero_line {D : Type*} [Category D] [Preadditive D]
    (F : FGModuleCat.{0} ℂ ⥤ D) [F.Additive] (h : IsZero (F.obj (FGModuleCat.of ℂ ℂ)))
    (X : FGModuleCat.{0} ℂ) : IsZero (F.obj X) := by
  let v := Module.finBasis ℂ X
  have e : 𝟙 X = ∑ i, (FGModuleCat.ofHom (v.coord i) : X ⟶ FGModuleCat.of ℂ ℂ) ≫
      (FGModuleCat.ofHom (LinearMap.toSpanSingleton ℂ X (v i)) : FGModuleCat.of ℂ ℂ ⟶ X) := by
    apply FGModuleCat.hom_ext
    ext x
    let φ : (X ⟶ X) →+ X := AddMonoidHom.mk' (fun f => f.hom.hom x) fun _ _ => rfl
    change x = φ (∑ i, _)
    rw [map_sum]
    exact (v.sum_repr x).symm
  refine (IsZero.iff_id_eq_zero _).2 ?_
  rw [← F.map_id, e, F.map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [F.map_comp, h.eq_of_tgt (F.map _) 0, zero_comp]

end HigherFusion.KillLabel

end
