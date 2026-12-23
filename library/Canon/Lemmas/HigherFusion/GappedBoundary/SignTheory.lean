/-
The signs of closed framed 1-manifolds as the values of a theory.
-/
import Canon.Lemmas.Bordism.Higher.ConstFunctor
import Canon.Lemmas.Bordism.Higher.SliceSignFaces
import Canon.Lemmas.HigherCat.EquivalentObj
import Canon.Lemmas.HigherFusion.GappedBoundary.CircleBordism

/-!
# The theory of signs

The signs of the closed 1-manifolds in framed bordisms of dimensions zero to three are the values of
a theory. Its target has as cells the assignments of a sign to each way to choose a 1-morphism in a
cell. At the bounding circle the value is constant at `1`, at the non-bounding circle it is not. So
the theory tells the two circles apart up to equivalence. The target has no units: it only serves
to test notions that are stated for any target.

## Main definitions

* `HigherFusion.PointModels.signGamma`: the target.
* `HigherFusion.PointModels.signTheory`: the theory.

## Main results

* `HigherFusion.PointModels.eq_of_isEquivalentObj_arrows_signGamma`: equivalent 1-morphisms of the
  target are equal.
* `HigherFusion.PointModels.arrowSigns_boundingCircle`,
  `HigherFusion.PointModels.arrowSigns_nonBoundingCircle_ne`: the values at the two circles.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherBord

noncomputable section

namespace HigherFusion.PointModels

/-- Assignments of signs to the 1-morphisms of a cell: to each way to choose one of a tuple, or a
union of some, and two of the places in the first direction. -/
def signGamma : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3 where
  obj m :=
    let P : SimplexCategoryᵒᵖ ⥤ Type :=
      { obj := fun a => @Quiver.Hom SegalGamma _ m (1 : ℕ) × (⦋1⦌ ⟶ a.unop) → ℤˣ
        map := fun f => ↾fun s x => s (x.1, x.2 ≫ f.unop) }
    (Pi.eval (fun _ : Fin 3 => SimplexCategory) 0).op ⋙ P ⋙ discrete
  map g := { app := fun K => discrete.map (↾fun s x => s (g ≫ x.1, x.2)) }

/-- Equivalent 1-morphisms have the same signs. -/
theorem eq_of_isEquivalentObj_arrows_signGamma {p q : ((signGamma.obj (1 : ℕ)).curry _⦋1⦌).Obj}
    (h : IsEquivalentObj ((signGamma.obj (1 : ℕ)).curry _⦋1⦌) p q) : p = q := by
  let φ : (signGamma.obj (1 : ℕ)).curry _⦋1⦌ ⟶ NUpleSimplicialSpace.const 2
      (discrete.obj (@Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ) × (⦋1⦌ ⟶ ⦋1⦌) → ℤˣ)) :=
    { app := fun K => 𝟙 _
      naturality := fun _ _ _ => by
        ext d z
        exact funext fun x => congrArg z (Prod.ext rfl (Category.comp_id x.2)) }
  exact eq_of_isEquivalentObj_const_discrete (n := 2) (isEquivalentObj_objMap φ h)

/-- The constant map to the sign `1`. -/
def signConst (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) : A ⟶ signGamma where
  app m :=
    { app := fun K => SSet.const (Y := (signGamma.obj m).obj K)
        (show ((signGamma.obj m).obj K) _⦋0⦌ from fun _ => 1)
      naturality := fun _ _ _ => by
        ext d z
        rfl }

section Signs

variable {m : SegalGamma} {K : (Fin 3 → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-- The signs of the 1-morphisms in a cell of framed bordisms. -/
def arrowSigns (p : (((PBordFrGamma 3 3).obj m).obj K).obj L)
    (x : @Quiver.Hom SegalGamma _ m (1 : ℕ) × (⦋1⦌ ⟶ K.unop 0)) : ℤˣ :=
  StableStrTuple.arrowSign (StableStrTuple.gamma x.1.hom.toFun p) x.2.toOrderHom 0

variable (p : (((PBordFrGamma 3 3).obj m).obj K).obj L)

theorem arrowSigns_map {K' : (Fin 3 → SimplexCategory)ᵒᵖ} (φ : K ⟶ K')
    (x : @Quiver.Hom SegalGamma _ m (1 : ℕ) × (⦋1⦌ ⟶ K'.unop 0)) :
    arrowSigns ((((PBordFrGamma 3 3).obj m).map φ).app L p) x =
      arrowSigns p (x.1, x.2 ≫ φ.unop 0) := by
  have h := StableStrTuple.gamma_reindex x.1.hom.toFun (fun i => (φ.unop i).toOrderHom) p
  have h' := congrArg (fun q => StableStrTuple.arrowSign q x.2.toOrderHom 0) h
  have h'' := StableStrTuple.arrowSign_reindex (β := 0) (StableStrTuple.gamma x.1.hom.toFun p)
    (fun i => (φ.unop i).toOrderHom) x.2.toOrderHom
  exact h'.trans h''

theorem arrowSigns_spatial {L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (x : @Quiver.Hom SegalGamma _ m (1 : ℕ) × (⦋1⦌ ⟶ K.unop 0)) :
    arrowSigns ((((PBordFrGamma 3 3).obj m).obj K).map f p) x = arrowSigns p x := by
  have h := StableStrTuple.gamma_spatial x.1.hom.toFun f.unop.toOrderHom p
  have h' := congrArg (fun q => StableStrTuple.arrowSign q x.2.toOrderHom 0) h
  have h'' := StableStrTuple.arrowSign_spatial (β := 0) (StableStrTuple.gamma x.1.hom.toFun p)
    f.unop.toOrderHom x.2.toOrderHom
  exact h'.trans h''

theorem arrowSigns_gamma {m' : SegalGamma} (g : m ⟶ m')
    (x : @Quiver.Hom SegalGamma _ m' (1 : ℕ) × (⦋1⦌ ⟶ K.unop 0)) :
    arrowSigns ((((PBordFrGamma 3 3).map g).app K).app L p) x = arrowSigns p (g ≫ x.1, x.2) := by
  have h := StableStrTuple.gamma_comp g.hom.toFun x.1.hom.toFun x.1.hom.map_point p
  have h' := congrArg (fun q => StableStrTuple.arrowSign q x.2.toOrderHom 0) h
  exact h'.symm

end Signs

/-- The theory of the signs of closed 1-manifolds. -/
def signTheory : (symmMonoidalFun (PBordFrGamma 3 3) signGamma).Obj :=
  symmMonoidalFun.ofNatTrans
    { app := fun m =>
        { app := fun K =>
            { app := fun L => ↾fun p x => arrowSigns p x
              naturality := fun L L' f => by
                ext p
                exact funext (arrowSigns_spatial p f) }
          naturality := fun K K' φ => by
            ext L p
            exact funext (arrowSigns_map p φ) }
      naturality := fun m m' g => by
        ext K L p
        exact funext (arrowSigns_gamma p g) }

section Values

variable {p : (((PBordFrGamma 3 3).obj (1 : ℕ)).obj (op arrowLevel)) _⦋0⦌}

/-- The value of the theory of signs at a 1-morphism. -/
theorem evalAt_signTheory :
    (symmMonoidalFun.evalAt signGamma (op arrowLevel) p).app (op ⦋0⦌) signTheory = arrowSigns p :=
  (symmMonoidalFun.evalAt_ofNatTrans _ _ p).trans rfl

/-- A closed 1-manifold is one of the 1-morphisms in it. -/
theorem arrowSigns_id : arrowSigns p (𝟙 _, 𝟙 _) = StableStrTuple.sign p 0 := by
  have h := congrArg (fun q => StableStrTuple.arrowSign q OrderHom.id 0)
    (StableStrTuple.gamma_id p)
  exact h.trans (StableStrTuple.sign_reindex p ⟨rfl, rfl⟩)

/-- A closed 1-manifold with the sign `1` has no other signs in it. -/
theorem arrowSigns_eq_one (hp : StableStrTuple.HasSign p 0 1) : arrowSigns p = 1 := by
  refine funext fun ⟨f, α⟩ => ?_
  have hq : (StableStrTuple.gamma f.hom.toFun p).HasSign 0 1 := by
    have h := StableStrTuple.HasSign.gamma (p := p) (s := fun _ => 1)
      (fun β => Fin.fin_one_eq_zero β ▸ hp) f.hom.toFun 0
    simpa using h
  by_cases h : α.toOrderHom 0 = 0 ∧ α.toOrderHom (Fin.last 1) = Fin.last 1
  · exact (hq.reindex h).sign_eq
  · refine StableStrTuple.sign_of_eq_empty _ (Set.eq_empty_of_forall_notMem fun w ⟨hw, hb⟩ => ?_)
    have h1 : (p.1.1 0).b 0 w.1.1.2.2 ≤ w.1.1.2.1 0 ∧
      w.1.1.2.1 0 ≤ (p.1.1 0).a (1 : Fin 2) w.1.1.2.2 := hq.1 w hw
    have h2 : (p.1.1 0).a (α.toOrderHom 0) w.1.1.2.2 < w.1.1.2.1 0 ∧
      w.1.1.2.1 0 < (p.1.1 0).b (α.toOrderHom 1) w.1.1.2.2 := hb 0
    have key : ∀ a b : Fin 2, ¬ (a = 0 ∧ b = 1) → a = 1 ∨ b = 0 := by decide
    rcases key (α.toOrderHom 0) (α.toOrderHom 1) h with h3 | h3
    · rw [h3] at h2
      exact h1.2.not_gt h2.1
    · rw [h3] at h2
      exact h1.1.not_gt h2.2

/-- The sign of a vertex with empty ends is that of the object of the looping on it. -/
theorem hasSign_of_frameSign (h : HasEmptyEnds p) {s : ℤˣ}
    (hs : objMap ((frameSign.{0}).app (1 : ℕ)) (loopOfEmptyEnds p h) =
      gammaConst.ofElement 2 _ (ULift.up (Additive.ofMul s))) : StableStrTuple.HasSign p 0 s := by
  have h1 := hasSign_loopTuple (loopOfEmptyEnds.{0} p h) (0 : Fin 1)
  have h2 : (loopTuple (loopOfEmptyEnds.{0} p h)).sign (0 : Fin 1) = s :=
    congrArg (fun s => Additive.toMul (gammaConst.toElement s).down) hs
  rw [h2, loopTuple_loopOfEmptyEnds] at h1
  exact h1

end Values

/-- All signs in the bounding circle are `1`. -/
theorem arrowSigns_boundingCircle : arrowSigns boundingCircle = 1 :=
  arrowSigns_eq_one (hasSign_of_frameSign _ frameSign_boundingCircleLoop)

/-- The non-bounding circle has the sign `-1`. -/
theorem arrowSigns_nonBoundingCircle_ne : arrowSigns nonBoundingCircle ≠ 1 := fun h => by
  have h1 := arrowSigns_id.symm.trans (congrFun h _)
  rw [(hasSign_of_frameSign _ frameSign_nonBoundingCircleLoop).sign_eq] at h1
  exact absurd h1 (by decide)

end HigherFusion.PointModels

end
