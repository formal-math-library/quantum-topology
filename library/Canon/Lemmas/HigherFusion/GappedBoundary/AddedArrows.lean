import Canon.HigherCat.DwyerKan
import Canon.Lemmas.HigherCat.ArrowsOverPoint
import Canon.Lemmas.HigherCat.BarGamma
import Canon.Lemmas.HigherCat.ConstDiscreteHom
import Canon.Lemmas.HigherCat.GammaMonoidZero
import Canon.Lemmas.HigherCat.HomSpaceProduct

/-!
# Adjoining 1-morphisms to a symmetric monoidal 2-category

The product of a `Γ`-object of 2-uple simplicial spaces with the 2-category that has one object,
the natural numbers as 1-morphisms and only identity 2-morphisms.  The inclusion at zero is
fully faithful on 2-morphisms and is not essentially surjective on 1-morphisms.

## Main definitions

* `HigherFusion.natArrows`: one object, the natural numbers as 1-morphisms, identity 2-morphisms.
* `HigherFusion.addedArrows X`: the product of `X` with it.
* `HigherFusion.addedArrows.incl X`: the inclusion at zero.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory

noncomputable section

namespace HigherFusion

open HigherCat HigherCat.NUpleSimplicialSpace

/-- The first entry of a pair of indices, as a one-entry multi-index. -/
def firstEntry : (Fin 2 → SimplexCategory) ⥤ (Fin 1 → SimplexCategory) where
  obj l _ := l 0
  map f _ := f 0

/-- The 1-fold bar construction of the natural numbers, constant in the second direction. -/
def natArrowsMon : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ AddCommMonCat.{u} :=
  firstEntry.op ⋙ (barMon 1).obj (AddCommMonCat.of (ULift.{u} ℕ))

/-- The symmetric monoidal 2-category with one object, the natural numbers as 1-morphisms and
identity 2-morphisms only. -/
abbrev natArrows : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2 :=
  gammaMonoid.obj natArrowsMon

variable (X : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2)

/-- The product of `X` with the natural numbers as 1-morphisms. -/
def addedArrows : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2 where
  obj m :=
    { obj := fun k => (X.obj m).obj k ⊗ (natArrows.obj m).obj k
      map := fun ψ => (X.obj m).map ψ ⊗ₘ (natArrows.obj m).map ψ
      map_id := fun k => by rw [(X.obj m).map_id, (natArrows.obj m).map_id, id_tensorHom_id]
      map_comp := fun ψ φ => by
        rw [(X.obj m).map_comp, (natArrows.obj m).map_comp, tensorHom_comp_tensorHom] }
  map f :=
    { app := fun k => (X.map f).app k ⊗ₘ (natArrows.map f).app k
      naturality := fun k k' ψ => by
        simp only [tensorHom_comp_tensorHom, (X.map f).naturality, (natArrows.map f).naturality] }
  map_id m := by
    apply NatTrans.ext
    funext k
    simp [X.map_id]
  map_comp f g := by
    apply NatTrans.ext
    funext k
    simp [X.map_comp, tensorHom_comp_tensorHom]

namespace addedArrows

/-- The inclusion at zero. -/
def incl : X ⟶ addedArrows X where
  app m :=
    { app := fun k => lift (𝟙 _) (((gammaMonoid.zeroTrans X natArrowsMon).app m).app k)
      naturality := fun k k' ψ => by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
          simp [addedArrows, ((gammaMonoid.zeroTrans X natArrowsMon).app m).naturality] }
  naturality m m' f := by
    apply NatTrans.ext
    funext k
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp [addedArrows]
    · simp only [addedArrows, NatTrans.comp_app, Category.assoc, lift_snd, tensorHom_snd,
        lift_snd_assoc]
      exact congrArg (fun t => t.app k) ((gammaMonoid.zeroTrans X natArrowsMon).naturality f)

/-- The projection to `X` at level `m`. -/
def base (m : SegalGamma) : (addedArrows X).obj m ⟶ X.obj m where
  app k := fst _ _
  naturality k k' ψ := by simp [addedArrows]

/-- The projection to the numbers at level `m`. -/
def label (m : SegalGamma) : (addedArrows X).obj m ⟶ natArrows.obj m where
  app k := snd _ _
  naturality k k' ψ := by simp [addedArrows]

end addedArrows

namespace natArrows

variable (x y : (natArrows.{u}.obj (1 : ℕ)).Obj)

/-- The value of the arrows: a constant diagram on the set of natural numbers as box
functions on one interval. -/
def value : (natArrows.{u}.obj (1 : ℕ)).homSpace x y ⟶
    NUpleSimplicialSpace.const 1
      (discrete.obj (Fin 1 → boxSubmonoid (ULift.{u} ℕ) (fun _ : Fin 1 => ⦋1⦌))) where
  app k := hoPullback.fst _ _
  naturality k k' ψ := by
    refine Eq.trans ?_ (Category.comp_id _).symm
    dsimp only [homSpace, hoPullbackFunctor]
    exact (hoPullback.map_fst _ _ _ _ _).trans (Category.comp_id _)

/-- It is an isomorphism. -/
theorem isIso_value : IsIso (value x y) := by
  have : ∀ k, IsIso ((value x y).app k) := fun k =>
    isIso_homSpace_fst (X := natArrows.{u}.obj (1 : ℕ)) x y k.unop fun j =>
      ⟨fun c d => funext fun m => (boxSubmonoid.eq_zero_of_len_eq_zero (i := (0 : Fin 1)) rfl (c m)).trans
        (boxSubmonoid.eq_zero_of_len_eq_zero (i := (0 : Fin 1)) rfl (d m)).symm⟩
  exact NatIso.isIso_of_isIso_app _

/-- The 2-morphisms between two equal 1-morphisms form a point. -/
def isTerminalHomHom (a b : ((natArrows.{u}.obj (1 : ℕ)).homSpace x y).Obj)
    (h : objMap (value x y) a = objMap (value x y) b) (k : (Fin 0 → SimplexCategory)ᵒᵖ) :
    IsTerminal ((((natArrows.{u}.obj (1 : ℕ)).homSpace x y).homSpace a b).obj k) := by
  have := isIso_value x y
  have : IsIso (homSpaceMap (value x y) a b) := isIso_homSpaceMap _ _ _
  refine IsTerminal.ofIso ?_ ((asIso (homSpaceMap (value x y) a b)).app k ≪≫
    (homSpaceConstDiscreteIso 0 _ _ _).app k).symm
  let S := discreteFibre
    (lift (𝟙 (discrete.obj (Fin 1 → boxSubmonoid (ULift.{u} ℕ) (fun _ : Fin 1 => ⦋1⦌))))
      (𝟙 (discrete.obj (Fin 1 → boxSubmonoid (ULift.{u} ℕ) (fun _ : Fin 1 => ⦋1⦌)))))
    (lift (SSet.const (objMap (value x y) a) : Δ[0] ⟶ _) (SSet.const (objMap (value x y) b)))
  let s₀ : S := ⟨objMap (value x y) a, Prod.ext rfl h⟩
  have hS : Subsingleton S :=
    ⟨fun s t => Subtype.ext ((congrArg Prod.fst s.2).trans (congrArg Prod.fst t.2).symm)⟩
  show IsTerminal (discrete.obj S)
  exact IsTerminal.ofUniqueHom (fun W => SSet.const (show (discrete.obj S) _⦋0⦌ from s₀))
    fun W φ => by
      ext j z
      exact hS.elim _ _

end natArrows

namespace addedArrows

variable (x y : (X.obj (1 : ℕ)).Obj)

/-- The inclusion is zero on the numbers. -/
theorem value_label_incl (a : ((X.obj (1 : ℕ)).homSpace x y).Obj) :
    objMap (natArrows.value _ _) (objMap (homSpaceMap (label X (1 : ℕ)) _ _)
      (objMap (homSpaceMap ((incl X).app (1 : ℕ)) x y) a)) = fun _ => 0 := by
  have h : ∀ {Y Z : NUpleSimplicialSpace.{u} 2} (f : Y ⟶ Z) (s t : Y.Obj) (r : (Y.homSpace s t).Obj),
      (hoPullback.fst _ _).app (op ⦋0⦌) (objMap (homSpaceMap f s t) r) =
        (f.app (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))).app (op ⦋0⦌)
          ((hoPullback.fst _ _).app (op ⦋0⦌) r) := fun f s t r =>
    congrArg (fun e => e.app (op ⦋0⦌) r) (homSpaceMap_app_comp_fst f s t (op (zeroIndex 1)))
  exact (h (label X (1 : ℕ)) _ _ _).trans (congrArg _ (h ((incl X).app (1 : ℕ)) x y a))

/-- The 2-morphisms of the product are those of `X` between images of the inclusion. -/
theorem isIso_homSpaceMap_base (x y : ((addedArrows X).obj (1 : ℕ)).Obj)
    (a b : (((addedArrows X).obj (1 : ℕ)).homSpace x y).Obj)
    (h : objMap (natArrows.value _ _) (objMap (homSpaceMap (label X (1 : ℕ)) x y) a) =
      objMap (natArrows.value _ _) (objMap (homSpaceMap (label X (1 : ℕ)) x y) b)) :
    IsIso (homSpaceMap (homSpaceMap (base X (1 : ℕ)) x y) a b) := by
  have : ∀ k, IsIso ((homSpaceMap (homSpaceMap (base X (1 : ℕ)) x y) a b).app k) := fun k => by
    have hu := natArrows.isTerminalHomHom _ _ (objMap (homSpaceMap (label X (1 : ℕ)) x y) a)
      (objMap (homSpaceMap (label X (1 : ℕ)) x y) b) h k
    have hl := isIso_lift_homSpaceMap_app _ _
      (isIso_lift_homSpaceMap_app (base X (1 : ℕ)) (label X (1 : ℕ)) (fun j => by
        show IsIso (lift (fst _ _) (snd _ _))
        rw [lift_fst_snd]
        infer_instance) x y) a b k
    rw [← lift_fst ((homSpaceMap (homSpaceMap (base X (1 : ℕ)) x y) a b).app k)
      ((homSpaceMap (homSpaceMap (label X (1 : ℕ)) x y) a b).app k)]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hl
      ⟨⟨lift (𝟙 _) (hu.from _),
        CartesianMonoidalCategory.hom_ext _ _ (by simp) (hu.hom_ext _ _), by simp⟩⟩
  exact NatIso.isIso_of_isIso_app _

/-- The inclusion induces isomorphisms on the 2-morphisms. -/
theorem isIso_homSpaceMap_incl (a b : ((X.obj (1 : ℕ)).homSpace x y).Obj) :
    IsIso (homSpaceMap (homSpaceMap ((incl X).app (1 : ℕ)) x y) a b) := by
  have e₁ : (incl X).app (1 : ℕ) ≫ base X (1 : ℕ) = 𝟙 _ := by
    apply NatTrans.ext
    funext k
    exact lift_fst _ _
  have hc₁ : homSpaceMap ((incl X).app (1 : ℕ)) x y ≫ homSpaceMap (base X (1 : ℕ)) _ _ = 𝟙 _ :=
    (homSpaceMap_comp _ _ x y).symm.trans
      ((homSpaceMapOfEq_congr e₁ rfl rfl rfl rfl).trans (homSpaceMap_id _ x y))
  have := isIso_homSpaceMap_base X _ _ _ _
    ((value_label_incl X x y a).trans (value_label_incl X x y b).symm)
  have h₁ : IsIso (homSpaceMap ((incl X).app (1 : ℕ)) x y ≫
      homSpaceMap (base X (1 : ℕ)) _ _) := by
    rw [hc₁]
    exact IsIso.id _
  have h := isIso_homSpaceMap (homSpaceMap ((incl X).app (1 : ℕ)) x y ≫
    homSpaceMap (base X (1 : ℕ)) _ _) a b
  rw [homSpaceMap_comp] at h
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ this h

/-- The product has 1-morphisms with label other than zero. -/
theorem exists_value_label_ne_zero (x : ((addedArrows X).obj (1 : ℕ)).Obj) :
    ∃ g : (((addedArrows X).obj (1 : ℕ)).homSpace x x).Obj,
      objMap (natArrows.value _ _) (objMap (homSpaceMap (label X (1 : ℕ)) x x) g) ≠ fun _ => 0 := by
  obtain ⟨c, hc⟩ := (boxSubmonoid.eval_corner_bijective (A := ULift.{u} ℕ)
    (m := fun _ : Fin 1 => ⦋1⦌) rfl).2 ⟨1⟩
  have hv := natArrows.isIso_value.{u} (objMap (label X (1 : ℕ)) x) (objMap (label X (1 : ℕ)) x)
  let v := natArrows.value.{u} (objMap (label X (1 : ℕ)) x) (objMap (label X (1 : ℕ)) x)
  let r := objMap (@inv _ _ _ _ v hv) (fun _ => c)
  have hr : objMap v r = fun _ => c :=
    congrArg (fun t => objMap t (fun _ => c)) (@IsIso.inv_hom_id _ _ _ _ v hv)
  obtain ⟨g, -, hg⟩ := exists_objMap_eq_of_isIso_lift (homSpaceMap (base X (1 : ℕ)) x x)
    (homSpaceMap (label X (1 : ℕ)) x x)
    (isIso_lift_homSpaceMap_app _ _ (fun j => by
      show IsIso (lift (fst _ _) (snd _ _))
      rw [lift_fst_snd]
      infer_instance) x x _) (idHom _ _) r
  refine ⟨g, fun e => ?_⟩
  have e' := ((congrArg (objMap v) hg).trans hr).symm.trans e
  rw [congrFun e' (0 : Fin 1)] at hc
  exact absurd (congrArg ULift.down hc) Nat.zero_ne_one

end addedArrows

end HigherFusion
