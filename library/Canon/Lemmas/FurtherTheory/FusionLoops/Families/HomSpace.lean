import Canon.Lemmas.FurtherTheory.FusionLoops.Families.HoPullback

/-!
# Families in spaces of arrows

* `powerHomSpace`: Families of arrows are arrows between constant families.
* `powerHomSpace_evalPower`: Evaluation at a vertex of a family of arrows is the arrow of
  evaluations.
* `objMap_evalPower_constObj`: a constant family has its object as every value.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial Opposite
  _root_.HigherCat HigherCat

open _root_.FurtherTheory.FusionLoops.CobordismLow.DimensionOne (evalPower swapLeft constPower)

noncomputable section

namespace FusionFieldTheory

variable {K : SSet.{0}}

variable {J : Type} [SmallCategory J] {A A' B B' H H' : J ⥤ SSet.{0}} {f : A ⟶ H} {g : B ⟶ H}
  {f' : A' ⟶ H'} {g' : B' ⟶ H'}

section Tensor

variable {I : Type} [SmallCategory I] {D A₁ A₁' A₂ A₂' : I ⥤ SSet.{0}}

/-- Families of pairs are pairs of families. -/
theorem whiskerRight_lift_powerTensor (p : D ⟶ A₁) (q : D ⟶ A₂) (α : A₁ ⋙ ihom K ⟶ A₁')
    (β : A₂ ⋙ ihom K ⟶ A₂') :
    Functor.whiskerRight (lift p q) (ihom K) ≫ powerTensor α β =
      lift (Functor.whiskerRight p (ihom K) ≫ α) (Functor.whiskerRight q (ihom K) ≫ β) := by
  rw [powerTensor, comp_lift, ← Functor.whiskerRight_comp_assoc, ← Functor.whiskerRight_comp_assoc,
    lift_fst, lift_snd]

/-- The first of a family of pairs. -/
theorem powerTensor_fst (α : A₁ ⋙ ihom K ⟶ A₁') (β : A₂ ⋙ ihom K ⟶ A₂') :
    powerTensor α β ≫ fst A₁' A₂' = Functor.whiskerRight (fst A₁ A₂) (ihom K) ≫ α :=
  lift_fst _ _

/-- The second of a family of pairs. -/
theorem powerTensor_snd (α : A₁ ⋙ ihom K ⟶ A₁') (β : A₂ ⋙ ihom K ⟶ A₂') :
    powerTensor α β ≫ snd A₁' A₂' = Functor.whiskerRight (snd A₁ A₂) (ihom K) ≫ β :=
  lift_snd _ _

end Tensor

section Maps

/-- Equal maps carry families equally. -/
theorem powerHoPullback_congr {a a' : A ⋙ ihom K ⟶ A'} {b b' : B ⋙ ihom K ⟶ B'}
    {c c' : H ⋙ ihom K ⟶ H'} {h₁ : Functor.whiskerRight f (ihom K) ≫ c = a ≫ f'}
    {h₂ : Functor.whiskerRight g (ihom K) ≫ c = b ≫ g'}
    {h₁' : Functor.whiskerRight f (ihom K) ≫ c' = a' ≫ f'}
    {h₂' : Functor.whiskerRight g (ihom K) ≫ c' = b' ≫ g'} (e : a = a') (e' : b = b')
    (e'' : c = c') : powerHoPullback a b c h₁ h₂ = powerHoPullback a' b' c' h₁' h₂' := by
  subst e e' e''
  rfl

end Maps

section Natural

/-- Evaluation at a vertex is natural in the diagram. -/
theorem whiskerRight_evalPower {J : Type} [SmallCategory J] {A A' : J ⥤ SSet.{0}} (φ : A ⟶ A')
    (k : K _⦋0⦌) :
    Functor.whiskerRight φ (ihom K) ≫ evalPower A' k = evalPower A k ≫ φ :=
  NatTrans.ext (funext fun _ ↦ map_valueAt _ k)

end Natural

section Pairs

variable {I : Type} [SmallCategory I] {A₁ A₁' A₂ A₂' A₁'' A₂'' : I ⥤ SSet.{0}}

/-- Maps of the factors act on families of pairs factorwise. -/
theorem powerTensor_tensorHom (α : A₁ ⋙ ihom K ⟶ A₁') (β : A₂ ⋙ ihom K ⟶ A₂')
    (φ : A₁' ⟶ A₁'') (ψ : A₂' ⟶ A₂'') :
    powerTensor α β ≫ (φ ⊗ₘ ψ) = powerTensor (α ≫ φ) (β ≫ ψ) := by
  rw [powerTensor, powerTensor, lift_map, Category.assoc, Category.assoc]

/-- Evaluation at a vertex of a family of pairs is the pair of evaluations. -/
theorem powerTensor_evalPower (k : K _⦋0⦌) :
    powerTensor (evalPower A₁ k) (evalPower A₂ k) = evalPower (A₁ ⊗ A₂) k := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [powerTensor_fst, whiskerRight_evalPower]
  · rw [powerTensor_snd, whiskerRight_evalPower]

end Pairs

section Constants

variable (K)

/-- The families of points of a point are the point. -/
def powerTerminal (J : Type) [SmallCategory J] :
    (Functor.const J).obj (Δ[0] : SSet.{0}) ⋙ ihom K ⟶ (Functor.const J).obj Δ[0] where
  app _ := SSet.stdSimplex.isTerminalObj₀.from _
  naturality _ _ _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- There is one family of points of a point. -/
theorem ihom_obj₀_hom_ext {W : SSet.{0}} (φ ψ : W ⟶ (ihom K).obj Δ[0]) : φ = ψ :=
  uncurry_injective (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

variable {n : ℕ} (X : NUpleSimplicialSpace.{0} (n + 1))

/-- The families over `K` of an `n`-uple simplicial space. -/
abbrev powerSpace {m : ℕ} (Z : NUpleSimplicialSpace.{0} m) : NUpleSimplicialSpace.{0} m :=
  Z ⋙ ihom K

/-- The constant family on an object. -/
abbrev constObj {m : ℕ} {Z : NUpleSimplicialSpace.{0} m} (x : Z.Obj) : (powerSpace K Z).Obj :=
  NUpleSimplicialSpace.objMap (constPower Z K) x

/-- The degenerate images of a constant family are the constant families. -/
theorem whiskerRight_objPoint (x : X.Obj) :
    Functor.whiskerRight (X.objPoint x) (ihom K) =
      powerTerminal K _ ≫ (powerSpace K X).objPoint (constObj K x) := by
  refine NatTrans.ext (funext fun k ↦ ?_)
  have e : (SSet.const ((X.map (toZero ((consFunctor n).obj (⦋0⦌, k.unop))).op).app (op ⦋0⦌) x) :
      Δ[0] ⟶ _) ≫ (constPower X K).app (op ((consFunctor n).obj (⦋0⦌, k.unop))) =
        ((powerSpace K X).objPoint (constObj K x)).app k := by
    refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
    rw [← NatTrans.comp_app_apply, (constPower X K).naturality]
    rfl
  refine Eq.trans ?_ (congrArg (SSet.stdSimplex.isTerminalObj₀.from _ ≫ ·) e)
  refine Eq.trans ?_ (congrArg (_ ≫ ·)
    (CobordismLow.DimensionOne.constantFamilyMaps_naturality (K := K) _).symm)
  refine Eq.trans ?_ (Category.assoc _ _ _)
  exact ((congrArg (· ≫ _) (ihom_obj₀_hom_ext K _ (𝟙 _))).trans (Category.id_comp _)).symm

/-- **Families of arrows are arrows between constant families.** -/
def powerHomSpace (x y : X.Obj) :
    powerSpace K (X.homSpace x y) ⟶ (powerSpace K X).homSpace (constObj K x) (constObj K y) :=
  powerHoPullback (𝟙 _) (powerTerminal K _) (powerTensor (𝟙 _) (𝟙 _))
    (((whiskerRight_lift_powerTensor _ _ _ _).trans
      (congrArg₂ lift (Category.comp_id _) (Category.comp_id _))).trans (Category.id_comp _).symm)
    ((whiskerRight_lift_powerTensor _ _ _ _).trans ((congrArg₂ lift
      ((Category.comp_id _).trans (whiskerRight_objPoint K X x))
      ((Category.comp_id _).trans (whiskerRight_objPoint K X y))).trans (comp_lift _ _ _).symm))

open NUpleSimplicialSpace

/-- Evaluation at a vertex of a family of arrows is the arrow of evaluations. -/
theorem powerHomSpace_evalPower (k : K _⦋0⦌) (x y : X.Obj)
    (hx : objMap (evalPower X k) (constObj K x) = x)
    (hy : objMap (evalPower X k) (constObj K y) = y) :
    powerHomSpace K X x y ≫ homSpaceMapOfEq (evalPower X k) hx hy =
      evalPower (X.homSpace x y) k := by
  refine (powerHoPullback_map _ _ _ _ _ _ _ _ _ _).trans ((powerHoPullback_congr ?_ ?_ ?_).trans
    (powerHoPullback_evalPower k (whiskerRight_evalPower _ k) (whiskerRight_evalPower _ k)))
  · exact Category.id_comp _
  · exact NatTrans.ext (funext fun _ ↦ SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  · exact (powerTensor_tensorHom _ _ _ _).trans ((congrArg₂ powerTensor (Category.id_comp _)
      (Category.id_comp _)).trans (powerTensor_evalPower k))

end Constants

end FusionFieldTheory

end

end FurtherTheory.FusionLoops

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops

open CategoryTheory MonoidalClosed Simplicial Opposite _root_.HigherCat HigherCat
  HigherCat.NUpleSimplicialSpace

open _root_.FurtherTheory.FusionLoops.CobordismLow.DimensionOne (evalPower constPower)

noncomputable section

namespace FusionFieldTheory

/-- A constant family has its object as every value. -/
theorem objMap_evalPower_constObj {n : ℕ} {K : SSet.{0}} (k : K _⦋0⦌)
    {Z : NUpleSimplicialSpace.{0} n} (z : Z.Obj) : objMap (evalPower Z k) (constObj K z) = z :=
  (NatTrans.comp_app_apply _ _ _ _).symm.trans
    (congrArg (fun φ : Z.obj (op (zeroIndex n)) ⟶ Z.obj (op (zeroIndex n)) ↦ φ.app (op ⦋0⦌) z)
      (constantFamily_valueAt k _))

end FusionFieldTheory

end

end FurtherTheory.FusionLoops
