import Canon.LanglandsStatement.CentralTwist
import Canon.Lemmas.LanglandsStatement.CentralTwistFixtures

/-!
# The group of two elements translating itself

The prestack with two points acts on itself as the group of two elements acts on itself by
translation.  The twist by a constant local system then moves a constant map on a neighbourhood to
the constant map with the sum of the two values.
-/

namespace LanglandsStatement.RepresentationFamilyFixtures

universe u

open CategoryTheory Limits Opposite Simplicial DerivedGeometry InfinityCat
open CentralTwistFixtures
open MonoidalCategory CartesianMonoidalCategory

noncomputable section

/-- Two points, as a simplicial set. -/
abbrev boolSet : SSet.{u + 1} := (Functor.const _).obj (ULift.{u + 1} Bool)

variable {k : Type u} [Field k]

/-- Which of the two points a point of their prestack is. -/
def whichPoint : (twoPoints k).points ⟶ boolSet.{u} :=
  pullback.snd _ _ ≫
    { app := fun _ => ↾fun y => ⟨((ComposableArrows.left y).2).down⟩
      naturality := fun d d' θ => ConcreteCategory.hom_ext _ _ fun y => by
        have e := (y.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0)))).2
        exact congrArg (fun z : ULift.{u + 1} Bool => ULift.up z.down) e.symm }

/-- The constant sections are the two points. -/
theorem whichPoint_pointSection (b : Bool) {d : SimplexCategoryᵒᵖ}
    (A : (animatedAlgebras k).obj d) :
    whichPoint.app _ ((pointSection k b).app _ A) = ⟨b⟩ := by
  have e : pointSection k b ≫ pullback.snd (animatedAlgebras.reducedPiZero k) _ =
      animatedAlgebras.reducedPiZero k ≫ nerveMap
        ({ obj := fun R => ⟨R, ⟨b⟩⟩, map := fun f => ⟨f, rfl⟩ } :
          CommAlgCat.{u} k ⥤ ((Functor.const (CommAlgCat.{u} k)).obj
            (ULift.{u + 1} Bool)).Elements) :=
    pullback.lift_snd _ _ _
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app e d) A
  exact congrArg (fun y : ComposableArrows _ d.unop.len =>
    (⟨((ComposableArrows.left y).2).down⟩ : ULift.{u + 1} Bool)) h

/-- A map to the two points with algebras, by the sections. -/
def pointCases : animatedAlgebras k ⊗ boolSet.{u} ⟶ (twoPoints k).points where
  app d := ↾fun x => (pointSection k x.2.down).app d x.1
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x =>
    NatTrans.naturality_apply (pointSection k x.2.down) θ x.1

/-- Two points, the second swapping the values of the first if it is the true one. -/
def boolSwap : boolSet.{u} ⊗ boolSet.{u} ⟶ boolSet.{u} where
  app _ := ↾fun x => ⟨Bool.xor x.1.down x.2.down⟩

variable (k) in
/-- The action of the two points on themselves by swapping. -/
def swapAction :
    Over.mk (pullback.fst (twoPoints k).proj (twoPoints k).proj ≫ (twoPoints k).proj) ⟶
      (twoPoints k).obj :=
  Over.homMk
    (lift (pullback.fst _ _ ≫ (twoPoints k).proj)
      (lift (pullback.fst _ _ ≫ whichPoint) (pullback.snd _ _ ≫ whichPoint) ≫ boolSwap) ≫
        pointCases)
    (by
      have h : pointCases ≫ (twoPoints k).proj = fst (animatedAlgebras k) boolSet.{u} := by
        ext d x
        exact ConcreteCategory.congr_hom
          (NatTrans.congr_app (pointSection_proj (k := k) x.2.down) d) x.1
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans ?_)
      exact lift_fst _ _)

/-- Of two constants the action gives the constant with their sum. -/
theorem lift_swapAction {T : SSet.{u + 1}} (a : T ⟶ animatedAlgebras k) (b c : Bool) (h) :
    pullback.lift (a ≫ pointSection k b) (a ≫ pointSection k c) h ≫ (swapAction k).left =
      a ≫ pointSection k (Bool.xor b c) := by
  refine (Category.assoc _ _ _).symm.trans ?_
  have e : pullback.lift (a ≫ pointSection k b) (a ≫ pointSection k c) h ≫
      lift (pullback.fst _ _ ≫ (twoPoints k).proj)
        (lift (pullback.fst _ _ ≫ whichPoint) (pullback.snd _ _ ≫ whichPoint) ≫ boolSwap) =
      lift a (SSet.const (⟨Bool.xor b c⟩ : ULift.{u + 1} Bool)) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, lift_fst, pullback.lift_fst_assoc, Category.assoc,
        pointSection_proj, Category.comp_id]
    · rw [Category.assoc, lift_snd, lift_snd, comp_lift_assoc, pullback.lift_fst_assoc,
        pullback.lift_snd_assoc]
      ext d x
      exact congrArg₂ (fun y z : ULift.{u + 1} Bool =>
        (⟨Bool.xor y.down z.down⟩ : ULift.{u + 1} Bool))
        (whichPoint_pointSection b _) (whichPoint_pointSection c _)
  rw [e]
  rfl

/-- The twist by a constant local system moves a constant map on a neighbourhood to the one with
the sum as value. -/
theorem localSystemTwist_constantPoint {S : SSet.{u + 1}} (q : S ⟶ animatedAlgebras k)
    (N : Over S) (c : N.left ⟶ (schemeDeRham (spectrum k)).points)
    (hc : c ≫ (schemeDeRham (spectrum k)).proj = N.hom ≫ q)
    (σ : SSet.stdSimplex.obj ⦋0⦌ ⟶ S) (b b' : Bool) :
    (localSystemTwist (spectrum k) (W := twoPoints k) (V := twoPoints k) (swapAction k)
        (constantSystem k b') q N c hc).left.app _ (constantPoint N q σ b) =
      constantPoint N q σ (Bool.xor b b') := by
  refine congrArg (MappingSimplex.mk _) (Over.OverMorphism.ext (pullback.hom_ext ?_ ?_))
  · simp only [twistAt, constantSystem, Over.homMk_left, Over.comp_left, Category.assoc]
    repeat' first
      | rfl
      | erw [pullback.lift_fst]
      | erw [pullback.lift_snd]
      | erw [pullback.lift_fst_assoc]
      | erw [pullback.lift_snd_assoc]
      | erw [pullback.lift_fst_assoc]
      | simp only [Category.assoc]
    let a := ((arrowsOut N).obj (Over.mk σ)).hom ≫ q
    have ha : ∀ c, a ≫ pointSection k c ≫ (twoPoints k).proj = a := fun c => by
      rw [pointSection_proj, Category.comp_id]
    refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ (swapAction k).left)
      (show _ = pullback.lift (a ≫ pointSection k b) (a ≫ pointSection k b')
        (((Category.assoc _ _ _).trans (ha b)).trans ((Category.assoc _ _ _).trans (ha b')).symm)
        from ?_)) ?_)
    · refine pullback.hom_ext ?_ ?_
      · refine Eq.trans ?_ (pullback.lift_fst _ _ _).symm
        rw [Category.assoc, pullback.lift_fst]
        erw [pullback.lift_fst_assoc, pullback.lift_fst]
        rfl
      · refine Eq.trans ?_ (pullback.lift_snd _ _ _).symm
        rw [Category.assoc, pullback.lift_snd]
        erw [pullback.lift_snd_assoc]
        change _ ≫ c ≫ (schemeDeRham _).proj ≫ _ = _
        rw [reassoc_of% hc]
        rfl
    · exact (lift_swapAction a b b' _).trans (by simp only [a, Category.assoc])
  · simp only [twistAt, constantSystem, Over.homMk_left, Over.comp_left, Category.assoc]
    repeat' first
      | rfl
      | erw [pullback.lift_snd]
      | erw [pullback.lift_snd_assoc]
      | erw [pullback.lift_fst_assoc]

end

end LanglandsStatement.RepresentationFamilyFixtures
