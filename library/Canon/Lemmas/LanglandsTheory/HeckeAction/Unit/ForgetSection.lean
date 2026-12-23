import Canon.LanglandsStatement.GlobalAutomorphicFamily
import Canon.Lemmas.InfinityCat.PullbackHomotopyIndex
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.ForgetChains
import Canon.Lemmas.LanglandsSpectral.HK.Family.KeepColoursLeft

/-!
# The points along the projection as points along the Hecke map

A dg point of the global spaces over operations in which the colour is forgotten gives one over
those in which it acts, with the trivial modification: the same algebras and the same bundles.

## Main definitions and results

* `LanglandsTheory.unitPoints`: the map of dg points.
* `LanglandsTheory.unitPoints_operations`, `LanglandsTheory.unitPoints_algebras`: its base.
* `LanglandsTheory.unitPoints_still`: where no operation changes the tuple it is the identity.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement
  LanglandsStatement.HeckeActionOperad

noncomputable section

namespace LanglandsTheory

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ) (n : ℕ)

/-- The dg points over operations of stages along the map that drops the colour. -/
abbrev forgottenPoints : SSet.{u + 1} :=
  (unitInsertion.{u + 1} n).forgetPoints (globalOperations χ hχ)

/-- Their operations of stages. -/
abbrev forgottenPoints.toStages : forgottenPoints χ hχ n ⟶
    nerve (unitInsertion.{u + 1} n).AvoidsInsertion.FullSubcategory :=
  pullback.fst _ _

/-- Their points of the global spaces. -/
abbrev forgottenPoints.toGlobal :
    forgottenPoints χ hχ n ⟶ (globalAutomorphicPoints χ hχ).left :=
  pullback.snd _ _ ≫ pullback.fst _ _

/-- Operations of stages between equal stages with a map between them have the same stages. -/
theorem src_eq_of_hom {n : ℕ} {a b : Operation (unitInsertion.{u} n).positions}
    (ha : a.src = a.tgt) (hb : b.src = b.tgt) (f : a ⟶ b) : a.src = b.src := by
  have h₁ := f.pre.down
  have h₂ := f.post.down
  rw [← ha, ← hb] at h₂
  have h := le_antisymm h₁ h₂
  revert h
  generalize a.src = x
  generalize b.src = y
  rcases x with ⟨_ | _⟩ | _ <;> rcases y with ⟨_ | _⟩ | _ <;> simp [InsertionStage.rank]

/-- Chains of stages and of chains over them, as chains of chains along the map that drops the
colour. -/
def ForgetChain.ofChains {m : ℕ}
    (τ : ComposableArrows (unitInsertion.{u + 1} n).AvoidsInsertion.FullSubcategory m)
    (c : ComposableArrows (HeckeChain χ hχ) m)
    (h : c ⋙ HeckeChain.toBase χ hχ ⋙ CategoryTheory.Prod.fst _ _ =
      τ ⋙ (unitInsertion.{u + 1} n).toForgetOperation) :
    ComposableArrows (ForgetChain χ hχ n) m where
  obj i := ⟨τ.obj i, c.obj i, Functor.congr_obj h i⟩
  map f := ⟨τ.map f, c.map f, Functor.congr_hom h f⟩
  map_id i := ForgetChain.Hom.ext (τ.map_id i) (c.map_id i)
  map_comp f g := ForgetChain.Hom.ext (τ.map_comp f g) (c.map_comp f g)

omit [CharZero k] in
/-- The operations under the chains of a point are those of its stages. -/
theorem forgottenPoints.compat (d : SimplexCategoryᵒᵖ) (x : (forgottenPoints χ hχ n).obj d) :
    (globalAutomorphicPoints.toChains χ hχ).app d ((toGlobal χ hχ n).app d x) ⋙
        HeckeChain.toBase χ hχ ⋙ CategoryTheory.Prod.fst _ _ =
      (toStages χ hχ n).app d x ⋙ (unitInsertion.{u + 1} n).toForgetOperation := by
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := nerveMap (unitInsertion.{u + 1} n).toForgetOperation)
    (g := globalOperations χ hχ)) d) x
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := reducedHeckeChains (k := k)) (g := nerveMap (HeckeChain.toBase χ hχ))) d)
    ((toGlobal χ hχ n).app d x)
  exact (congrArg (fun z : ComposableArrows (HeckeOperationWithAlgebra k) _ =>
    z ⋙ CategoryTheory.Prod.fst _ _) h₂).symm.trans h₁.symm

/-- Their chains along the map that drops the colour. -/
def forgetChains : forgottenPoints χ hχ n ⟶ nerve (ForgetChain χ hχ n) where
  app d := ↾fun x => ForgetChain.ofChains χ hχ n
    ((forgottenPoints.toStages χ hχ n).app d x)
    ((globalAutomorphicPoints.toChains χ hχ).app d ((forgottenPoints.toGlobal χ hχ n).app d x))
    (forgottenPoints.compat χ hχ n d x)
  naturality {d d'} θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    have e₁ := ConcreteCategory.congr_hom ((forgottenPoints.toStages χ hχ n).naturality θ) x
    have e₂ := ConcreteCategory.congr_hom ((forgottenPoints.toGlobal χ hχ n ≫
      globalAutomorphicPoints.toChains χ hχ).naturality θ) x
    have key : ∀ {m : ℕ}
        {τ τ' : ComposableArrows (unitInsertion.{u + 1} n).AvoidsInsertion.FullSubcategory m}
        {c c' : ComposableArrows (HeckeChain χ hχ) m} (_ : τ = τ') (_ : c = c') (h h'),
        ForgetChain.ofChains χ hχ n τ c h = ForgetChain.ofChains χ hχ n τ' c' h' := by
      rintro m τ _ c _ rfl rfl h h'
      rfl
    exact (key e₁ e₂ (forgottenPoints.compat χ hχ n d'
      ((forgottenPoints χ hχ n).map θ x)) (congrArg (fun z => θ.unop.toOrderHom.monotone.functor ⋙ z)
      (forgottenPoints.compat χ hχ n d x))).trans rfl

omit [CharZero k] in
/-- The operations and algebras of the chains with trivial modifications. -/
theorem forgetChains_toBase :
    lift (forgottenPoints.toStages χ hχ n ≫ nerveMap
        ((unitInsertion.{u + 1} n).AvoidsInsertion.ι ⋙ (unitInsertion.{u + 1} n).toBaseOperation))
      (forgottenPoints.toGlobal χ hχ n ≫ (globalAutomorphicPoints χ hχ).hom ≫ snd _ _) ≫
        reducedHeckeChains (k := k) =
      (forgetChains χ hχ n ≫ nerveMap (trivialModification χ hχ n)) ≫
        nerveMap (HeckeChain.toBase χ hχ) := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := reducedHeckeChains (k := k)) (g := nerveMap (HeckeChain.toBase χ hχ))) d)
    ((forgottenPoints.toGlobal χ hχ n).app d x)
  have hfst := congrArg (fun F => (forgetChains χ hχ n).app d x ⋙ F)
    (trivialModification_toBase_fst χ hχ n)
  have hsnd := congrArg (fun F => (forgetChains χ hχ n).app d x ⋙ F)
    (trivialModification_toBase_snd χ hχ n)
  have hred := congrArg (fun z : ComposableArrows (HeckeOperationWithAlgebra k) _ =>
    z ⋙ CategoryTheory.Prod.snd _ _) h₂
  exact (congrArg₂ Functor.prod' hfst.symm (hred.trans hsnd.symm) :)

/-- **The points along the projection as points along the Hecke map**, with trivial
modifications. -/
def unitPoints : forgottenPoints χ hχ n ⟶
    dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ) :=
  pullback.lift
    (pullback.lift _ (forgetChains χ hχ n ≫ nerveMap (trivialModification χ hχ n))
      (forgetChains_toBase χ hχ n))
    (pullback.snd _ _ ≫ pullback.snd _ _)
    ((pullback.lift_fst_assoc _ _ _ _).trans ((lift_snd _ _).trans
      ((Category.assoc _ _ _).trans ((congrArg (pullback.snd _ _ ≫ ·) pullback.condition).trans
        (Category.assoc _ _ _).symm))))

omit [CharZero k] in
/-- It is over the operations in which the colour acts. -/
theorem unitPoints_operations : unitPoints χ hχ n ≫ globalOperations χ hχ =
    pullback.fst _ _ ≫ nerveMap
      ((unitInsertion.{u + 1} n).AvoidsInsertion.ι ⋙ (unitInsertion.{u + 1} n).toBaseOperation) :=
  (pullback.lift_fst_assoc _ _ _ _).trans ((pullback.lift_fst_assoc _ _ _ _).trans (lift_fst _ _))

omit [CharZero k] in
/-- It keeps the algebras. -/
theorem unitPoints_algebras :
    unitPoints χ hχ n ≫ pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k) =
      pullback.snd _ _ ≫ pullback.snd _ _ :=
  pullback.lift_snd _ _ _

/-- **Where no operation changes the tuple it is the identity.** -/
theorem unitPoints_still (d : SimplexCategoryᵒᵖ) (x : (forgottenPoints χ hχ n).obj d)
    (hx : ∀ i, (((forgottenPoints.toStages χ hχ n).app d x).obj i).obj.src =
      (((forgottenPoints.toStages χ hχ n).app d x).obj i).obj.tgt) :
    (unitPoints χ hχ n).app d x =
      (pullback.snd _ _ : forgottenPoints χ hχ n ⟶ _).app d x := by
  have hc : (forgetChains χ hχ n).app d x ⋙ trivialModification χ hχ n =
      (globalAutomorphicPoints.toChains χ hχ).app d
        ((forgottenPoints.toGlobal χ hχ n).app d x) := by
    refine CategoryTheory.Functor.hext (fun i => ForgetChain.modifiedObj_eq (hx i)) fun i j f => ?_
    exact ForgetChain.modifiedHom_heq _ (hx i) (hx j) (src_eq_of_hom (hx i) (hx j)
      (((forgottenPoints.toStages χ hχ n).app d x).map f).hom)
  refine InfinityCat.pullback_simplex_ext (n := d.unop.len) ?_ ?_
  · refine InfinityCat.pullback_simplex_ext (n := d.unop.len) ?_ ?_
    · refine (ConcreteCategory.congr_hom (NatTrans.congr_app (show
        unitPoints χ hχ n ≫ pullback.fst _ _ ≫ pullback.fst _ _ = _ from
          (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_fst _ _ _)) d) x).trans ?_
      refine Prod.ext ?_ rfl
      refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
        (f := nerveMap (unitInsertion.{u + 1} n).toForgetOperation)
        (g := globalOperations χ hχ)) d) x)
      refine CategoryTheory.Functor.hext
        (fun i => toBaseOperation_eq_toForget (hx i)) fun i j f => ?_
      exact (conj_eqToHom_iff_heq' _ _ _ _).1 (ForgetChain.toBaseOperation_map_eq n (hx i) (hx j)
        (((forgottenPoints.toStages χ hχ n).app d x).map f)
        (src_eq_of_hom (hx i) (hx j) (((forgottenPoints.toStages χ hχ n).app d x).map f).hom))
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (show
        unitPoints χ hχ n ≫ pullback.fst _ _ ≫ pullback.snd _ _ = _ from
          (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_snd _ _ _)) d) x).trans hc
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (unitPoints_algebras χ hχ n) d) x)

end LanglandsTheory

end
