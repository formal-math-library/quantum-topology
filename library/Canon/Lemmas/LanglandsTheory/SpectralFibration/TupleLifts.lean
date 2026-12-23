import Canon.Lemmas.InfinityCat.ArrowFamily
import Canon.Lemmas.InfinityCat.UniqueLiftsHomotopy
import Canon.Lemmas.LanglandsSpectral.HK.Family.TupleLifts
import Canon.Lemmas.LanglandsTheory.SpectralFibration.SupportLifts

/-!
# Lifts of tuples along Hecke operations that keep the tuples

Along an arrow of operations of Hecke actions that keeps the tuple of outputs, and along one
between module outputs without labels, the tuples correspond one to one and no label is lost, so
a family of such arrows lifts to the tuples from its end, over constant algebras.

## Main results

* `LanglandsTheory.SpectralFibration.exists_tuple_lift`.
-/

universe u

open LanglandsSpectral
open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet

noncomputable section

namespace LanglandsTheory.SpectralFibration

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {C : SSet.{u + 1}}

/-- An arrow of operations keeps the output: it changes only the inputs. -/
def KeepsOutput {ρ ρ' : HeckeOperation.{u}} (f : ρ ⟶ ρ') : Prop :=
  ∃ h : ρ'.tgt = ρ.tgt, f.post = eqToHom h

/-- An arrow that keeps the output relabels. -/
theorem KeepsOutput.isRelabelling {ρ ρ' : HeckeOperation.{u}} {f : ρ ⟶ ρ'}
    (hf : KeepsOutput f) : IsRelabelling f :=
  .of_post f hf.1 hf.2

/-- An arrow that keeps the output identifies the tuples. -/
theorem KeepsOutput.bijective_map {ρ ρ' ρ'' : HeckeOperation.{u}} {f : ρ ⟶ ρ'}
    (hf : KeepsOutput f) (h : ρ' = ρ'') (A : CommAlgCat.{u} k) :
    Function.Bijective ((heckeTupleFunctor X).map
      ((f ≫ eqToHom h, 𝟙 A) : ((ρ, A) : HeckeOperationWithAlgebra k) ⟶ (ρ'', A))) := by
  subst h
  obtain ⟨s, t, e, r⟩ := ρ
  obtain ⟨s', t', e', r'⟩ := ρ'
  obtain ⟨p, q, hfac, hr⟩ := f
  obtain ⟨ht, hq⟩ := hf
  obtain rfl : t' = t := ht
  obtain rfl : q = 𝟙 t' := hq
  obtain rfl : r' = r := Option.some_injective _ ((congrFun (positionMap_id _ _) _).symm.trans hr)
  rw [eqToHom_refl, Category.comp_id]
  refine Function.bijective_iff_has_inverse.2 ⟨fun x => ⟨x.down⟩, fun x => ?_, fun x => ?_⟩ <;>
  · refine congrArg ULift.up (Subtype.ext (funext fun i => ?_))
    simp only [HeckeTuple.map]
    refine (congrArg (· ≫ _) (show (algSpec (CommRingCat.of k)).map (𝟙 A).op = 𝟙 _ by
      rw [op_id, CategoryTheory.Functor.map_id])).trans ((Category.id_comp _).trans ?_)
    exact congrArg x.down.1 (HeckeActionOperad.slotLabel_id _ _ i)

variable (X) in
/-- An arrow of operations keeps the tuples: it relabels, and the tuples over any algebra
correspond along it one to one. -/
structure KeepsTuples {ρ ρ' : HeckeOperation.{u}} (f : ρ ⟶ ρ') : Prop where
  /-- The part sees every label and keeps what the output sees. -/
  isRelabelling : IsRelabelling f
  /-- The tuples correspond one to one. -/
  bijective_map : ∀ A : CommAlgCat.{u} k, Function.Bijective ((heckeTupleFunctor X).map
    ((f, 𝟙 A) : ((ρ, A) : HeckeOperationWithAlgebra k) ⟶ (ρ', A)))

/-- An arrow that keeps the output keeps the tuples. -/
theorem KeepsOutput.keepsTuples {ρ ρ' : HeckeOperation.{u}} {f : ρ ⟶ ρ'} (hf : KeepsOutput f) :
    KeepsTuples X f :=
  ⟨hf.isRelabelling, fun A => by simpa using hf.bijective_map (X := X) rfl A⟩

/-- The same, followed by an identification. -/
theorem KeepsTuples.bijective_map_eqToHom {ρ ρ' ρ'' : HeckeOperation.{u}} {f : ρ ⟶ ρ'}
    (hf : KeepsTuples X f) (h : ρ' = ρ'') (A : CommAlgCat.{u} k) :
    Function.Bijective ((heckeTupleFunctor X).map
      ((f ≫ eqToHom h, 𝟙 A) : ((ρ, A) : HeckeOperationWithAlgebra k) ⟶ (ρ'', A))) := by
  subst h
  simpa using hf.bijective_map A

/-- An arrow that does not change the module output without labels keeps the tuples. -/
theorem keepsTuples_of_module {ρ ρ' : HeckeOperation.{u}} (f : ρ ⟶ ρ')
    (h : outputSlot ρ = .module) (h' : outputSlot ρ' = .module) (hs : ρ.tgt.size = 0)
    (hs' : ρ'.tgt.size = 0) : KeepsTuples X f := by
  have e : (outputSlot ρ).labels = 0 := by rw [h]; exact hs
  have e' : (outputSlot ρ').labels = 0 := by rw [h']; exact hs'
  have : IsEmpty (Fin (outputSlot ρ).labels) := e ▸ Fin.isEmpty
  have : IsEmpty (Fin (outputSlot ρ').labels) := e' ▸ Fin.isEmpty
  refine ⟨⟨isEmptyElim, fun _ => h', fun hg => ?_⟩, fun A => ?_⟩
  · rw [h] at hg
    obtain ⟨a, ha, -⟩ := hg
    cases ha
  · refine ⟨fun x y _ => congrArg ULift.up (Subtype.ext (funext isEmptyElim)), fun y => ?_⟩
    exact ⟨⟨⟨isEmptyElim, isEmptyElim⟩⟩, congrArg ULift.up (Subtype.ext (funext isEmptyElim))⟩

/-- The chains of operations under the chains of a category over the operations. -/
def heckeNerveMap {D : Type (u + 1)} [Category.{u} D]
    (F : D ⥤ HeckeOperation.{u}) :
    nerve D ⟶ nerve HeckeOperation.{u} where
  app _ := ↾fun c => c ⋙ F
  naturality _ _ _ := rfl

/-- The same for the chains of operations of a category over the operations. -/
theorem homEquiv_map_heckeNerveMap {D : Type (u + 1)} [Category.{u} D]
    (G : D ⥤ HeckeOperation.{u}) {x y : (nerve.{u, u + 1} D) _⦋0⦌}
    (e : SSet.Edge x y) :
    nerve.homEquiv (e.map (heckeNerveMap G)) = G.map (nerve.homEquiv e) := by
  simp only [nerve.homEquiv, Equiv.coe_fn_mk, Functor.map_comp, eqToHom_map]
  rfl

/-- A family of arrows that keep the tuples lifts to chains of tuples from its end, over
constant algebras. -/
theorem exists_tuple_cylinder (θ : C ⟶ nerve (Arrow HeckeOperation.{u}))
    (hθ : ∀ c, KeepsTuples X (arrowAt θ c).hom)
    (β : C ⟶ nerve (heckeTupleFunctor X).Elements)
    (hβ : β ≫ nerveMap (CategoryOfElements.π _) ≫ heckeNerveMap
      (CategoryTheory.Prod.fst HeckeOperation.{u} (CommAlgCat.{u} k)) =
      θ ≫ nerveMap Arrow.rightFunc) :
    ∃ G : C ⊗ Δ[1] ⟶ nerve (heckeTupleFunctor X).Elements,
      ι₁ ≫ G = β ∧
      G ≫ nerveMap (CategoryOfElements.π _) ≫ heckeNerveMap
        (CategoryTheory.Prod.fst HeckeOperation.{u} (CommAlgCat.{u} k)) =
        nerveArrowCylinder θ ∧
      G ≫ nerveMap (CategoryOfElements.π _) ≫
        nerveMap (CategoryTheory.Prod.snd HeckeOperation.{u} (CommAlgCat.{u} k)) =
        fst _ _ ≫ β ≫ nerveMap (CategoryOfElements.π _) ≫
          nerveMap (CategoryTheory.Prod.snd HeckeOperation.{u} (CommAlgCat.{u} k)) := by
  let y : C _⦋0⦌ → (heckeTupleFunctor X).Elements := fun c => nerveEquiv (β.app _ c)
  let a : C _⦋0⦌ → Arrow HeckeOperation.{u} := arrowAt θ
  have hc : ∀ c, (a c).right = (y c).1.1 := fun c =>
    congrArg (fun ψ : C ⟶ nerve HeckeOperation.{u} => nerveEquiv (ψ.app _ c)) hβ.symm
  let f : ∀ c, (((a c).left, (y c).1.2) : HeckeOperationWithAlgebra k) ⟶ (y c).1 := fun c =>
    ((a c).hom ≫ eqToHom (hc c), 𝟙 _)
  have hf : ∀ c, Function.Bijective ((heckeTupleFunctor X).map (f c)) := fun c =>
    (hθ c).bijective_map_eqToHom (hc c) _
  choose x hx using fun c => (hf c).2 (y c).2
  let obj : C _⦋0⦌ → Arrow (heckeTupleFunctor X).Elements := fun c =>
    Arrow.mk (CategoryOfElements.homMk (F := heckeTupleFunctor X)
      ⟨((a c).left, (y c).1.2), x c⟩ (y c) (f c) (hx c))
  have key : ∀ {c c' : C _⦋0⦌} (e : SSet.Edge c c'),
      (((nerve.homEquiv (e.map θ)).left, (nerve.homEquiv (e.map β)).1.2) :
        (((a c).left, (y c).1.2) : HeckeOperationWithAlgebra k) ⟶ ((a c').left, (y c').1.2)) ≫ f c' =
      f c ≫ (nerve.homEquiv (e.map β)).1 := by
    intro c c' e
    have h₁ : (nerve.homEquiv (e.map θ)).right ≫ eqToHom (hc c') =
        eqToHom (hc c) ≫ (nerve.homEquiv (e.map β)).1.1 := by
      have h := homEquiv_map_congr e hβ.symm
      rw [show nerve.homEquiv (e.map (θ ≫ nerveMap Arrow.rightFunc)) = _ from
        homEquiv_map_nerveMap Arrow.rightFunc (e.map θ)] at h
      rw [show nerve.homEquiv (e.map (β ≫ nerveMap (CategoryOfElements.π _) ≫ heckeNerveMap
          (CategoryTheory.Prod.fst HeckeOperation.{u} (CommAlgCat.{u} k)))) = _ from
        homEquiv_map_heckeNerveMap (CategoryOfElements.π (heckeTupleFunctor X) ⋙
          CategoryTheory.Prod.fst _ _) (e.map β)] at h
      exact h
    refine Prod.ext ?_ ((Category.comp_id _).trans (Category.id_comp _).symm)
    change (nerve.homEquiv (e.map θ)).left ≫ (a c').hom ≫ eqToHom (hc c') =
      ((a c).hom ≫ eqToHom (hc c)) ≫ (nerve.homEquiv (e.map β)).1.1
    rw [Category.assoc, ← h₁, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ _) (nerve.homEquiv (e.map θ)).w
  let map : ∀ {c c' : C _⦋0⦌}, SSet.Edge c c' → (obj c ⟶ obj c') := fun {c c'} e =>
    Arrow.homMk
      (⟨((nerve.homEquiv (e.map θ)).left, (nerve.homEquiv (e.map β)).1.2), (hf c').1 (by
        refine (Functor.map_comp_apply (heckeTupleFunctor X) _ _ _).symm.trans ?_
        refine (congrArg (fun g => (heckeTupleFunctor X).map g (x c)) (key e)).trans ?_
        refine (Functor.map_comp_apply (heckeTupleFunctor X) _ _ _).trans ?_
        exact ((congrArg _ (hx c)).trans (nerve.homEquiv (e.map β)).2).trans (hx c').symm)⟩ :
          (obj c).left ⟶ (obj c').left)
      (nerve.homEquiv (e.map β)) (CategoryOfElements.ext _ _ _ (key e))
  let L : C ⟶ nerve (Arrow (heckeTupleFunctor X).Elements) := nerveLift obj map
    (fun c => by
      have h₁ := (congrArg nerve.homEquiv (SSet.Edge.map_id c θ)).trans (nerve.homEquiv_id _)
      have h₂ := (congrArg nerve.homEquiv (SSet.Edge.map_id c β)).trans (nerve.homEquiv_id _)
      exact Arrow.hom_ext _ _ (CategoryOfElements.ext _ _ _
        (Prod.ext (congrArg CommaMorphism.left h₁) (congrArg (fun g => g.1.2) h₂))) h₂)
    fun t => by
      have h₁ := nerve.homEquiv_comp (t.map θ)
      have h₂ := nerve.homEquiv_comp (t.map β)
      exact Arrow.hom_ext _ _ (CategoryOfElements.ext _ _ _
        (Prod.ext (congrArg CommaMorphism.left h₁) (congrArg (fun g => g.1.2) h₂))) h₂
  have hLe : ∀ {c c' : C _⦋0⦌} (e : SSet.Edge c c'),
      L.app _ e.edge = ComposableArrows.mk₁ (map e) := fun e => nerveLift_app_edge _ _ _ _ e
  have hmk : ∀ {D : Type (u + 1)} [Category.{u} D] (φ : C ⟶ nerve D) {c c' : C _⦋0⦌}
      (e : SSet.Edge c c'), φ.app _ e.edge = ComposableArrows.mk₁ (nerve.homEquiv (e.map φ)) :=
    fun φ _ _ e => ((nerve.mk₁_homEquiv_apply (e.map φ)).trans (ComposableArrows.mk₁_hom _)).symm
  have hmk₀ : ∀ {D : Type (u + 1)} [Category.{0} D] (φ : C ⟶ nerve.{0, u + 1} D) {c c' : C _⦋0⦌}
      (e : SSet.Edge c c'), φ.app _ e.edge = ComposableArrows.mk₁ (nerve.homEquiv (e.map φ)) :=
    fun φ _ _ e => ((nerve.mk₁_homEquiv_apply (e.map φ)).trans (ComposableArrows.mk₁_hom _)).symm
  refine ⟨nerveArrowCylinder.{u + 1, u} L, ?_, ?_, ?_⟩
  · rw [ι₁_nerveArrowCylinder]
    refine hom_ext_of_app_one fun z => ?_
    let e : SSet.Edge (C.δ 1 z) (C.δ 0 z) := SSet.Edge.mk z rfl rfl
    refine Eq.trans ?_ (hmk β e).symm
    refine (congrArg ((nerveMap _).app _) (hLe e)).trans ?_
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  · refine cylinder_hom_ext ?_ ?_ fun c => ?_
    · rw [← Category.assoc, ι₀_nerveArrowCylinder, ι₀_nerveArrowCylinder]
      refine hom_ext_of_app_one fun z => ?_
      let e : SSet.Edge (C.δ 1 z) (C.δ 0 z) := SSet.Edge.mk z rfl rfl
      have hr : (nerveMap Arrow.leftFunc).app _ (θ.app _ z) =
          ComposableArrows.mk₁ (nerve.homEquiv (e.map θ)).left :=
        (congrArg ((nerveMap Arrow.leftFunc).app _) (hmk₀ θ e)).trans
          (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
      refine Eq.trans ?_ hr.symm
      refine (congrArg ((heckeNerveMap (Arrow.leftFunc ⋙ CategoryOfElements.π
        (heckeTupleFunctor X) ⋙
        CategoryTheory.Prod.fst HeckeOperation.{u} (CommAlgCat.{u} k))).app _)
          (hLe e)).trans ?_
      exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    · rw [← Category.assoc, ι₁_nerveArrowCylinder, ι₁_nerveArrowCylinder]
      rw [← hβ]
      refine hom_ext_of_app_one fun z => ?_
      let e : SSet.Edge (C.δ 1 z) (C.δ 0 z) := SSet.Edge.mk z rfl rfl
      refine Eq.trans ?_ (congrArg ((heckeNerveMap
        (CategoryOfElements.π (heckeTupleFunctor X) ⋙
        CategoryTheory.Prod.fst HeckeOperation.{u} (CommAlgCat.{u} k))).app _)
          (hmk β e)).symm
      refine (congrArg ((heckeNerveMap (Arrow.rightFunc ⋙ CategoryOfElements.π
        (heckeTupleFunctor X) ⋙
        CategoryTheory.Prod.fst HeckeOperation.{u} (CommAlgCat.{u} k))).app _)
          (hLe e)).trans ?_
      exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    · rw [arrowCylinder_component θ c]
      refine (congrArg ((heckeNerveMap (CategoryOfElements.π (heckeTupleFunctor X) ⋙
        CategoryTheory.Prod.fst HeckeOperation.{u} (CommAlgCat.{u} k))).app _)
          (arrowCylinder_component.{u + 1, u} L c)).trans ?_
      rw [show L.app _ c = nerveEquiv.symm (obj c) from nerveLift_app_zero _ _ _ _ c,
        Equiv.apply_symm_apply]
      exact ComposableArrows.ext₁ rfl (hc c).symm (Category.id_comp _).symm
  · refine cylinder_hom_ext ?_ ?_ fun c => ?_
    · rw [← Category.assoc, ι₀_nerveArrowCylinder, ι₀_fst_assoc]
      refine hom_ext_of_app_one fun z => ?_
      let e : SSet.Edge (C.δ 1 z) (C.δ 0 z) := SSet.Edge.mk z rfl rfl
      refine Eq.trans ?_ (congrArg ((nerveMap (CategoryOfElements.π _ ⋙
        CategoryTheory.Prod.snd HeckeOperation.{u} (CommAlgCat.{u} k))).app _)
          (hmk β e)).symm
      refine (congrArg ((nerveMap (Arrow.leftFunc ⋙ CategoryOfElements.π _ ⋙
        CategoryTheory.Prod.snd HeckeOperation.{u} (CommAlgCat.{u} k))).app _)
          (hLe e)).trans ?_
      exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    · rw [← Category.assoc, ι₁_nerveArrowCylinder, ι₁_fst_assoc]
      refine hom_ext_of_app_one fun z => ?_
      let e : SSet.Edge (C.δ 1 z) (C.δ 0 z) := SSet.Edge.mk z rfl rfl
      refine Eq.trans ?_ (congrArg ((nerveMap (CategoryOfElements.π _ ⋙
        CategoryTheory.Prod.snd HeckeOperation.{u} (CommAlgCat.{u} k))).app _)
          (hmk β e)).symm
      refine (congrArg ((nerveMap (Arrow.rightFunc ⋙ CategoryOfElements.π _ ⋙
        CategoryTheory.Prod.snd HeckeOperation.{u} (CommAlgCat.{u} k))).app _)
          (hLe e)).trans ?_
      exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    · refine (congrArg ((nerveMap (CategoryOfElements.π _ ⋙
        CategoryTheory.Prod.snd HeckeOperation.{u} (CommAlgCat.{u} k))).app _)
          (arrowCylinder_component.{u + 1, u} L c)).trans ?_
      rw [show L.app _ c = nerveEquiv.symm (obj c) from nerveLift_app_zero _ _ _ _ c,
        Equiv.apply_symm_apply]
      change _ = (nerveMap _).app _ ((nerveMap _).app _ (β.app _ (C.σ 0 c)))
      rw [σ_naturality_apply, show β.app _ c = ComposableArrows.mk₀ (y c) from
        ComposableArrows.ext₀ rfl, nerve.σ₀_mk₀_eq]
      exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The operation of a chain of operations with algebras. -/
theorem reducedHeckeChains_fst {k : Type u} [Field k] : reducedHeckeChains (k := k) ≫
    heckeNerveMap (CategoryTheory.Prod.fst HeckeOperation.{u} (CommAlgCat.{u} k)) =
    fst _ _ :=
  rfl

/-- The algebra of a chain of operations with algebras. -/
theorem reducedHeckeChains_snd {k : Type u} [Field k] : reducedHeckeChains (k := k) ≫
    nerveMap (CategoryTheory.Prod.snd HeckeOperation.{u} (CommAlgCat.{u} k)) =
    snd _ _ ≫ animatedAlgebras.reducedPiZero k :=
  rfl

/-- Chains in a product of categories are determined by their two components. -/
theorem nerve_prod_hom_ext {D' : Type (u + 1)} [Category.{u} D']
    {φ ψ : C ⟶ nerve (HeckeOperation.{u} × D')}
    (h : φ ≫ heckeNerveMap (CategoryTheory.Prod.fst _ D') =
      ψ ≫ heckeNerveMap (CategoryTheory.Prod.fst _ D'))
    (h' : φ ≫ nerveMap (CategoryTheory.Prod.snd HeckeOperation.{u} D') =
      ψ ≫ nerveMap (CategoryTheory.Prod.snd HeckeOperation.{u} D')) : φ = ψ :=
  NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => by
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app h d) x
    have e' := ConcreteCategory.congr_hom (NatTrans.congr_app h' d) x
    exact (congrArg₂ (fun (c : ComposableArrows HeckeOperation.{u} _)
      (c' : ComposableArrows D' _) =>
      Functor.prod' c c') e e'))

/-- **A family of arrows that keep the tuples lifts to the tuples from its end**, over a
constant algebra. -/
theorem exists_tuple_lift (θ : C ⟶ nerve (Arrow HeckeOperation.{u}))
    (hθ : ∀ c, KeepsTuples X (arrowAt θ c).hom) (γ : C ⟶ (heckeTuples X).left)
    (hγ : γ ≫ (heckeTuples X).hom ≫ fst _ _ = θ ≫ nerveMap Arrow.rightFunc) :
    ∃ τ : C ⊗ Δ[1] ⟶ (heckeTuples X).left,
      ι₁ ≫ τ = γ ∧ τ ≫ (heckeTuples X).hom = lift (nerveArrowCylinder θ)
        (fst _ _ ≫ γ ≫ (heckeTuples X).hom ≫ snd _ _) := by
  have hπ : ∀ {Z : SSet.{u + 1}} (Φ : nerve (HeckeOperationWithAlgebra k) ⟶ Z),
      (γ ≫ tupleChains X) ≫ nerveMap (CategoryOfElements.π _) ≫ Φ =
        γ ≫ (heckeTuples X).hom ≫ reducedHeckeChains ≫ Φ := fun Φ => by
    rw [Category.assoc, ← Category.assoc (tupleChains X), tupleChains_π, Category.assoc]
  obtain ⟨G, hG₁, hGop, hGalg⟩ := exists_tuple_cylinder θ hθ (γ ≫ tupleChains X) (by
    rw [hπ, reducedHeckeChains_fst]
    exact hγ)
  let τ : C ⊗ Δ[1] ⟶ (heckeTuples X).left := pullback.lift
    (lift (nerveArrowCylinder θ) (fst _ _ ≫ γ ≫ (heckeTuples X).hom ≫ snd _ _)) G (by
      refine nerve_prod_hom_ext ?_ ?_
      · refine (Category.assoc _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans hGop).symm)
        rw [reducedHeckeChains_fst, lift_fst]
      · refine (Category.assoc _ _ _).trans
          (Eq.trans ?_ ((Category.assoc _ _ _).trans hGalg).symm)
        rw [reducedHeckeChains_snd, lift_snd_assoc, hπ, reducedHeckeChains_snd]
        simp only [Category.assoc])
  refine ⟨τ, pullback.hom_ext ?_ ?_, pullback.lift_fst _ _ _⟩
  · refine (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    change _ = γ ≫ (heckeTuples X).hom
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ι₁_nerveArrowCylinder, ← hγ]
      exact (Category.assoc _ _ _).symm
    · rw [Category.assoc, lift_snd, ι₁_fst_assoc]
      exact (Category.assoc _ _ _).symm
  · exact (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) (pullback.lift_snd _ _ _)).trans hG₁)

end LanglandsTheory.SpectralFibration
