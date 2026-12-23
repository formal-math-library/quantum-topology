import Canon.Lemmas.FurtherTheory.InfinityCat.LocalizationOfFibres
import Canon.Lemmas.InfinityCat.ConstantTruthSection
import Canon.Lemmas.InfinityCat.CoreKanComplex
import Canon.Lemmas.InfinityCat.KanInvertible
import Canon.Lemmas.InfinityCat.PathObjectLocalization.Projection
import Canon.Lemmas.InfinityCat.UnitObjects
import Canon.AlgebraicTopology.HomotopyColimit.Cofinality
import Mathlib.CategoryTheory.Category.ULift

/-!
# Lifts of chains along a faithful functor

Let `p` be a faithful functor from a category `A` to a category `B`, for instance a functor on a
preorder.  The chains in `A`, with the operators up to vertical morphisms, are opfibred over the
chains in `B`.  If the lifts of every chain in `B` form a preorder with weakly contractible nerve,
the nerve of the chains in `B` is the localization of the nerve of these chains at the vertical
morphisms.

## Main results

* `FurtherNotions.GluedExcision.isLocalizationAt_base`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open InfinityCat CobordismGeneral.Localisation

namespace FurtherNotions.GluedExcision

section Contractible

variable {K M E : SSet.{u}}

/-- A diagram of equivalences on a weakly contractible simplicial set is constant. -/
theorem exists_natEquiv_const [Quasicategory K] [Quasicategory E] (hK : IsContractible K)
    (f : K ⟶ E) (hf : ∀ e, E.IsInvertibleEdge (f.app _ e)) :
    ∃ x : E _⦋0⦌, NatEquiv (SSet.const x) f := by
  have := kanComplex_core_of_innerHorns E
  have : Quasicategory (core E : SSet.{u}) := inferInstance
  let f' : K ⟶ (core E : SSet.{u}) := Subcomplex.lift f (by
    rintro d _ ⟨x, rfl⟩ e
    rw [← NatTrans.naturality_apply]
    exact (isInvertibleEdge_iff_edge (Edge.mk' _)).2 (hf _))
  have key : ∀ a b : K ⟶ (core E : SSet.{u}),
      Relation.EqvGen (fun a b => Nonempty (SSet.Homotopy a b)) a b → NatEquiv a b := by
    intro a b h
    induction h with
    | rel a b h =>
      obtain ⟨H⟩ := h
      exact natEquiv_of_areNaturallyEquivalent
        ⟨H.h, H.h₀, H.h₁, fun k => isInvertibleEdge_of_kanComplex _⟩
    | refl a => exact ⟨Iso.refl _⟩
    | symm _ _ _ ih => exact natEquiv_symm ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact natEquiv_trans ih₁ ih₂
  obtain ⟨h, hh⟩ := (hK (core E : SSet.{u})).1 f'
  refine ⟨(core E).ι.app _ (SSet.yonedaEquiv h), ?_⟩
  have := natEquiv_comp_right (key _ _ hh) (core E).ι
  rwa [← SSet.yonedaEquiv.symm_apply_apply h, SSet.yonedaEquiv_symm_zero, comp_const,
    const_comp] at this

/-- A map from a weakly contractible simplicial set to a point is a localization at all edges. -/
theorem isLocalizationAt_of_isContractible [Quasicategory K] [Quasicategory M]
    (hK : IsContractible K) (k : K _⦋0⦌) (hM : ∀ {Z : SSet.{u}} (f g : Z ⟶ M), f = g) (m : K ⟶ M) :
    IsLocalizationAt (fun _ => True) m := by
  refine isLocalizationAt_of_extension (fun e _ => ?_) (fun E _ f hf => ?_) fun E _ f g h => ?_
  · rw [show m.app _ e = (Edge.id (M.δ 1 (m.app _ e))).edge from
      SSet.yonedaEquiv.symm.injective (hM _ _)]
    exact ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩
  · obtain ⟨x, hx⟩ := exists_natEquiv_const hK f fun e => hf e trivial
    exact ⟨SSet.const x, by rwa [comp_const]⟩
  · have := natEquiv_comp_left (SSet.const k : M ⟶ K) h
    rwa [← Category.assoc, ← Category.assoc, hM (SSet.const k ≫ m) (𝟙 M),
      Category.id_comp, Category.id_comp] at this

end Contractible

variable {A B : Type u} [SmallCategory A] [SmallCategory B] (p : A ⥤ B)

/-- There is a morphism that `p` sends to an identity. -/
def IsVertical (a b : A) : Prop :=
  ∃ (f : a ⟶ b) (e : p.obj a = p.obj b), p.map f = eqToHom e

theorem isVertical_refl (a : A) : IsVertical p a a :=
  ⟨𝟙 a, rfl, p.map_id a⟩

variable {p} in
theorem IsVertical.trans {a b c : A} (h : IsVertical p a b) (h' : IsVertical p b c) :
    IsVertical p a c := by
  obtain ⟨f, e, he⟩ := h
  obtain ⟨g, e', he'⟩ := h'
  exact ⟨f ≫ g, e.trans e', by rw [p.map_comp, he, he', eqToHom_trans]⟩

/-- A chain in `A`. -/
structure LiftedChain (p : A ⥤ B) : Type u where
  /-- The length. -/
  len : SimplexCategory
  /-- The chain. -/
  chain : ComposableArrows A len.len

namespace LiftedChain

variable {p}

/-- An operator from a chain to another, up to vertical morphisms. -/
structure Hom (x y : LiftedChain p) : Type u where
  /-- The operator. -/
  operator : y.len ⟶ x.len
  image_eq : (SimplexCategory.toCat.map operator).toFunctor ⋙ x.chain ⋙ p = y.chain ⋙ p
  isVertical : ∀ i, IsVertical p (x.chain.obj (operator.toOrderHom i)) (y.chain.obj i)

instance : Category (LiftedChain p) where
  Hom := Hom
  id x := ⟨𝟙 _, rfl, fun i => isVertical_refl p _⟩
  comp f g := ⟨g.operator ≫ f.operator, (congrArg
    ((SimplexCategory.toCat.map g.operator).toFunctor ⋙ ·) f.image_eq).trans g.image_eq, fun i =>
      (f.isVertical (g.operator.toOrderHom i)).trans (g.isVertical i)⟩

variable (p) in
/-- The image of a chain. -/
def base : LiftedChain p ⥤ ULiftHom.{u} (nerve B).Elements where
  obj x := ULiftHom.objUp ⟨op x.len, x.chain ⋙ p⟩
  map {x y} f := ULift.up ⟨f.operator.op, f.image_eq⟩

theorem hom_ext {x y : LiftedChain p} {f g : x ⟶ y} (h : f.operator = g.operator) : f = g := by
  cases f
  cases g
  cases h
  rfl

/-- Applying an operator to a chain is cocartesian. -/
theorem exists_isStronglyCocartesian (x : LiftedChain p) {i : ULiftHom.{u} (nerve B).Elements}
    (f : (base p).obj x ⟶ i) :
    ∃ (y : LiftedChain p) (φ : x ⟶ y), (base p).IsStronglyCocartesian f φ := by
  obtain ⟨⟨m⟩, τ⟩ := i
  obtain ⟨(g : (op x.len : SimplexCategoryᵒᵖ) ⟶ op m),
    (hg : (nerve B).map g (x.chain ⋙ p) = τ)⟩ := f
  subst hg
  let y : LiftedChain p := ⟨m, (SimplexCategory.toCat.map g.unop).toFunctor ⋙ x.chain⟩
  let φ : x ⟶ y := ⟨g.unop, rfl, fun _ => isVertical_refl p _⟩
  refine ⟨y, φ, @Functor.IsStronglyCocartesian.mk _ _ _ _ _ _ _ _ _ _ _
    (IsHomLift.map (base p) φ) fun {z} h ψ hψ => ?_⟩
  have e := @IsHomLift.eq_of_isHomLift _ _ _ _ (base p) x z _ ψ hψ
  have e' : h.down.1.unop ≫ g.unop = ψ.operator :=
    congrArg (fun k : (base p).obj x ⟶ (base p).obj z => k.down.1.unop) e
  let χ : y ⟶ z := ⟨h.down.1.unop, by
    have := ψ.image_eq
    rwa [← e'] at this, fun i => by
    have := ψ.isVertical i
    rwa [← e'] at this⟩
  refine ⟨χ, ⟨IsHomLift.map (base p) χ, hom_ext e'⟩, fun χ' ⟨hχ', _⟩ => hom_ext ?_⟩
  exact (congrArg (fun k : (base p).obj y ⟶ (base p).obj z => k.down.1.unop)
    (@IsHomLift.eq_of_isHomLift _ _ _ _ (base p) y z h χ' hχ')).symm

/-- A vertical morphism of chains lies over the identity of their image. -/
theorem isHomLift_id {m : SimplexCategory} {c c' : ComposableArrows A m.len}
    (φ : (⟨m, c⟩ : LiftedChain p) ⟶ ⟨m, c'⟩) (hφ : φ.operator = 𝟙 m)
    {τ : ComposableArrows B m.len} (h : c ⋙ p = τ) :
    (base p).IsHomLift (𝟙 (ULiftHom.objUp ⟨op m, τ⟩ : ULiftHom.{u} (nerve B).Elements)) φ := by
  subst h
  obtain ⟨f, hf, hv⟩ := φ
  obtain rfl : f = 𝟙 m := hφ
  have key : ∀ (τ : ComposableArrows B m.len) (_ : c ⋙ p = τ)
      (k : (ULiftHom.objUp ⟨op m, c ⋙ p⟩ : ULiftHom.{u} (nerve B).Elements) ⟶
        ULiftHom.objUp ⟨op m, τ⟩), k.down.1 = 𝟙 _ → ∃ e, k = eqToHom e := by
    rintro _ rfl k hk
    exact ⟨rfl, ULift.ext _ _ (Subtype.ext hk)⟩
  obtain ⟨e, he⟩ := key _ hf
    ((base p).map (⟨𝟙 m, hf, hv⟩ : (⟨m, c⟩ : LiftedChain p) ⟶ ⟨m, c'⟩)) rfl
  exact IsHomLift.of_commsq _ _ _ rfl e.symm ((congrArg (· ≫ _) he).trans
    ((eqToHom_trans _ _).trans (Category.comp_id _).symm))

/-- A morphism of chains of one length over an identity has the identity operator. -/
theorem operator_eq_id {m : SimplexCategory} {c c' : ComposableArrows A m.len}
    (φ : (⟨m, c⟩ : LiftedChain p) ⟶ ⟨m, c'⟩) {i : ULiftHom.{u} (nerve B).Elements}
    (h : (base p).IsHomLift (𝟙 i) φ) : φ.operator = 𝟙 m := by
  have key : ∀ {σ τ : ComposableArrows B m.len}
      (e : (ULiftHom.objUp ⟨op m, σ⟩ : ULiftHom.{u} (nerve B).Elements) = ULiftHom.objUp ⟨op m, τ⟩),
      (eqToHom e).down.1 = 𝟙 (op m) := fun {σ τ} e => by
    obtain rfl : σ = τ := eq_of_heq (Sigma.mk.inj e).2
    rfl
  have h' := IsHomLift.fac' (base p) (𝟙 i) φ
  rw [Category.id_comp, eqToHom_trans] at h'
  exact Quiver.Hom.op_inj ((congrArg (fun k => k.down.1) h').trans (key _))

end LiftedChain

/-- The lifts of a chain, ordered by vertical morphisms. -/
def ChainLift {n : ℕ} (τ : ComposableArrows B n) : Type u :=
  {c : ComposableArrows A n // c ⋙ p = τ}

namespace ChainLift

variable {p}

instance {n : ℕ} (τ : ComposableArrows B n) : Preorder (ChainLift p τ) where
  le x y := ∀ i, IsVertical p (x.1.obj i) (y.1.obj i)
  le_refl _ _ := isVertical_refl p _
  le_trans _ _ _ h h' i := (h i).trans (h' i)

open LiftedChain

/-- The lifts of a chain as chains over it. -/
def toFibre {m : SimplexCategory} (τ : ComposableArrows B m.len) :
    ChainLift p τ ⥤ (base p).Fiber (ULiftHom.objUp ⟨op m, τ⟩) where
  obj x := ⟨⟨m, x.1⟩, congrArg (fun τ : ComposableArrows B m.len =>
    (ULiftHom.objUp ⟨op m, τ⟩ : ULiftHom.{u} (nerve B).Elements)) x.2⟩
  map {x y} h := ⟨(⟨𝟙 m, x.2.trans y.2.symm, leOfHom h⟩ :
    (⟨m, x.1⟩ : LiftedChain p) ⟶ ⟨m, y.1⟩), isHomLift_id _ rfl x.2⟩

/-- The lifts of a chain are the fibre over it. -/
instance isEquivalence_toFibre {m : SimplexCategory} (τ : ComposableArrows B m.len) :
    (toFibre (p := p) τ).IsEquivalence where
  faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  full := ⟨fun {x y} ⟨φ, hφ⟩ => by
    obtain ⟨f, hf, hv⟩ := φ
    obtain rfl : f = 𝟙 m := operator_eq_id _ hφ
    exact ⟨homOfLE hv, rfl⟩⟩
  essSurj := ⟨fun ⟨⟨n, c⟩, h⟩ => by
    obtain ⟨h, h'⟩ := Sigma.mk.inj h
    obtain rfl : n = m := op_injective h
    exact ⟨⟨c, eq_of_heq h'⟩, ⟨Iso.refl _⟩⟩⟩

end ChainLift

/-- The morphisms over identities. -/
def overIdentities : MorphismProperty (LiftedChain p) :=
  fun x _ φ => (LiftedChain.base p).IsHomLift (𝟙 ((LiftedChain.base p).obj x)) φ

open LiftedChain RelativeLocalization in
/-- **If the lifts of every chain form a preorder with weakly contractible nerve, the chains are the
localization of the lifted chains at the vertical morphisms.** -/
theorem isLocalizationAt_base (hp : ∀ {n : ℕ} (τ : ComposableArrows B n),
      Nonempty (ChainLift p τ) ∧ IsContractible (nerve (ChainLift p τ))) :
    IsLocalizationAt (nerveEdges (overIdentities p)) (nerveMap (base p)) := by
  have hW : IsStableVertical (base p) (overIdentities p) :=
    { vertical := fun _ _ _ h => h
      iso := fun _ _ _ _ h => h
      comp := fun x y z f g (hf : (base p).IsHomLift _ _) (hg : (base p).IsHomLift _ _) =>
        IsHomLift.comp_lift_id_right' (base p) _ f ((base p).obj y) g
      transport := fun x x' y y' i j f φ φ' w w' _ _ hw' _ _ => by
        obtain rfl := IsHomLift.domain_eq (base p) (𝟙 j) w'
        exact hw' }
  have hΛ : nerveMap (base p) ≫ 𝟙 _ = nerveMap (base p) := Category.comp_id _
  refine FurtherTheory.isLocalizationAt_of_fibres (fun x _ f => exists_isStronglyCocartesian x f) hW
    (isCoCartesianFibration_id _) hΛ ?_ (fun _ _ => isCoCartesianEdge_id _) ?_
  · intro e he
    obtain ⟨x, y, φ, rfl⟩ := ComposableArrows.mk₁_surjective e
    replace he : (base p).IsHomLift (𝟙 ((base p).obj x)) φ := he
    have : IsIso ((base p).map φ) := by
      rw [IsHomLift.fac' (base p) (𝟙 ((base p).obj x)) φ]
      infer_instance
    rw [nerveMap_app_mk₁]
    exact isInvertibleEdge_nerve_mk₁ _
  · intro i
    have := quasicategory_fibre (𝟙 (nerve (ULiftHom.{u} (nerve B).Elements))) (nerveEquiv.symm i)
    obtain ⟨⟨m⟩, (τ : ComposableArrows B m.len)⟩ := i
    have hall : ∀ {x y : (base p).Fiber (ULiftHom.objUp ⟨op m, τ⟩)} (f : x ⟶ y),
        overIdentities p f.1 := fun {x y} f => by
      change (base p).IsHomLift (𝟙 ((base p).obj x.1)) f.1
      rw [show (base p).obj x.1 = _ from x.2]
      exact f.2
    refine FurtherTheory.isLocalizationAt_of_equivalence_comp (ChainLift.toFibre τ)
      (fun x y f _ => hall f) (fun _ _ _ f g hf hg => hall _) ?_
    obtain ⟨⟨k⟩, hτ⟩ := hp τ
    refine (congrArg (fun S => IsLocalizationAt S _) (funext fun e => propext
      ⟨fun _ => hall _, fun _ => trivial⟩)).mp (isLocalizationAt_of_isContractible hτ
        (nerveEquiv.symm k) (fun f g => ?_) _)
    exact TruthSection.hom_ext_fibre_id _ f g

end FurtherNotions.GluedExcision
