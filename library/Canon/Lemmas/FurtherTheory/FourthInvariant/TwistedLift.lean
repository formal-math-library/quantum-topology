/-
Lifts into the braided autoequivalences twisted by a cocycle of invertible objects.
-/
import Canon.Lemmas.CategoricalGroup.Lifts
import Canon.Lemmas.TensorCat.GradedExtension.BraidedTwist
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.InvertibleAut
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ObstructionClass
import Canon.Lemmas.TensorCat.Picard.SelfTransport
import Canon.TensorCat.Picard.LiftRealisation

/-!
# Lifts twisted by a cocycle of invertible objects

Let `z` be a 2-cocycle of a group `G` with values in the invertible objects of a non-degenerate
braided fusion category `C`.  Its double braidings twist the trivial lift `G → Aut^br(C)`.  The
twisted lift is realised by `C` in every degree with the products `(m, n) ↦ z_{g,h} ⊗ (m ⊗ n)`, and
the pentagons fail by the braiding of `z_{g,h}` with `z_{l,n}`.

* `FurtherTheory.FourthInvariant.LineCocycle.lift`: the lift.
* `FurtherTheory.FourthInvariant.LineCocycle.isFourthObstruction_lift`: its fourth obstruction.
-/

noncomputable section

namespace FurtherTheory.FourthInvariant

open CategoryTheory MonoidalCategory IsCategoricalGroup TensorCat SemisimpleModuleCat BimodClass

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u t

section Product

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]
  {A B D E : C.carrier}

theorem twistAssocApp_naturality₁ (ψ : A ⊗ B ≅ D ⊗ E) {m m' : C.carrier} (f : m ⟶ m')
    (n x : C.carrier) :
    A ◁ (B ◁ (f ▷ n)) ▷ x ≫ (twistAssocApp ψ m' n x).hom =
      (twistAssocApp ψ m n x).hom ≫ D ◁ f ▷ (E ⊗ n ⊗ x) := by
  simpa using twistAssocApp_naturality ψ f (𝟙 n) (𝟙 x)

theorem twistAssocApp_naturality₂ (ψ : A ⊗ B ≅ D ⊗ E) (m : C.carrier) {n n' : C.carrier}
    (g : n ⟶ n') (x : C.carrier) :
    A ◁ (B ◁ (m ◁ g)) ▷ x ≫ (twistAssocApp ψ m n' x).hom =
      (twistAssocApp ψ m n x).hom ≫ D ◁ m ◁ (E ◁ (g ▷ x)) := by
  simpa using twistAssocApp_naturality ψ (𝟙 m) g (𝟙 x)

theorem twistAssocApp_self_left (ψ : A ⊗ B ≅ D ⊗ E) (m b n x : C.carrier) :
    A ◁ (B ◁ ((β_ m b).inv ▷ n ≫ (α_ m b n).hom)) ▷ x ≫ (twistAssocApp ψ m (b ⊗ n) x).hom ≫
        D ◁ m ◁ (E ◁ (α_ b n x).hom ≫ (α_ E b (n ⊗ x)).inv ≫ (β_ E b).hom ▷ (n ⊗ x) ≫
          (α_ b E (n ⊗ x)).hom) =
      (twistAssocApp ψ (b ⊗ m) n x).hom ≫
        D ◁ ((β_ m b).inv ▷ (E ⊗ n ⊗ x) ≫ (α_ m b (E ⊗ n ⊗ x)).hom) := by
  rw [MonoidalCategory.whiskerLeft_comp B, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp A,
    Category.assoc, twistAssocApp_balancing_left, ← Category.assoc, twistAssocApp_naturality₁,
    Category.assoc, ← MonoidalCategory.whiskerLeft_comp]

theorem twistAssocApp_self_middle (ψ : A ⊗ B ≅ D ⊗ E) (m n g x : C.carrier) :
    A ◁ (B ◁ (((α_ m g n).inv ≫ (β_ m g).hom ▷ n) ≫ (α_ g m n).hom) ≫
          (α_ B g (m ⊗ n)).inv ≫ (β_ B g).hom ▷ (m ⊗ n) ≫ (α_ g B (m ⊗ n)).hom) ▷ x ≫
        A ◁ ((β_ (B ⊗ m ⊗ n) g).inv ▷ x ≫ (α_ (B ⊗ m ⊗ n) g x).hom) ≫
          (twistAssocApp ψ m n (g ⊗ x)).hom =
      (twistAssocApp ψ m (g ⊗ n) x).hom ≫
        D ◁ m ◁ (E ◁ ((β_ n g).inv ▷ x ≫ (α_ n g x).hom)) := by
  have key : (B ◁ (((α_ m g n).inv ≫ (β_ m g).hom ▷ n) ≫ (α_ g m n).hom) ≫
        (α_ B g (m ⊗ n)).inv ≫ (β_ B g).hom ▷ (m ⊗ n) ≫ (α_ g B (m ⊗ n)).hom) ≫
          (β_ (B ⊗ m ⊗ n) g).inv =
      B ◁ (m ◁ (β_ n g).inv) ≫ B ◁ (α_ m n g).inv ≫ (α_ B (m ⊗ n) g).inv := by
    simp [BraidedCategory.braiding_tensor_left_inv]
  have h := twistAssocApp_balancing_right ψ m n g x
  generalize B ◁ (((α_ m g n).inv ≫ (β_ m g).hom ▷ n) ≫ (α_ g m n).hom) ≫
    (α_ B g (m ⊗ n)).inv ≫ (β_ B g).hom ▷ (m ⊗ n) ≫ (α_ g B (m ⊗ n)).hom = P at key ⊢
  generalize B ◁ (α_ m n g).inv ≫ (α_ B (m ⊗ n) g).inv = Q at key h
  calc
    _ = A ◁ (P ≫ (β_ (B ⊗ m ⊗ n) g).inv) ▷ x ≫ A ◁ (α_ (B ⊗ m ⊗ n) g x).hom ≫
        (twistAssocApp ψ m n (g ⊗ x)).hom := by
      simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = A ◁ (B ◁ (m ◁ (β_ n g).inv)) ▷ x ≫ A ◁ Q ▷ x ≫ A ◁ (α_ (B ⊗ m ⊗ n) g x).hom ≫
        (twistAssocApp ψ m n (g ⊗ x)).hom := by
      rw [key]
      simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = _ := by
      rw [h, ← Category.assoc, twistAssocApp_naturality₂]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

theorem twistAssocApp_self_right (ψ : A ⊗ B ≅ D ⊗ E) (m n x d : C.carrier) :
    (A ◁ (((α_ (B ⊗ m ⊗ n) d x).inv ≫ (β_ (B ⊗ m ⊗ n) d).hom ▷ x) ≫
            (α_ d (B ⊗ m ⊗ n) x).hom) ≫
          (α_ A d ((B ⊗ m ⊗ n) ⊗ x)).inv ≫ (β_ A d).hom ▷ ((B ⊗ m ⊗ n) ⊗ x) ≫
            (α_ d A ((B ⊗ m ⊗ n) ⊗ x)).hom) ≫
        d ◁ (twistAssocApp ψ m n x).hom =
      (twistAssocApp ψ m n (d ⊗ x)).hom ≫
        D ◁ m ◁ (E ◁ (((α_ n d x).inv ≫ (β_ n d).hom ▷ x) ≫ (α_ d n x).hom) ≫
          (α_ E d (n ⊗ x)).inv ≫ (β_ E d).hom ▷ (n ⊗ x) ≫ (α_ d E (n ⊗ x)).hom) ≫
        D ◁ (((α_ m d (E ⊗ n ⊗ x)).inv ≫ (β_ m d).hom ▷ (E ⊗ n ⊗ x)) ≫
          (α_ d m (E ⊗ n ⊗ x)).hom) ≫
          (α_ D d (m ⊗ E ⊗ n ⊗ x)).inv ≫ (β_ D d).hom ▷ (m ⊗ E ⊗ n ⊗ x) ≫
            (α_ d D (m ⊗ E ⊗ n ⊗ x)).hom := by
  let χ : A ⊗ B ⊗ m ⊗ n ⟶ D ⊗ m ⊗ E ⊗ n :=
    𝟙 _ ⊗≫ ψ.hom ▷ (m ⊗ n) ⊗≫ D ◁ (β_ E m).hom ▷ n ⊗≫ 𝟙 _
  have hχ (y : C.carrier) : (twistAssocApp ψ m n y).hom = 𝟙 _ ⊗≫ χ ▷ y ⊗≫ 𝟙 _ := by
    rw [twistAssocApp_hom]
    simp only [χ]
    monoidal
  rw [hχ, hχ]
  calc
    _ = 𝟙 _ ⊗≫ ((β_ (A ⊗ B ⊗ m ⊗ n) d).hom ≫ d ◁ χ) ▷ x ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_tensor_left_hom A]
      monoidal
    _ = 𝟙 _ ⊗≫ (χ ▷ d ≫ (β_ (D ⊗ m ⊗ E ⊗ n) d).hom) ▷ x ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_naturality_left]
    _ = _ := by
      rw [BraidedCategory.braiding_tensor_left_hom D, BraidedCategory.braiding_tensor_left_hom m,
        BraidedCategory.braiding_tensor_left_hom E]
      monoidal

variable [IsSemisimple C.carrier]

/-- Multiplication by `z` on the left, a module functor of `C` through the braiding. -/
def mulSelf (z : C.carrier) : (self C).toBimod ⟶ (self C).toBimod :=
  let F := FinBimodCat.braidedMul z
  @moduleFunctor k _ C _ (self C) (self C) F.toFunctor F.leftLinear F.isRightExactLinear

/-- The product `(m, n) ↦ z ⊗ (m ⊗ n)` of two copies of `C`. -/
def mulComposite (z : C.carrier) (hz : (FinBimodCat.braidedMul z).toFunctor.IsEquivalence) :
    FinBimodCat.Composite (self C).toBimod (self C).toBimod (self C).toBimod :=
  (selfComposite (self C)).postcomp (mulSelf z) hz

theorem isModuleComposite_mulComposite (z : C.carrier)
    (hz : (FinBimodCat.braidedMul z).toFunctor.IsEquivalence) :
    IsModuleComposite (mulComposite z hz) :=
  isModuleComposite_postcomp (isModuleComposite_selfComposite (self C)) (fun _ _ => rfl) hz

/-- The associativity isomorphism of such products given by `ψ`. -/
def mulAssocIso (hA : (FinBimodCat.braidedMul A).toFunctor.IsEquivalence)
    (hB : (FinBimodCat.braidedMul B).toFunctor.IsEquivalence)
    (hD : (FinBimodCat.braidedMul D).toFunctor.IsEquivalence)
    (hE : (FinBimodCat.braidedMul E).toFunctor.IsEquivalence) (ψ : A ⊗ B ≅ D ⊗ E) :
    BimodClass.AssocIso (mulComposite B hB) (mulComposite A hA) (mulComposite E hE)
      (mulComposite D hD) where
  iso m n x := twistAssocApp ψ m n x
  iso_naturality f g h := twistAssocApp_naturality ψ f g h
  iso_balancing_left m b n x := twistAssocApp_self_left ψ m b n x
  iso_balancing_right m n g x := twistAssocApp_self_middle ψ m n g x
  iso_left α m n x := twistAssocApp_left ψ α m n x
  iso_right m n x d := twistAssocApp_self_right ψ m n x d

end Product

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]
  {G : Type t} [Group G]

/-- The double braiding of `b` with `z ⊗ (m ⊗ n)`, from those of `b` with the three factors. -/
theorem doubleBraiding_line {A : Type u} [Category.{v} A] [MonoidalCategory A]
    [BraidedCategory A] {z : A} (hz : IsInvertible z) (b m n : A) :
    (β_ b (z ⊗ m ⊗ n)).hom ≫ (β_ (z ⊗ m ⊗ n) b).hom =
      (((α_ b z (m ⊗ n)).inv ≫ (β_ b z).hom ▷ (m ⊗ n) ≫ (α_ z b (m ⊗ n)).hom) ≫
          z ◁ (α_ b m n).inv) ≫ z ◁ ((β_ b m).hom ▷ n ≫ (α_ m b n).hom) ≫
        z ◁ m ◁ ((β_ b n).hom ≫ (β_ n b).hom) ≫ z ◁ ((α_ m b n).inv ≫ (β_ b m).inv ▷ n) ≫
          z ◁ ((β_ b m).hom ≫ (β_ m b).hom) ▷ n ≫
            (z ◁ (α_ b m n).hom ≫ (α_ z b (m ⊗ n)).inv ≫ (β_ b z).inv ▷ (m ⊗ n) ≫
              (α_ b z (m ⊗ n)).hom) ≫ monodromyApp hz b ▷ (z ⊗ m ⊗ n) := by
  have h : (β_ b z).inv ▷ (m ⊗ n) ≫ (α_ b z (m ⊗ n)).hom ≫ monodromyApp hz b ▷ (z ⊗ m ⊗ n) =
      (β_ z b).hom ▷ (m ⊗ n) ≫ (α_ b z (m ⊗ n)).hom := by
    rw [← associator_naturality_left, monodromyApp_whiskerRight, ← comp_whiskerRight_assoc,
      Iso.inv_hom_id_assoc]
  simp only [Category.assoc, h]
  simp [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom]

variable (C G) in
/-- A 2-cocycle of invertible objects, with isomorphisms for the cocycle law. -/
structure LineCocycle where
  /-- The objects. -/
  line : G → G → C.carrier
  /-- They are invertible. -/
  isInvertible (g h : G) : IsInvertible (line g h)
  /-- The cocycle law. -/
  iso {g h l gh hl : G} (p : g * h = gh) (q : h * l = hl) :
    line gh l ⊗ line g h ≅ line g hl ⊗ line h l

namespace LineCocycle

variable (z : LineCocycle C G)

theorem isTwistedCocycle : IsTwistedCocycle
    (fun g => (MonoidalFunctor.trivial (Discrete G) (BraidedAutGroupoid k C.carrier)).obj ⟨g⟩)
    fun p => monodromyUnitAut k (z.isInvertible p.1 p.2) := fun g h l => by
  change conj (𝟙_ (BraidedAutGroupoid k C.carrier)) _ * _ = _
  rw [conj_unit, MulAut.one_apply]
  refine Iso.ext (BraidedEquivalenceGroupoid.hom_ext fun x => ?_)
  change monodromyApp (z.isInvertible g (h * l)) x ≫ monodromyApp (z.isInvertible h l) x =
    monodromyApp (z.isInvertible g h) x ≫ monodromyApp (z.isInvertible (g * h) l) x
  rw [monodromyApp_comp, monodromyApp_comp]
  exact monodromyApp_congr _ (β_ _ _ ≪≫ (z.iso rfl rfl).symm) _ x

/-- The monoidal functor to `Aut^br(C)` with trivial objects, whose tensorators are the monoidal
automorphisms of the identity given by the cocycle. -/
def lift : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier) :=
  twist (MonoidalFunctor.trivial _ _) _ z.isTwistedCocycle

theorem autTensorator_lift {g h m : G} (e : g * h = m) (b : C.carrier) :
    autTensorator z.lift e b = monodromyApp (z.isInvertible g h) b := by
  subst e
  refine (Category.comp_id _).trans ?_
  have h₁ := change_hom
    (functorFamily (MonoidalFunctor.trivial (Discrete G) (BraidedAutGroupoid k C.carrier)))
    (fun p => monodromyUnitAut k (z.isInvertible p.1 p.2)) g h
  have h₃ := unitAct_unit (monodromyUnitAut k (z.isInvertible g h))
  let ev := fun f : 𝟙_ (BraidedAutGroupoid k C.carrier) ⊗ 𝟙_ _ ⟶ 𝟙_ _ =>
    (f.iso.hom.hom.hom.app b : b ⟶ b)
  let ev' := fun f : Aut (𝟙_ (BraidedAutGroupoid k C.carrier)) =>
    (f.hom.iso.hom.hom.hom.app b : b ⟶ b)
  have h₂ : ev _ = ev _ := congrArg ev h₁
  refine h₂.trans ?_
  have h₄ : ev' _ = ev' _ := congrArg ev' h₃
  exact (Category.id_comp (ev' _)).trans h₄

section Realisation

variable [IsSemisimple C.carrier]

/-- The lift is realised by `C` in every degree. -/
def realisation (hC : IsFusion k C.carrier ∧ HasTrivialMugerCenter C.carrier)
    (hz : ∀ g h, (@FinBimodCat.braidedMul k _ C (reverseBraiding C.carrier)
      (z.line g h)).toFunctor.IsEquivalence) :
    LiftRealisation z.lift where
  isNondegenerate := hC
  module _ := SemisimpleModuleCat.self C
  isInvertible _ := @SemisimpleModuleCat.isInvertible_self k _ C (reverseBraiding C.carrier) _
  twist _ (b : C.carrier) (m : C.carrier) := β_ b m ≪≫ β_ m b
  twist_naturality _ {b b'} {m m'} f f' := by
    change (f ⊗ₘ f') ≫ (β_ b' m').hom ≫ (β_ m' b').hom =
      ((β_ b m).hom ≫ (β_ m b).hom) ≫ (f ⊗ₘ f')
    rw [BraidedCategory.braiding_naturality_assoc, BraidedCategory.braiding_naturality,
      Category.assoc]
  twist_action _ (b : C.carrier) (a : C.carrier) (m : C.carrier) := by
    change (β_ b (a ⊗ m)).hom ≫ (β_ (a ⊗ m) b).hom =
      (α_ b a m).inv ≫ (β_ b a).hom ▷ m ≫ (α_ a b m).hom ≫
        a ◁ ((β_ b m).hom ≫ (β_ m b).hom) ≫
          (α_ a b m).inv ≫ (β_ a b).hom ▷ m ≫ (α_ b a m).hom
    simp [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom]
  twist_tensor _ (b : C.carrier) (b' : C.carrier) (m : C.carrier) := by
    change (β_ (b ⊗ b') m).hom ≫ (β_ m (b ⊗ b')).hom =
      (β_ b' b).inv ▷ m ≫ (α_ b' b m).hom ≫ b' ◁ ((β_ b m).hom ≫ (β_ m b).hom) ≫
        (α_ b' b m).inv ≫ (β_ b' b).hom ▷ m ≫ (α_ b b' m).hom ≫
          b ◁ ((β_ b' m).hom ≫ (β_ m b').hom) ≫ (α_ b b' m).inv ≫ 𝟙 (b ⊗ b') ▷ m
    rw [← cancel_epi ((α_ b' b m).inv ≫ (β_ b' b).hom ▷ m)]
    have key := BraidedCategory.braiding_naturality_right b' ((β_ b m).hom ≫ (β_ m b).hom)
    simp only [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom,
      MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc, id_whiskerRight,
      Category.comp_id, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
      hom_inv_whiskerRight_assoc] at key ⊢
    simp only [← Category.assoc] at key
    replace key := congrArg (fun f => f ≫ (α_ b m b').hom) key
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at key
    rw [← reassoc_of% key]
  product {g h _} _ := @mulComposite k _ C (reverseBraiding C.carrier) _ (z.line g h) (hz g h)
  product_isModuleComposite {g h _} _ :=
    @isModuleComposite_mulComposite k _ C (reverseBraiding C.carrier) _ (z.line g h) (hz g h)
  twist_product {g h f} e (b : C.carrier) (m : C.carrier) (n : C.carrier) := by
    rw [autTensorator_lift]
    exact doubleBraiding_line (z.isInvertible g h) b m n

end Realisation

/-- **The fourth obstruction of the twisted lift** is the class by which the isomorphisms of the
cocycle law fail to commute, the braiding exchanging `z_{g,h}` and `z_{l,n}`. -/
theorem isFourthObstruction_lift [IsSemisimple C.carrier] {G : Type (max w t)} [Group G]
    (z : LineCocycle C G)
    (hC : IsFusion k C.carrier ∧ HasTrivialMugerCenter C.carrier)
    (x : groupCohomology.cocycles (trivialUnitsModule.{w, t} k G) 4)
    (hx : ∀ {g h l n gh hl ln ghl hln : G} (p₁ : g * h = gh) (p₂ : h * l = hl) (p₃ : l * n = ln)
      (p₄ : gh * l = ghl) (p₅ : g * hl = ghl) (p₆ : hl * n = hln) (p₇ : h * ln = hln),
      (α_ _ _ _).inv ≫ (z.iso p₄ p₃).hom ▷ z.line g h ≫ (α_ _ _ _).hom ≫
          z.line gh ln ◁ (β_ (z.line g h) (z.line l n)).inv ≫ (α_ _ _ _).inv ≫
            (z.iso p₁ p₇).hom ▷ z.line l n ≫ (α_ _ _ _).hom =
        ((Additive.toMul (groupCohomology.iCocycles (trivialUnitsModule.{w, t} k G) 4 x
            ![g, h, l, n]).down : kˣ) : k) •
          (z.line ghl n ◁ (z.iso p₁ p₂).hom ≫ (α_ _ _ _).inv ≫
            (z.iso p₅ p₆).hom ▷ z.line h l ≫ (α_ _ _ _).hom ≫
              z.line g hln ◁ (z.iso p₂ p₃).hom)) :
    IsFourthObstruction.{w, v, u, t} z.lift (groupCohomology.π _ 4 x) := by
  have hz (g h : G) : (@FinBimodCat.braidedMul k _ C (reverseBraiding C.carrier)
      (z.line g h)).toFunctor.IsEquivalence := by
    obtain ⟨y, ⟨e₁⟩, ⟨e₂⟩⟩ := (exists_exactPairing_isIso_iff _).1 (z.isInvertible g h)
    exact @FinBimodCat.isEquivalence_braidedMul k _ C (reverseBraiding C.carrier) _ _ e₁ e₂
  refine ⟨z.realisation hC hz, fun {g h l gh hl m} p q p' q' =>
    @mulAssocIso k _ C (reverseBraiding C.carrier) _ _ _ _ _ (hz _ _) (hz _ _) (hz _ _) (hz _ _)
      (z.iso p q), x, rfl, ?_⟩
  intro g h l n gh hl ln ghl hln m p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀ b₁ b₂ b₃ b₄
  exact @twistAssocApp_pentagon k _ C (reverseBraiding C.carrier) _ _ _ _ _ _ _ _ _ _
    (z.iso p₄ p₃) (z.iso p₁ p₇) (z.iso p₁ p₂) (z.iso p₅ p₆) (z.iso p₂ p₃) _
      (hx p₁ p₂ p₃ p₄ p₅ p₆ p₇) b₁ b₂ b₃ b₄

end LineCocycle

end FurtherTheory.FourthInvariant

end
