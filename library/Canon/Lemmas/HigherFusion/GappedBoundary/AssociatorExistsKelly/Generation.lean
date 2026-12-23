/-
Relative Deligne–Kelly products are generated under finite colimits by the products of objects,
and consequences for families of balanced functors.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.InducedFunctorKelly
import Mathlib.CategoryTheory.Limits.FullSubcategory
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Generation of relative Deligne–Kelly products, and families of balanced functors

* `HigherFusion.prop_of_kelly`: a property of objects that is closed under finite colimits and
  holds of the products of objects holds of every object of a relative Deligne–Kelly product.
* `HigherFusion.isRightExactLinear_colimit`: a colimit of right exact linear functors is right
  exact linear.
* `HigherFusion.isRightExactLinear_flip_obj_of_kelly`: right exactness in a parameter is
  detected at the products of objects.
* `HigherFusion.exists_functor_of_kelly`: balanced functors factor.
* `HigherFusion.exists_functor_parameter_of_kelly`: a family of balanced functors that is
  functorial in a parameter factors functorially.
* `HigherFusion.exists_natIso_of_kelly`, `HigherFusion.eq_of_naturality_of_kelly`: natural
  isomorphisms and natural families out of the product are given at the products of objects.
-/

namespace HigherFusion

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

variable {k : Type w} [Field k]
variable {B : Type u} [Category.{v} B] [MonoidalCategory B]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction B M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction B N]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
variable {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L] [HasFiniteColimits L]
variable {b : BalancedFunctor k B M N P}

/-- A natural balanced family of isomorphisms at the products of objects extends to a natural
isomorphism of right exact linear functors out of a relative Deligne–Kelly product. -/
theorem exists_natIso_of_kelly (hb : IsRelativeDeligneKellyProduct k b) {H H' : P ⥤ L}
    (hH : IsRightExactLinear k H) (hH' : IsRightExactLinear k H')
    (θ : ∀ (m : M) (n : N), H.obj ((b.functor.obj m).obj n) ≅ H'.obj ((b.functor.obj m).obj n))
    (hθ₁ : ∀ (m : M) {n n' : N} (g : n ⟶ n'), H.map ((b.functor.obj m).map g) ≫ (θ m n').hom =
      (θ m n).hom ≫ H'.map ((b.functor.obj m).map g))
    (hθ₂ : ∀ {m m' : M} (f : m ⟶ m') (n : N), H.map ((b.functor.map f).app n) ≫ (θ m' n).hom =
      (θ m n).hom ≫ H'.map ((b.functor.map f).app n))
    (hθ₃ : ∀ (m : M) (c : B) (n : N), H.map (b.balancing m c n).hom ≫ (θ m (c ⊙ₗ n)).hom =
      (θ (m ⊙ᵣ c) n).hom ≫ H'.map (b.balancing m c n).hom) :
    ∃ φ : H ≅ H', ∀ (m : M) (n : N), φ.hom.app ((b.functor.obj m).obj n) = (θ m n).hom :=
  exists_iso_of_kelly hb hH hH' θ
    (fun {m m' n n'} f g => by
      rw [Functor.map_comp, Functor.map_comp, Category.assoc, hθ₁ m' g, reassoc_of% hθ₂ f n])
    hθ₃

/-- Natural families of morphisms between right exact linear functors out of a relative
Deligne–Kelly product agree once they agree at the products of objects. -/
theorem eq_of_naturality_of_kelly (hb : IsRelativeDeligneKellyProduct k b) {H H' : P ⥤ L}
    (hH : IsRightExactLinear k H) (hH' : IsRightExactLinear k H')
    {f g : ∀ p : P, H.obj p ⟶ H'.obj p}
    (hf : ∀ {p p' : P} (v : p ⟶ p'), H.map v ≫ f p' = f p ≫ H'.map v)
    (hg : ∀ {p p' : P} (v : p ⟶ p'), H.map v ≫ g p' = g p ≫ H'.map v)
    (h : ∀ (m : M) (n : N), f ((b.functor.obj m).obj n) = g ((b.functor.obj m).obj n)) (p : P) :
    f p = g p :=
  congrArg (fun t => t.app p)
    (detectsNatTrans_of_kelly hb hH hH' ⟨f, fun _ _ v => hf v⟩ ⟨g, fun _ _ v => hg v⟩ h)

/-- A balanced functor into a category with finite colimits factors through a relative
Deligne–Kelly product, with isomorphisms at the products of objects that are natural and
compatible with the balancings. -/
theorem exists_functor_of_kelly (hb : IsRelativeDeligneKellyProduct k b)
    (F : BalancedFunctor k B M N L) :
    ∃ (G : P ⥤ L) (_ : IsRightExactLinear k G)
      (e : ∀ (m : M) (n : N), G.obj ((b.functor.obj m).obj n) ≅ (F.functor.obj m).obj n),
      PrTensorLemmas.IsBalancedComparison b F G e := by
  have := hb.isEquivalence L
  let G := (b.postcompFunctor L).objPreimage F
  let φ : (b.postcompFunctor L).obj G ≅ F := (b.postcompFunctor L).objObjPreimageIso F
  exact ⟨G.obj, G.property, fun m n => ((BalancedFunctor.functorIso φ).app m).app n,
    fun f n => congrArg (fun t => t.app n) ((BalancedFunctor.functorIso φ).hom.naturality f),
    fun m _ _ g => ((BalancedFunctor.functorIso φ).hom.app m).naturality g,
    fun m c n => φ.hom.comm m c n⟩

/-- A property of objects that is closed under isomorphisms and finite colimits and holds of
the products of objects holds of every object of a relative Deligne–Kelly product. -/
theorem prop_of_kelly (hb : IsRelativeDeligneKellyProduct k b) (S : ObjectProperty P)
    [S.IsClosedUnderIsomorphisms]
    (hS : ∀ (J : Type) [SmallCategory J] [FinCategory J], S.IsClosedUnderColimitsOfShape J)
    (h : ∀ (m : M) (n : N), S ((b.functor.obj m).obj n)) (p : P) : S p := by
  have := hb.hasFiniteColimits
  have hcre : ∀ (J : Type) [SmallCategory J] [FinCategory J], CreatesColimitsOfShape J S.ι :=
    fun J _ _ => inferInstance
  have : HasFiniteColimits S.FullSubcategory :=
    ⟨fun J _ _ => hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape S.ι⟩
  have hι : IsRightExactLinear k S.ι := ⟨inferInstance, inferInstance, ⟨fun J _ _ => inferInstance⟩⟩
  -- the universal functor corestricted to the objects with the property
  let F : M ⥤ N ⥤ S.FullSubcategory :=
    { obj := fun m => S.lift (b.functor.obj m) (h m)
      map := fun f =>
        { app := fun n => ObjectProperty.homMk ((b.functor.map f).app n)
          naturality := fun n n' g => ObjectProperty.hom_ext _ ((b.functor.map f).naturality g) }
      map_id := fun m => by
        ext n
        exact congrArg (fun t => NatTrans.app t n) (b.functor.map_id m)
      map_comp := fun f g => by
        ext n
        exact congrArg (fun t => NatTrans.app t n) (b.functor.map_comp f g) }
  have hrex : ∀ {X : Type u} [Category.{v} X] [Preadditive X] [Linear k X]
      (G : X ⥤ S.FullSubcategory),
      IsRightExactLinear k (G ⋙ S.ι) → IsRightExactLinear k G := by
    intro X _ _ _ G ⟨h₁, h₂, h₃⟩
    refine ⟨⟨fun {_ _ f g} => ObjectProperty.hom_ext _ (h₁.map_add (f := f) (g := g))⟩,
      ⟨fun f r => ObjectProperty.hom_ext _ (h₂.map_smul f r)⟩, ⟨fun J _ _ => ?_⟩⟩
    exact preservesColimitsOfShape_of_reflects_of_preserves G S.ι
  let b' : BalancedFunctor k B M N S.FullSubcategory :=
    { functor := F
      isRightExactBilinear :=
        ⟨fun m => hrex _ (b.isRightExactBilinear.1 m), fun n => hrex _ (b.isRightExactBilinear.2 n)⟩
      balancing := fun m c n => ObjectProperty.isoMk _ (b.balancing m c n)
      balancing_naturality := fun f g t =>
        ObjectProperty.hom_ext _ (b.balancing_naturality f g t)
      pentagon := fun m c c' n => ObjectProperty.hom_ext _ (b.pentagon m c c' n)
      triangle := fun m n => ObjectProperty.hom_ext _ (b.triangle m n) }
  obtain ⟨G, hG, e, he₁, he₂, he₃⟩ := exists_functor_of_kelly hb b'
  obtain ⟨φ, -⟩ := exists_natIso_of_kelly hb (hG.comp hι) isRightExactLinear_id
    (fun m n => S.ι.mapIso (e m n)) (fun m _ _ g => congrArg (fun t => t.hom) (he₂ m g))
    (fun f n => congrArg (fun t => t.hom) (he₁ f n))
    (fun m c n => congrArg (fun t => t.hom) (he₃ m c n))
  exact S.prop_of_iso (φ.app p) (G.obj p).property

section Parameter

variable {K : Type u} [Category.{v} K] [Preadditive K] [Linear k K]

omit [Preadditive P] [Linear k P] in
/-- A colimit of finitely many right exact linear functors is right exact linear. -/
theorem isRightExactLinear_colimit {J : Type} [SmallCategory J] [FinCategory J]
    (Φ : J ⥤ K ⥤ L) (h : ∀ j, IsRightExactLinear k (Φ.obj j)) :
    IsRightExactLinear k (colimit Φ) := by
  have hext : ∀ {x : K} {y : L} (f g : (colimit Φ).obj x ⟶ y),
      (∀ j, (colimit.ι Φ j).app x ≫ f = (colimit.ι Φ j).app x ≫ g) → f = g := fun {x y} f g H =>
    (isColimitOfPreserves ((evaluation K L).obj x) (colimit.isColimit Φ)).hom_ext H
  have hadd : (colimit Φ).Additive := ⟨fun {x y f g} => hext _ _ fun j => by
    have := (h j).1
    simp only [Preadditive.comp_add, ← NatTrans.naturality, Functor.map_add,
      Preadditive.add_comp]⟩
  refine ⟨hadd, ⟨fun {x y} f r => hext _ _ fun j => by
    have := (h j).2.1
    simp only [Linear.comp_smul, ← NatTrans.naturality, Functor.map_smul, Linear.smul_comp]⟩, ?_⟩
  refine ⟨fun I _ _ => ?_⟩
  have hflip : PreservesColimitsOfShape I Φ.flip := ⟨fun {F} => ⟨fun {c} hc =>
    ⟨evaluationJointlyReflectsColimits _ fun j => by
      have := (h j).2.2
      exact isColimitOfPreserves (Φ.obj j) hc⟩⟩⟩
  have : PreservesColimitsOfSize.{0, 0} (colim : (J ⥤ L) ⥤ L) :=
    colimConstAdj.leftAdjoint_preservesColimits
  exact preservesColimitsOfShape_of_natIso (colimitIsoFlipCompColim Φ).symm

/-- Let `G : K × P → L` be right exact linear in the variable in a relative Deligne–Kelly
product `P`. If it is right exact linear in the variable in `K` at the products of objects,
then it is so at every object of `P`. -/
theorem isRightExactLinear_flip_obj_of_kelly (hb : IsRelativeDeligneKellyProduct k b)
    (G : K ⥤ P ⥤ L) (hG : ∀ x, IsRightExactLinear k (G.obj x))
    (h : ∀ (m : M) (n : N), IsRightExactLinear k (G.flip.obj ((b.functor.obj m).obj n)))
    (p : P) : IsRightExactLinear k (G.flip.obj p) := by
  let S : ObjectProperty P := fun q => IsRightExactLinear k (G.flip.obj q)
  have : S.IsClosedUnderIsomorphisms :=
    ⟨fun e hq => IsRightExactLinear.of_iso (G.flip.mapIso e) hq⟩
  refine prop_of_kelly hb S (fun J _ _ => .mk fun q ⟨pr⟩ => ?_) h p
  have hpres : PreservesColimit pr.diag G.flip := ⟨fun {c} hc =>
    ⟨evaluationJointlyReflectsColimits _ fun x => by
      have := (hG x).2.2
      exact isColimitOfPreserves (G.obj x) hc⟩⟩
  exact IsRightExactLinear.of_iso
    ((colimit.isColimit (pr.diag ⋙ G.flip)).coconePointUniqueUpToIso
      (isColimitOfPreserves G.flip pr.isColimit))
    (isRightExactLinear_colimit _ fun j => pr.prop_diag_obj j)

/-- A family of balanced functors `F j : M × N → L`, functorial in an object `j` of a category,
factors through a relative Deligne–Kelly product by right exact linear functors that are
functorial in `j`, with isomorphisms at the products of objects that are natural and compatible
with the balancings. -/
theorem exists_functor_parameter_of_kelly (hb : IsRelativeDeligneKellyProduct k b)
    {J : Type u} [Category.{v} J] (F : J ⥤ BalancedFunctor k B M N L) :
    ∃ (G : J ⥤ P ⥤ L) (_ : ∀ j : J, IsRightExactLinear k (G.obj j))
      (φ : ∀ (j : J) (m : M) (n : N),
        (G.obj j).obj ((b.functor.obj m).obj n) ≅ ((F.obj j).functor.obj m).obj n),
      (∀ {j j' : J} (f : j ⟶ j') (m : M) (n : N),
        (G.map f).app ((b.functor.obj m).obj n) ≫ (φ j' m n).hom =
          (φ j m n).hom ≫ ((F.map f).natTrans.app m).app n) ∧
      (∀ (j : J) {m m' : M} (f : m ⟶ m') (n : N),
        (G.obj j).map ((b.functor.map f).app n) ≫ (φ j m' n).hom =
          (φ j m n).hom ≫ ((F.obj j).functor.map f).app n) ∧
      (∀ (j : J) (m : M) {n n' : N} (g : n ⟶ n'),
        (G.obj j).map ((b.functor.obj m).map g) ≫ (φ j m n').hom =
          (φ j m n).hom ≫ ((F.obj j).functor.obj m).map g) ∧
      ∀ (j : J) (m : M) (c : B) (n : N),
        (G.obj j).map (b.balancing m c n).hom ≫ (φ j m (c ⊙ₗ n)).hom =
          (φ j (m ⊙ᵣ c) n).hom ≫ ((F.obj j).balancing m c n).hom := by
  have hE := hb.isEquivalence L
  let E := b.postcompFunctor L
  let 𝕃 : J ⥤ (rightExactLinear k P L).FullSubcategory := F ⋙ E.inv
  let ψ : 𝕃 ⋙ E ≅ F := Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft F E.asEquivalence.counitIso ≪≫ Functor.rightUnitor _
  exact ⟨𝕃 ⋙ (rightExactLinear k P L).ι, fun j => (𝕃.obj j).property,
    fun j m n => ((BalancedFunctor.functorIso (ψ.app j)).app m).app n,
    fun {j j'} f m n =>
      congrArg (fun t : (𝕃 ⋙ E).obj j ⟶ F.obj j' => (t.natTrans.app m).app n)
        (ψ.hom.naturality f),
    fun j {m m'} f n => congrArg (fun t => t.app n) ((ψ.hom.app j).natTrans.naturality f),
    fun j m {n n'} g => ((ψ.hom.app j).natTrans.app m).naturality g,
    fun j m c n => (ψ.hom.app j).comm m c n⟩

end Parameter

end HigherFusion
