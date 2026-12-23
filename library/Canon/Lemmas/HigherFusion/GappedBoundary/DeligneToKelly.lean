/-
Over semisimple categories a Deligne tensor product is a Deligne–Kelly tensor product.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.ThroughTransformation
import Canon.TensorCat.DeligneKelly
import Canon.TensorCat.DeligneTensor

/-!
# Deligne products of semisimple categories among finitely cocomplete targets

A Deligne tensor product is universal among abelian targets. When the two factors and the
product are finite semisimple, it is universal among all linear categories with finite colimits,
so it is a product in `Cat_ℂ`. A bilinear functor out of `M × N` takes its values through its
value `Y` at a pair of generators, and `Hom(Y, -)` embeds that part of the target fully
faithfully into modules over the endomorphisms of `Y`.

* `HigherFusion.through_deligne`: every object of the product passes through `g ⊠ h`.
* `HigherFusion.isEquivalence_postcompBilinear`: composition with the product is an
  equivalence for every finitely cocomplete target, with all natural transformations.
* `HigherFusion.isDeligneKellyProduct_of_isDeligneTensorProduct`.
-/

namespace HigherFusion

open CategoryTheory CategoryTheory.Limits TensorCat

universe w v

attribute [local instance] ModuleCat.Algebra.instLinear

variable {k : Type w} [Field k] [PerfectField k]
variable {M : Type (v + 1)} [Category.{v} M] [Preadditive M] [Linear k M] [IsFiniteAbelian k M]
  [IsSemisimple M]
variable {N : Type (v + 1)} [Category.{v} N] [Preadditive N] [Linear k N] [IsFiniteAbelian k N]
  [IsSemisimple N]
variable {P : Type (v + 1)} [Category.{v} P] [Preadditive P] [Linear k P] [IsFiniteAbelian k P]
  [IsSemisimple P]

omit [PerfectField k] [IsFiniteAbelian k M] [IsSemisimple M] [IsFiniteAbelian k N]
  [IsSemisimple N] in
/-- A bilinear functor carries a pair of objects through `g` and `h` to an object through its
value at `(g, h)`. -/
theorem through_bifunctor {L : Type (v + 1)} [Category.{v} L] [Preadditive L] [Linear k L]
    {F : M ⥤ N ⥤ L} (hF : IsRightExactBilinear k F) {g m : M} {h n : N} (hm : through g m)
    (hn : through h n) : through ((F.obj g).obj h) ((F.obj m).obj n) := by
  have := (hF.1 m).1
  have := (hF.2 h).1
  exact through.trans (through.map hn (F.obj m)) (through.map hm (F.flip.obj h))

omit [PerfectField k] [IsFiniteAbelian k M] [IsSemisimple M] [IsFiniteAbelian k N]
  [IsSemisimple N] in
/-- Every object of a semisimple Deligne product passes through a pure tensor of generators. -/
theorem through_deligne {T : M ⥤ N ⥤ P} (hT : IsDeligneTensorProduct k T) {g : M} {h : N}
    (hg : ∀ m, through g m) (hh : ∀ n, through h n) (p : P) :
    through ((T.obj g).obj h) p := by
  refine through_of_detecting k (fun S hS hzero => ?_) p
  let G : P ⥤ ModuleCat.{v} (End S)ᵐᵒᵖ := preadditiveCoyonedaObj S
  have : G.Linear k := ⟨fun {X Y} f c => ModuleCat.hom_ext (LinearMap.ext fun y : S ⟶ X => by
    change y ≫ (c • f) = algebraMap k (End S) c ≫ (y ≫ f)
    simp only [Linear.comp_smul, Algebra.algebraMap_eq_smul_one, End.one_def]
    exact ((Linear.smul_comp S S Y c (𝟙 S) (y ≫ f)).trans (by rw [Category.id_comp])).symm)⟩
  have hG : IsRightExactLinear k G := isRightExactLinear_of_isSemisimple k G
  have := hT.isEquivalence (ModuleCat.{v} (End S)ᵐᵒᵖ)
  let G₀ : (rightExactLinear k P (ModuleCat.{v} (End S)ᵐᵒᵖ)).FullSubcategory := ⟨G, hG⟩
  have h0 : (𝟙 G₀ : G₀ ⟶ G₀) = ⟨(0 : G ⟶ G)⟩ := by
    apply (postcompBilinear k (ModuleCat.{v} (End S)ᵐᵒᵖ) T hT.isRightExactBilinear).map_injective
    apply ObjectProperty.hom_ext
    refine NatTrans.ext (funext fun m => NatTrans.ext (funext fun n =>
      ModuleCat.hom_ext (LinearMap.ext fun (y : S ⟶ (T.obj m).obj n) => ?_)))
    have hy : y = 0 := hzero _ (through_bifunctor hT.isRightExactBilinear (hg m) (hh n)) y
    subst hy
    rfl
  have h1 := congrArg (fun θ : G₀ ⟶ G₀ => (θ.hom.app S).hom (𝟙 S)) h0
  exact id_nonzero S h1

/-- Composition with a semisimple Deligne product is an equivalence from right exact linear
functors to bilinear functors, with all natural transformations, for every target with finite
colimits. -/
theorem isEquivalence_postcompBilinear {T : M ⥤ N ⥤ P} (hT : IsDeligneTensorProduct k T)
    (L : Type (v + 1)) [Category.{v} L] [Preadditive L] [Linear k L] [HasFiniteColimits L] :
    (postcompBilinear k L T hT.isRightExactBilinear).IsEquivalence := by
  have : HasFiniteBiproducts L := HasFiniteBiproducts.of_hasFiniteCoproducts
  have : HasBinaryBiproducts L := hasBinaryBiproducts_of_finite_biproducts L
  obtain ⟨g, hg⟩ := exists_generator k M
  obtain ⟨h, hh⟩ := exists_generator k N
  have ht := through_deligne hT hg hh
  let t := (T.obj g).obj h
  refine
    { faithful := ⟨fun {G G'} {θ θ'} e => ?_⟩
      full := ⟨fun {G G'} β => ?_⟩
      essSurj := ⟨fun F => ?_⟩ }
  · have := G.property.1
    have := G'.property.1
    exact ObjectProperty.hom_ext _ (natTrans_ext_of_through ht
      (congrArg (fun τ : _ ⟶ _ => (τ.hom.app g).app h) e))
  · have := G.property.1
    have := G.property.2.1
    have := G'.property.1
    have := G'.property.2.1
    -- both functors take their values through the sum `Y` of their values at `t`
    let Y : L := biprod (G.obj.obj t) (G'.obj.obj t)
    have hG : ∀ p, through Y (G.obj.obj p) := fun p =>
      through.trans (through.map (ht p) G.obj) (through.of_retract_self
        ({ i := biprod.inl, r := biprod.fst } : Retract (G.obj.obj t) Y))
    have hG' : ∀ p, through Y (G'.obj.obj p) := fun p =>
      through.trans (through.map (ht p) G'.obj) (through.of_retract_self
        ({ i := biprod.inr, r := biprod.snd } : Retract (G'.obj.obj t) Y))
    let E : (rightExactLinear k P (ModuleCat.{v} (End Y)ᵐᵒᵖ)).FullSubcategory :=
      ⟨throughLift G.obj hG, isRightExactLinear_of_isSemisimple k _⟩
    let E' : (rightExactLinear k P (ModuleCat.{v} (End Y)ᵐᵒᵖ)).FullSubcategory :=
      ⟨throughLift G'.obj hG', isRightExactLinear_of_isSemisimple k _⟩
    let β' : (postcompBilinear k _ T hT.isRightExactBilinear).obj E ⟶
        (postcompBilinear k _ T hT.isRightExactBilinear).obj E' := ObjectProperty.homMk
      { app := fun m =>
          { app := fun n => (throughHom Y).map (ObjectProperty.homMk ((β.hom.app m).app n))
            naturality := fun n n' f => by
              refine (((throughHom Y).map_comp _ _).symm.trans ?_).trans
                ((throughHom Y).map_comp _ _)
              exact congrArg _ (ObjectProperty.hom_ext _ ((β.hom.app m).naturality f)) }
        naturality := fun m m' f => by
          ext1; ext1 n
          refine (((throughHom Y).map_comp _ _).symm.trans ?_).trans
            ((throughHom Y).map_comp _ _)
          exact congrArg _ (ObjectProperty.hom_ext _
            (NatTrans.congr_app (β.hom.naturality f) n)) }
    have := hT.isEquivalence (ModuleCat.{v} (End Y)ᵐᵒᵖ)
    obtain ⟨θ', hθ'⟩ := (postcompBilinear k _ T hT.isRightExactBilinear).map_surjective β'
    obtain ⟨θ, hθ⟩ := exists_natTrans_of_throughLift θ'.hom
    refine ⟨ObjectProperty.homMk θ, ObjectProperty.hom_ext _ ?_⟩
    ext m n
    have h₁ := congrArg (fun τ : _ ⟶ _ => (τ.hom.app m).app n) hθ'
    exact congrArg InducedCategory.Hom.hom ((throughHom Y).map_injective ((hθ _).trans h₁))
  · have hF := F.property
    let Y : L := (F.obj.obj g).obj h
    have hFY : ∀ m n, through Y ((F.obj.obj m).obj n) := fun m n =>
      through_bifunctor hF (hg m) (hh n)
    let F' : M ⥤ N ⥤ ModuleCat.{v} (End Y)ᵐᵒᵖ :=
      { obj := fun m => throughLift (F.obj.obj m) (hFY m)
        map := fun {m m'} f =>
          { app := fun n => (throughHom Y).map (ObjectProperty.homMk ((F.obj.map f).app n))
            naturality := fun n n' g' => by
              refine (((throughHom Y).map_comp _ _).symm.trans ?_).trans
                ((throughHom Y).map_comp _ _)
              exact congrArg _ (ObjectProperty.hom_ext _ ((F.obj.map f).naturality g')) }
        map_id := fun m => by
          ext1; ext1 n
          refine Eq.trans ?_ ((throughHom Y).map_id _)
          refine congrArg (throughHom Y).map (ObjectProperty.hom_ext _ ?_)
          exact (NatTrans.congr_app (F.obj.map_id m) n)
        map_comp := fun f f' => by
          ext1; ext1 n
          refine Eq.trans ?_ ((throughHom Y).map_comp _ _)
          refine congrArg (throughHom Y).map (ObjectProperty.hom_ext _ ?_)
          exact
            (NatTrans.congr_app (F.obj.map_comp f f') n) }
    have hF' : IsRightExactBilinear k F' := by
      refine ⟨fun m => ?_, fun n => ?_⟩
      · have := (hF.1 m).1
        have := (hF.1 m).2.1
        exact isRightExactLinear_of_isSemisimple k (throughLift (F.obj.obj m) (hFY m))
      · have := (hF.2 n).1
        have := (hF.2 n).2.1
        exact (isRightExactLinear_of_isSemisimple k
          (throughLift (F.obj.flip.obj n) (fun m => hFY m n))).of_iso
            (NatIso.ofComponents fun m => Iso.refl _)
    have := hT.isEquivalence (ModuleCat.{v} (End Y)ᵐᵒᵖ)
    obtain ⟨G', ⟨e⟩⟩ := Functor.EssSurj.mem_essImage
      (F := postcompBilinear k _ T hT.isRightExactBilinear) ⟨F', hF'⟩
    have := G'.property.1
    have := G'.property.2.1
    obtain ⟨G, hG, hadd, hlin, ⟨u⟩⟩ := exists_lift_of_essImage (k := k) ht G'.obj
      ⟨⟨Y, hFY g h⟩, ⟨(((rightExactBilinear k M N _).ι.mapIso e).app g).symm.app h⟩⟩
    -- the isomorphism in modules lifts
    let E₂ : ∀ m n, (throughHom Y).obj ⟨G.obj ((T.obj m).obj n), hG _⟩ ≅
        (throughHom Y).obj ⟨(F.obj.obj m).obj n, hFY m n⟩ := fun m n =>
      u.app _ ≪≫ (((rightExactBilinear k M N _).ι.mapIso e).app m).app n
    let φ : ∀ m n, G.obj ((T.obj m).obj n) ≅ (F.obj.obj m).obj n := fun m n =>
      (through Y).ι.mapIso ((throughHom Y).preimageIso (E₂ m n))
    refine ⟨⟨G, isRightExactLinear_of_isSemisimple k G⟩, ⟨ObjectProperty.isoMk _
      (NatIso.ofComponents (fun m => NatIso.ofComponents (φ m) ?_) ?_)⟩⟩
    · intro n n' f
      have hnat : (throughLift G hG).map ((T.obj m).map f) ≫ (E₂ m n').hom =
          (E₂ m n).hom ≫ (F'.obj m).map f := by
        change (throughLift G hG).map ((T.obj m).map f) ≫ u.hom.app ((T.obj m).obj n') ≫
            (e.hom.hom.app m).app n' =
          (u.hom.app ((T.obj m).obj n) ≫ (e.hom.hom.app m).app n) ≫ (F'.obj m).map f
        refine (Category.assoc _ _ _).symm.trans
          ((congrArg (fun z => z ≫ _) (u.hom.naturality ((T.obj m).map f))).trans ?_)
        refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
        exact congrArg _ (((e.hom.hom).app m).naturality f)
      exact congrArg InducedCategory.Hom.hom ((throughHom Y).map_injective
        (X := ⟨G.obj ((T.obj m).obj n), hG _⟩) (Y := ⟨(F.obj.obj m).obj n', hFY m n'⟩)
        (a₁ := ObjectProperty.homMk (G.map ((T.obj m).map f)) ≫
          (throughHom Y).preimage (E₂ m n').hom)
        (a₂ := (throughHom Y).preimage (E₂ m n).hom ≫ ObjectProperty.homMk ((F.obj.obj m).map f))
        (by
          rw [Functor.map_comp, Functor.map_comp, Functor.map_preimage, Functor.map_preimage]
          exact hnat))
    · intro m m' f
      ext1; ext1 n
      have hnat : (throughLift G hG).map ((T.map f).app n) ≫ (E₂ m' n).hom =
          (E₂ m n).hom ≫ (F'.map f).app n := by
        change (throughLift G hG).map ((T.map f).app n) ≫ u.hom.app ((T.obj m').obj n) ≫
            (e.hom.hom.app m').app n =
          (u.hom.app ((T.obj m).obj n) ≫ (e.hom.hom.app m).app n) ≫ (F'.map f).app n
        refine (Category.assoc _ _ _).symm.trans
          ((congrArg (fun z => z ≫ _) (u.hom.naturality ((T.map f).app n))).trans ?_)
        refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
        exact congrArg _ (NatTrans.congr_app (e.hom.hom.naturality f) n)
      exact congrArg InducedCategory.Hom.hom ((throughHom Y).map_injective
        (X := ⟨G.obj ((T.obj m).obj n), hG _⟩) (Y := ⟨(F.obj.obj m').obj n, hFY m' n⟩)
        (a₁ := ObjectProperty.homMk (G.map ((T.map f).app n)) ≫
          (throughHom Y).preimage (E₂ m' n).hom)
        (a₂ := (throughHom Y).preimage (E₂ m n).hom ≫ ObjectProperty.homMk ((F.obj.map f).app n))
        (by
          rw [Functor.map_comp, Functor.map_comp, Functor.map_preimage, Functor.map_preimage]
          exact hnat))

/-- A Deligne tensor product of finite semisimple categories with semisimple product is a
Deligne–Kelly tensor product. -/
theorem isDeligneKellyProduct_of_isDeligneTensorProduct [HasFiniteColimits P] {T : M ⥤ N ⥤ P}
    (hT : IsDeligneTensorProduct k T) : IsDeligneKellyProduct k T where
  hasFiniteColimits := inferInstance
  rexBifunctor := hT.isRightExactBilinear
  isEquivalence E _ _ _ _ := by
    have : (postcompBilinear k E T hT.isRightExactBilinear).IsEquivalence :=
      isEquivalence_postcompBilinear hT E
    exact inferInstanceAs
      (postcompBilinear k E T hT.isRightExactBilinear).asEquivalence.core.functor.IsEquivalence

end HigherFusion
