/-
The Γ-object of a symmetric monoidal infinity-category, as the space of composite algebras.
-/
import Canon.InfinityCat.GammaClassifyingDiagram
import Canon.Lemmas.FurtherTheory.GammaSectionsEvaluation
import Canon.Lemmas.HigherCat.RowPresentationObjects
import Canon.Lemmas.InfinityCat.CoCartesianDegenerate

/-!
# The `Γ`-object of a symmetric monoidal infinity-category with no tensor products used

With no tensor products used to form algebras (`n = 0`) an algebra of an infinity-category is an
object, and the uple space of composite algebras is the classifying diagram.  The powers of a
symmetric monoidal infinity-category `q` are then its coCartesian sections over the pointed maps
out of `⟨m⟩`.  So the `Γ`-object of composite algebras of `q` is its `Γ`-object of classifying
diagrams: the symmetric monoidal infinity-category `q`, presented by complete Segal spaces.

## Main results

* `HigherCat.isAlgEmbedding_classifyingIncl`: the classifying diagram is the uple space of
  composite algebras.
* `HigherCat.isAlgGamma_gammaClassifyingDiagram`: the `Γ`-object of `q` is the `Γ`-object of
  composite algebras.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

namespace InfinityCat

variable {C : SSet.{u}}

/-- Over the base with no tensor products every infinity-category is monoidal: every degenerate
edge is coCartesian and every fibre is everything. -/
theorem isDeltaMonoidal_zero [Quasicategory C] (p : C ⟶ NDelta.{u} 0) : IsDeltaMonoidal 0 p where
  isCoCartesianFibration := ⟨innerFibration_zero p, fun x f _ => ⟨C.σ 0 x,
    δ_comp_σ_succ_apply (i := 0) x, Subsingleton.elim _ _,
    isCoCartesianEdge_σ_zero (innerFibration_zero p) x⟩⟩
  segal I := by
    have hle : ∀ s t : (NDelta.{u} 0) _⦋0⦌, fibre p s ≤ fibre p t := fun s t => by
      rw [fibre_zero_eq_top, fibre_zero_eq_top]
    have := innerFibration_zero p
    have : Quasicategory (fibre p (NDelta.pt I) : SSet.{u}) := quasicategory_fibre p _
    refine ⟨fun _ => Subcomplex.homOfLE (hle _ _), fun c => ⟨fst _ _ ≫ (fibre p _).ι,
      ⟨NDelta.hom_zero_ext _ _ _, fun k => ?_⟩, ι₀_fst_assoc _ _, ?_⟩, ?_⟩
    · rw [lift_fst_assoc, const_comp]
      exact (const_app_edge k.1 (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).symm ▸
        isCoCartesianEdge_σ_zero (innerFibration_zero p) k.1
    · rw [ι₁_fst_assoc, Subcomplex.homOfLE_ι]
    · let c₀ : DeltaN.Cell I := fun k => k.elim0
      have : IsIso (Pi.lift fun _ : DeltaN.Cell I =>
          (Subcomplex.homOfLE (hle (NDelta.pt I) (NDelta.corolla 0)))) :=
        ⟨⟨Pi.π (fun _ : DeltaN.Cell I => (fibre p (NDelta.corolla 0) : SSet.{u})) c₀ ≫
            Subcomplex.homOfLE (hle _ _), by
          rw [← Category.assoc, Pi.lift_π]
          rfl, Pi.hom_ext _ _ fun c => by
          rw [Category.assoc, Category.assoc, Pi.lift_π, Category.id_comp,
            show c = c₀ from funext fun k => k.elim0]
          exact Category.comp_id _⟩⟩
      exact isEquivalence_of_isIso _

/-- With no tensor products every simplex of maps to an infinity-category is a simplex of
composite algebras. -/
theorem compositeAlg_zero_eq_top [Quasicategory C] (p : C ⟶ NDelta.{u} 0)
    (I : Fin 0 → SimplexCategory) : compositeAlg p I = ⊤ := by
  have := isDeltaMonoidal_zero p
  have := HigherCat.isIso_curry_snd
    (nerveEquiv.symm (op (Over.mk (𝟙 (DeltaN.of.{u} I)))) : (NDelta.over.{u} I) _⦋0⦌)
    (NDelta.hom_over_zero_ext _) C
  refine top_le_iff.1 fun Δ x _ => ?_
  obtain ⟨y, rfl⟩ := ((isIso_iff_bijective
    ((MonoidalClosed.curry (snd (NDelta.over.{u} I) C)).app Δ)).1 inferInstance).2 x
  exact curry_snd_app_mem_compositeAlg_zero I y fun v =>
    isCoCartesianEdge_σ_zero (innerFibration_zero p) _

/-- The invertible families of maps from `A` to `C`, each of their terms taken as a constant map
from `O`. -/
noncomputable abbrev constChains (A O C : SSet.{u}) :
    (core ((ihom A).obj C) : SSet.{u}) ⟶ (ihom A).obj ((ihom O).obj C) :=
  (core ((ihom A).obj C)).ι ≫ (ihom A).map (MonoidalClosed.curry (snd O C))

/-- The families of constant maps are natural in the two sources. -/
theorem constChains_pre {A A' O O' : SSet.{u}} (θ : A' ⟶ A) (g : O' ⟶ O) (C : SSet.{u}) :
    coreMap ((MonoidalClosed.pre θ).app C) ≫ constChains A' O' C =
      constChains A O C ≫ (ihom A).map ((MonoidalClosed.pre g).app C) ≫
        (MonoidalClosed.pre θ).app _ := by
  have h : MonoidalClosed.curry (snd O C) ≫ (MonoidalClosed.pre g).app C =
      MonoidalClosed.curry (snd O' C) :=
    (MonoidalClosed.curry_pre_app _ _).trans
      (congrArg MonoidalClosed.curry (whiskerRight_snd _ _))
  rw [constChains, constChains, coreMap_ι_assoc, ← h, Category.assoc,
    ← Category.assoc ((ihom A).map _), ← CategoryTheory.Functor.map_comp,
    ← (MonoidalClosed.pre θ).naturality]

/-- The families of constant maps are natural in the target. -/
theorem constChains_map (A O : SSet.{u}) {C D : SSet.{u}} (φ : C ⟶ D) :
    coreMap ((ihom A).map φ) ≫ constChains A O D =
      constChains A O C ≫ (ihom A).map ((ihom O).map φ) := by
  rw [constChains, constChains, coreMap_ι_assoc, Category.assoc,
    ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, curry_snd_comp_map]

/-- If every map from `O` to `C` is constant, all families are families of constant maps. -/
theorem range_constChains (A : SSet.{u}) {O C : SSet.{u}}
    [IsIso (MonoidalClosed.curry (snd O C))] {T : ((ihom O).obj C).Subcomplex} (hT : T = ⊤) :
    Subcomplex.range (constChains A O C) =
      Subcomplex.range ((core ((ihom A).obj (T : SSet.{u}))).ι ≫ (ihom A).map T.ι) := by
  have := isIso_ι_of_eq_top hT
  let κ := MonoidalClosed.curry (snd O C) ≫ inv T.ι
  have hκ : κ ≫ T.ι = MonoidalClosed.curry (snd O C) := by simp [κ]
  have : IsIso (coreMap ((ihom A).map κ)) :=
    ⟨coreMap ((ihom A).map (inv κ)), by simp [← coreMap_comp], by simp [← coreMap_comp]⟩
  have e : constChains A O C =
      coreMap ((ihom A).map κ) ≫ (core ((ihom A).obj (T : SSet.{u}))).ι ≫ (ihom A).map T.ι := by
    rw [coreMap_ι_assoc, ← CategoryTheory.Functor.map_comp, hκ]
  rw [e, Subcomplex.range_comp, Subcomplex.range_eq_top, Subcomplex.image_top]

/-- The smash product with `{*, 1}` is the identity. -/
theorem FinPtd.sectL_one_comp_smash :
    Prod.sectL FinPtd.{u} (FinPtd.of.{u} 1) ⋙ FinPtd.smash = 𝟭 FinPtd.{u} := by
  have hobj : ∀ a : FinPtd.{u}, (Prod.sectL FinPtd.{u} (FinPtd.of.{u} 1) ⋙ FinPtd.smash).obj a =
      (𝟭 FinPtd.{u}).obj a := fun a => ULift.ext _ _ (mul_one a.card)
  have h : ∀ a : FinPtd.{u}, FinPtd.smashOneIso.{u}.hom.app a = eqToHom (hobj a) :=
    fun a => funext fun (i : Fin (a.card * 1)) =>
      (congrArg some (Fin.ext (Nat.div_one (i : ℕ)))).trans (FinPtd.eqToHom_apply _ i).symm
  refine CategoryTheory.Functor.ext hobj fun a b f => ?_
  have := FinPtd.smashOneIso.{u}.hom.naturality f
  rw [h, h] at this
  rw [← Category.assoc, ← comp_eqToHom_iff]
  exact this

/-- The only object of `Δ⁰` has one cell, so with no tensor products the powers lie over the map
that sends a pointed map out of `⟨m⟩` to its target. -/
theorem gammaBase_zero (m : HigherCat.SegalGamma) :
    gammaBase.{u} 0 m = fst _ _ ≫ gammaUnderForget m := by
  have hcut : ∀ {I J : (DeltaN.{u} 0)ᵒᵖ} (g : I ⟶ J),
      ((DeltaN.cut.{u} 0).map g : FinPtd.of.{u} 1 ⟶ FinPtd.of.{u} 1) = 𝟙 (FinPtd.of.{u} 1) :=
    fun g => funext fun i => by
      show (DeltaN.cutCell g.unop _).map _ = some i
      rw [DeltaN.cutCell, dif_pos fun k => k.elim0]
      exact congrArg some (Subsingleton.elim (α := Fin 1) _ _)
  have h₁ : (Under.forget (FinPtd.ofGamma.{u}.obj m)).prod (DeltaN.cut.{u} 0) =
      (CategoryTheory.Prod.fst _ _ ⋙ Under.forget (FinPtd.ofGamma.{u}.obj m)) ⋙
        Prod.sectL FinPtd.{u} (FinPtd.of.{u} 1) :=
    CategoryTheory.Functor.hext (fun _ => rfl) fun I J g =>
      heq_of_eq (CategoryTheory.Prod.hom_ext rfl (hcut g.2))
  have hF : (Under.forget (FinPtd.ofGamma.{u}.obj m)).prod (DeltaN.cut.{u} 0) ⋙ FinPtd.smash =
      CategoryTheory.Prod.fst _ _ ⋙ Under.forget (FinPtd.ofGamma.{u}.obj m) := by
    rw [h₁, Functor.assoc, FinPtd.sectL_one_comp_smash]
    rfl
  exact congrArg (fun F => nerveProd _ _ ≫ nerveMap F) hF

end InfinityCat

namespace HigherCat

/-- The natural map from the classifying diagram of a simplicial set to the uple space of all
maps, with no tensor products: each term of a chain is taken as the constant map from the point
`N((Δ⁰_{/I})ᵒᵖ)`. -/
noncomputable def classifyingIncl : classifyingSegalSpace.{u} ⟶ algAmbient.{u} 0 where
  app C :=
    { app := fun K => constChains (stdSimplex.{u}.obj (K.unop 0))
        (NDelta.over.{u} ((initFunctor 0).obj K.unop)) C
      naturality := fun _ _ f => constChains_pre (stdSimplex.{u}.map (f.unop 0))
        ((NDelta.overFunctor.{u} 0).map ((initFunctor 0).map f.unop)) C }
  naturality _ _ φ := NatTrans.ext (funext fun _ => constChains_map _ _ φ)

/-- With no tensor products the uple space of composite algebras of an infinity-category is its
classifying diagram. -/
theorem isAlgEmbedding_classifyingIncl {C : SSet.{u}} [Quasicategory C] (p : C ⟶ NDelta.{u} 0) :
    IsAlgEmbedding p (classifyingIncl.{u}.app C) := fun K =>
  have := isIso_curry_snd
    (nerveEquiv.symm (op (Over.mk (𝟙 (DeltaN.of.{u} ((initFunctor 0).obj K))))) :
      (NDelta.over.{u} ((initFunctor 0).obj K)) _⦋0⦌) (NDelta.hom_over_zero_ext _) C
  ⟨show Mono (constChains _ _ C) from inferInstance,
    range_constChains _ (compositeAlg_zero_eq_top p _)⟩

variable {V : SSet.{u}} (q : V ⟶ NFin.{u})

/-- The natural map from the coCartesian sections over the pointed maps out of `⟨m⟩` to the
simplicial sets that contain the powers of `q` with no tensor products. -/
noncomputable def sectionsToPowers : gammaSections q ⟶ gammaUnder.{u}.rightOp ⋙
    MonoidalClosed.internalHom.flip.obj V ⋙ tensorRight (NDelta.{u} 0) where
  app m := (coCartesianSections q (gammaUnderTarget m)).ι ≫
    _ ◁ SSet.const (NDelta.pt.{u} fun i : Fin 0 => i.elim0)
  naturality m m' f := by
    show gammaSectionsMap q f ≫ _ ≫ _ =
      (_ ≫ _) ≫ (MonoidalClosed.pre (gammaUnder.{u}.map f.op)).app V ▷ _
    rw [Category.assoc, whisker_exchange, ← Category.assoc, gammaSectionsMap_ι, Category.assoc]

/-- The powers with no tensor products are the coCartesian sections over the pointed maps out of
`⟨m⟩`. -/
theorem range_sectionsToPowers (m : SegalGamma) :
    Subcomplex.range ((sectionsToPowers q).app m) = deltaPower q 0 m := by
  let c : 𝟙_ SSet.{u} ⟶ NDelta.{u} 0 := SSet.const (NDelta.pt.{u} fun i : Fin 0 => i.elim0)
  have h : c ≫ MonoidalClosed.curry (gammaBase.{u} 0 m) =
      MonoidalClosed.curry (gammaUnderTarget m) := by
    rw [← MonoidalClosed.curry_natural_left, gammaBase_zero, whiskerLeft_fst_assoc]
  have key : ∀ (Δ : SimplexCategoryᵒᵖ)
      (x : ((ihom (gammaUnder.{u}.obj (op m))).obj V ⊗ 𝟙_ SSet.{u}).obj Δ),
      (_ ◁ c).app Δ x ∈ (deltaPower q 0 m).obj Δ ↔
        x ∈ (coCartesianSections q (gammaUnderTarget m)).obj Δ := fun Δ x => by
    refine and_congr_left fun _ => ?_
    show _ = (c ≫ MonoidalClosed.curry (gammaBase.{u} 0 m)).app Δ x.2 ↔ _
    rw [h]
    rfl
  ext Δ y
  constructor
  · rintro ⟨x, rfl⟩
    exact (key Δ x.1).2 x.2
  · intro hy
    have e : (_ ◁ c).app Δ ((y.1, PUnit.unit) :
        ((ihom (gammaUnder.{u}.obj (op m))).obj V ⊗ 𝟙_ SSet.{u}).obj Δ) = y :=
      Prod.ext rfl (Subsingleton.elim _ _)
    exact ⟨⟨_, (key Δ _).1 (e.symm ▸ hy)⟩, e⟩

variable {q}

/-- For a coCartesian fibration `q` over the nerve of pointed finite sets, such as a symmetric
monoidal infinity-category, the `Γ`-object of classifying diagrams is the `Γ`-object of composite
algebras with no tensor products. -/
theorem isAlgGamma_gammaClassifyingDiagram (hq : IsCoCartesianFibration q) :
    IsAlgGamma q 0 (gammaClassifyingDiagram q) := by
  refine ⟨Functor.whiskerLeft (gammaSections q) classifyingIncl.{u} ≫
    Functor.whiskerRight (sectionsToPowers q) (algAmbient 0), fun m K => ?_⟩
  have := FurtherTheory.quasicategory_gammaSections hq m
  have hm : Mono ((sectionsToPowers q).app m) := (NatTrans.mono_iff_mono_app _).2 fun Δ =>
    (mono_iff_injective _).2 fun x y h => Subtype.ext
      (Prod.ext (congrArg (fun z => z.1) h) (Subsingleton.elim (α := PUnit) _ _))
  let b : (gammaSections q).obj m ≅ (deltaPower q 0 m : SSet.{u}) :=
    asIso (Subcomplex.toRange ((sectionsToPowers q).app m)) ≪≫
      Subcomplex.eqToIso (range_sectionsToPowers q m)
  obtain ⟨h₁, h₂⟩ := (isAlgEmbedding_classifyingIncl (b.hom ≫ deltaPower.proj q 0 m)).comp_iso_over
    b (q := deltaPower.proj q 0 m) rfl K
  have e : (classifyingIncl.{u}.app ((gammaSections q).obj m) ≫
      (algAmbient 0).map ((sectionsToPowers q).app m)).app (op K) =
        (classifyingIncl.{u}.app _ ≫ (algAmbient 0).map b.hom).app (op K) ≫
          ((algAmbient 0).map (deltaPower q 0 m).ι).app (op K) := by
    rw [← NatTrans.comp_app, Category.assoc, ← CategoryTheory.Functor.map_comp]
    rfl
  have h₃ := @mono_comp _ _ _ _ _ _ h₁ _ (mono_algAmbient_map_app (deltaPower q 0 m).ι (op K))
  exact ⟨e ▸ h₃, (congrArg Subcomplex.range e).trans ((Subcomplex.range_comp _ _).trans
    (congrArg (fun S => Subcomplex.image S _) h₂))⟩

end HigherCat
