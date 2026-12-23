import Canon.Lemmas.HigherFusion.Condensation.FreeReplacement.Shapes
import Canon.Lemmas.HigherFusion.Condensation.SourceCells
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.CategoryTheory.SmallObject.Basic

/-!
# Replacement of diagrams by cells of shapes

The product of a map of shapes with a map of simplicial sets, taken relative to the boundaries,
is a cell.  Lifting against it is lifting of the map of simplicial sets against restriction along
the map of shapes.  The small object argument for the cells of horns along subshapes of
corepresented shapes, and of boundaries along given maps of shapes, replaces a diagram
functorially by one with Kan levels and fibrant restrictions along which the given maps restrict
by trivial fibrations, and restriction of coherent transformations along the replacement is a
trivial fibration into every diagram whose resolution has these properties.

## Main definitions

* `HigherFusion.shapeCell α j`, `HigherFusion.replacementCells α`.

## Main results

* `HigherFusion.exists_replacement`.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
  Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open HigherCat

universe u

namespace HigherFusion

variable {D : Type} [SmallCategory D] {S T : D ⥤ Type u} {A B : SSet.{u}}

/-- The product of a map of shapes with a simplicial set. -/
def shapeProdMap (α : S ⟶ T) (A : SSet.{u}) : shapeProd S A ⟶ shapeProd T A :=
  Functor.whiskerRight α discrete ▷ _

/-- The product of a shape with a map of simplicial sets. -/
def shapeProdPush (S : D ⥤ Type u) (j : A ⟶ B) : shapeProd S A ⟶ shapeProd S B :=
  _ ◁ (Functor.const D).map j

/-- Maps of shapes and maps of cells commute on products. -/
theorem shapeProdMap_comp_push (α : S ⟶ T) (j : A ⟶ B) :
    shapeProdMap α A ≫ shapeProdPush T j = shapeProdPush S j ≫ shapeProdMap α B :=
  (whisker_exchange _ _).symm

/-- The cell of a map of shapes and a map of simplicial sets. -/
noncomputable def shapeCell (α : S ⟶ T) (j : A ⟶ B) :
    pushout (shapeProdMap α A) (shapeProdPush S j) ⟶ shapeProd T B :=
  pushout.desc (shapeProdPush T j) (shapeProdMap α B) (shapeProdMap_comp_push α j)

/-- If the cell extends over a diagram, the map of simplicial sets lifts against restriction
along the map of shapes. -/
theorem hasLiftingProperty_res_of_shapeCell (α : S ⟶ T) (j : A ⟶ B) {R : D ⥤ SSet.{u}}
    [HasLiftingProperty (shapeCell α j) (terminal.from R)] :
    HasLiftingProperty j (shapeSpace.res α R) := by
  refine ⟨fun {a b} sq => ?_⟩
  have w : shapeProdMap α A ≫ shapeSpace.desc a = shapeProdPush S j ≫ shapeSpace.desc b :=
    (shapeSpace.desc_res α a).symm.trans ((congrArg shapeSpace.desc sq.w).trans
      (shapeSpace.desc_comp j b))
  have sq' : CommSq (pushout.desc _ _ w) (shapeCell α j) (terminal.from R) (terminal.from _) :=
    ⟨terminal.hom_ext _ _⟩
  refine CommSq.HasLift.mk' ⟨(shapeSpace.homEquiv T R B).symm sq'.lift, ?_, ?_⟩ <;>
    refine (shapeSpace.homEquiv _ R _).injective ?_
  · refine (shapeSpace.desc_comp j _).trans ?_
    refine (congrArg (shapeProdPush T j ≫ ·) ((shapeSpace.homEquiv T R B).apply_symm_apply _)).trans
      ?_
    rw [← pushout.inl_desc (shapeProdPush T j) (shapeProdMap α B) (shapeProdMap_comp_push α j),
      Category.assoc]
    exact (congrArg (pushout.inl _ _ ≫ ·) sq'.fac_left).trans (pushout.inl_desc _ _ w)
  · refine (shapeSpace.desc_res α _).trans ?_
    refine (congrArg (shapeProdMap α B ≫ ·) ((shapeSpace.homEquiv T R B).apply_symm_apply _)).trans
      ?_
    rw [← pushout.inr_desc (shapeProdPush T j) (shapeProdMap α B) (shapeProdMap_comp_push α j),
      Category.assoc]
    exact (congrArg (pushout.inr _ _ ≫ ·) sq'.fac_left).trans (pushout.inr_desc _ _ w)

section Power

variable {H : D ⥤ SSet.{u}} {K L : SSet.{u}}

/-- A map into a cotensor as a family of maps out of products with the exponent. -/
def fromPower (φ : shapeProd S B ⟶ H ⋙ ihom K) : K ⊗ B ⟶ shapeSpace S H :=
  (shapeSpace.homEquiv S H (K ⊗ B)).symm
    { app := fun d => lift (snd (discrete.obj (S.obj d)) (K ⊗ B) ≫ fst K B)
        (lift (fst _ _) (snd _ _ ≫ snd K B)) ≫ uncurry (φ.app d)
      naturality := fun d d' g => by
        have h : K ◁ (shapeProd S B).map g ≫ uncurry (φ.app d') =
            uncurry (φ.app d) ≫ H.map g :=
          (uncurry_natural_left _ _).symm.trans
            ((congrArg uncurry (φ.naturality g)).trans (uncurry_natural_right _ _))
        refine SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ fun x => ?_
        exact congrArg (fun m => m.app q (x.2.1, (x.1, x.2.2))) h }

/-- A family of maps out of products with an exponent as a map into the cotensor. -/
def toPower (f : K ⊗ B ⟶ shapeSpace S H) : shapeProd S B ⟶ H ⋙ ihom K where
  app d := curry (lift (snd K ((shapeProd S B).obj d) ≫ fst (discrete.obj (S.obj d)) B)
    (lift (fst _ _) (snd _ _ ≫ snd _ _)) ≫ (shapeSpace.homEquiv S H (K ⊗ B) f).app d)
  naturality d d' g := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    refine Eq.trans ?_ (uncurry_natural_right _ _).symm
    rw [uncurry_curry]
    refine SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ fun x => ?_
    exact congrArg (fun m => m.app q (x.2.1, (x.1, x.2.2)))
      ((shapeSpace.homEquiv S H (K ⊗ B) f).naturality g)

/-- Maps into a cotensor are families of maps out of products with the exponent. -/
def powerEquiv (S : D ⥤ Type u) (H : D ⥤ SSet.{u}) (B K : SSet.{u}) :
    (shapeProd S B ⟶ H ⋙ ihom K) ≃ (K ⊗ B ⟶ shapeSpace S H) where
  toFun := fromPower
  invFun := toPower
  left_inv φ := by
    refine NatTrans.ext (funext fun d => uncurry_injective ?_)
    refine (uncurry_curry _).trans ?_
    refine SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ fun x => ?_
    rfl
  right_inv f := by
    refine (shapeSpace.homEquiv _ _ _).injective (NatTrans.ext (funext fun d => ?_))
    let m := lift (snd K ((shapeProd S B).obj d) ≫ fst (discrete.obj (S.obj d)) B)
      (lift (fst _ _) (snd _ _ ≫ snd _ _)) ≫ (shapeSpace.homEquiv S H (K ⊗ B) f).app d
    have e : uncurry (A := K) ((toPower f).app d) = m := uncurry_curry _
    refine SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ fun x => ?_
    refine (congrArg (fun t => t.app q (x.2.1, (x.1, x.2.2))) e).trans ?_
    rfl

/-- The transpose commutes with maps of shapes. -/
theorem fromPower_map (α : S ⟶ T) (φ : shapeProd T B ⟶ H ⋙ ihom K) :
    fromPower (shapeProdMap α B ≫ φ) = fromPower φ ≫ shapeSpace.res α H := by
  ext q x
  refine shapeSpace.hom_ext fun d p => ?_
  exact congrArg (fun m => m.app q ((x.1, (p, x.2)) : (K ⊗ (shapeProd S B).obj d).obj q))
    (uncurry_natural_left ((shapeProdMap α B).app d) (φ.app d))

/-- The transpose commutes with maps of cells. -/
theorem fromPower_push (j : A ⟶ B) (φ : shapeProd S B ⟶ H ⋙ ihom K) :
    fromPower (shapeProdPush S j ≫ φ) = K ◁ j ≫ fromPower φ := by
  ext q x
  refine shapeSpace.hom_ext fun d p => ?_
  exact congrArg (fun m => m.app q ((x.1, (p, x.2)) : (K ⊗ (shapeProd S A).obj d).obj q))
    (uncurry_natural_left ((shapeProdPush S j).app d) (φ.app d))

/-- The transpose commutes with maps of the exponent. -/
theorem fromPower_pre (i : L ⟶ K) (φ : shapeProd S B ⟶ H ⋙ ihom K) :
    fromPower (φ ≫ Functor.whiskerLeft H (MonoidalClosed.pre i)) = i ▷ B ≫ fromPower φ := by
  ext q x
  refine shapeSpace.hom_ext fun d p => ?_
  have h : uncurry (φ.app d ≫ (MonoidalClosed.pre i).app (H.obj d)) =
      i ▷ _ ≫ uncurry (φ.app d) := by
    rw [uncurry_natural_left, uncurry_pre]
    exact whisker_exchange_assoc (g := φ.app d) (f := i) _
  exact congrArg (fun m => m.app q (x.1, (p, x.2))) h

/-- A cell lifts against a map of cotensors if the product of the two inclusions lifts against
restriction along the map of shapes. -/
theorem hasLiftingProperty_shapeCell_power (α : S ⟶ T) (U : K.Subcomplex) (V : B.Subcomplex)
    [HasLiftingProperty (U.unionProd V).ι (shapeSpace.res α H)] :
    HasLiftingProperty (shapeCell α V.ι) (Functor.whiskerLeft H (MonoidalClosed.pre U.ι)) := by
  refine ⟨fun {top c} sq => ?_⟩
  let a := pushout.inl (shapeProdMap α V.toSSet) (shapeProdPush S V.ι) ≫ top
  let b := pushout.inr (shapeProdMap α V.toSSet) (shapeProdPush S V.ι) ≫ top
  have hab : shapeProdMap α V.toSSet ≫ a = shapeProdPush S V.ι ≫ b := by
    simp only [a, b, pushout.condition_assoc]
  have ha : a ≫ Functor.whiskerLeft H (MonoidalClosed.pre U.ι) = shapeProdPush T V.ι ≫ c := by
    simp only [a, Category.assoc, sq.w, shapeCell, pushout.inl_desc_assoc]
  have hb : b ≫ Functor.whiskerLeft H (MonoidalClosed.pre U.ι) = shapeProdMap α B ≫ c := by
    simp only [b, Category.assoc, sq.w, shapeCell, pushout.inr_desc_assoc]
  have po := SSet.Subcomplex.unionProd.isPushout U V
  have sq' : CommSq (po.desc (fromPower a) (fromPower c)
      (by rw [← fromPower_pre, ha, fromPower_push]))
      (U.unionProd V).ι (shapeSpace.res α H) (fromPower b) := ⟨by
    refine po.hom_ext ?_ ?_
    · rw [po.inl_desc_assoc, ← fromPower_map, hab, fromPower_push]
      simp
    · rw [po.inr_desc_assoc, ← fromPower_map, ← hb, fromPower_pre]
      simp⟩
  have l₁ : K ◁ V.ι ≫ sq'.lift = fromPower a := by
    rw [← SSet.Subcomplex.unionProd.ι₁_ι U V, Category.assoc, sq'.fac_left, po.inl_desc]
  have l₂ : U.ι ▷ B ≫ sq'.lift = fromPower c := by
    rw [← SSet.Subcomplex.unionProd.ι₂_ι U V, Category.assoc, sq'.fac_left, po.inr_desc]
  have e := (powerEquiv T H B K).apply_symm_apply sq'.lift
  refine CommSq.HasLift.mk' ⟨(powerEquiv T H B K).symm sq'.lift, ?_, ?_⟩
  · refine pushout.hom_ext ?_ ?_
    · simp only [shapeCell, pushout.inl_desc_assoc]
      refine (powerEquiv T H V.toSSet K).injective ?_
      exact (fromPower_push _ _).trans ((congrArg (_ ≫ ·) e).trans l₁)
    · simp only [shapeCell, pushout.inr_desc_assoc]
      refine (powerEquiv S H B K).injective ?_
      exact (fromPower_map _ _).trans ((congrArg (· ≫ _) e).trans sq'.fac_right)
  · refine (powerEquiv T H B U.toSSet).injective ?_
    exact (fromPower_pre _ _).trans ((congrArg (_ ≫ ·) e).trans l₂)

end Power

/-- A diagram with fibrant restrictions to subshapes has Kan levels. -/
theorem HasFibrantRestrictions.kanComplex {H : D ⥤ SSet.{u}} (hH : HasFibrantRestrictions H)
    (c : D) : SSet.KanComplex (H.obj c) := by
  let E : SSet.{u} := shapeSpace ((⊥ : Subfunctor (corepresented.{u} c)).toFunctor) H
  have he : ∀ (d : D), IsEmpty ((⊥ : Subfunctor (corepresented.{u} c)).toFunctor.obj d) :=
    fun d => ⟨fun p => p.2⟩
  have : IsIso (terminal.from E) := by
    let e : ∀ q, E.obj q := fun q =>
      { app := fun d => ↾fun p => (he d).elim p
        naturality := fun d d' g => by ext p; exact (he d).elim p }
    let inv : ⊤_ SSet.{u} ⟶ E :=
      { app := fun q => ↾fun _ => e q
        naturality := fun q q' θ => by
          ext
          exact shapeSpace.hom_ext fun d p => (he d).elim p }
    exact ⟨inv, by ext q x; exact shapeSpace.hom_ext fun d p => (he d).elim p,
      terminal.hom_ext _ _⟩
  have := hH c ⊥
  rw [SSet.KanComplex, isFibrant_iff, show terminal.from (H.obj c) =
    (shapeSpace.evalIso c H).inv ≫ shapeSpace.res (⊥ : Subfunctor (corepresented.{u} c)).ι H ≫
      terminal.from E from terminal.hom_ext _ _]
  infer_instance

/-- A small family of maps in a locally presentable category permits the small object argument. -/
theorem hasSmallObjectArgument_ofHoms_family {C : Type (u + 1)} [Category.{u} C]
    [IsLocallyPresentable.{u} C] {ι : Type u} {src tgt : ι → C} (f : ∀ i, src i ⟶ tgt i) :
    MorphismProperty.HasSmallObjectArgument.{u} (MorphismProperty.ofHoms f) := by
  obtain ⟨κ₀, _, _⟩ := IsLocallyPresentable.exists_cardinal.{u} C
  choose κ hκ hsrc using fun i => Functor.IsAccessible.exists_cardinal.{u}
    (F := coyoneda.obj (op (src i)))
  let top := Order.succ (max Cardinal.aleph0 (⨆ i, κ i))
  have htop : top.IsRegular := Cardinal.isRegular_succ (le_max_left _ _)
  have : Fact top.IsRegular := ⟨htop⟩
  have : Nonempty top.ord.ToType := by simpa using htop.ne_zero
  have := WellFoundedLT.toOrderBot top.ord.ToType
  refine ⟨top, inferInstance, inferInstance, { preservesColimit := ?_ }⟩
  rintro _ _ _ _ _ ⟨i⟩ _ _
  have := hκ i
  have := hsrc i
  have hle : κ i ≤ top := (le_ciSup Cardinal.bddAbove_of_small i).trans
    ((le_max_right _ _).trans (Order.le_succ _))
  have := isCardinalPresentable_of_le (src i) hle
  have := preservesColimitsOfShape_of_isCardinalPresentable (src i) top top.ord.ToType
  infer_instance

/-- Diagrams on a category of the lowest universe in a locally presentable category with
pullbacks form a locally presentable category. -/
theorem isLocallyPresentable_smallDiagrams (C : Type) [SmallCategory C] (A : Type (u + 1))
    [Category.{u} A] [IsLocallyPresentable.{u} A] [HasPullbacks A] :
    IsLocallyPresentable.{u} (Cᵒᵖ ⥤ A) :=
  ((ULiftHomULiftCategory.equiv.{u, u} C).op.congrLeft (E := A)).symm.isLocallyPresentable

variable {τ : Type} (α : τ → Arrow (D ⥤ Type u))

/-- The cells of horns along subshapes of corepresented shapes, and of boundaries along the maps
of a family. -/
noncomputable def replacementCell :
    (Σ c : D, Subfunctor (corepresented.{u} c)) × (Σ m : ℕ, Fin (m + 2)) ⊕ τ × ℕ →
      Arrow (D ⥤ SSet.{u})
  | .inl (⟨_, U⟩, ⟨m, i⟩) => Arrow.mk (shapeCell U.ι Λ[m + 1, i].ι)
  | .inr (t, m) => Arrow.mk (shapeCell (α t).hom ∂Δ[m].ι)

/-- The class of cells of a replacement. -/
noncomputable def replacementCells : MorphismProperty (D ⥤ SSet.{u}) :=
  MorphismProperty.ofHoms fun x => (replacementCell α x).hom

/-- **Functorial replacement by cells**: a functor with a natural map into diagrams with fibrant
restrictions along which the given maps restrict by trivial fibrations, restriction along this
map being a trivial fibration into diagrams whose resolutions have the same properties. -/
theorem exists_replacement {D' : Type} [SmallCategory D'] {τ : Type}
    (α : τ → Arrow (D'ᵒᵖ ⥤ Type u)) :
    ∃ (R : (D'ᵒᵖ ⥤ SSet.{u}) ⥤ D'ᵒᵖ ⥤ SSet.{u}) (η : 𝟭 (D'ᵒᵖ ⥤ SSet.{u}) ⟶ R),
      ∀ P, (HasFibrantRestrictions (R.obj P) ∧
        ∀ t, (MorphismProperty.monomorphisms SSet.{u}).rlp
          (shapeSpace.res (α t).hom (R.obj P))) ∧
        ∀ G : D'ᵒᵖ ⥤ SSet.{u}, HasFibrantRestrictions (coherentRan (𝟭 _) G) →
          (∀ t, (MorphismProperty.monomorphisms SSet.{u}).rlp
            (shapeSpace.res (α t).hom (coherentRan (𝟭 _) G))) →
          (MorphismProperty.monomorphisms SSet.{u}).rlp
            (coherentNat.precomp (η.app P) G) := by
  have : IsLocallyPresentable.{u} (SimplexCategoryᵒᵖ ⥤ Type u) :=
    isLocallyPresentable_smallDiagrams SimplexCategory (Type u)
  have : IsLocallyPresentable.{u} (D'ᵒᵖ ⥤ SSet.{u}) :=
    isLocallyPresentable_smallDiagrams D' (SimplexCategoryᵒᵖ ⥤ Type u)
  let W := replacementCells α
  have : MorphismProperty.HasSmallObjectArgument.{u} W :=
    hasSmallObjectArgument_ofHoms_family fun x => (replacementCell α x).hom
  have hW : ∀ x, W (replacementCell α x).hom := fun x => ⟨x⟩
  let data := MorphismProperty.functorialFactorizationData W.rlp.llp W.rlp
  let F : (D'ᵒᵖ ⥤ SSet.{u}) ⥤ Arrow (D'ᵒᵖ ⥤ SSet.{u}) :=
    { obj := fun X => Arrow.mk (terminal.from X)
      map := fun f => Arrow.homMk f (𝟙 _) }
  refine ⟨F ⋙ data.Z, Functor.whiskerLeft F data.i, fun P => ⟨?_, fun G hG hGt => ?_⟩⟩
  · have hR := data.hp (F.obj P)
    rw [terminal.hom_ext (data.p.app (F.obj P)) (terminal.from _)] at hR
    refine ⟨fun c U => ?_, fun t => ?_⟩
    · rw [HomotopicalAlgebra.fibration_iff]
      intro A B i hi
      simp only [J, MorphismProperty.iSup_iff] at hi
      obtain ⟨m, ⟨j⟩⟩ := hi
      have : HasLiftingProperty (shapeCell U.ι Λ[m + 1, j].ι)
          (terminal.from ((F ⋙ data.Z).obj P)) := hR _ (hW (.inl (⟨c, U⟩, ⟨m, j⟩)))
      exact hasLiftingProperty_res_of_shapeCell U.ι Λ[m + 1, j].ι
    · rw [SSet.rlp_monomorphisms]
      rintro _ _ _ ⟨m⟩
      have : HasLiftingProperty (shapeCell (α t).hom ∂Δ[m].ι)
          (terminal.from ((F ⋙ data.Z).obj P)) := hR _ (hW (.inr (t, m)))
      exact hasLiftingProperty_res_of_shapeCell (α t).hom ∂Δ[m].ι
  · refine coherentNat.rlp_precomp_of_llp_rlp (W := W) ?_ (data.hi (F.obj P))
    intro S T w hw
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨l⟩
    rw [coherentNat.hasLiftingProperty_precomp_iff]
    cases hw with
    | mk x =>
      rcases x with ⟨⟨c, U⟩, m, j⟩ | ⟨t, m⟩
      · have := hG c U
        have : HasLiftingProperty ((∂Δ[l] : SSet.Subcomplex Δ[l]).unionProd Λ[m + 1, j]).ι
            (shapeSpace.res U.ι (coherentRan (𝟭 _) G)) :=
          (SSet.anodyneExtensions_unionProd_ι _ _ (SSet.anodyneExtensions.horn_ι j)) _
            ((HomotopicalAlgebra.fibration_iff _).1 inferInstance)
        exact hasLiftingProperty_shapeCell_power U.ι _ _
      · have := hGt t ((∂Δ[l] : SSet.Subcomplex Δ[l]).unionProd ∂Δ[m]).ι
          (MorphismProperty.monomorphisms.infer_property _)
        exact hasLiftingProperty_shapeCell_power (α t).hom _ _

end HigherFusion
