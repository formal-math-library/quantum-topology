import Canon.AlgebraicTopology.Quasicategory.PresheafCategory
import Canon.Lemmas.InfinityCat.Monadicity.OppositeAdjunction
import Canon.Lemmas.InfinityCat.NerveEdges
import Canon.Lemmas.InfinityCat.RightAdjointLimits
import Canon.Lemmas.InfinityCat.SpacesComponentsAdjunction
import Canon.Lemmas.FurtherNotions.InfinityTests.ConservativeColimits
import Canon.Lemmas.FurtherNotions.InfinityTests.FiniteCoproducts
import Canon.Lemmas.SSet.FunctorComplexVertex
import Canon.Lemmas.SSet.NerveOppositeCategory
import Canon.Lemmas.SSet.NerveZeroVertex
import Mathlib.CategoryTheory.Limits.FintypeCat
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import Mathlib.CategoryTheory.Limits.Yoneda

/-!
# Presheaves of sets as presheaves of discrete spaces

A presheaf of sets on a category is a presheaf of discrete spaces on its nerve.  It takes finite
coproducts to products of spaces exactly when it takes them to products of sets.  On finite sets
the functions with two values do so.  The constant functions with two values do not: they take the
coproduct of no sets to the product of no sets, and fail for two sets.

* `InfinityCat.preservesFiniteCoproducts_discretePresheaf_iff`
* `InfinityCat.preservesFiniteCoproducts_functions`
* `InfinityCat.not_preservesFiniteCoproducts_constantFunctions`
* `InfinityCat.mapsToColimit_constantFunctions_of_isEmpty`
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  DerivedGeometry

noncomputable section

namespace InfinityCat

/-- A map of sets is invertible when it is so as a map of discrete spaces. -/
theorem isConservative_discreteMap : IsConservative discreteMap.{w} := by
  intro x y e he
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
  have h := isInvertibleEdge_of_edge_eq (f' := (nerve.edgeMk f).map
    (nerveMap (discreteKanComplex ⋙ componentsFunctor)))
    (congrArg (fun φ => φ.app (op ⦋1⦌) (nerve.edgeMk f).edge) discreteMap_comp_componentsMap)
    (he.map componentsMap)
  have h' := (isInvertibleEdge_iff_isIso_homEquiv _).1 h
  rw [nerve.homEquiv_edgeMk_map_nerveMap] at h'
  have : IsIso f := (NatIso.isIso_map_iff componentsConstantIso f).1 h'
  exact isInvertibleEdge_edgeMk_of_isIso (f := f)

/-- The opposite of the category of sets has finite coproducts. -/
theorem hasFiniteCoproducts_nerve_type_op : HasFiniteCoproducts (nerve (Type w)).op := by
  intro K _ _ q
  let i := SSet.nerveOppositeIso (Type w)
  obtain ⟨q, rfl⟩ : ∃ q', q' ≫ i.hom = q := ⟨q ≫ i.inv, by simp⟩
  obtain ⟨c, hc⟩ := (hasFiniteCoproducts_nerve_iff_limits.{w, w + 1} (D := (Type w)ᵒᵖ)).2
    inferInstance K q
  obtain ⟨c', -, -, hc'⟩ := mapsToColimit_of_isIso i.hom hc
  exact ⟨c', hc'⟩

variable {K : SSet.{w + 1}} [K.Finite] [K.HasDimensionLT 1]

/-- Finite products of sets can be recognised after the discrete embedding in spaces. -/
theorem mapsToColimit_comp_opFunctor_discreteMap_iff {X : SSet.{w + 1}}
    (F : X ⟶ (nerve (Type w)).op) {p : K ⟶ X} (c : (coconeSpace p) _⦋0⦌) :
    MapsToColimit (F ≫ opFunctor.map discreteMap) c ↔ MapsToColimit F c := by
  have : Quasicategory (nerve (Type w)).op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory SSet.infinityCategoryOfSpaces.{w} :=
    SSet.quasicategory_infinityCategoryOfSpaces
  have : Quasicategory SSet.infinityCategoryOfSpaces.{w}.op := SSet.JoyalHorn.quasicategory_op
  have hp (d : (coconeSpace (p ≫ F)) _⦋0⦌) (hd : SSet.IsColimitCocone d) :
      MapsToColimit (opFunctor.map discreteMap) d := componentsAdjunction.{w}.op.mapsToColimit hd
  refine ⟨fun hc => ?_, fun hc => hc.comp hp⟩
  obtain ⟨h, hh⟩ := hasFiniteCoproducts_nerve_type_op K (p ≫ F)
  refine (mapsToColimit_iff F c).2 (((isConservative_opFunctor_map_iff _).2
    isConservative_discreteMap).isColimitCocone hh (hp h hh) ?_)
  rw [mapsToColimit_iff_isColimitCocone] at hc ⊢
  rwa [coconeCylinder_coconeSpaceMap, coconeApex_coconeSpaceMap, Category.assoc]

variable {I : Type (w + 1)} [Category.{w} I]

/-- A presheaf of sets on a category, as a presheaf of discrete spaces on its nerve. -/
def discretePresheaf (G : Iᵒᵖ ⥤ Type w) : (SSet.presheaves.{w} (nerve I)) _⦋0⦌ :=
  diagramVertex ((SSet.nerveOppositeIso I).inv ≫ nerveMap G ≫ discreteMap)

/-- A presheaf of sets takes the coproducts of a finite discrete shape to products of sets exactly
when it takes them to products of discrete spaces. -/
theorem forall_mapsToColimit_discretePresheaf_iff (G : Iᵒᵖ ⥤ Type w) :
    (∀ (p : K ⟶ (nerve I).op.op) (c : (coconeSpace p) _⦋0⦌), SSet.IsColimitCocone c →
        MapsToColimit (opFunctor.map (homOfVertex (discretePresheaf G))) c) ↔
      ∀ (p : K ⟶ nerve I) (c : (coconeSpace p) _⦋0⦌), SSet.IsColimitCocone c →
        MapsToColimit (nerveMap G.rightOp) c := by
  let φ := opFunctorCompOpFunctorIso.{w + 1}.app (nerve I)
  let ψ := SSet.nerveOppositeIso (Type w)
  have hG : opFunctor.map (homOfVertex (discretePresheaf G)) =
      (φ.hom ≫ nerveMap G.rightOp ≫ ψ.hom) ≫ opFunctor.map discreteMap := by
    rw [discretePresheaf, homOfVertex_diagramVertex_eq]
    rfl
  rw [hG]
  constructor
  · intro h p c hc
    have h' := (mapsToColimit_of_isIso φ.inv hc).comp fun c₁ h₁ =>
      ((mapsToColimit_comp_opFunctor_discreteMap_iff _ c₁).1 (h _ c₁ h₁)).comp fun c₂ h₂ =>
        mapsToColimit_of_isIso ψ.inv h₂
    rwa [Category.assoc, Category.assoc, ψ.hom_inv_id, Category.comp_id,
      φ.inv_hom_id_assoc] at h'
  · intro h p c hc
    rw [mapsToColimit_comp_opFunctor_discreteMap_iff]
    exact (mapsToColimit_of_isIso φ.hom hc).comp fun c₁ h₁ =>
      (h _ c₁ h₁).comp fun c₂ h₂ => mapsToColimit_of_isIso ψ.hom h₂

/-- **A presheaf of sets takes finite coproducts to products of discrete spaces exactly when it
takes them to products of sets.** -/
theorem preservesFiniteCoproducts_discretePresheaf_iff (G : Iᵒᵖ ⥤ Type w) :
    PreservesFiniteCoproducts (opFunctor.map (homOfVertex (discretePresheaf G))) ↔
      Limits.PreservesFiniteProducts G := by
  have h : PreservesFiniteCoproducts (opFunctor.map (homOfVertex (discretePresheaf G))) ↔
      PreservesFiniteCoproducts (nerveMap G.rightOp) :=
    forall₃_congr fun K _ _ => forall_mapsToColimit_discretePresheaf_iff G
  rw [h, preservesFiniteCoproducts_nerveMap_iff_limits.{w, w + 1}]
  exact ⟨fun _ => Limits.preservesFiniteProducts_leftOp G.rightOp,
    fun _ => Limits.preservesFiniteCoproducts_rightOp G⟩

/-- The functions with two values on finite sets, as a presheaf. -/
abbrev functions : FintypeCat.{0}ᵒᵖ ⥤ Type := FintypeCat.incl.op ⋙ yoneda.obj Bool

/-- A function with two values on a sum of finite sets is a family of such functions. -/
theorem preservesFiniteCoproducts_functions :
    PreservesFiniteCoproducts (opFunctor.map (homOfVertex (discretePresheaf functions))) := by
  rw [preservesFiniteCoproducts_discretePresheaf_iff]
  have := Limits.preservesFiniteLimits_op FintypeCat.incl.{0}
  infer_instance

/-- The constant functions with two values on finite sets, as a presheaf. -/
def constantFunctions : FintypeCat.{0}ᵒᵖ ⥤ Type where
  obj S := {f : S.unop → Bool // ∀ s t, f s = f t}
  map g := ↾fun f => ⟨fun s => f.1 (g.unop s), fun _ _ => f.2 _ _⟩

/-- Constant functions on two sets need not come from a constant function on their sum. -/
theorem not_preservesFiniteCoproducts_constantFunctions :
    ¬ PreservesFiniteCoproducts
      (opFunctor.map (homOfVertex (discretePresheaf constantFunctions))) := by
  rw [preservesFiniteCoproducts_discretePresheaf_iff]
  intro h
  let X : FintypeCat.{0} := FintypeCat.of PUnit
  let i (b : Bool) : X ⟶ FintypeCat.of Bool := FintypeCat.homMk fun _ => b
  have hi : Limits.IsLimit (Limits.BinaryFan.mk (i true).op (i false).op) :=
    Limits.BinaryFan.isLimitMk
      (fun s => (FintypeCat.homMk fun b =>
        bif b then s.fst.unop PUnit.unit else s.snd.unop PUnit.unit).op)
      (fun s => rfl) (fun s => rfl) fun s m h₁ h₂ => by
        apply Quiver.Hom.unop_inj
        ext b
        cases b
        · exact ConcreteCategory.congr_hom (congrArg Quiver.Hom.unop h₂) PUnit.unit
        · exact ConcreteCategory.congr_hom (congrArg Quiver.Hom.unop h₁) PUnit.unit
  have hl := Limits.mapIsLimitOfPreservesOfIsLimit constantFunctions _ _ hi
  let v (b : Bool) : PUnit ⟶ constantFunctions.obj (op X) := ↾fun _ => ⟨fun _ => b, fun _ _ => rfl⟩
  let s := Limits.BinaryFan.mk (v true) (v false)
  let x : constantFunctions.obj (op (FintypeCat.of Bool)) := hl.lift s PUnit.unit
  have h1 : x.1 true = true := congrArg (fun f => f.1 PUnit.unit)
    (ConcreteCategory.congr_hom (hl.fac s ⟨.left⟩) PUnit.unit)
  have h2 : x.1 false = false := congrArg (fun f => f.1 PUnit.unit)
    (ConcreteCategory.congr_hom (hl.fac s ⟨.right⟩) PUnit.unit)
  exact absurd (h1.symm.trans ((x.2 _ _).trans h2)) (by decide)

/-- The presheaf of constant functions nevertheless takes the coproduct of no sets to the product
of no spaces. -/
theorem mapsToColimit_constantFunctions_of_isEmpty {K : SSet.{1}} [IsEmpty (K _⦋0⦌)]
    {p : K ⟶ (nerve FintypeCat.{0}).op.op} {c : (coconeSpace p) _⦋0⦌}
    (hc : SSet.IsColimitCocone c) :
    MapsToColimit (opFunctor.map (homOfVertex (discretePresheaf constantFunctions))) c := by
  have hK (n) : IsEmpty (K.obj n) :=
    ⟨fun x => IsEmpty.false (K.map (SimplexCategory.const ⦋0⦌ n.unop 0).op x)⟩
  have hI : Limits.IsInitial K := Limits.IsInitial.ofUniqueHom
    (fun Z => { app := fun n => ↾fun x => (hK n).elim x
                naturality := fun n _ _ => by ext x; exact (hK n).elim x })
    fun Z m => by ext n x; exact (hK n).elim x
  have : K.HasDimensionLT 1 := ⟨fun n _ => Set.eq_univ_of_forall fun x => (hK _).elim x⟩
  have : IsEmpty K.N := ⟨fun x => (hK _).elim x.simplex⟩
  have : K.Finite := ⟨inferInstance⟩
  refine (forall_mapsToColimit_discretePresheaf_iff constantFunctions).2 (fun p c hc => ?_) p c hc
  rw [isColimitCocone_iff_isHomInitial_of_isInitial hI] at hc
  rw [mapsToColimit_iff, isColimitCocone_iff_isHomInitial_of_isInitial hI,
    coconeApex_coconeSpaceMap]
  obtain ⟨S, hS⟩ := nerveEquiv.symm.surjective (coconeApex c)
  rw [← hS, isHomInitial_nerve_iff_isInitial] at hc
  obtain ⟨hc⟩ := hc
  rw [← hS]
  have hS' (s : S) : False := (hc.to (FintypeCat.of PEmpty.{1}) s).elim
  exact (isHomInitial_nerve_iff_isInitial (constantFunctions.rightOp.obj S)).2
    ⟨Limits.initialOpOfTerminal ((Limits.Types.isTerminalEquivUnique _).symm
      { default := ⟨fun s => (hS' s).elim, fun s => (hS' s).elim⟩
        uniq := fun f => Subtype.ext (funext fun s => (hS' s).elim) })⟩

end InfinityCat
