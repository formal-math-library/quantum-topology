import Canon.Lemmas.InfinityCat.YonedaEvaluation.Labels
import Mathlib.Logic.Small.Basic

/-!
# Transformations of maps into the universe

A map `φ` between the left families of two maps `F₀` and `F₁` into the universe of left families
gives a transformation from `F₀` to `F₁`: the classifying map of its mapping cylinder, with labels
chosen so that the ends are `F₀` and `F₁` themselves, and so that the transformation is constant
wherever `φ` is the identity.

## Main definitions

* `transformation`: the transformation of a map of left families.
* `memberTransformation`: the members of `F₀` along the transformation.

## Main results

* `ι₀_transformation`, `ι₁_transformation`: its ends.
* `whiskerRight_transformation`: where the map is the identity, the transformation is constant.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open InfinityCat InfinityCat.LeftStraighten Family
open FoundationalLemmas.SigmaInfinity FurtherNotions.MappingSpectrum

noncomputable section

namespace InfinityCat.YonedaEvaluation

variable {B : SSet.{u + 1}} {F₀ F₁ : B ⟶ leftUniverse.{u}}

/-- The members over a product of a map from the first factor. -/
def productMembers (F : B ⟶ leftUniverse.{u}) (W : SSet.{u + 1}) :
    (spaceFamily.{u}.pull F).total ⊗ W ≅ (spaceFamily.{u}.pull (fst B W ≫ F)).total where
  hom := { app := fun _ => ↾fun p => ⟨(p.1.1, p.2), p.1.2⟩, naturality := fun _ _ _ => rfl }
  inv := { app := fun _ => ↾fun p => (⟨p.1.1, p.2⟩, p.1.2), naturality := fun _ _ _ => rfl }

/-- The part of a cylinder over the start of the interval. -/
abbrev startPart (B : SSet.{u + 1}) : (B ⊗ (Δ[1] : SSet.{u + 1})).Subcomplex :=
  zeroPart (snd B (Δ[1] : SSet.{u + 1}))

variable (φ : Family.Hom (spaceFamily.{u}.pull F₀) (spaceFamily.{u}.pull F₁))

/-- A map of families, over the start of the interval. -/
def startHom : Family.Hom (spaceFamily.{u}.pull ((startPart B).ι ≫ fst _ _ ≫ F₀))
    ((spaceFamily.{u}.pull (fst B Δ[1] ≫ F₁)).pull (startPart B).ι) where
  app b v := φ.app b.1.1 v
  app_act θ h v := φ.app_act θ (congrArg (fun z => z.1.1) h) v

/-- The cylinder of a map of families over the product with the interval. -/
abbrev mapCylinder : Family (B ⊗ (Δ[1] : SSet.{u + 1})) :=
  Family.cylinder (startHom φ)

/-- The members of the source, in the cylinder. -/
def toCylinder : Family.Hom (spaceFamily.{u}.pull (fst B Δ[1] ≫ F₀)) (mapCylinder φ) :=
  cylinderLift (startHom φ)
    { app := fun b v => φ.app b.1 v
      app_act := fun θ h v => φ.app_act θ (congrArg (fun z => z.1) h) v }
    { app := fun _ v => v
      app_act := fun _ _ _ => rfl }
    fun _ _ => rfl

/-- At the start the cylinder has the members of the source. -/
theorem bijective_toCylinder_of_mem {d : SimplexCategoryᵒᵖ} (z : (B ⊗ (Δ[1] : SSet.{u + 1})).obj d)
    (hz : z ∈ (startPart B).obj d) : Function.Bijective ((toCylinder φ).app z) := by
  let ψ := (cylinderZeroIso (startHom φ)).equiv (⟨z, hz⟩ : (startPart B : SSet.{u + 1}).obj d)
  refine (Equiv.comp_bijective _ ψ).1 ?_
  have h : ψ ∘ (toCylinder φ).app z = id := funext fun v =>
    (spaceFamily.{u}.pull (fst B Δ[1] ≫ F₀)).act_id (Functor.map_id_apply _ _ _) v
  rw [h]
  exact Function.bijective_id

/-- Where the map is bijective the cylinder has the members of the source. -/
theorem bijective_toCylinder {d : SimplexCategoryᵒᵖ} (z : (B ⊗ (Δ[1] : SSet.{u + 1})).obj d)
    (hφ : ∀ {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (b : B.obj d'), B.map θ z.1 = b →
      Function.Bijective (φ.app b)) : Function.Bijective ((toCylinder φ).app z) := by
  have h₀ := hφ (𝟙 d) z.1 (Functor.map_id_apply B d z.1)
  refine ⟨fun v w h => h₀.1 (congrArg CylinderFibre.top h), fun c => ?_⟩
  obtain ⟨v, hv⟩ := h₀.2 c.top
  refine ⟨v, CylinderFibre.ext hv (funext fun d' => funext fun θ => funext fun w => funext fun h =>
    (hφ θ w.1.1 (congrArg (fun z => z.1) h)).1 ?_)⟩
  refine Eq.trans ?_ (c.app_base θ w h).symm
  rw [← hv]
  exact φ.app_act θ (congrArg (fun z => z.1) h) v

/-- The members of the cylinder are small. -/
theorem small_mapCylinder {d : SimplexCategoryᵒᵖ} (z : (B ⊗ (Δ[1] : SSet.{u + 1})).obj d) :
    Small.{u} ((mapCylinder φ).Fibre z) := by
  let S := fun (p : Σ d' : SimplexCategoryᵒᵖ, {θ : d ⟶ d' //
      (B ⊗ (Δ[1] : SSet.{u + 1})).map θ z ∈ (startPart B).obj d'}) =>
    (F₀.app p.1 ((B ⊗ (Δ[1] : SSet.{u + 1})).map p.2.1 z).1).1.Fibre (tautSimplex p.1)
  let f : (mapCylinder φ).Fibre z →
      (F₁.app d z.1).1.Fibre (tautSimplex d) × (∀ p, S p) := fun v =>
    (v.top.down, fun p => (v.base p.2.1 ⟨_, p.2.2⟩ rfl).down)
  refine small_of_injective (f := f) fun v v' hv => CylinderFibre.ext
    (ULift.ext _ _ (congrArg Prod.fst hv)) (funext fun d' => funext fun θ => funext fun w =>
      funext fun hw => ULift.ext _ _ ?_)
  obtain ⟨w, hw'⟩ := w
  change _ = w at hw
  subst hw
  exact congrFun (congrArg Prod.snd hv) ⟨d', θ, hw'⟩

open Classical in
/-- The labels of the cylinder: the members of the target at the end, before it those of the
source, where these are all. -/
def mapLabelling : SmallLabelling (mapCylinder φ) := fun d z =>
  if hz : stdSimplex.asOrderHom z.2 0 ≠ 0 then
    ⟨(F₁.app d z.1).1.Fibre (tautSimplex d), Equiv.ulift.symm.trans
      (Equiv.ofBijective _ (cylinderTargetBijective (startHom φ) z hz)).symm⟩
  else if hz' : Function.Bijective ((toCylinder φ).app z) then
    ⟨(F₀.app d z.1).1.Fibre (tautSimplex d), Equiv.ulift.symm.trans (Equiv.ofBijective _ hz')⟩
  else
    haveI := small_mapCylinder φ z
    ⟨Shrink.{u} ((mapCylinder φ).Fibre z), (equivShrink _).symm⟩

/-- Where the cylinder has the members of the source, it is the restriction of their family. -/
def cylinderIso {A : SSet.{u + 1}} (g : A ⟶ B ⊗ Δ[1])
    (hg : ∀ {d : SimplexCategoryᵒᵖ} (a : A.obj d),
      Function.Bijective ((toCylinder φ).app (g.app d a))) :
    Family.Iso (spaceFamily.{u}.pull (g ≫ fst _ _ ≫ F₀)) ((mapCylinder φ).pull g) where
  equiv a := Equiv.ofBijective _ (hg a)
  equiv_act θ h v := (toCylinder φ).app_act θ
    ((NatTrans.naturality_apply g θ _).symm.trans (congrArg (g.app _) h)) v

/-- At the end the cylinder is the target. -/
def cylinderEndIso : Family.Iso (spaceFamily.{u}.pull F₁) ((mapCylinder φ).pull ι₁) :=
  Family.Iso.symm
    { equiv := fun b => Equiv.ofBijective _ (cylinderTargetBijective (startHom φ) (ι₁.app _ b)
        (show (1 : Fin 2) ≠ 0 from Fin.zero_ne_one.symm))
      equiv_act := fun θ h v => (cylinderToTarget (startHom φ)).app_act θ
        ((NatTrans.naturality_apply ι₁ θ _).symm.trans (congrArg (ι₁.app _) h)) v }

variable {φ}

/-- The labels of the cylinder where it has the members of the source, unless they are changed by
the map at the end. -/
theorem mapLabelling_eq {d : SimplexCategoryᵒᵖ} {z : (B ⊗ (Δ[1] : SSet.{u + 1})).obj d}
    (hz : Function.Bijective ((toCylinder φ).app z))
    (h : stdSimplex.asOrderHom z.2 0 ≠ 0 → F₁.app d z.1 = F₀.app d z.1 ∧
      ∀ v : (spaceFamily.{u}.pull F₀).Fibre z.1, HEq (φ.app z.1 v).down v.down) :
    mapLabelling φ d z = ⟨(F₀.app d z.1).1.Fibre (tautSimplex d),
      Equiv.ulift.symm.trans (Equiv.ofBijective _ hz)⟩ := by
  by_cases hz₁ : stdSimplex.asOrderHom z.2 0 ≠ 0
  · have key : ∀ {X : Type (u + 1)} (p q : Σ L : Type u, L ≃ X) (_ : p.1 = q.1)
        (_ : ∀ v w, HEq v w → p.2 v = q.2 w), p = q := by
      rintro X ⟨L, e⟩ ⟨_, e'⟩ (rfl : L = _) h
      exact congrArg (Sigma.mk L) (Equiv.ext fun v => h v v HEq.rfl)
    refine (dif_pos hz₁).trans (key _ _ ?_ fun v w hvw => ?_)
    · exact congrArg (fun σ : leftUniverse.{u}.obj d => σ.1.Fibre (tautSimplex d)) (h hz₁).1
    · refine (Equiv.symm_apply_eq (Equiv.ofBijective _
        (cylinderTargetBijective (startHom φ) z hz₁))).2 (ULift.ext _ _ (eq_of_heq ?_))
      exact hvw.trans ((h hz₁).2 ⟨w⟩).symm
  · exact (dif_neg hz₁).trans (dif_pos hz)

variable (φ)

/-- The cylinder is left. -/
theorem isLeft_mapCylinder : (mapCylinder φ).IsLeft :=
  have hU : spaceFamily.{u}.IsLeft := leftFibrations_universalFamily
  (hU.pull _).cylinder (hU.pull _) _

/-- The transformation of a map of families. -/
def transformation : B ⊗ Δ[1] ⟶ leftUniverse.{u} :=
  classifyLabelled (mapCylinder φ) (mapLabelling φ) (isLeft_mapCylinder φ)

/-- The members of the source along the transformation. -/
def memberTransformation : (spaceFamily.{u}.pull F₀).total ⊗ Δ[1] ⟶ spaceFamily.{u}.total :=
  (productMembers F₀ Δ[1]).hom ≫ (toCylinder φ).totalMap ≫
    (classifyLabelledIso _ (mapLabelling φ) (isLeft_mapCylinder φ)).totalMap ≫
      spaceFamily.{u}.pullMap (transformation φ)

theorem memberTransformation_proj : memberTransformation φ ≫ spaceFamily.{u}.proj =
    (spaceFamily.{u}.pull F₀).proj ▷ Δ[1] ≫ transformation φ :=
  rfl

variable {φ}

/-- The transformation where the cylinder has the members of the source as labels. -/
theorem comp_transformation {A : SSet.{u + 1}} (g : A ⟶ B ⊗ Δ[1])
    (hg : ∀ {d : SimplexCategoryᵒᵖ} (a : A.obj d),
      Function.Bijective ((toCylinder φ).app (g.app d a)))
    (h : ∀ (d : SimplexCategoryᵒᵖ) (a : A.obj d), stdSimplex.asOrderHom (g.app d a).2 0 ≠ 0 →
      F₁.app d (g.app d a).1 = F₀.app d (g.app d a).1 ∧
        ∀ v : (spaceFamily.{u}.pull F₀).Fibre (g.app d a).1, HEq (φ.app _ v).down v.down) :
    g ≫ transformation φ = g ≫ fst _ _ ≫ F₀ ∧
      (spaceFamily.{u}.pull (fst B Δ[1] ≫ F₀)).pullMap g ≫ (toCylinder φ).totalMap ≫
        (classifyLabelledIso _ (mapLabelling φ) (isLeft_mapCylinder φ)).totalMap ≫
          spaceFamily.{u}.pullMap (transformation φ) =
        spaceFamily.{u}.pullMap (g ≫ fst _ _ ≫ F₀) :=
  have hP := fun d a => mapLabelling_eq (hg a) (h d a)
  ⟨comp_classifyLabelled_eq (cylinderIso φ g hg) (isLeft_mapCylinder φ) hP,
    comp_classifyLabelledIso (cylinderIso φ g hg) (isLeft_mapCylinder φ) hP⟩

variable (φ)

/-- The conditions at the start of the interval. -/
private theorem start_aux : ι₀ ≫ transformation φ = F₀ ∧
    ι₀ ≫ memberTransformation φ = spaceFamily.{u}.pullMap F₀ :=
  comp_transformation (φ := φ) ι₀ (fun _ => bijective_toCylinder_of_mem φ _ fun _ => rfl)
    fun _ _ h => absurd rfl h

/-- The transformation begins at the source. -/
@[reassoc (attr := simp)]
theorem ι₀_transformation : ι₀ ≫ transformation φ = F₀ :=
  (start_aux φ).1

/-- At the start the members are those of the source. -/
@[reassoc (attr := simp)]
theorem ι₀_memberTransformation :
    ι₀ ≫ memberTransformation φ = spaceFamily.{u}.pullMap F₀ :=
  (start_aux φ).2

/-- The labels at the end of the interval. -/
theorem mapLabelling_end (d : SimplexCategoryᵒᵖ) (b : B.obj d) :
    mapLabelling φ d (ι₁.app d b) = ⟨(F₁.app d b).1.Fibre (tautSimplex d),
      Equiv.ulift.symm.trans ((cylinderEndIso φ).equiv b)⟩ :=
  dif_pos (show (1 : Fin 2) ≠ 0 from Fin.zero_ne_one.symm)

/-- The transformation ends at the target. -/
@[reassoc (attr := simp)]
theorem ι₁_transformation : ι₁ ≫ transformation φ = F₁ :=
  comp_classifyLabelled_eq (cylinderEndIso φ) (isLeft_mapCylinder φ) (mapLabelling_end φ)

/-- At the end the members are moved by the map. -/
@[reassoc (attr := simp)]
theorem ι₁_memberTransformation :
    ι₁ ≫ memberTransformation φ = φ.totalMap ≫ spaceFamily.{u}.pullMap F₁ := by
  have h : ι₁ ≫ (productMembers F₀ Δ[1]).hom ≫ (toCylinder φ).totalMap =
      φ.totalMap ≫ (cylinderEndIso φ).totalMap ≫ (mapCylinder φ).pullMap ι₁ := by
    refine NatTrans.ext <| funext fun d => ConcreteCategory.hom_ext _ _ fun ⟨b, v⟩ => ?_
    exact congrArg (Sigma.mk (ι₁.app d b)) (((cylinderEndIso φ).equiv b).symm_apply_eq.1 rfl)
  rw [← comp_classifyLabelledIso (cylinderEndIso φ) (isLeft_mapCylinder φ) (mapLabelling_end φ)]
  refine Eq.trans ?_ ((congrArg (fun ψ => ψ ≫ (classifyLabelledIso _ (mapLabelling φ)
    (isLeft_mapCylinder φ)).totalMap ≫ spaceFamily.{u}.pullMap (transformation φ)) h).trans ?_)
  · simp only [memberTransformation, Category.assoc]
  · simp only [Category.assoc, transformation]

/-- **Where the map is the identity, the transformation is constant.** -/
theorem whiskerRight_transformation {A : SSet.{u + 1}} (j : A ⟶ B) (h₁ : j ≫ F₁ = j ≫ F₀)
    (h₂ : (spaceFamily.{u}.pull F₀).pullMap j ≫ φ.totalMap ≫ spaceFamily.{u}.pullMap F₁ =
      (spaceFamily.{u}.pull F₀).pullMap j ≫ spaceFamily.{u}.pullMap F₀) :
    j ▷ Δ[1] ≫ transformation φ = fst _ _ ≫ j ≫ F₀ ∧
      (spaceFamily.{u}.pull F₀).pullMap j ▷ Δ[1] ≫ memberTransformation φ =
        fst _ _ ≫ (spaceFamily.{u}.pull F₀).pullMap j ≫ spaceFamily.{u}.pullMap F₀ := by
  have hF : ∀ {d} (a : A.obj d), F₁.app d (j.app d a) = F₀.app d (j.app d a) := fun {d} a =>
    congrArg (fun ψ : A ⟶ leftUniverse.{u} => ψ.app d a) h₁
  have hφ : ∀ {d} (a : A.obj d) (v : (spaceFamily.{u}.pull F₀).Fibre (j.app d a)),
      HEq (φ.app _ v).down v.down := fun {d} a v =>
    (universalFamily_total_eq_iff.1 (congrArg (fun ψ : ((spaceFamily.{u}.pull F₀).pull j).total ⟶
      spaceFamily.{u}.total => ψ.app d ⟨a, v⟩) h₂)).2
  have key : ∀ {d} (σ σ' : leftUniverse.{u}.obj d) (_ : σ' = σ)
      (f : spaceFamily.{u}.Fibre σ → spaceFamily.{u}.Fibre σ') (_ : ∀ v, HEq (f v).down v.down),
      Function.Bijective f := by
    rintro d σ _ rfl f hf
    obtain rfl : f = id := funext fun v => ULift.ext _ _ (eq_of_heq (hf v))
    exact Function.bijective_id
  have hg : ∀ {d} (a : (A ⊗ (Δ[1] : SSet.{u + 1})).obj d),
      Function.Bijective ((toCylinder φ).app ((j ▷ Δ[1]).app d a)) := fun {d} a =>
    bijective_toCylinder φ _ fun {d'} θ b hb => by
      obtain rfl : j.app d' (A.map θ a.1) = b := (NatTrans.naturality_apply j θ a.1).trans hb
      exact key _ _ (hF _) _ (hφ _)
  have h := comp_transformation (φ := φ) (j ▷ Δ[1]) hg fun d a _ => ⟨hF a.1, hφ a.1⟩
  exact ⟨h.1.trans (whiskerRight_fst_assoc _ _ _),
    congrArg ((productMembers (j ≫ F₀) Δ[1]).hom ≫ ·) h.2⟩

end InfinityCat.YonedaEvaluation
