import Canon.Lemmas.FurtherTheory.StolzTeichner.AxisCollar
import Canon.Lemmas.FurtherTheory.StolzTeichner.CylinderCore

/-!
# Circles and cylinders

The quotient of the super Euclidean plane by the translation `z ↦ z + 1`, over a superdomain of
parameters, with the quotient of the line `z = z̄` as core, is the circle of length one with the
periodic spin structure.  Cylinders are bordisms from this circle to itself.

## Main definitions

* `FurtherTheory.SuperCylinder.circle V q`: the circle as a collar.
* `FurtherTheory.SuperCylinder.rotation q hτ h`: its rotations.
* `FurtherTheory.SuperCylinder.cylinder q hτ h0`: the cylinder given by a smooth function `τ` of the
  parameters with values in the closed upper half plane.
-/

open TopologicalSpace Set
open scoped ContDiff

noncomputable section

namespace FurtherTheory

namespace CSManifold

/-- Near any subset the composite of two morphisms is what it is as a composite of morphisms that
are defined on open subsets. -/
theorem agreeNear_ofHom_comp {L M N : CSManifold.{0}} {g : Hom M N} {f : Hom L M} {k : Hom L N}
    (e : g.comp f = k) (A : Set L.space) :
    ((LocalHom.ofHom g).comp (.ofHom f)).AgreeNear A (.ofHom k) := by
  subst e
  refine ⟨⊤, fun x _ => LocalHom.mem_domain_comp.2 ⟨trivial, trivial⟩, le_rfl, fun _ _ => trivial,
    (LocalHom.comp_map_comp_lift (.ofHom g) (.ofHom f) (L.incl ⊤) (fun x =>
      LocalHom.mem_domain_comp.2 ⟨trivial, trivial⟩) (fun _ => trivial) fun _ => trivial).trans ?_⟩
  exact congrArg g.comp (incl_comp_lift ((LocalHom.ofHom f).map.comp ((L.incl ⊤).lift _))
    (U := ⊤) _)

/-- The map of points that belongs to the germ of a morphism. -/
theorem toFun_mk_ofHom {M N : CSManifold.{0}} (f : Hom M N) {A : Set M.space} {B : Set N.space}
    (h : A ⊆ (LocalHom.ofHom f).domain ∧ (LocalHom.ofHom f).image A ⊆ B) (x : A) :
    (Germ.toFun (Quot.mk _ ⟨LocalHom.ofHom f, h⟩) x).1 = f x.1 :=
  rfl

end CSManifold

namespace SuperCylinder

open CSManifold Supermanifold

variable {p : ℕ} (V : Opens (EuclideanSpace ℝ (Fin p))) (q : ℕ)

/-- The circle of length one, over a superdomain: the line `z = z̄` in `ℤ\𝔼^{2|1}`. -/
def circle : Collar (superDomain p q V) :=
  .ofAxis (cylinderFamily V q) (isAxis_circle V q) (isProperMap_height V) (above V) (below V)
    (disjoint_above_below V) (compl_height V) fun _ hy => mem_closure_cylinder hy

theorem range_incl_circle : range (circle V q).incl = cylinderHeight (V := V) ⁻¹' {0} :=
  (isAxis_circle V q).range_incl

variable {V} {τ : EuclideanSpace ℝ (Fin p) → ℂ}

theorem isMap_rotation (hτ : ContDiffOn ℝ ∞ τ V) (h : ∀ s ∈ V, (τ s).im = 0) :
    Collar.IsMap (.id _) (circle V q) (circle V q) (.ofHom (translate q hτ)) := by
  have h0 : (cylinderFamily V q).IsAxial ((translate q hτ).comp
      (((planeDomain q (cylinderOpens V)).incl ⊤).comp
        ((isAxis_circle V q).incl.lift fun _ => trivial))) :=
    isAxial_translate_comp q hτ h
      ((incl_comp_lift _ _).symm ▸ (isAxis_circle V q).isAxial_incl)
  refine Collar.isMap_ofAxis (cylinderTranslation q hτ).isIsometry (fun _ => trivial)
    (fun y => (height_rotate q hτ h _).trans y.2) h0 ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    exact (show 0 < cylinderHeight y.1 from hy).trans_eq (height_rotate q hτ h y.1).symm
  · rintro _ ⟨y, hy, rfl⟩
    exact (height_rotate q hτ h y.1).trans_lt (show cylinderHeight y.1 < 0 from hy)

/-- The rotation of the circle by a smooth real function of the parameters. -/
def rotation (hτ : ContDiffOn ℝ ∞ τ V) (h : ∀ s ∈ V, (τ s).im = 0) :
    Collar.Map (.id _) (circle V q) (circle V q) where
  germ := Quot.mk _ ⟨.ofHom (translate q hτ), fun _ _ => trivial, by
    rw [range_incl_circle]
    rintro _ ⟨y, hy, rfl⟩
    exact (height_rotate q hτ h y.1).trans hy⟩
  exists_isMap := ⟨_, rfl, isMap_rotation q hτ h⟩

theorem mem_image_translate (hτ : ContDiffOn ℝ ∞ τ V) (P : ℝ → Prop)
    {y : joinOpens (cylinderOpens V)} : y ∈ (LocalHom.ofHom (translate q hτ)).image
      {x : joinOpens (cylinderOpens V) | P (cylinderHeight x)} ↔
        P (cylinderHeight y - (τ (param y)).im) := by
  refine Iff.trans ?_ (Set.ext_iff.1 (image_translate q hτ fun _ h => P h) y)
  exact ⟨fun ⟨y, hy, e⟩ => ⟨y.1, hy, e⟩, fun ⟨y, hy, e⟩ => ⟨⟨y, trivial⟩, hy, e⟩⟩

theorem mem_image_id {A : Set (joinOpens (cylinderOpens V))} {y : joinOpens (cylinderOpens V)} :
    y ∈ (LocalHom.ofHom (.id (planeDomain q (cylinderOpens V)))).image A ↔ y ∈ A :=
  Set.ext_iff.1 (LocalHom.image_ofHom_id (M := planeDomain q (cylinderOpens V)) A) y

theorem mem_remainder (hτ : ContDiffOn ℝ ∞ τ V) {y : joinOpens (cylinderOpens V)} :
    y ∈ Bordism.remainder (Y₀ := circle V q) (Y₁ := circle V q)
      (M := planeDomain q (cylinderOpens V)) (.ofHom (translate q hτ)) (.ofHom (.id _)) ↔
        0 ≤ cylinderHeight y ∧ cylinderHeight y ≤ (τ (param y)).im := by
  refine (not_congr (or_congr (mem_image_translate q hτ fun h => 0 < h)
    (mem_image_id q (A := {x | cylinderHeight x < 0})))).trans ?_
  exact not_or.trans ((and_congr (not_lt.trans sub_nonpos)
    (not_lt (a := cylinderHeight y) (b := 0))).trans and_comm)

theorem mem_minus_union_core {y : joinOpens (cylinderOpens V)} :
    y ∈ ((circle V q).minus ∪ range (circle V q).incl : Set (circle V q).total.space) ↔
      cylinderHeight y ≤ 0 :=
  (or_congr (Iff.refl (cylinderHeight y < 0)) (Set.ext_iff.1 (range_incl_circle V q) y)).trans
    le_iff_lt_or_eq.symm

theorem translate_translate_neg (hτ : ContDiffOn ℝ ∞ τ V) (y : joinOpens (cylinderOpens V)) :
    translate q hτ (translate q hτ.neg y) = y := by
  obtain ⟨⟨s, z⟩, rfl⟩ := surjective_cover y
  rw [translate_cover, translate_cover]
  exact congrArg (fun z => cover (s, z)) (add_neg_cancel_left (τ s) z)

theorem height_translate_neg (hτ : ContDiffOn ℝ ∞ τ V) (y : joinOpens (cylinderOpens V)) :
    cylinderHeight (translate q hτ.neg y) = cylinderHeight y - (τ (param y)).im := by
  rw [height_translate, sub_eq_neg_add]
  rfl

/-- The cylinder between two circles at the distance given by the imaginary part of a smooth
function `τ` of the parameters: the circle is mapped to `ℤ\𝔼^{2|1}` by the translation by `τ` at the
one end and identically at the other. -/
def cylinder (hτ : ContDiffOn ℝ ∞ τ V) (h0 : ∀ s : V, 0 ≤ (τ s).im) :
    Bordism (circle V q) (circle V q) where
  surface := cylinderFamily V q
  source := .ofHom (translate q hτ)
  target := .ofHom (.id _)
  isIsometry_source := (cylinderTranslation q hτ).isIsometry
  isIsometry_target := (cylinderFamily V q).isIsometry_id
  core_subset_source := fun _ _ => trivial
  core_subset_target := fun _ _ => trivial
  injOn_source := fun _ _ _ _ h =>
    Subtype.ext (injective_of_cover (fun s z => translate_cover q hτ (s, z)) h)
  injOn_target := Subtype.val_injective.injOn
  disjoint_source := disjoint_left.2 fun y h h' =>
    (sub_pos.1 ((mem_image_translate q hτ fun h => 0 < h).1 h)).not_ge
      (((mem_minus_union_core q).1 ((mem_image_id q).1 h')).trans (h0 _))
  disjoint_target := disjoint_left.2 fun y h h' =>
    not_lt_of_ge ((mem_minus_union_core q).1 ((mem_image_id q).1 h'))
      ((mem_image_id q (A := {x | 0 < cylinderHeight x})).1 h)
  isProperMap_core := isProperMap_band (continuous_im hτ) h0 fun _ => mem_remainder q hτ
  isThickening V₀ V₁ h₀ h₁ := by
    have hp : Continuous fun y : joinOpens (cylinderOpens V) => (τ (param y)).im :=
      (continuous_im hτ).comp continuous_param
    have h : IsOpen {y : joinOpens (cylinderOpens V) | (0 < cylinderHeight y ∨ y ∈ V₁) ∧
        (cylinderHeight y < (τ (param y)).im ∨ translate q hτ.neg y ∈ V₀)} :=
      ((isOpen_lt continuous_const continuous_cylinderHeight).union V₁.2).inter
        ((isOpen_lt continuous_cylinderHeight hp).union
          (V₀.2.preimage (translate q hτ.neg).toContinuousMap.continuous))
    refine fun y hy => mem_interior.2 ⟨_, fun y hy => ?_, h, ?_⟩
    · rcases lt_or_ge (cylinderHeight y) 0 with h | h
      · exact .inr ((mem_image_id q (A := {x | x ∈ V₁ ∧ cylinderHeight x < 0})).2
          ⟨hy.1.resolve_left h.not_gt, h⟩)
      rcases lt_or_ge (τ (param y)).im (cylinderHeight y) with h' | h'
      · exact .inl (.inr ⟨⟨translate q hτ.neg y, trivial⟩, ⟨hy.2.resolve_left h'.not_gt,
          (sub_pos.2 h').trans_eq (height_translate_neg q hτ y).symm⟩,
            translate_translate_neg q hτ y⟩)
      · exact .inl (.inl ((mem_remainder q hτ).2 ⟨h, h'⟩))
    · have h := (mem_remainder q hτ).1 hy
      exact ⟨h.1.lt_or_eq.imp id fun e => h₁ ((range_incl_circle V q).symm.subset e.symm),
        h.2.lt_or_eq.imp id fun e => h₀ ((range_incl_circle V q).symm.subset
          ((height_translate_neg q hτ y).trans (sub_eq_zero.2 e)))⟩

theorem mem_core_cylinder (hτ : ContDiffOn ℝ ∞ τ V) (h0 : ∀ s : V, 0 ≤ (τ s).im)
    {y : joinOpens (cylinderOpens V)} : y ∈ (cylinder q hτ h0).core ↔
      0 ≤ cylinderHeight y ∧ cylinderHeight y ≤ (τ (param y)).im :=
  mem_remainder q hτ

theorem param_translate (hτ : ContDiffOn ℝ ∞ τ V) (y : joinOpens (cylinderOpens V)) :
    param (translate q hτ y) = param y := by
  obtain ⟨⟨s, z⟩, rfl⟩ := surjective_cover y
  rw [translate_cover, param_cover, param_cover]

theorem im_eq_add {τ' σ : EuclideanSpace ℝ (Fin p) → ℂ}
    (h : ∀ s ∈ V, wind (σ s) = wind (τ' s + τ s)) (s : V) :
    (σ s).im = (τ' s).im + (τ s).im := by
  have e := congrArg height (h s s.2)
  rwa [height_wind, height_wind, Complex.add_im] at e

theorem mem_range_outgoing (hτ : ContDiffOn ℝ ∞ τ V) (h0 : ∀ s : V, 0 ≤ (τ s).im)
    (x : (cylinder q hτ h0).core) :
    x ∈ range (cylinder q hτ h0).outgoing.toFun ↔ cylinderHeight (V := V) x.1 = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    exact (range_incl_circle V q).subset y.2
  · exact fun h => ⟨⟨x.1, (range_incl_circle V q).symm.subset h⟩, rfl⟩

section

variable {τ' σ : EuclideanSpace ℝ (Fin p) → ℂ} (hτ : ContDiffOn ℝ ∞ τ V)
    (hτ' : ContDiffOn ℝ ∞ τ' V) (hσ : ContDiffOn ℝ ∞ σ V)
    (h : ∀ s ∈ V, wind (σ s) = wind (τ' s + τ s)) (h0 : ∀ s : V, 0 ≤ (τ s).im)
    (h0' : ∀ s : V, 0 ≤ (τ' s).im) (hσ0 : ∀ s : V, 0 ≤ (σ s).im)

/-- The map of the first of two cylinders to the cylinder that is glued from them. -/
def cylinderFirst : Germ (cylinder q hτ h0).core (cylinder q hσ hσ0).core :=
  Quot.mk _ ⟨.ofHom (translate q hτ'), fun _ _ => trivial, by
    rintro _ ⟨y, hy, rfl⟩
    have hy := (mem_core_cylinder q hτ h0).1 hy
    have e := height_translate q hτ' y.1
    have e' := param_translate q hτ' y.1
    refine (mem_core_cylinder q hσ hσ0).2 ⟨?_, ?_⟩
    · exact (add_nonneg (h0' _) hy.1).trans_eq e.symm
    · refine e.trans_le (((add_le_add_iff_left _).2 hy.2).trans_eq ?_)
      exact (im_eq_add h _).symm.trans (congrArg (fun s : V => (σ s).im) e'.symm)⟩

/-- The map of the second of two cylinders to the cylinder that is glued from them. -/
def cylinderSecond : Germ (cylinder q hτ' h0').core (cylinder q hσ hσ0).core :=
  Quot.mk _ ⟨.ofHom (.id _), fun _ _ => trivial, by
    rintro _ ⟨y, hy, rfl⟩
    have hy := (mem_core_cylinder q hτ' h0').1 hy
    exact (mem_core_cylinder q hσ hσ0).2
      ⟨hy.1, hy.2.trans ((le_add_of_nonneg_right (h0 _)).trans_eq (im_eq_add h _).symm)⟩⟩

theorem cylinderFirst_apply (x : (cylinder q hτ h0).core) :
    ((cylinderFirst q hτ hτ' hσ h h0 h0' hσ0).toFun x).1 = translate q hτ' x.1 :=
  toFun_mk_ofHom _ _ _

theorem cylinderSecond_apply (x : (cylinder q hτ' h0').core) :
    ((cylinderSecond q hτ' hσ h h0 h0' hσ0).toFun x).1 = x.1 :=
  toFun_mk_ofHom _ _ _

theorem bijective_cylinder : Function.Bijective (Sum.elim
    (fun x : ((range (cylinder q hτ h0).outgoing.toFun)ᶜ : Set (cylinder q hτ h0).core) =>
      (cylinderFirst q hτ hτ' hσ h h0 h0' hσ0).toFun x.1)
        (cylinderSecond q hτ' hσ h h0 h0' hσ0).toFun) := by
  have h₁ (x : (cylinder q hτ h0).core) := cylinderFirst_apply q hτ hτ' hσ h h0 h0' hσ0 x
  have h₂ (x : (cylinder q hτ' h0').core) := cylinderSecond_apply q hτ' hσ h h0 h0' hσ0 x
  refine ⟨.sumElim (fun x y e => Subtype.ext (Subtype.ext ?_)) (fun x y e => Subtype.ext ?_)
    fun x y e => ?_, fun y => ?_⟩
  · exact injective_of_cover (fun s z => translate_cover q hτ' (s, z))
      ((h₁ _).symm.trans ((congrArg Subtype.val e).trans (h₁ _)))
  · exact (h₂ x).symm.trans ((congrArg Subtype.val e).trans (h₂ y))
  · have e := (h₁ x.1).symm.trans ((congrArg Subtype.val e).trans (h₂ y))
    have hx := (mem_core_cylinder q hτ h0).1 x.1.2
    have hy := (mem_core_cylinder q hτ' h0').1 y.2
    have hx' : cylinderHeight (V := V) x.1.1 ≠ 0 := fun h =>
      x.2 ((mem_range_outgoing q hτ h0 x.1).2 h)
    have e₁ := height_translate q hτ' x.1.1
    have e₂ := param_translate q hτ' x.1.1
    rw [e] at e₁ e₂
    rw [e₂, e₁] at hy
    exact hx' (((add_le_iff_nonpos_right _).1 hy.2).antisymm hx.1)
  · have hy := (mem_core_cylinder q hσ hσ0).1 y.2
    rw [im_eq_add h] at hy
    rcases le_or_gt (cylinderHeight (V := V) y.1) (τ' (param (V := V) y.1)).im with h | h
    · exact ⟨.inr ⟨y.1, (mem_core_cylinder q hτ' h0').2 ⟨hy.1, h⟩⟩, Subtype.ext (h₂ _)⟩
    · have e₁ := height_translate_neg q hτ' y.1
      have e₂ := param_translate q hτ'.neg y.1
      have hx : translate q hτ'.neg y.1 ∈ (cylinder q hτ h0).core := by
        refine (mem_core_cylinder q hτ h0).2 ?_
        rw [e₁, e₂]
        exact ⟨sub_nonneg.2 h.le, sub_le_iff_le_add'.2 hy.2⟩
      exact ⟨.inl ⟨⟨_, hx⟩, fun hr => (sub_pos.2 h).ne' (e₁.symm.trans
        ((mem_range_outgoing q hτ h0 ⟨_, hx⟩).1 hr))⟩,
          Subtype.ext ((h₁ _).trans (translate_translate_neg q hτ' y.1))⟩

/-- Two cylinders are glued to the cylinder of the sum, which may be changed by integers. -/
theorem isGluing_cylinder : Bordism.IsGluing (cylinderFirst q hτ hτ' hσ h h0 h0' hσ0)
    (cylinderSecond q hτ' hσ h h0 h0' hσ0) :=
  ⟨⟨⟨_, rfl, (cylinderTranslation q hτ').isIsometry⟩,
      ⟨_, rfl, (cylinderFamily V q).isIsometry_id⟩⟩,
    ⟨Quot.sound (agreeNear_ofHom_comp (translate_comp q hτ hτ' hσ h) _),
      Quot.sound (agreeNear_ofHom_comp (f := .id _) rfl _),
      Quot.sound ((agreeNear_ofHom_comp (f := .id _) rfl _).trans
        (agreeNear_ofHom_comp (g := .id _) rfl _).symm)⟩,
    bijective_cylinder q hτ hτ' hσ h h0 h0' hσ0⟩

end

/-- A cylinder of height zero is the identity of the circle, with a rotation at the incoming end. -/
def cylinderMapRefl (hτ : ContDiffOn ℝ ∞ τ V) (h : ∀ s ∈ V, (τ s).im = 0) :
    Bordism.Map (.id _) (cylinder q hτ fun s => (h s s.2).ge) (.refl (circle V q)) where
  onSurface := Quot.mk _ ⟨.ofHom (.id _), fun _ _ => trivial, by
    rw [Bordism.core_refl]
    rintro _ ⟨y, hy, rfl⟩
    have hy := (mem_core_cylinder q hτ _).1 hy
    exact (range_incl_circle V q).symm.subset ((hy.2.trans_eq (h _ (param _).2)).antisymm hy.1)⟩
  isIsometric := ⟨_, rfl, (cylinderFamily V q).isIsometry_id⟩
  onSource := rotation q hτ h
  onTarget := .id _
  incoming_comp := Quot.sound ((agreeNear_ofHom_comp (g := .id _) rfl _).trans
    (agreeNear_ofHom_comp (g := .id _) rfl _).symm)
  outgoing_comp := Quot.sound ((agreeNear_ofHom_comp (g := .id _) rfl _).trans
    (agreeNear_ofHom_comp (g := .id _) rfl _).symm)

theorem isFibrewise_rotation (hτ : ContDiffOn ℝ ∞ τ V) (h : ∀ s ∈ V, (τ s).im = 0) :
    (rotation q hτ h).IsFibrewise := fun s => by
  have e (x) : ((rotation q hτ h).germ.toFun x).1 = translate q hτ x.1 := toFun_mk_ofHom _ _ _
  refine ⟨fun x hx => ?_, fun x _ y _ hxy => Subtype.ext ?_, fun y hy => ?_⟩
  · exact (congrArg (param (V := V)) (e x)).trans ((param_translate q hτ x.1).trans hx)
  · exact injective_of_cover (fun s z => translate_cover q hτ (s, z))
      ((e x).symm.trans ((congrArg Subtype.val hxy).trans (e y)))
  · have h' : cylinderHeight (translate q hτ.neg y.1) = 0 :=
      (height_translate_neg q hτ y.1).trans (((congrArg _ (h _ (param _).2)).trans
        (sub_zero _)).trans ((range_incl_circle V q).subset y.2))
    exact ⟨⟨translate q hτ.neg y.1, (range_incl_circle V q).symm.subset h'⟩,
      (param_translate q hτ.neg y.1).trans hy,
      Subtype.ext ((e _).trans (translate_translate_neg q hτ y.1))⟩

theorem isFibrewise_cylinderMapRefl (hτ : ContDiffOn ℝ ∞ τ V) (h : ∀ s ∈ V, (τ s).im = 0) :
    (cylinderMapRefl q hτ h).IsFibrewise := by
  refine ⟨isFibrewise_rotation q hτ h, Germ.isFibrewise_id _ _, fun s => ?_⟩
  have e (x) : ((cylinderMapRefl q hτ h).onSurface.toFun x).1 = x.1 := toFun_mk_ofHom _ _ _
  refine ⟨fun x hx => ?_, fun x _ y _ hxy => Subtype.ext ?_, fun y hy => ?_⟩
  · exact (congrArg (param (V := V)) (e x)).trans hx
  · exact (e x).symm.trans ((congrArg Subtype.val hxy).trans (e y))
  · have h' : cylinderHeight (V := V) y.1 = 0 :=
      (range_incl_circle V q).subset ((Bordism.core_refl _).subset y.2)
    exact ⟨⟨y.1, (mem_core_cylinder q hτ _).2 ⟨h'.ge, h'.trans_le (h _ (param _).2).ge⟩⟩, hy,
      Subtype.ext (e _)⟩

end SuperCylinder

end FurtherTheory

end
