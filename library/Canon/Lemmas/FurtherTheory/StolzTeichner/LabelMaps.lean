import Canon.Lemmas.FurtherTheory.StolzTeichner.ComponentLabels
import Canon.Lemmas.FurtherTheory.StolzTeichner.EmptyLocus

/-!
# Restriction of labels

## Main definitions

* `FurtherTheory.Bordism.restrictLabels φ h`: the restriction of labels along the germ of a morphism
  of the surfaces that maps the core to the core.

## Main results

* `FurtherTheory.Bordism.Map.bijective_onLabels`: a fibrewise invertible map of bordisms gives a
  pullback of the coverings.
* `FurtherTheory.Bordism.exists_glued_label`: labellings of two pieces that agree where the pieces
  meet are restrictions of one labelling.
-/

open TopologicalSpace Set

noncomputable section

namespace FurtherTheory

open CSManifold

namespace CSManifold.Germ

variable {K L M N : CSManifold.{0}} {A : Set K.space} {B : Set L.space} {B' : Set M.space}
  {C : Set N.space}

theorem continuous_toFun (φ : Germ A B) : Continuous φ.toFun := by
  obtain ⟨φ, rfl⟩ := Quot.exists_rep φ
  exact (φ.1.map.toContinuousMap.continuous.comp
    (continuous_subtype_val.subtype_mk fun x => φ.2.1 x.2)).subtype_mk _

theorem toFun_toFun {ψ : Germ B C} {φ : Germ A B} {χ : Germ A C} (h : ψ.comp φ = χ) (x) :
    ψ.toFun (φ.toFun x) = χ.toFun x := by
  rw [← h, toFun_comp]

theorem toFun_comm {ψ : Germ B C} {φ : Germ A B} {ψ' : Germ B' C} {φ' : Germ A B'}
    (h : ψ.comp φ = ψ'.comp φ') (x) : ψ.toFun (φ.toFun x) = ψ'.toFun (φ'.toFun x) := by
  rw [toFun_toFun h, toFun_comp]

end CSManifold.Germ

namespace Bordism

variable {T S : CSManifold.{0}} {Y₀ Y₁ : Collar S} {Y₀' Y₁' : Collar T} {B : Bordism Y₀ Y₁}
  {B' : Bordism Y₀' Y₁'} {f : CSManifold.Hom T S} {F : Type}

/-- The map of the cores over one parameter. -/
def onCore (φ : Germ B'.core B.core) (h : ∀ x, B.surface.proj (φ.toFun x) = f (B'.surface.proj x))
    (t : T.space) (x : B'.CoreAt t) : B.CoreAt (f t) :=
  ⟨φ.toFun x.1, (h x.1).trans (congrArg f x.2)⟩

theorem continuous_onCore (φ : Germ B'.core B.core)
    (h : ∀ x, B.surface.proj (φ.toFun x) = f (B'.surface.proj x)) (t : T.space) :
    Continuous (onCore φ h t) :=
  (φ.continuous_toFun.comp continuous_subtype_val).subtype_mk _

/-- The restriction of labels along a germ. -/
def restrictLabels [Finite F] (φ : Germ B'.core B.core)
    (h : ∀ x, B.surface.proj (φ.toFun x) = f (B'.surface.proj x)) :
    FiniteCovering.Map f (B.labels F) (B'.labels F) where
  app t l := ⟨l.1 ∘ onCore φ h t, l.2.comp_continuous (continuous_onCore φ h t)⟩
  isSection {V U} hV σ hσ := by
    let i : B'.CoreOver U → B.CoreOver V := fun x =>
      (onCore φ h (B'.surface.proj x.1) ⟨x.1, rfl⟩).over (s := ⟨_, hV x.2⟩)
    have hi : Continuous i := (φ.continuous_toFun.comp continuous_subtype_val).subtype_mk _
    exact Eq.mp (congrArg IsLocallyConstant (funext fun x : B'.CoreOver U =>
      labelAt_eq (fun s => (σ s).1) ⟨_, hV x.2⟩ _)) (hσ.comp_continuous hi)

/-- Labellings are equal if they are so at every point of the core. -/
theorem section_ext [Finite F] {U : Opens S.space} {σ τ : (B.labels F).Section U}
    (h : ∀ s x, (σ.1 s).1 x = (τ.1 s).1 x) : σ = τ :=
  Subtype.ext (funext fun s => Subtype.ext (funext (h s)))

/-- The restriction of labels along a map of bordisms. -/
abbrev Map.onLabels [Finite F] (φ : Map f B' B) : FiniteCovering.Map f (B.labels F) (B'.labels F) :=
  restrictLabels φ.onSurface φ.proj_toFun

/-- A labelling is locally constant if it is so on a compact space that is mapped onto the core. -/
theorem isLocallyConstant_of_comp {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] {j : X → Y} (hj : Continuous j) (hs : Function.Surjective j)
    {l : Y → F} (hl : IsLocallyConstant (l ∘ j)) : IsLocallyConstant l := fun s =>
  (hj.isClosedMap.isQuotientMap hj hs).isOpen_preimage.1 (hl s)

instance (s : S.space) : CompactSpace (B.CoreAt s) :=
  isCompact_iff_compactSpace.1 (B.isProperMap_core.isCompact_preimage isCompact_singleton)

theorem bijective_restrictLabels [Finite F] (φ : Germ B'.core B.core)
    (h : ∀ x, B.surface.proj (φ.toFun x) = f (B'.surface.proj x)) {t : T.space}
    (hφ : Function.Bijective (onCore φ h t)) :
    Function.Bijective ((restrictLabels (F := F) φ h).app t) := by
  refine ⟨fun l l' e => Subtype.ext (hφ.2.injective_comp_right (congrArg Subtype.val e)),
    fun l => ?_⟩
  let e := Equiv.ofBijective _ hφ
  have he : (l.1 ∘ e.symm) ∘ onCore φ h t = l.1 :=
    funext fun x => congrArg l.1 (e.symm_apply_apply x)
  have hl : IsLocallyConstant ((l.1 ∘ e.symm) ∘ onCore φ h t) := by
    rw [he]
    exact l.2
  exact ⟨⟨l.1 ∘ e.symm, isLocallyConstant_of_comp (continuous_onCore φ h t) hφ.2 hl⟩,
    Subtype.ext he⟩

theorem Map.IsFibrewise.bijective_onLabels [Finite F] {φ : Map f B' B} (h : φ.IsFibrewise)
    (t : T.space) : Function.Bijective ((φ.onLabels (F := F)).app t) := by
  refine bijective_restrictLabels _ _ ⟨fun x y e => Subtype.ext
    ((h.2.2 t).injOn x.2 y.2 (congrArg Subtype.val e)), fun y => ?_⟩
  obtain ⟨x, hx, e⟩ := (h.2.2 t).surjOn y.2
  exact ⟨⟨x, hx⟩, Subtype.ext e⟩

/-- Labellings of the pieces of a core that agree where the pieces meet are restrictions of one
labelling. -/
theorem exists_glued_label {X₁ X₂ X : Type*} [TopologicalSpace X₁] [CompactSpace X₁]
    [TopologicalSpace X₂] [CompactSpace X₂] [TopologicalSpace X] [T2Space X] {i₁ : X₁ → X}
    {i₂ : X₂ → X} (h₁ : Continuous i₁) (h₂ : Continuous i₂) {D : Set X₁}
    (h : Function.Bijective (Sum.elim (fun x : D => i₁ x) i₂)) {l₁ : X₁ → F} {l₂ : X₂ → F}
    (hl₁ : IsLocallyConstant l₁) (hl₂ : IsLocallyConstant l₂)
    (hD : ∀ b ∉ D, ∃ a, i₂ a = i₁ b ∧ l₂ a = l₁ b) :
    ∃ l : {l : X → F // IsLocallyConstant l}, l.1 ∘ i₂ = l₂ ∧ l.1 ∘ i₁ = l₁ := by
  let e := Equiv.ofBijective _ h
  let l := Sum.elim (fun x : D => l₁ x) l₂ ∘ e.symm
  have hl : ∀ x, l (e x) = Sum.elim (fun x : D => l₁ x) l₂ x := fun x =>
    congrArg _ (e.symm_apply_apply x)
  have e₂ : l ∘ i₂ = l₂ := funext fun a => hl (.inr a)
  have e₁ : l ∘ i₁ = l₁ := funext fun b => by
    by_cases hb : b ∈ D
    · exact hl (.inl ⟨b, hb⟩)
    · obtain ⟨a, ha, ha'⟩ := hD b hb
      exact (congrArg l ha).symm.trans ((congrFun e₂ a).trans ha')
  have hs : Function.Surjective (Sum.elim i₁ i₂) :=
    h.2.forall.2 (Sum.rec (fun x => ⟨.inl x, rfl⟩) fun x => ⟨.inr x, rfl⟩)
  exact ⟨⟨l, isLocallyConstant_of_comp (h₁.sumElim h₂) hs fun s => isOpen_sum_iff.2
    ⟨(congrArg (fun l => IsOpen (l ⁻¹' s)) e₁).mpr (hl₁ s),
      (congrArg (fun l => IsOpen (l ⁻¹' s)) e₂).mpr (hl₂ s)⟩⟩, e₂, e₁⟩

theorem bijective_onCore {Y₂ Y₃ Y₄ Y₅ : Collar S} {B₁ : Bordism Y₂ Y₃} {B₂ : Bordism Y₄ Y₅}
    {φ₁ : Germ B₁.core B.core} {φ₂ : Germ B₂.core B.core} {D : Set B₁.core}
    (h : Function.Bijective (Sum.elim (fun x : D => φ₁.toFun x) φ₂.toFun))
    (h₁ : ∀ x, B.surface.proj (φ₁.toFun x) = B₁.surface.proj x)
    (h₂ : ∀ x, B.surface.proj (φ₂.toFun x) = B₂.surface.proj x) (s : S.space) :
    Function.Bijective (Sum.elim (fun x : ((fun x => x.1) ⁻¹' D : Set (B₁.CoreAt s)) =>
      onCore (f := .id S) φ₁ h₁ s x) (onCore (f := .id S) φ₂ h₂ s)) := by
  refine ⟨.sumElim (fun x y e => ?_) (fun x y e => ?_) fun x y e => ?_, fun z => ?_⟩
  · have := h.1 (a₁ := .inl ⟨x.1.1, x.2⟩) (a₂ := .inl ⟨y.1.1, y.2⟩) (congrArg Subtype.val e)
    exact Subtype.ext (Subtype.ext (congrArg (fun z : D => z.1) (Sum.inl.inj this)))
  · exact Subtype.ext (Sum.inr.inj (h.1 (a₁ := .inr x.1) (a₂ := .inr y.1) (congrArg Subtype.val e)))
  · exact Sum.inl_ne_inr (h.1 (a₁ := .inl ⟨x.1.1, x.2⟩) (a₂ := .inr y.1) (congrArg Subtype.val e))
  · obtain ⟨x, e⟩ := h.2 z.1
    have he := (congrArg (fun y : B.core => B.surface.proj y) e).trans z.2
    rcases x with x | x
    · exact ⟨.inl ⟨⟨x.1, (h₁ x.1).symm.trans he⟩, x.2⟩, Subtype.ext e⟩
    · exact ⟨.inr ⟨x, (h₂ x).symm.trans he⟩, Subtype.ext e⟩

section Gluing

variable {Y₂ : Collar S} {B₁ : Bordism Y₀ Y₁} {B₂ : Bordism Y₁ Y₂} {C : Bordism Y₀ Y₂}
  {g₁ : Germ B₁.core C.core} {g₂ : Germ B₂.core C.core}

theorem IsGluing.proj_first (g : IsGluing g₁ g₂) (x) :
    C.surface.proj (g₁.toFun x) = B₁.surface.proj x :=
  g.1.1.proj_toFun x

theorem IsGluing.proj_second (g : IsGluing g₁ g₂) (x) :
    C.surface.proj (g₂.toFun x) = B₂.surface.proj x :=
  g.1.2.proj_toFun x

/-- The restriction of labels to the first of two bordisms that are glued. -/
abbrev IsGluing.onFirst [Finite F] (g : IsGluing g₁ g₂) :
    FiniteCovering.Map (.id S) (C.labels F) (B₁.labels F) :=
  restrictLabels g₁ g.proj_first

/-- The restriction of labels to the second of two bordisms that are glued. -/
abbrev IsGluing.onSecond [Finite F] (g : IsGluing g₁ g₂) :
    FiniteCovering.Map (.id S) (C.labels F) (B₂.labels F) :=
  restrictLabels g₂ g.proj_second

end Gluing

end Bordism

end FurtherTheory

end
