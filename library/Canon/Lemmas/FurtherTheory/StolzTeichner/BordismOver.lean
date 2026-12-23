import Canon.FurtherTheory.StolzTeichner.Twist

/-!
# Bordisms over a manifold

The composites, identities and flips of bordisms over a manifold `X`, and the ways to glue a bordism
from itself and the identity of one of its collars.  Maps and disjoint unions of collars over `X`
are those of their identity bordisms.  Every map and disjoint union of bordisms restricts to the
collars.

## Main definitions

* `FurtherTheory.Bordism.Over.Map.ofCollar φ`: a map of collars over `X`.
* `FurtherTheory.Bordism.Over.Map.source φ`, `FurtherTheory.Bordism.Over.Map.target φ`: the maps of
  the collars that belong to a map of bordisms over `X`.
* `FurtherTheory.Bordism.Over.Union.ofCollar`, `FurtherTheory.Bordism.Over.Union.source w`,
  `FurtherTheory.Bordism.Over.Union.target w`: the same for disjoint unions.
* `FurtherTheory.Bordism.Over.Gluing.reflLeft B`, `FurtherTheory.Bordism.Over.Gluing.reflRight B`:
  a bordism over `X` glued from itself and an identity.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FurtherTheory.Bordism

open CSManifold

section Refl

variable {S' S : CSManifold.{u}} {f : Hom S' S} {Y₀ Y₁ Y' : Collar S'} {Y Y₂ : Collar S}

theorem Map.isFibrewise_comp {S'' : CSManifold.{u}} {g : Hom S'' S'} {Z₀ Z₁ : Collar S''}
    {B'' : Bordism Z₀ Z₁} {B' : Bordism Y₀ Y₁} {B : Bordism Y Y₂} {ψ : Map f B' B}
    {φ : Map g B'' B'} (hψ : ψ.IsFibrewise) (hφ : φ.IsFibrewise) : (ψ.comp φ).IsFibrewise :=
  ⟨hψ.1.comp hφ.1, hψ.2.1.comp hφ.2.1, hψ.2.2.comp hφ.2.2⟩

theorem Map.isFibrewise_id (B : Bordism Y Y₂) : (Map.id B).IsFibrewise :=
  ⟨Germ.isFibrewise_id _ _, Germ.isFibrewise_id _ _, Germ.isFibrewise_id _ _⟩

theorem isFibrewise_flip (B : Bordism Y Y₂) : B.flip.IsFibrewise :=
  ⟨Germ.isFibrewise_flip _ _, Germ.isFibrewise_flip _ _, Germ.isFibrewise_flip _ _⟩

/-- A map of identity bordisms is given by the map of the collars. -/
theorem Map.ofCollar_onSource (φ : Map f (refl Y') (refl Y)) : ofCollar φ.onSource = φ := by
  have h : (ofCollar φ.onSource).onSurface = φ.onSurface := by
    refine (congrArg (Germ.comp · (.ofSubset (core_refl Y').subset)) φ.incoming_comp).trans ?_
    exact φ.onSurface.comp_ofSubset_comp_ofSubset (core_refl Y').subset (core_refl Y').superset
  refine Map.ext h rfl (Collar.Map.ext ?_)
  have e : (refl Y).incoming.comp φ.onSource.germ = (refl Y).incoming.comp φ.onTarget.germ :=
    φ.incoming_comp.trans φ.outgoing_comp.symm
  have k (χ : Germ (range Y'.incl) (range Y.incl)) :
      (Germ.ofSubset (core_refl Y).subset).comp ((refl Y).incoming.comp χ) = χ := by
    refine (Germ.comp_assoc _ _ _).symm.trans ?_
    exact (congrArg (Germ.comp · χ) (Germ.ofSubset_comp_ofSubset (core_refl Y).superset _)).trans
      χ.id_comp
  exact (k _).symm.trans ((congrArg (Germ.comp (.ofSubset (core_refl Y).subset)) e).trans (k _))

theorem Map.toFun_ofCollar (φ : Collar.Map f Y' Y) (x : (refl Y').core) :
    (ofCollar φ).onSurface.toFun x = ⟨(φ.germ.toFun ⟨x.1, (core_refl Y').subset x.2⟩).1,
      (core_refl Y).superset (Subtype.prop _)⟩ :=
  (Germ.toFun_comp _ _ _).trans (Germ.toFun_comp _ _ _)

theorem Map.isUnion_ofCollar {Y Z W : Collar S} {φ : Collar.Map (.id S) Y W}
    {ψ : Collar.Map (.id S) Z W} (h : φ.IsUnion ψ) : (ofCollar φ).IsUnion (ofCollar ψ) := by
  refine ⟨h, h, (congrArg Function.Bijective (funext ?_)).mp
    (((Equiv.setCongr (core_refl W).symm).bijective.comp h).comp
      ((Equiv.setCongr (core_refl Y)).sumCongr (.setCongr (core_refl Z))).bijective)⟩
  rintro (x | x)
  · exact (toFun_ofCollar φ x).symm
  · exact (toFun_ofCollar ψ x).symm

theorem Map.eq_of_onSource {φ ψ : Map f (refl Y') (refl Y)} (h : φ.onSource = ψ.onSource) :
    φ = ψ := by
  rw [← φ.ofCollar_onSource, h, ψ.ofCollar_onSource]

theorem Map.onTarget_eq (φ : Map f (refl Y') (refl Y)) : φ.onTarget = φ.onSource :=
  (congrArg onTarget φ.ofCollar_onSource).symm

/-- The map of an identity bordism, followed by the map of a core to another one. -/
theorem Map.comp_onSurface_ofCollar {M' M : CSManifold.{u}} {A' : Set M'.space} {A : Set M.space}
    {ψ : Collar.Map f Y' Y} {o' : Germ (range Y'.incl) A'} {o : Germ (range Y.incl) A}
    {k : Germ A' A} (h : o.comp ψ.germ = k.comp o') :
    k.comp (o'.comp (.ofSubset (core_refl Y').subset)) =
      (o.comp (.ofSubset (core_refl Y).subset)).comp (ofCollar ψ).onSurface := by
  refine (Germ.comp_assoc _ _ _).symm.trans ((congrArg (Germ.comp · _) (h.symm.trans
    ((congrArg (Germ.comp · _) (o.comp_ofSubset_comp_ofSubset (core_refl Y).superset
      (core_refl Y).subset).symm).trans (Germ.comp_assoc _ _ _)))).trans (Germ.comp_assoc _ _ _))

/-- **Identity bordisms are neutral**: a bordism is glued from the identity of its incoming collar
and itself, and from itself and the identity of its outgoing collar. -/
theorem exists_isGluing_refl (B : Bordism Y Y₂) :
    (∃ g : Germ (refl Y).core B.core, IsGluing g (.id B.core)) ∧
      ∃ g : Germ (refl Y₂).core B.core, IsGluing (.id B.core) g :=
  ⟨⟨_, isGluing_reflLeft B⟩, _, isGluing_reflRight B⟩

theorem outgoing_refl_comp (Y : Collar S) :
    (refl Y).outgoing.comp (.ofSubset (core_refl Y).subset) = .id _ :=
  Germ.ofSubset_comp_ofSubset _ (core_refl Y).superset

end Refl

namespace Over

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X] {S'' S' S : CSManifold.{u}} {g : Hom S'' S'} {f : Hom S' S}
  {A₀'' A₁'' : Collar.Over I X S''} {A₀' A₁' A' : Collar.Over I X S'}
  {A₀ A₁ A C₀ C₁ C D₀ D₁ D : Collar.Over I X S} {B'' : Over A₀'' A₁''} {B' : Over A₀' A₁'}
  {B : Over A₀ A₁}

theorem Map.toMap_injective : Function.Injective (Map.toMap : Map f B' B → _) := by
  rintro ⟨φ, _, _⟩ ⟨_, _, _⟩ rfl
  rfl

/-- The composite of two maps. -/
def Map.comp (ψ : Map f B' B) (φ : Map g B'' B') : Map (f.comp g) B'' B :=
  ⟨ψ.toMap.comp φ.toMap, Bordism.Map.isFibrewise_comp ψ.isFibrewise φ.isFibrewise,
    ψ.isOver.comp φ.isOver⟩

/-- The identity. -/
def Map.id (B : Over A₀ A₁) : Map (.id S) B B :=
  ⟨.id _, Bordism.Map.isFibrewise_id _, Germ.isOver_id _ _⟩

/-- The flip, which changes the sign of odd functions. -/
def flip (B : Over A₀ A₁) : Map S.flip B B :=
  ⟨B.toBordism.flip, isFibrewise_flip _, Germ.isOver_flip _ _⟩

theorem isOver_onSource {φ : Bordism.Map f B'.toBordism B.toBordism}
    (h : φ.onSurface.IsOver B'.toTarget B.toTarget) : φ.onSource.germ.IsOver A₀'.2 A₀.2 :=
  .of_comp (φ.incoming_comp ▸ h.comp B'.isOver_incoming) B.isOver_incoming

theorem isOver_onTarget {φ : Bordism.Map f B'.toBordism B.toBordism}
    (h : φ.onSurface.IsOver B'.toTarget B.toTarget) : φ.onTarget.germ.IsOver A₁'.2 A₁.2 :=
  .of_comp (φ.outgoing_comp ▸ h.comp B'.isOver_outgoing) B.isOver_outgoing

theorem isOver_ofCollar {φ : Collar.Map f A'.1 A.1} (h : φ.germ.IsOver A'.2 A.2) :
    (Bordism.Map.ofCollar φ).onSurface.IsOver A'.2 A.2 :=
  ((Germ.isOver_ofSubset _ (core_refl A.1).superset).comp h).comp
    (Germ.isOver_ofSubset _ (core_refl A'.1).subset)

/-- A map of collars over `X`. -/
def Map.ofCollar (φ : Collar.Map f A'.1 A.1) (h : φ.IsFibrewise) (h' : φ.germ.IsOver A'.2 A.2) :
    Map f (refl A') (refl A) :=
  ⟨.ofCollar φ, Bordism.Map.isFibrewise_ofCollar h, isOver_ofCollar h'⟩

/-- The map of the incoming collars. -/
def Map.source (φ : Map f B' B) : Map f (refl A₀') (refl A₀) :=
  .ofCollar φ.onSource φ.isFibrewise.1 (isOver_onSource φ.isOver)

/-- The map of the outgoing collars. -/
def Map.target (φ : Map f B' B) : Map f (refl A₁') (refl A₁) :=
  .ofCollar φ.onTarget φ.isFibrewise.2.1 (isOver_onTarget φ.isOver)

theorem Map.eq_of_onSource {φ ψ : Map f (refl A') (refl A)} (h : φ.onSource = ψ.onSource) : φ = ψ :=
  toMap_injective (Bordism.Map.eq_of_onSource h)

theorem Map.source_eq (φ : Map f (refl A') (refl A)) : φ.source = φ :=
  eq_of_onSource rfl

theorem Map.target_eq (φ : Map f (refl A') (refl A)) : φ.target = φ :=
  eq_of_onSource φ.toMap.onTarget_eq

/-- A bordism over `X` is glued from the identity of its incoming collar and itself. -/
def Gluing.reflLeft (B : Over A₀ A₁) : Gluing (refl A₀) B B :=
  ⟨_, _, isGluing_reflLeft B.toBordism,
    B.isOver_incoming.comp (Germ.isOver_ofSubset _ (core_refl A₀.1).subset), Germ.isOver_id _ _⟩

/-- A bordism over `X` is glued from itself and the identity of its outgoing collar. -/
def Gluing.reflRight (B : Over A₀ A₁) : Gluing B (refl A₁) B :=
  ⟨_, _, isGluing_reflRight B.toBordism, Germ.isOver_id _ _,
    B.isOver_outgoing.comp (Germ.isOver_ofSubset _ (core_refl A₁.1).subset)⟩

/-- A disjoint union of collars over `X`. -/
def Union.ofCollar (φ : Collar.Map (.id S) A.1 D.1) (ψ : Collar.Map (.id S) C.1 D.1)
    (h : φ.IsUnion ψ) (hφ : φ.germ.IsOver A.2 D.2) (hψ : ψ.germ.IsOver C.2 D.2) :
    Union (refl A) (refl C) (refl D) :=
  ⟨.ofCollar φ, .ofCollar ψ, Bordism.Map.isUnion_ofCollar h, isOver_ofCollar hφ, isOver_ofCollar hψ⟩

variable {C' : Over C₀ C₁} {D' : Over D₀ D₁}

/-- The disjoint union of the incoming collars. -/
def Union.source (w : Union B C' D') : Union (refl A₀) (refl C₀) (refl D₀) :=
  .ofCollar _ _ w.isUnion.1 (isOver_onSource w.isOver_left) (isOver_onSource w.isOver_right)

/-- The disjoint union of the outgoing collars. -/
def Union.target (w : Union B C' D') : Union (refl A₁) (refl C₁) (refl D₁) :=
  .ofCollar _ _ w.isUnion.2.1 (isOver_onTarget w.isOver_left) (isOver_onTarget w.isOver_right)

theorem Union.ext {w w' : Union B C' D'} (h : w.left = w'.left) (h' : w.right = w'.right) :
    w = w' := by
  cases w
  cases w'
  subst h h'
  rfl

theorem Union.source_eq (w : Union (refl A) (refl C) (refl D)) : w.source = w :=
  Union.ext (Bordism.Map.eq_of_onSource rfl) (Bordism.Map.eq_of_onSource rfl)

theorem Union.target_eq (w : Union (refl A) (refl C) (refl D)) : w.target = w :=
  Union.ext (Bordism.Map.eq_of_onSource w.left.onTarget_eq)
    (Bordism.Map.eq_of_onSource w.right.onTarget_eq)

theorem Gluing.eq_reflLeft {g : Gluing (refl A₀) B B} (h : g.second = .id _) : g = reflLeft B := by
  obtain ⟨k, l, hg, hk, hl⟩ := g
  subst h
  have e : k = (reflLeft B).first := (k.comp_ofSubset_comp_ofSubset (core_refl A₀.1).subset
    (core_refl A₀.1).superset).symm.trans (congrArg (Germ.comp · _) hg.2.1.1)
  subst e
  rfl

theorem Gluing.eq_reflRight {g : Gluing B (refl A₁) B} (h : g.first = .id _) : g = reflRight B := by
  obtain ⟨k, l, hg, hk, hl⟩ := g
  subst h
  have e : l = (reflRight B).second := (l.comp_ofSubset_comp_ofSubset (core_refl A₁.1).subset
    (core_refl A₁.1).superset).symm.trans (congrArg (Germ.comp · _) hg.2.1.2.1)
  subst e
  rfl

/-- The two ways to glue an identity bordism from two copies of itself agree. -/
theorem reflLeft_refl (A : Collar.Over I X S) :
    Gluing.reflLeft (refl A) = Gluing.reflRight (refl A) :=
  Gluing.eq_reflRight (outgoing_refl_comp A.1)

end Over

end FurtherTheory.Bordism

end
