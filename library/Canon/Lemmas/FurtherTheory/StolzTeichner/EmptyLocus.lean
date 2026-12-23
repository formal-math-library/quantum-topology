import Canon.Lemmas.FurtherTheory.StolzTeichner.LocalIsometry
import Mathlib.Topology.Sets.Closeds

/-!
# Parameters with an empty core

The parameters over which the core of a collar or bordism is empty form a closed and open set.

## Main definitions

* `FurtherTheory.Collar.emptyLocus`, `FurtherTheory.Bordism.emptyLocus`: these sets.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace FurtherTheory

open CSManifold

/-- A germ of an isometry over `f` is a map over `f`. -/
theorem EuclideanFamily.IsIsometricGerm.proj_toFun {S' S : CSManifold.{u}} {f : Hom S' S}
    {Y' : EuclideanFamily S'} {Y : EuclideanFamily S} {A : Set Y'.total.space}
    {B : Set Y.total.space} {φ : Germ A B} (h : IsIsometricGerm f Y' Y φ) (x : A) :
    Y.proj (φ.toFun x) = f (Y'.proj x) := by
  obtain ⟨ψ, rfl, h⟩ := h
  exact h.proj_apply _

variable {S' S : CSManifold.{u}} {f : Hom S' S}

namespace Collar

theorem Map.proj_toFun {Y' : Collar S'} {Y : Collar S} (φ : Map f Y' Y) (x) :
    Y.proj (φ.germ.toFun x) = f (Y'.proj x) :=
  EuclideanFamily.IsIsometricGerm.proj_toFun (φ.exists_isMap.imp fun _ h => ⟨h.1, h.2.1⟩) x

/-- The parameters over which the core of a collar is empty. -/
def emptyLocus (Y : Collar S) : Clopens S.space where
  carrier := (range (Y.proj.comp Y.incl))ᶜ
  isClopen' := ⟨Y.isOpenMap_core.isOpen_range.isClosed_compl,
    Y.isProperMap_core.isClosedMap.isClosed_range.isOpen_compl⟩

theorem mem_emptyLocus {Y : Collar S} {s : S.space} :
    s ∈ Y.emptyLocus ↔ ∀ y : range Y.incl, Y.proj y ≠ s :=
  ⟨fun h ⟨_, y, hy⟩ e => h ⟨y, (congrArg Y.proj hy).trans e⟩, fun h ⟨y, e⟩ => h ⟨_, y, rfl⟩ e⟩

theorem emptyLocus_eq_top (Y : Collar S) [IsEmpty Y.core.space] : Y.emptyLocus = ⊤ :=
  top_unique fun _ _ => mem_emptyLocus.2 fun y => isEmptyElim y.2.choose

theorem Map.IsFibrewise.mem_emptyLocus {Y' : Collar S'} {Y : Collar S} {φ : Map f Y' Y}
    (h : φ.IsFibrewise) (s : S'.space) : s ∈ Y'.emptyLocus ↔ f s ∈ Y.emptyLocus := by
  rw [Collar.mem_emptyLocus, Collar.mem_emptyLocus]
  refine ⟨fun hs y hy => ?_, fun hs y hy => hs _ ((φ.proj_toFun y).trans (congrArg f hy))⟩
  obtain ⟨y', hy', -⟩ := (h s).surjOn hy
  exact hs y' hy'

theorem Map.IsUnion.emptyLocus_eq {Y Y' Y'' : Collar S} {φ : Map (.id S) Y Y''}
    {φ' : Map (.id S) Y' Y''} (w : φ.IsUnion φ') :
    Y''.emptyLocus = Y.emptyLocus ⊓ Y'.emptyLocus := by
  ext s
  refine mem_emptyLocus.trans ((w.2.forall.trans Sum.forall).trans
    (and_congr (mem_emptyLocus.trans ?_) (mem_emptyLocus.trans ?_)).symm)
  · exact forall_congr' fun y => by rw [Sum.elim_inl, φ.proj_toFun]; rfl
  · exact forall_congr' fun y => by rw [Sum.elim_inr, φ'.proj_toFun]; rfl

end Collar

namespace Bordism

variable {Y₀ Y₁ Y₂ : Collar S} (B : Bordism Y₀ Y₁)

theorem proj_incoming (y) : B.surface.proj (B.incoming.toFun y) = Y₀.proj y :=
  B.isIsometry_source.proj_apply _

theorem proj_outgoing (y) : B.surface.proj (B.outgoing.toFun y) = Y₁.proj y :=
  B.isIsometry_target.proj_apply _

/-- The parameters over which the core of a bordism is empty. -/
def emptyLocus : Clopens S.space where
  carrier := (range fun x : B.core => B.surface.proj x)ᶜ
  isClopen' := ⟨B.isOpenMap_core.isOpen_range.isClosed_compl,
    B.isProperMap_core.isClosedMap.isClosed_range.isOpen_compl⟩

variable {B} in
theorem mem_emptyLocus {s : S.space} :
    s ∈ B.emptyLocus ↔ ∀ y : B.core, B.surface.proj y ≠ s :=
  not_exists

theorem emptyLocus_le_source : B.emptyLocus ≤ Y₀.emptyLocus := fun _ hs =>
  Collar.mem_emptyLocus.2 fun y h => mem_emptyLocus.1 hs _ ((B.proj_incoming y).trans h)

theorem emptyLocus_le_target : B.emptyLocus ≤ Y₁.emptyLocus := fun _ hs =>
  Collar.mem_emptyLocus.2 fun y h => mem_emptyLocus.1 hs _ ((B.proj_outgoing y).trans h)

theorem emptyLocus_refl (Y : Collar S) : (refl Y).emptyLocus = Y.emptyLocus := by
  ext s
  refine mem_emptyLocus.trans (Iff.trans ?_ Collar.mem_emptyLocus.symm)
  exact ⟨fun h y => h ⟨y.1, (core_refl Y).superset y.2⟩,
    fun h y => h ⟨y.1, (core_refl Y).subset y.2⟩⟩

theorem IsGluing.emptyLocus_eq {B₁ : Bordism Y₀ Y₁} {B₂ : Bordism Y₁ Y₂} {B : Bordism Y₀ Y₂}
    {g₁ : Germ B₁.core B.core} {g₂ : Germ B₂.core B.core} (g : IsGluing g₁ g₂) :
    B.emptyLocus = B₂.emptyLocus ⊓ B₁.emptyLocus := by
  ext s
  change s ∈ B.emptyLocus ↔ s ∈ B₂.emptyLocus ∧ s ∈ B₁.emptyLocus
  have h₁ := g.1.1.proj_toFun
  have h₂ := g.1.2.proj_toFun
  simp only [mem_emptyLocus]
  refine ⟨fun h => ⟨fun x e => h _ ((h₂ x).trans e), fun x e => h _ ((h₁ x).trans e)⟩,
    fun h => g.2.2.2.forall.2 ?_⟩
  rintro (x | x) e
  exacts [h.2 x ((h₁ x).symm.trans e), h.1 x ((h₂ x).symm.trans e)]

theorem Map.proj_toFun {Y₀' Y₁' : Collar S'} {B' : Bordism Y₀' Y₁'} {B : Bordism Y₀ Y₁}
    (φ : Map f B' B) (x) : B.surface.proj (φ.onSurface.toFun x) = f (B'.surface.proj x) :=
  φ.isIsometric.proj_toFun x

theorem Map.IsUnion.emptyLocus_eq {Y₀' Y₁' Z₀ Z₁ : Collar S} {B : Bordism Y₀ Y₁}
    {B' : Bordism Y₀' Y₁'} {C : Bordism Z₀ Z₁} {φ : Map (.id S) B C} {φ' : Map (.id S) B' C}
    (w : φ.IsUnion φ') : C.emptyLocus = B.emptyLocus ⊓ B'.emptyLocus := by
  ext s
  refine mem_emptyLocus.trans ((w.2.2.2.forall.trans Sum.forall).trans
    (and_congr (mem_emptyLocus.trans ?_) (mem_emptyLocus.trans ?_)).symm)
  · exact forall_congr' fun y => by rw [Sum.elim_inl, φ.proj_toFun]; rfl
  · exact forall_congr' fun y => by rw [Sum.elim_inr, φ'.proj_toFun]; rfl

theorem Map.IsFibrewise.mem_emptyLocus {Y₀' Y₁' : Collar S'} {B' : Bordism Y₀' Y₁'}
    {B : Bordism Y₀ Y₁} {φ : Map f B' B} (h : φ.IsFibrewise) (s : S'.space) :
    s ∈ B'.emptyLocus ↔ f s ∈ B.emptyLocus := by
  rw [Bordism.mem_emptyLocus, Bordism.mem_emptyLocus]
  refine ⟨fun hs y hy => ?_, fun hs y hy => hs _ ((φ.proj_toFun y).trans (congrArg f hy))⟩
  obtain ⟨y', hy', -⟩ := (h.2.2 s).surjOn hy
  exact hs y' hy'

end Bordism

end FurtherTheory

end
