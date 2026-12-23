import Canon.FurtherTheory.StolzTeichner.Bordism

/-!
# The empty collar

Over every parameter space there is the collar without points.  A collar with empty core has exactly
one map to every other one, so that there is, up to isomorphism, only the empty one.

## Main definitions

* `FurtherTheory.emptyCollar S`: the empty collar over `S`.
* `FurtherTheory.emptyBordism S`: the empty bordism over `S`.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace FurtherTheory

open CSManifold

variable {L M N S' S : CSManifold.{u}}

namespace CSManifold

instance [IsEmpty M.space] (U : Opens M.space) : Subsingleton (M.functions U) :=
  ⟨fun _ _ => eq_of_locally_eq fun x => isEmptyElim x⟩

/-- There is one morphism from a supermanifold without points to any other one. -/
instance [IsEmpty L.space] : Unique (Hom L N) where
  default :=
    { toContinuousMap := ⟨isEmptyElim, continuous_of_discreteTopology⟩
      pullback := fun _ =>
        { toFun := fun _ => 0
          map_one' := Subsingleton.elim _ _
          map_mul' := fun _ _ => Subsingleton.elim _ _
          map_zero' := rfl
          map_add' := fun _ _ => Subsingleton.elim _ _
          commutes' := fun _ => Subsingleton.elim _ _
          map_parity := fun _ => Subsingleton.elim _ _ }
      pullback_restrict := fun _ _ => Subsingleton.elim _ _ }
  uniq _ := Hom.ext_onGlobal fun _ => Subsingleton.elim _ _

instance : IsEmpty (M.sub ⊥).space := ⟨fun x => x.2⟩

instance [IsEmpty L.space] (f : Hom L N) : IsEmpty (range f) :=
  isEmpty_coe_sort.2 (range_eq_empty _)

/-- The morphism that is defined nowhere. -/
instance : Inhabited (LocalHom M N) :=
  ⟨⊥, default⟩

instance : IsEmpty (M.sub (default : LocalHom M N).domain).space :=
  inferInstanceAs (IsEmpty (M.sub ⊥).space)

theorem LocalHom.image_default (A : Set M.space) : (default : LocalHom M N).image A = ∅ :=
  image_eq_empty.2 (eq_empty_of_isEmpty _)

/-- There is one germ along the empty set. -/
instance {A : Set M.space} {B : Set N.space} [IsEmpty A] : Unique (Germ A B) where
  default := Quot.mk _ ⟨default, fun x hx => isEmptyElim (⟨x, hx⟩ : A), by
    rintro _ ⟨x, -, -⟩
    exact isEmptyElim x⟩
  uniq φ := by
    obtain ⟨φ, rfl⟩ := Quot.exists_rep φ
    exact Quot.sound ⟨⊥, bot_le, bot_le, fun x hx => isEmptyElim (⟨x, hx⟩ : A),
      Subsingleton.elim _ _⟩

/-- Every germ with values in the empty set is fibrewise invertible. -/
theorem Germ.isFibrewise_of_isEmpty {P Q : CSManifold.{u}} (p : Hom M P) (q : Hom N Q) (f : Hom P Q)
    {A : Set M.space} {B : Set N.space} [IsEmpty B] (φ : Germ A B) : φ.IsFibrewise p q f := fun _ =>
  ⟨fun x => isEmptyElim (φ.toFun x), fun x => isEmptyElim (φ.toFun x), fun y => isEmptyElim y⟩

end CSManifold

/-- The superalgebra with one element. -/
def zeroSuperalgebra : ComplexSuperalgebra.{u} where
  carrier := PUnit
  parity := .refl
  parity_parity _ := rfl
  even_comm _ _ _ := rfl
  odd_comm _ _ _ := rfl
  coe_smul _ _ := rfl
  parity_smul _ _ := rfl

/-- The supermanifold without points. -/
def emptyManifold (p q : ℕ) : CSManifold.{u} where
  space := PEmpty
  functions _ := zeroSuperalgebra
  restrict _ := .id _
  restrict_refl _ _ := rfl
  restrict_restrict _ _ _ := rfl
  glue _ _ _ := ⟨PUnit.unit, fun _ => rfl, fun _ _ => rfl⟩
  evenDim := p
  oddDim := q
  locallyTrivial := PEmpty.rec

instance (p q : ℕ) : IsEmpty (emptyManifold.{u} p q).space := inferInstanceAs (IsEmpty PEmpty)

/-- The empty collar over `S`. -/
def emptyCollar (S : CSManifold.{u}) : Collar S where
  total := emptyManifold (S.evenDim + 2) (S.oddDim + 1)
  proj := default
  atlas := ∅
  isOpenEmbedding _ h := h.elim
  exists_chart y := isEmptyElim y
  isometricAt _ h := h.elim
  core := emptyManifold (S.evenDim + 1) (S.oddDim + 1)
  incl := default
  isEmbedding_incl := ⟨.of_subsingleton _, fun _ _ x => isEmptyElim x⟩
  evenDim_core := rfl
  oddDim_core := rfl
  z_eq_zbar _ h := h.elim
  isProperMap_core := Continuous.isProperMap continuous_of_discreteTopology
  plus := ⊥
  minus := ⊥
  disjoint_sides := disjoint_bot_left
  compl_core := Subsingleton.elim _ _
  core_subset_closure := by
    rintro _ ⟨x, -⟩
    exact isEmptyElim x

instance : IsEmpty (emptyCollar S).total.space := inferInstanceAs (IsEmpty PEmpty)

instance : IsEmpty (emptyCollar S).core.space := inferInstanceAs (IsEmpty PEmpty)

theorem EuclideanFamily.isIsometry_default (f : Hom S' S) (Y' : EuclideanFamily S')
    (Y : EuclideanFamily S) : EuclideanFamily.IsIsometry f Y' Y default :=
  have : IsEmpty (Y'.sub (default : LocalHom Y'.total Y.total).domain).total.space :=
    inferInstanceAs (IsEmpty (default : LocalHom Y'.total Y.total).domain)
  ⟨⟨_, Subsingleton.elim _ _, fun _ _ _ _ y => isEmptyElim y⟩, rfl⟩

namespace Collar

variable {f : Hom S' S}

/-- A collar with empty core has exactly one map to each collar. -/
instance {Y' : Collar S'} {Y : Collar S} [IsEmpty Y'.core.space] : Unique (Map f Y' Y) where
  default :=
    { germ := default
      exists_isMap := ⟨_, rfl, EuclideanFamily.isIsometry_default _ _ _,
        ⟨fun y => isEmptyElim y, default, Subsingleton.elim _ _⟩,
        (LocalHom.image_default _).subset.trans (empty_subset _),
        (LocalHom.image_default _).subset.trans (empty_subset _)⟩ }
  uniq _ := Map.ext (Subsingleton.elim _ _)

/-- Every map to a collar with empty core is fibrewise invertible. -/
theorem Map.isFibrewise_of_isEmpty {Y' : Collar S'} {Y : Collar S} [IsEmpty Y.core.space]
    (φ : Map f Y' Y) : φ.IsFibrewise :=
  φ.germ.isFibrewise_of_isEmpty _ _ _

/-- A collar is the disjoint union of one with empty core and itself. -/
theorem isUnion_id {Y' Y : Collar S} [IsEmpty Y'.core.space] (φ : Map (.id S) Y' Y) :
    φ.IsUnion (.id Y) :=
  ⟨.sumElim (fun x => isEmptyElim x) Function.injective_id fun x => isEmptyElim x,
    fun y => ⟨.inr y, rfl⟩⟩

end Collar

/-- The empty bordism over `S`. -/
abbrev emptyBordism (S : CSManifold.{u}) : Bordism (emptyCollar S) (emptyCollar S) :=
  .refl (emptyCollar S)

namespace Bordism

variable {f : Hom S' S} {Y₀' Y₁' : Collar S'} {Y₀ Y₁ : Collar S}

instance : IsEmpty (emptyBordism S).core :=
  ⟨fun x => isEmptyElim (α := (emptyCollar S).total.space) x.1⟩

theorem isEmpty_source (B : Bordism Y₀ Y₁) [IsEmpty B.core] : IsEmpty Y₀.core.space :=
  ⟨fun y => isEmptyElim (B.incoming.toFun ⟨_, y, rfl⟩)⟩

theorem isEmpty_target (B : Bordism Y₀ Y₁) [IsEmpty B.core] : IsEmpty Y₁.core.space :=
  ⟨fun y => isEmptyElim (B.outgoing.toFun ⟨_, y, rfl⟩)⟩

/-- A bordism with empty core has exactly one map to each bordism. -/
instance {B' : Bordism Y₀' Y₁'} {B : Bordism Y₀ Y₁} [IsEmpty B'.core] : Unique (Map f B' B) :=
  have := B'.isEmpty_source
  have := B'.isEmpty_target
  { default :=
      { onSurface := default
        isIsometric := ⟨_, rfl, EuclideanFamily.isIsometry_default _ _ _⟩
        onSource := default
        onTarget := default
        incoming_comp := Subsingleton.elim _ _
        outgoing_comp := Subsingleton.elim _ _ }
    uniq := fun _ => Map.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      (Subsingleton.elim _ _) }

/-- Every map to a bordism with empty core is fibrewise invertible. -/
theorem Map.isFibrewise_of_isEmpty {B' : Bordism Y₀' Y₁'} {B : Bordism Y₀ Y₁} [IsEmpty B.core]
    (φ : Map f B' B) : φ.IsFibrewise :=
  have := B.isEmpty_source
  have := B.isEmpty_target
  ⟨φ.onSource.isFibrewise_of_isEmpty, φ.onTarget.isFibrewise_of_isEmpty,
    φ.onSurface.isFibrewise_of_isEmpty _ _ _⟩

/-- A bordism is the disjoint union of one with empty core and itself. -/
theorem isUnion_id {Z₀ Z₁ : Collar S} {C : Bordism Z₀ Z₁} {B : Bordism Y₀ Y₁} [IsEmpty C.core]
    (φ : Map (.id S) C B) : φ.IsUnion (.id B) :=
  have := C.isEmpty_source
  have := C.isEmpty_target
  ⟨Collar.isUnion_id _, Collar.isUnion_id _, .sumElim (fun x => isEmptyElim x)
    Function.injective_id fun x => isEmptyElim x, fun y => ⟨.inr y, rfl⟩⟩

end Bordism

end FurtherTheory

end
