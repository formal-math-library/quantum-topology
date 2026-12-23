import Canon.Lemmas.Supergeometry.OpenSub
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.LocallyConstant.Algebra

/-!
# Local systems of super vector spaces

A local system on a supermanifold assigns to each of its points a finite-dimensional super vector
space, and to neighbouring points isomorphisms of these spaces, by which vectors can be moved.

## Main definitions

* `FurtherNotions.LocalSystem S`: the local systems on `S`.
* `FurtherNotions.LocalSystem.FlatSection L U`: the sections over an open set `U` whose vectors are
  moved to each other.
* `FurtherNotions.LocalSystem.FlatForm L U`: the linear forms on the fibres over `U` with constant
  values on flat sections.
-/

open TopologicalSpace Set Filter
open scoped Topology

noncomputable section

universe u

namespace FurtherNotions

open Supermanifold

/-- A local system of finite-dimensional real super vector spaces on a supermanifold, given by its
fibres and by the maps that move vectors from one fibre to another.  Only the maps between
neighbouring fibres matter. -/
structure LocalSystem (S : Supermanifold.{u}) where
  /-- The fibre over a point. -/
  fibre : S.space → Type u
  [addCommGroup : ∀ s, AddCommGroup (fibre s)]
  [module : ∀ s, Module ℝ (fibre s)]
  [finite : ∀ s, Module.Finite ℝ (fibre s)]
  /-- The grading involution. -/
  parity : ∀ s, fibre s →ₗ[ℝ] fibre s
  parity_parity : ∀ s x, parity s (parity s x) = x
  /-- The map that moves vectors. -/
  move : ∀ s t, fibre s →ₗ[ℝ] fibre t
  move_parity : ∀ s, ∀ᶠ t in 𝓝 s, ∀ x, move s t (parity s x) = parity t (move s t x)
  move_move : ∀ s, ∀ᶠ t in 𝓝 s, Function.Bijective (move s t) ∧
    ∀ᶠ r in 𝓝 t, ∀ x, move t r (move s t x) = move s r x

namespace LocalSystem

variable {S : Supermanifold.{u}} (L : LocalSystem S) {U V : Opens S.space}

instance (s : S.space) : AddCommGroup (L.fibre s) :=
  L.addCommGroup s

instance (s : S.space) : Module ℝ (L.fibre s) :=
  L.module s

instance (s : S.space) : Module.Finite ℝ (L.fibre s) :=
  L.finite s

theorem move_self (s : S.space) (x : L.fibre s) : L.move s s x = x := by
  obtain ⟨t, ⟨h, -⟩, h'⟩ := ((L.move_move s).and (L.move_move s).self_of_nhds.2).exists
  exact h.1 (h' x)

/-- The flat sections over an open set: vectors are moved to vectors of the section. -/
def flatSections (U : Opens S.space) : Submodule ℝ (∀ s : U, L.fibre s) where
  carrier := {e | ∀ s : U, ∀ᶠ t : U in 𝓝 s, L.move s t (e s) = e t}
  zero_mem' _ := .of_forall fun _ => map_zero _
  add_mem' h h' s := ((h s).and (h' s)).mono fun _ ht =>
    (map_add _ _ _).trans (congrArg₂ (· + ·) ht.1 ht.2)
  smul_mem' c _ h s := (h s).mono fun _ ht => (map_smul _ c _).trans (congrArg (c • ·) ht)

/-- The flat linear forms over an open set: their values do not change if vectors are moved. -/
def flatForms (U : Opens S.space) : Submodule ℝ (∀ s : U, Module.Dual ℝ (L.fibre s)) where
  carrier := {l | ∀ s : U, ∀ᶠ t : U in 𝓝 s, ∀ x, l t (L.move s t x) = l s x}
  zero_mem' _ := .of_forall fun _ _ => rfl
  add_mem' h h' s := ((h s).and (h' s)).mono fun _ ht x => congrArg₂ (· + ·) (ht.1 x) (ht.2 x)
  smul_mem' c _ h s := (h s).mono fun _ ht x => congrArg (c • ·) (ht x)

/-- A flat section over an open set. -/
def FlatSection (U : Opens S.space) : Type u := L.flatSections U

/-- A flat linear form over an open set. -/
def FlatForm (U : Opens S.space) : Type u := L.flatForms U

instance : AddCommGroup (L.FlatSection U) := inferInstanceAs (AddCommGroup (L.flatSections U))

instance : Module ℝ (L.FlatSection U) := inferInstanceAs (Module ℝ (L.flatSections U))

instance : AddCommGroup (L.FlatForm U) := inferInstanceAs (AddCommGroup (L.flatForms U))

instance : Module ℝ (L.FlatForm U) := inferInstanceAs (Module ℝ (L.flatForms U))

variable {L}

/-- The restriction of a flat section. -/
def FlatSection.restrict (h : U ≤ V) : L.FlatSection V →ₗ[ℝ] L.FlatSection U where
  toFun e := ⟨fun s => e.1 ⟨s, h s.2⟩, fun s =>
    (continuous_inclusion h).continuousAt.eventually (e.2 ⟨s, h s.2⟩)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The restriction of a flat form. -/
def FlatForm.restrict (h : U ≤ V) : L.FlatForm V →ₗ[ℝ] L.FlatForm U where
  toFun l := ⟨fun s => l.1 ⟨s, h s.2⟩, fun s =>
    (continuous_inclusion h).continuousAt.eventually (l.2 ⟨s, h s.2⟩)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The value of a flat section at a point. -/
def FlatSection.eval (s : U) : L.FlatSection U →ₗ[ℝ] L.fibre s where
  toFun e := e.1 s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The value of a flat form at a point. -/
def FlatForm.eval (s : U) : L.FlatForm U →ₗ[ℝ] Module.Dual ℝ (L.fibre s) where
  toFun l := l.1 s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- What holds near a point of an open set holds on a smaller open set. -/
theorem exists_opens {P : U → Prop} {s : U} (h : ∀ᶠ t in 𝓝 s, P t) :
    ∃ (W : Opens S.space) (hW : W ≤ U), s.1 ∈ W ∧ ∀ t : W, P ⟨t, hW t.2⟩ := by
  obtain ⟨O, hO, ho, hs⟩ := eventually_nhds_iff.1 h
  refine ⟨⟨Subtype.val '' O, U.2.isOpenMap_subtype_val _ ho⟩, ?_, ⟨s, hs, rfl⟩, ?_⟩
  · rintro _ ⟨t, -, rfl⟩
    exact t.2
  · rintro ⟨_, t, ht, rfl⟩
    exact hO t ht

/-- Flat sections that agree at a point agree near it. -/
theorem FlatSection.eventually_eq {e e' : L.FlatSection U} {s : U} (h : e.1 s = e'.1 s) :
    ∀ᶠ t in 𝓝 s, e.1 t = e'.1 t :=
  ((e.2 s).and (e'.2 s)).mono fun t ht => ht.1.symm.trans ((congrArg (L.move s t) h).trans ht.2)

/-- Flat forms that agree at a point agree near it. -/
theorem FlatForm.eventually_eq {l l' : L.FlatForm U} {s : U} (h : l.1 s = l'.1 s) :
    ∀ᶠ t in 𝓝 s, l.1 t = l'.1 t := by
  filter_upwards [l.2 s, l'.2 s, continuous_subtype_val.continuousAt.eventually (L.move_move s)]
    with t ht ht' hm
  refine LinearMap.ext fun y => ?_
  obtain ⟨x, rfl⟩ := hm.1.2 y
  exact (ht x).trans ((LinearMap.congr_fun h x).trans (ht' x).symm)

/-- The values of flat forms on flat sections, which are locally constant. -/
def pairing : L.FlatForm U →ₗ[ℝ] L.FlatSection U →ₗ[ℝ] LocallyConstant U ℝ :=
  LinearMap.mk₂ ℝ (fun l e => {
    toFun := fun t => l.1 t (e.1 t)
    isLocallyConstant := (IsLocallyConstant.iff_eventually_eq _).2 fun s =>
      ((e.2 s).and (l.2 s)).mono fun t ht => (congrArg (l.1 t) ht.1.symm).trans (ht.2 _) })
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun l _ _ => LocallyConstant.ext fun t => map_add (l.1 t) _ _)
    fun c l _ => LocallyConstant.ext fun t => map_smul (l.1 t) c _

/-- The grading involution of flat sections. -/
def FlatSection.flip : L.FlatSection U →ₗ[ℝ] L.FlatSection U where
  toFun e := ⟨fun s => L.parity s (e.1 s), fun s =>
    ((e.2 s).and (continuous_subtype_val.continuousAt.eventually (L.move_parity s))).mono
      fun t ht => (ht.2 _).trans (congrArg (L.parity t) ht.1)⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => map_smul _ _ _)

/-- The grading involution of flat forms. -/
def FlatForm.flip : L.FlatForm U →ₗ[ℝ] L.FlatForm U where
  toFun l := ⟨fun s => (l.1 s).comp (L.parity s), fun s =>
    ((l.2 s).and (continuous_subtype_val.continuousAt.eventually (L.move_parity s))).mono
      fun t ht x => (congrArg (l.1 t) (ht.2 x).symm).trans (ht.1 _)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem FlatSection.flip_flip (e : L.FlatSection U) : e.flip.flip = e :=
  Subtype.ext (funext fun _ => L.parity_parity _ _)

theorem FlatForm.flip_flip (l : L.FlatForm U) : l.flip.flip = l :=
  Subtype.ext (funext fun s => LinearMap.ext fun x => congrArg (l.1 s) (L.parity_parity _ x))

/-- The part of degree `p` modulo two of a flat section. -/
def FlatSection.part (p : ℕ) : L.FlatSection U →ₗ[ℝ] L.FlatSection U :=
  (2⁻¹ : ℝ) • (LinearMap.id + (-1 : ℤ) ^ p • FlatSection.flip)

theorem FlatSection.part_apply (p : ℕ) (e : L.FlatSection U) :
    e.part p = (2⁻¹ : ℝ) • (e + (-1 : ℤ) ^ p • e.flip) :=
  rfl

theorem FlatSection.flip_part (p : ℕ) (e : L.FlatSection U) :
    (e.part p).flip = (-1 : ℤ) ^ p • e.part p := by
  have h : ((-1 : ℤ) ^ p) * (-1) ^ p = 1 := by
    rw [← mul_pow]
    simp
  rw [part_apply, map_smul, map_add, map_zsmul, flip_flip, smul_comm ((-1 : ℤ) ^ p) (2⁻¹ : ℝ),
    smul_add _ e, smul_smul, h, one_smul, add_comm]

theorem FlatSection.part_flip (p : ℕ) (e : L.FlatSection U) : e.flip.part p = (e.part p).flip := by
  rw [part_apply, part_apply, map_smul, map_add, map_zsmul]

theorem FlatSection.part_zero_add_part_one (e : L.FlatSection U) : e.part 0 + e.part 1 = e := by
  rw [part_apply, part_apply, pow_zero, pow_one, one_smul, neg_smul, one_smul, ← smul_add,
    add_add_add_comm, add_neg_cancel, add_zero, ← two_smul ℝ, smul_smul,
    inv_mul_cancel₀ two_ne_zero, one_smul]

variable (L)

/-- The points to which vectors in the fibre over `s` are moved well. -/
def near (s : S.space) : Opens S.space where
  carrier := interior {t | Function.Bijective (L.move s t) ∧
    ∀ᶠ r in 𝓝 t, ∀ x, L.move t r (L.move s t x) = L.move s r x}
  is_open' := isOpen_interior

theorem mem_near (s : S.space) : s ∈ L.near s :=
  mem_interior_iff_mem_nhds.2 (L.move_move s)

variable {L}

theorem move_near {s : S.space} (t : L.near s) : Function.Bijective (L.move s t) ∧
    ∀ᶠ r in 𝓝 t.1, ∀ x, L.move t r (L.move s t x) = L.move s r x :=
  have h := interior_subset t.2
  h

variable (L)

/-- The flat section near `s` with a given value at `s`. -/
def extend (s : S.space) : L.fibre s →ₗ[ℝ] L.FlatSection (L.near s) where
  toFun x := ⟨fun t => L.move s t x, fun t =>
    (continuous_subtype_val.continuousAt.eventually (move_near t).2).mono fun _ h => h x⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => map_smul _ _ _)

/-- The isomorphism of a fibre with those near it. -/
def moveEquiv (s : S.space) (t : L.near s) : L.fibre s ≃ₗ[ℝ] L.fibre t :=
  .ofBijective (L.move s t) (move_near t).1

/-- The flat form near `s` with a given value at `s`. -/
def extendForm (s : S.space) : Module.Dual ℝ (L.fibre s) →ₗ[ℝ] L.FlatForm (L.near s) where
  toFun l := ⟨fun t => l.comp (L.moveEquiv s t).symm.toLinearMap, fun t =>
    ((continuous_subtype_val.continuousAt.eventually (move_near t).2)).mono fun r h y => by
      obtain ⟨x, rfl⟩ := (L.moveEquiv s t).surjective y
      refine congrArg l ?_
      exact (L.moveEquiv s r).symm_apply_eq.2 (h x) |>.trans
        ((L.moveEquiv s t).symm_apply_apply x).symm⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {L}

theorem extendForm_extend {s : S.space} (t : L.near s) (l : Module.Dual ℝ (L.fibre s))
    (x : L.fibre s) : (L.extendForm s l).1 t ((L.extend s x).1 t) = l x :=
  congrArg l ((L.moveEquiv s t).symm_apply_apply x)

/-- Near every point a flat section extends a vector in the fibre over `s`. -/
theorem exists_restrict_eq_extend {s : S.space} (h : U ≤ L.near s) (e : L.FlatSection U)
    {t : S.space} (ht : t ∈ U) : ∃ (W : Opens S.space) (hW : W ≤ U), t ∈ W ∧
      ∃ x, e.restrict hW = (L.extend s x).restrict (hW.trans h) := by
  let x := (L.moveEquiv s ⟨t, h ht⟩).symm (e.1 ⟨t, ht⟩)
  obtain ⟨W, hW, hs, he⟩ := exists_opens (FlatSection.eventually_eq (s := ⟨t, ht⟩) (e := e)
    (e' := (L.extend s x).restrict h) ((L.moveEquiv s ⟨t, h ht⟩).apply_symm_apply _).symm)
  exact ⟨W, hW, hs, x, Subtype.ext (funext he)⟩

/-- Near every point a flat form extends a form on the fibre over `s`. -/
theorem exists_restrict_eq_extendForm {s : S.space} (h : U ≤ L.near s) (l : L.FlatForm U)
    {t : S.space} (ht : t ∈ U) : ∃ (W : Opens S.space) (hW : W ≤ U), t ∈ W ∧
      ∃ m, l.restrict hW = (L.extendForm s m).restrict (hW.trans h) := by
  let m := (l.1 ⟨t, ht⟩).comp (L.moveEquiv s ⟨t, h ht⟩).toLinearMap
  obtain ⟨W, hW, hs, he⟩ := exists_opens (FlatForm.eventually_eq (s := ⟨t, ht⟩) (l := l)
    (l' := (L.extendForm s m).restrict h) (LinearMap.ext fun y =>
      congrArg (l.1 ⟨t, ht⟩) ((L.moveEquiv s ⟨t, h ht⟩).apply_symm_apply y).symm))
  exact ⟨W, hW, hs, m, Subtype.ext (funext he)⟩

end LocalSystem

end FurtherNotions

end
