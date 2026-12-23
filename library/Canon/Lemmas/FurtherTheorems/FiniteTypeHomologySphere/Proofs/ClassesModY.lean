/-
Lagrangian cobordisms modulo `Y_n`-equivalence.
-/
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.TensorFunctor
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.ClassAlgebra
import Canon.Lemmas.FurtherTheory.HomologyCylinders.NodeSplit.Descent
import Canon.Lemmas.FurtherTheorems.FiniteTypeHomologySphere.TensorCongruence
import Canon.Lemmas.FurtherNotions.Proofs.HomologyCylinderFiltration
import Canon.Lemmas.StatementNotions.RelativeCobordism.HalfTurn

/-!
# Lagrangian cobordisms modulo `Y_{n+1}`-equivalence

Composition and the tensor product pass to the classes of Lagrangian cobordisms modulo
`Y_{n+1}`-equivalence.  Modulo it the homology cylinders are invertible, and they form a group with
an N-series which ends at the step `n + 1`.

## Main definitions

* `FurtherTheorems.FiniteTypeHomologySphere.ClassMod n g f`: the classes.
* `FurtherTheorems.FiniteTypeHomologySphere.Near d`: `Y_d`-equivalence of classes.
* `FurtherTheorems.FiniteTypeHomologySphere.series n g d`: the invertible classes near the identity.

## Main results

* `FurtherTheorems.FiniteTypeHomologySphere.isUnit_of_near`.
* `FurtherTheorems.FiniteTypeHomologySphere.commutator_mem_series`.
-/

open FiniteTypeFoundations FiniteTypeFoundations.CylinderLie
open scoped commutatorElement

noncomputable section

namespace FurtherTheorems.FiniteTypeHomologySphere

variable {n g f h k l m : ℕ}

/-- `Y_{n+1}`-equivalence of Lagrangian classes. -/
def ySetoid (n g f : ℕ) : Setoid (LagrangianClass g f) where
  r a b := YkEquivalent (n + 1) a.1 b.1
  iseqv := ⟨fun _ => .refl _, .symm _ _, .trans _ _ _⟩

/-- The classes of Lagrangian cobordisms modulo `Y_{n+1}`-equivalence. -/
def ClassMod (n g f : ℕ) : Type 1 :=
  Quotient (ySetoid n g f)

namespace ClassMod

/-- The class of a Lagrangian cobordism. -/
def mk (n : ℕ) (a : LagrangianClass g f) : ClassMod n g f :=
  Quotient.mk (ySetoid n g f) a

theorem mk_eq_mk {a b : LagrangianClass g f} :
    mk n a = mk n b ↔ YkEquivalent (n + 1) a.1 b.1 :=
  Quotient.eq (r := ySetoid n g f)

theorem mk_surjective (x : ClassMod n g f) : ∃ a, mk n a = x :=
  Quotient.exists_rep x

/-- Composition, the first on top. -/
def comp (x : ClassMod n g h) (y : ClassMod n h f) : ClassMod n g f :=
  Quotient.map₂ (sa := ySetoid n g h) (sb := ySetoid n h f) (sc := ySetoid n g f)
    LagrangianClass.comp (fun _ _ ha _ _ hb => YkEquivalent.comp ha hb) x y

/-- The tensor product. -/
def tensor (x : ClassMod n g f) (y : ClassMod n h k) : ClassMod n (g + h) (f + k) :=
  Quotient.map₂ (sa := ySetoid n g f) (sb := ySetoid n h k) (sc := ySetoid n (g + h) (f + k))
    LagrangianClass.tensor (fun _ _ ha _ _ hb => ykEquivalent_tensor ha hb) x y

/-- The identity. -/
def id (n g : ℕ) : ClassMod n g g :=
  mk n (idClass g)

theorem comp_mk (a : LagrangianClass g h) (b : LagrangianClass h f) :
    comp (mk n a) (mk n b) = mk n (LagrangianClass.comp a b) := rfl

theorem tensor_mk (a : LagrangianClass g f) (b : LagrangianClass h k) :
    tensor (mk n a) (mk n b) = mk n (LagrangianClass.tensor a b) := rfl

theorem comp_assoc (x : ClassMod n g h) (y : ClassMod n h k) (z : ClassMod n k f) :
    comp (comp x y) z = comp x (comp y z) := by
  obtain ⟨a, rfl⟩ := mk_surjective x
  obtain ⟨b, rfl⟩ := mk_surjective y
  obtain ⟨c, rfl⟩ := mk_surjective z
  exact congrArg (mk n) (Subtype.ext (CobordismClass.comp_assoc a.1 b.1 c.1))

theorem id_comp (x : ClassMod n g f) : comp (id n g) x = x := by
  obtain ⟨a, rfl⟩ := mk_surjective x
  exact congrArg (mk n) (Subtype.ext (CobordismClass.identity_comp a.1))

theorem comp_id (x : ClassMod n g f) : comp x (id n f) = x := by
  obtain ⟨a, rfl⟩ := mk_surjective x
  exact congrArg (mk n) (Subtype.ext (CobordismClass.comp_identity a.1))

theorem comp_tensor (x : ClassMod n g m) (y : ClassMod n h l) (x' : ClassMod n m f)
    (y' : ClassMod n l k) :
    comp (tensor x y) (tensor x' y') = tensor (comp x x') (comp y y') := by
  obtain ⟨a, rfl⟩ := mk_surjective x
  obtain ⟨b, rfl⟩ := mk_surjective y
  obtain ⟨c, rfl⟩ := mk_surjective x'
  obtain ⟨d, rfl⟩ := mk_surjective y'
  exact congrArg (mk n) (LagrangianClass.comp_tensor a b c d)

theorem id_tensor_id (n g h : ℕ) : tensor (id n g) (id n h) = id n (g + h) :=
  congrArg (mk n) (Subtype.ext (CobordismClass.tensor_mk (Cobordism.isTensor_identity g h)))

theorem tensor_id_zero (x : ClassMod n g f) : tensor x (id n 0) = x := by
  obtain ⟨a, rfl⟩ := mk_surjective x
  exact congrArg (mk n) (Subtype.ext
    (StatementNotions.RelativeCobordism.tensor_identity_zero a.1))

/-- The classes of endomorphisms form a monoid, the first factor on top. -/
instance monoid (n g : ℕ) : Monoid (ClassMod n g g) where
  mul := comp
  one := id n g
  mul_assoc := comp_assoc
  one_mul := id_comp
  mul_one := comp_id

theorem mul_def (x y : ClassMod n g g) : x * y = comp x y := rfl

theorem one_def : (1 : ClassMod n g g) = id n g := rfl

end ClassMod

open ClassMod

/-- The index in the range from `1` to `n + 1` nearest to `d`. -/
def clip (n d : ℕ) : ℕ :=
  max 1 (min d (n + 1))

theorem one_le_clip (n d : ℕ) : 1 ≤ clip n d :=
  le_max_left _ _

theorem clip_le_succ (n d : ℕ) : clip n d ≤ n + 1 :=
  max_le n.succ_pos (min_le_right _ _)

theorem clip_le {d : ℕ} (n : ℕ) (hd : 1 ≤ d) : clip n d ≤ d :=
  max_le hd (min_le_left _ _)

theorem clip_mono (n : ℕ) {d e : ℕ} (h : d ≤ e) : clip n d ≤ clip n e :=
  max_le_max le_rfl (min_le_min h le_rfl)

/-- `Y_d`-equivalence of classes modulo `Y_{n+1}`-equivalence, for `d ≥ 1`; it is equality when
`d > n`. -/
def Near (d : ℕ) (x y : ClassMod n g f) : Prop :=
  Quotient.liftOn₂ (s₁ := ySetoid n g f) (s₂ := ySetoid n g f) x y
    (fun a b => YkEquivalent (clip n d) a.1 b.1) fun a b a' b' ha hb => propext <| by
      have ha' := FurtherTheory.HomologyCylinders.ykEquivalent_of_le (one_le_clip n d)
        (clip_le_succ n d) ha
      have hb' := FurtherTheory.HomologyCylinders.ykEquivalent_of_le (one_le_clip n d)
        (clip_le_succ n d) hb
      exact ⟨fun e => .trans _ _ _ (.symm _ _ ha') (.trans _ _ _ e hb'),
        fun e => .trans _ _ _ ha' (.trans _ _ _ e (.symm _ _ hb'))⟩

theorem near_mk {d : ℕ} {a b : LagrangianClass g f} :
    Near d (mk n a) (mk n b) ↔ YkEquivalent (clip n d) a.1 b.1 := Iff.rfl

namespace Near

variable {d e : ℕ} {x y z : ClassMod n g f}

/-- `Y_d`-equivalent classes are near. -/
theorem of_ykEquivalent (hd : 1 ≤ d) {a b : LagrangianClass g f} (h : YkEquivalent d a.1 b.1) :
    Near d (mk n a) (mk n b) :=
  FurtherTheory.HomologyCylinders.ykEquivalent_of_le (one_le_clip n d) (clip_le n hd) h

theorem refl (d : ℕ) (x : ClassMod n g f) : Near d x x := by
  obtain ⟨a, rfl⟩ := mk_surjective x
  exact Relation.EqvGen.refl _

theorem symm (h : Near d x y) : Near d y x := by
  obtain ⟨a, rfl⟩ := mk_surjective x
  obtain ⟨b, rfl⟩ := mk_surjective y
  exact Relation.EqvGen.symm _ _ h

theorem trans (h : Near d x y) (h' : Near d y z) : Near d x z := by
  obtain ⟨a, rfl⟩ := mk_surjective x
  obtain ⟨b, rfl⟩ := mk_surjective y
  obtain ⟨c, rfl⟩ := mk_surjective z
  exact Relation.EqvGen.trans _ _ _ h h'

theorem mono (h : Near d x y) (he : e ≤ d) : Near e x y := by
  obtain ⟨a, rfl⟩ := mk_surjective x
  obtain ⟨b, rfl⟩ := mk_surjective y
  exact FurtherTheory.HomologyCylinders.ykEquivalent_of_le (one_le_clip n e) (clip_mono n he) h

/-- In high degrees nearness is equality. -/
theorem eq (h : Near d x y) (hd : n + 1 ≤ d) : x = y := by
  obtain ⟨a, rfl⟩ := mk_surjective x
  obtain ⟨b, rfl⟩ := mk_surjective y
  rw [near_mk, show clip n d = n + 1 by unfold clip; omega] at h
  exact mk_eq_mk.2 h

theorem comp {x x' : ClassMod n g h} {y y' : ClassMod n h f} (hx : Near d x x')
    (hy : Near d y y') : Near d (comp x y) (comp x' y') := by
  obtain ⟨a, rfl⟩ := mk_surjective x
  obtain ⟨b, rfl⟩ := mk_surjective y
  obtain ⟨a', rfl⟩ := mk_surjective x'
  obtain ⟨b', rfl⟩ := mk_surjective y'
  exact YkEquivalent.comp hx hy

theorem tensor {x x' : ClassMod n g f} {y y' : ClassMod n h k} (hx : Near d x x')
    (hy : Near d y y') : Near d (tensor x y) (tensor x' y') := by
  obtain ⟨a, rfl⟩ := mk_surjective x
  obtain ⟨b, rfl⟩ := mk_surjective y
  obtain ⟨a', rfl⟩ := mk_surjective x'
  obtain ⟨b', rfl⟩ := mk_surjective y'
  exact ykEquivalent_tensor hx hy

end Near

/-- A class near the identity is that of a homology cylinder. -/
theorem exists_cylinder {d : ℕ} {a : LagrangianClass g g} (h : YkEquivalent d a.1 (idClass g).1) :
    ∃ x : Cylinder g, x.1 = a.1 ∧ YEquivalent d x 1 := by
  obtain ⟨M, hM⟩ : ∃ M, Quot.mk _ M = a.1 := a.1.exists_rep
  refine ⟨⟨a.1, M, hM, ?_⟩, rfl, h⟩
  exact YkEquivalent.isHomologyCylinder (.symm _ _ (hM ▸ h))
    (Cobordism.firstHomologyMap_identity_ends g)

/-- **Classes near the identity are invertible.** -/
theorem isUnit_of_near {d : ℕ} {x : ClassMod n g g} (h : Near d x 1) : IsUnit x := by
  obtain ⟨a, rfl⟩ := mk_surjective x
  obtain ⟨c, hc, -⟩ := exists_cylinder (near_mk.1 h)
  obtain ⟨c', h₁, h₂⟩ :=
    FurtherNotions.HomologyCylinderFiltration.exists_yEquivalent_mul_one ⟨n + 1, n.succ_pos⟩ c
  have e : lagClass c = a := Subtype.ext hc
  refine isUnit_iff_exists.2 ⟨mk n (lagClass c'), ?_, ?_⟩
  · rw [← e]
    exact mk_eq_mk.2 h₂
  · rw [← e]
    exact mk_eq_mk.2 h₁

/-- The invertible classes near the identity, in the degree `d`. -/
def series (n g d : ℕ) : Subgroup (ClassMod n g g)ˣ where
  carrier := {u | Near d (u : ClassMod n g g) 1}
  one_mem' := Near.refl d ((1 : (ClassMod n g g)ˣ) : ClassMod n g g)
  mul_mem' {u v} hu hv := by
    have h := Near.comp (n := n) hu hv
    exact h.trans (by rw [one_def, id_comp]; exact Near.refl d _)
  inv_mem' {u} hu := by
    have h := (Near.refl d ((u⁻¹ : (ClassMod n g g)ˣ) : ClassMod n g g)).comp hu
    rw [← mul_def, Units.inv_mul, one_def, comp_id] at h
    exact h.symm

theorem mem_series {d : ℕ} {u : (ClassMod n g g)ˣ} :
    u ∈ series n g d ↔ Near d (u : ClassMod n g g) 1 := Iff.rfl

theorem series_anti {i j : ℕ} (h : i ≤ j) : series n g j ≤ series n g i :=
  fun _ hu => Near.mono hu h

theorem series_succ_eq_bot (n g : ℕ) : series n g (n + 1) = ⊥ :=
  eq_bot_iff.2 fun _ hu => Subgroup.mem_bot.2 (Units.ext (Near.eq hu le_rfl))

/-- **The degrees of commutators add.** -/
theorem commutator_mem_series {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) {u v : (ClassMod n g g)ˣ}
    (hu : u ∈ series n g i) (hv : v ∈ series n g j) : ⁅u, v⁆ ∈ series n g (i + j) := by
  suffices h : Near (i + j) ((u * v : (ClassMod n g g)ˣ) : ClassMod n g g)
      ((v * u : (ClassMod n g g)ˣ) : ClassMod n g g) by
    have h' := h.comp (Near.refl (i + j) (((v * u)⁻¹ : (ClassMod n g g)ˣ) : ClassMod n g g))
    rw [← mul_def, ← mul_def, ← Units.val_mul, ← Units.val_mul, mul_inv_cancel] at h'
    rw [mem_series, commutatorElement_def]
    simpa [mul_assoc] using h'
  obtain ⟨a, ha⟩ := mk_surjective (u : ClassMod n g g)
  obtain ⟨b, hb⟩ := mk_surjective (v : ClassMod n g g)
  rw [mem_series, ← ha] at hu
  rw [mem_series, ← hb] at hv
  obtain ⟨x, hx, hx'⟩ := exists_cylinder (near_mk.1 hu)
  obtain ⟨y, hy, hy'⟩ := exists_cylinder (near_mk.1 hv)
  have h := FurtherNotions.HomologyCylinderFiltration.yEquivalent_mul_comm
    (i := ⟨clip n i, one_le_clip n i⟩) (j := ⟨clip n j, one_le_clip n j⟩) hx' hy'
  have ea : lagClass x = a := Subtype.ext hx
  have eb : lagClass y = b := Subtype.ext hy
  rw [Units.val_mul, Units.val_mul, ← ha, ← hb, ← ea, ← eb]
  exact FurtherTheory.HomologyCylinders.ykEquivalent_of_le (one_le_clip n _)
    (show clip n (i + j) ≤ clip n i + clip n j by unfold clip; omega) (.symm _ _ h)

end FurtherTheorems.FiniteTypeHomologySphere

end
