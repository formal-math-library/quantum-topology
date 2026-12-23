import Mathlib.GroupTheory.Coxeter.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Int.Order.Units
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-!
# Doubling finite sets of chambers of a right-angled Coxeter group

Let `D` be a graph on `S`, so that two generators of the right-angled Coxeter group commute when
they are adjacent. A chamber system is a finite set with a transitive-enough action of the group
and a position in the group of each point, such that every generator that moves a point multiplies
its position. It can be doubled along the fixed points of a generator `c` that lie on one wall.
The doubling is the reduction modulo two of an extension by the integers, which is the reason why
the resulting chain of stabilisers descends slowly enough for the RFRS condition.

## Main definitions

* `SimpleGraph.coxeterMatrix`: the Coxeter matrix of the right-angled Coxeter group of a graph.
* `SimpleGraph.ChamberSystem`: finite chamber systems with positions.
* `SimpleGraph.ChamberSystem.double`: doubling along a wall.
-/

universe u

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

namespace SimpleGraph

variable {S : Type u} (D : SimpleGraph S)

open Classical in
/-- The Coxeter matrix with entry two at adjacent vertices and infinity, written zero, at distinct
vertices that are not adjacent. -/
noncomputable def coxeterMatrix : CoxeterMatrix S where
  M := Matrix.of fun s t => if s = t then 1 else if D.Adj s t then 2 else 0
  isSymm := Matrix.IsSymm.ext fun s t => by
    simp only [Matrix.of_apply, eq_comm (a := t) (b := s), D.adj_comm t s]
  diagonal s := by simp
  off_diagonal s t h := by
    simp only [Matrix.of_apply, if_neg h]
    split <;> decide

/-- Commuting involutions satisfy the relations of a right-angled Coxeter group. -/
theorem isLiftable_coxeterMatrix {G : Type*} [Monoid G] {f : S → G} (h₂ : ∀ s, f s * f s = 1)
    (hc : ∀ s t, D.Adj s t → Commute (f s) (f t)) : D.coxeterMatrix.IsLiftable f := by
  classical
  intro s t
  change (f s * f t) ^ (if s = t then 1 else if D.Adj s t then 2 else 0) = 1
  split_ifs with hst hadj
  · rw [pow_one, hst, h₂]
  · rw [(hc s t hadj).mul_pow, sq, sq, h₂, h₂, one_mul]
  · exact pow_zero _

/-- The homomorphism from a right-angled Coxeter group given by commuting involutions. -/
noncomputable def coxeterLift {G : Type*} [Monoid G] (f : S → G) (h₂ : ∀ s, f s * f s = 1)
    (hc : ∀ s t, D.Adj s t → Commute (f s) (f t)) : D.coxeterMatrix.Group →* G :=
  D.coxeterMatrix.toCoxeterSystem.lift ⟨f, D.isLiftable_coxeterMatrix h₂ hc⟩

@[simp] theorem coxeterLift_simple {G : Type*} [Monoid G] (f : S → G) (h₂ : ∀ s, f s * f s = 1)
    (hc : ∀ s t, D.Adj s t → Commute (f s) (f t)) (s : S) :
    D.coxeterLift f h₂ hc (D.coxeterMatrix.toCoxeterSystem.simple s) = f s :=
  D.coxeterMatrix.toCoxeterSystem.lift_apply_simple _ s

/-- Generators at adjacent vertices commute. -/
theorem commute_simple {s t : S} (h : D.Adj s t) :
    Commute (D.coxeterMatrix.toCoxeterSystem.simple s)
      (D.coxeterMatrix.toCoxeterSystem.simple t) := by
  classical
  set cs := D.coxeterMatrix.toCoxeterSystem
  have e := cs.simple_mul_simple_pow s t
  have hm : D.coxeterMatrix s t = 2 := by
    change (if s = t then 1 else if D.Adj s t then 2 else 0) = 2
    rw [if_neg h.ne, if_pos h]
  rw [hm, sq] at e
  have := eq_inv_of_mul_eq_one_left e
  rwa [mul_inv_rev, cs.inv_simple, cs.inv_simple] at this

/-- The Coxeter system of the right-angled Coxeter group. -/
noncomputable abbrev cox : CoxeterSystem D.coxeterMatrix D.coxeterMatrix.Group :=
  D.coxeterMatrix.toCoxeterSystem

variable {Col : Type*} (θ : S → Col)

open Classical in
/-- The sign character of a colour: the generators of that colour go to `-1`, the others to `1`. -/
noncomputable def colourSign (k : Col) : D.coxeterMatrix.Group →* ℤˣ :=
  D.coxeterLift (fun s => if θ s = k then -1 else 1) (fun _ => Int.units_mul_self _)
    fun _ _ _ => Commute.all _ _

/-- The subgroup of the elements with even count of every colour. -/
noncomputable def evenSubgroup : Subgroup D.coxeterMatrix.Group :=
  (MonoidHom.mk' (fun w k => D.colourSign θ k w) fun a b => funext fun _ => map_mul _ a b).ker

theorem mem_evenSubgroup {w : D.coxeterMatrix.Group} :
    w ∈ D.evenSubgroup θ ↔ ∀ k, D.colourSign θ k w = 1 :=
  ⟨fun h k => congrFun h k, fun h => funext h⟩

instance [Finite Col] : (D.evenSubgroup θ).FiniteIndex := by
  unfold evenSubgroup; infer_instance

instance : (D.evenSubgroup θ).Normal := by
  unfold evenSubgroup; infer_instance

/-- A finite set of chambers: an action of the right-angled Coxeter group and a position of each
point, which a generator that moves the point multiplies from the left. -/
structure ChamberSystem where
  /-- The points. -/
  carrier : Type u
  [finite : Finite carrier]
  /-- The action. -/
  act : D.coxeterMatrix.Group →* Equiv.Perm carrier
  /-- The base point. -/
  base : carrier
  /-- The position of a point. -/
  pos : carrier → D.coxeterMatrix.Group
  pos_base : pos base = 1
  pos_act : ∀ q s, act (D.coxeterMatrix.toCoxeterSystem.simple s) q ≠ q →
    pos (act (D.coxeterMatrix.toCoxeterSystem.simple s) q) =
      D.coxeterMatrix.toCoxeterSystem.simple s * pos q

/-- A chamber system has finitely many points. -/
instance (P : D.ChamberSystem) : Finite P.carrier := P.finite

namespace ChamberSystem

variable {D}

/-- The chamber system with a single point. -/
noncomputable def trivial : D.ChamberSystem where
  carrier := PUnit
  act := 1
  base := PUnit.unit
  pos _ := 1
  pos_base := rfl
  pos_act _ _ h := absurd rfl h

variable (P : D.ChamberSystem)

/-- The stabiliser of the base point. -/
def stab : Subgroup D.coxeterMatrix.Group where
  carrier := {w | P.act w P.base = P.base}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul, Equiv.Perm.mul_apply] at ha hb ⊢
    rw [hb, ha]
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq, map_inv, Equiv.Perm.inv_eq_iff_eq] at ha ⊢
    exact ha.symm

theorem mem_stab {w : D.coxeterMatrix.Group} : w ∈ P.stab ↔ P.act w P.base = P.base := Iff.rfl

instance finiteIndex_stab : P.stab.FiniteIndex := by
  have : Finite (D.coxeterMatrix.Group ⧸ P.stab) := by
    refine Finite.of_injective (Quotient.lift (fun w => P.act w P.base) fun a b h => ?_) ?_
    · replace h := QuotientGroup.leftRel_apply.1 h
      rw [mem_stab, map_mul, Equiv.Perm.mul_apply, map_inv,
        Equiv.Perm.inv_eq_iff_eq] at h
      exact h.symm
    · rintro ⟨a⟩ ⟨b⟩ h
      refine QuotientGroup.eq.2 ?_
      change P.act a P.base = P.act b P.base at h
      rw [mem_stab, map_mul, Equiv.Perm.mul_apply, ← h, map_inv, Equiv.Perm.inv_eq_iff_eq]
  exact Subgroup.finiteIndex_of_finite_quotient

theorem stab_trivial : (trivial : D.ChamberSystem).stab = ⊤ := top_unique fun _ _ => rfl

@[simp] theorem act_act (s : S) (q : P.carrier) :
    P.act (D.cox.simple s) (P.act (D.cox.simple s) q) = q := by
  rw [← Equiv.Perm.mul_apply, ← map_mul, CoxeterSystem.simple_mul_simple_self, map_one]
  rfl

/-- The path of a word from the base point never rests. -/
def Free : List S → Prop
  | [] => True
  | s :: ω => Free ω ∧ P.act (D.cox.wordProd (s :: ω)) P.base ≠ P.act (D.cox.wordProd ω) P.base

theorem pos_of_free : ∀ {ω : List S}, P.Free ω →
    P.pos (P.act (D.cox.wordProd ω) P.base) = D.cox.wordProd ω
  | [], _ => by simp [P.pos_base]
  | s :: ω, ⟨h, hs⟩ => by
    rw [CoxeterSystem.wordProd_cons, map_mul, Equiv.Perm.mul_apply] at hs ⊢
    rw [P.pos_act _ _ hs, pos_of_free h]

/-- An element represented by a word whose path never rests moves the base point. -/
theorem not_mem_stab {ω : List S} (h : P.Free ω) (hne : D.cox.wordProd ω ≠ 1) :
    D.cox.wordProd ω ∉ P.stab := fun hm =>
  hne (by rw [← P.pos_of_free h, (P.mem_stab.1 hm), P.pos_base])

section Double

/-- The fixed points of the generator `c` on the wall with reflection `r`. -/
def wall (c : S) (r : D.coxeterMatrix.Group) : Set P.carrier :=
  {q | P.act (D.cox.simple c) q = q ∧ (P.pos q)⁻¹ * D.cox.simple c * P.pos q = r}

variable {c : S} {r : D.coxeterMatrix.Group}

theorem act_self_mem_wall {q : P.carrier} :
    P.act (D.cox.simple c) q ∈ P.wall c r ↔ q ∈ P.wall c r := by
  constructor <;> intro h
  · have e := h.1
    rw [act_act] at e
    rwa [← e] at h
  · rwa [h.1]

theorem act_mem_wall {t : S} (htc : D.Adj t c) {q : P.carrier} :
    P.act (D.cox.simple t) q ∈ P.wall c r ↔ q ∈ P.wall c r := by
  suffices H : ∀ q, q ∈ P.wall c r → P.act (D.cox.simple t) q ∈ P.wall c r from
    ⟨fun h => P.act_act t q ▸ H _ h, H q⟩
  intro q hq
  by_cases e : P.act (D.cox.simple t) q = q
  · rwa [e]
  have hcomm := D.commute_simple htc
  refine ⟨?_, ?_⟩
  · rw [← Equiv.Perm.mul_apply, ← map_mul, ← hcomm.eq, map_mul, Equiv.Perm.mul_apply, hq.1]
  · rw [P.pos_act _ _ e, ← hq.2, mul_inv_rev, CoxeterSystem.inv_simple, mul_assoc (P.pos q)⁻¹,
      hcomm.eq, mul_assoc (P.pos q)⁻¹, mul_assoc (D.cox.simple c),
      ← mul_assoc (D.cox.simple t) (D.cox.simple t),
      CoxeterSystem.simple_mul_simple_self, one_mul, mul_assoc]

variable {A : Type*} [AddCommGroup A]

open Classical in
/-- One generator in the extension along a wall: the colour of `c` changes the sign, and `c` adds
`a` on the wall. -/
noncomputable def extStep (c : S) (r : D.coxeterMatrix.Group) (a : A) (s : S)
    (p : P.carrier × A) : P.carrier × A :=
  (P.act (D.cox.simple s) p.1,
    if θ s = θ c then -p.2 + (if s = c ∧ p.1 ∈ P.wall c r then a else 0) else p.2)

theorem extStep_extStep (a : A) (s : S) (p : P.carrier × A) :
    P.extStep θ c r a s (P.extStep θ c r a s p) = p := by
  obtain ⟨q, m⟩ := p
  have hw : (s = c ∧ P.act (D.cox.simple s) q ∈ P.wall c r) ↔ (s = c ∧ q ∈ P.wall c r) :=
    and_congr_right fun h => h ▸ P.act_self_mem_wall
  by_cases h : s = c ∧ q ∈ P.wall c r
  · obtain ⟨rfl, h⟩ := h
    simp [extStep, h, P.act_self_mem_wall]
  · by_cases hs : θ s = θ c <;> simp [extStep, hs, h, mt hw.1 h]

variable (hθ : ∀ s t, D.Adj s t → θ s ≠ θ t)
include hθ

theorem extStep_comm (a : A) {s t : S} (h : D.Adj s t) (p : P.carrier × A) :
    P.extStep θ c r a s (P.extStep θ c r a t p) = P.extStep θ c r a t (P.extStep θ c r a s p) := by
  obtain ⟨q, m⟩ := p
  simp only [extStep, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · rw [← Equiv.Perm.mul_apply, ← map_mul, (D.commute_simple h).eq, map_mul,
      Equiv.Perm.mul_apply]
  have := hθ s t h
  by_cases hs : θ s = θ c
  · have ht : θ t ≠ θ c := fun ht => this (hs.trans ht.symm)
    by_cases hsc : s = c
    · subst hsc
      by_cases hw : q ∈ P.wall s r <;> simp [ht, hw, P.act_mem_wall h.symm]
    · simp [hs, ht, hsc]
  · by_cases ht : θ t = θ c
    · by_cases htc : t = c
      · subst htc
        by_cases hw : q ∈ P.wall t r <;> simp [hs, hw, P.act_mem_wall h]
      · simp [hs, ht, htc]
    · simp [hs, ht]

/-- The extension along a wall, as an action of the whole group. -/
noncomputable def ext (c : S) (r : D.coxeterMatrix.Group) (a : A) :
    D.coxeterMatrix.Group →* Equiv.Perm (P.carrier × A) :=
  D.coxeterLift (fun s => Function.Involutive.toPerm _ (P.extStep_extStep θ (c := c) (r := r) a s))
    (fun s => Equiv.ext (P.extStep_extStep θ a s))
    fun _ _ h => Equiv.ext (P.extStep_comm θ hθ a h)

theorem ext_simple (a : A) (s : S) (p : P.carrier × A) :
    P.ext θ hθ c r a (D.cox.simple s) p = P.extStep θ c r a s p := by
  unfold ext; erw [coxeterLift_simple]; rfl

/-- The extension lies over the action. -/
theorem ext_fst (a : A) (w : D.coxeterMatrix.Group) :
    ∀ p, (P.ext θ hθ c r a w p).1 = P.act w p.1 := by
  induction w using D.coxeterMatrix.toCoxeterSystem.simple_induction_left with
  | one => intro p; simp
  | mul_simple_left w s ih =>
    intro p
    simp only [map_mul, Equiv.Perm.mul_apply, ext_simple, extStep, ih]

/-- Homomorphisms of the coefficients commute with the extensions. -/
theorem ext_map {B : Type*} [AddCommGroup B] (f : A →+ B) (a : A) (w : D.coxeterMatrix.Group) :
    ∀ p, P.ext θ hθ c r (f a) w (p.1, f p.2) =
      ((P.ext θ hθ c r a w p).1, f (P.ext θ hθ c r a w p).2) := by
  induction w using D.coxeterMatrix.toCoxeterSystem.simple_induction_left with
  | one => intro p; simp
  | mul_simple_left w s ih =>
    intro p
    simp only [map_mul, Equiv.Perm.mul_apply, ext_simple, ih]
    simp only [extStep, Prod.mk.injEq, true_and]
    split_ifs <;> simp

/-- Above each point an element acts by its sign followed by a translation. -/
theorem exists_ext_eq (a : A) (w : D.coxeterMatrix.Group) : ∀ q : P.carrier, ∃ τ : A, ∀ m,
    (P.ext θ hθ c r a w (q, m)).2 = (D.colourSign θ (θ c) w : ℤ) • m + τ := by
  induction w using D.coxeterMatrix.toCoxeterSystem.simple_induction_left with
  | one => intro q; exact ⟨0, fun m => by simp⟩
  | mul_simple_left w s ih =>
    intro q
    classical
    obtain ⟨τ, hτ⟩ := ih q
    simp only [map_mul, Equiv.Perm.mul_apply, ext_simple, extStep, hτ, ext_fst, colourSign,
      coxeterLift_simple]
    by_cases h₁ : θ s = θ c
    · by_cases h₂ : s = c ∧ P.act w q ∈ P.wall c r
      · exact ⟨-τ + a, fun m => by simp [h₂]; abel⟩
      · exact ⟨-τ, fun m => by simp [h₁, h₂]; abel⟩
    · exact ⟨τ, fun m => by simp [h₁]⟩

/-- The double of a chamber system along a wall. -/
noncomputable def double (c : S) (r : D.coxeterMatrix.Group) : D.ChamberSystem where
  carrier := P.carrier × ZMod 2
  act := P.ext θ hθ c r 1
  base := (P.base, 0)
  pos p := if p.2 = 0 then P.pos p.1 else P.pos p.1 * r
  pos_base := by simp [P.pos_base]
  pos_act := by
    classical
    rintro ⟨q, m⟩ s hne
    rw [ext_simple] at hne ⊢
    by_cases hw : s = c ∧ q ∈ P.wall c r
    · obtain ⟨rfl, hq⟩ := hw
      have e : P.extStep θ s r (1 : ZMod 2) s (q, m) = (q, m + 1) := by
        simpa [extStep, hq, ZMod.neg_eq_self_mod_two] using hq.1
      rw [e]
      have hr : D.cox.simple s * P.pos q = P.pos q * r := by rw [← hq.2]; group
      obtain rfl | rfl := (by decide : ∀ m : ZMod 2, m = 0 ∨ m = 1) m
      · simp only [zero_add, one_ne_zero, if_true, if_false, hr]
      · simp only [(by decide : (1 + 1 : ZMod 2) = 0), one_ne_zero, if_true, if_false]
        rw [← hr, ← mul_assoc, CoxeterSystem.simple_mul_simple_self, one_mul]
    · have e : P.extStep θ c r (1 : ZMod 2) s (q, m) = (P.act (D.cox.simple s) q, m) := by
        simp [extStep, hw, ZMod.neg_eq_self_mod_two]
      rw [e] at hne ⊢
      have hq : P.act (D.cox.simple s) q ≠ q := fun h => hne (by rw [h])
      simp only [P.pos_act _ _ hq]
      split_ifs <;> simp [mul_assoc]

variable (c r)

theorem double_stab_le : (P.double θ hθ c r).stab ≤ P.stab := fun w hw => by
  have := congrArg Prod.fst (((P.double θ hθ c r).mem_stab).1 hw)
  exact (P.ext_fst θ hθ (1 : ZMod 2) w (P.base, 0)).symm.trans this

/-- On the even part of the stabiliser, leaving the stabiliser of the double is detected by a real
character. -/
theorem mem_double_stab {H : Subgroup D.coxeterMatrix.Group}
    (hH : H ≤ D.evenSubgroup θ ⊓ P.stab) {x : H}
    (hx : ∀ χ : H →* Multiplicative ℝ, χ x = 1) :
    (x : D.coxeterMatrix.Group) ∈ (P.double θ hθ c r).stab := by
  have key : ∀ y : H, ∀ m : ℤ, P.ext θ hθ c r (1 : ℤ) y (P.base, m) =
      (P.base, m + (P.ext θ hθ c r (1 : ℤ) y (P.base, 0)).2) := by
    intro y m
    obtain ⟨τ, hτ⟩ := P.exists_ext_eq θ hθ (1 : ℤ) y P.base
    refine Prod.ext ((P.ext_fst θ hθ _ _ _).trans (hH y.2).2) ?_
    rw [hτ, hτ, (mem_evenSubgroup D θ).1 (hH y.2).1]
    simp
  let χ : H →* Multiplicative ℝ := MonoidHom.mk'
    (fun y => Multiplicative.ofAdd ((P.ext θ hθ c r (1 : ℤ) y (P.base, 0)).2 : ℝ)) fun a b => by
      rw [← ofAdd_add, ← Int.cast_add, Subgroup.coe_mul, map_mul, Equiv.Perm.mul_apply, key b 0,
        key a _]
      simp [add_comm]
  have h0 : (P.ext θ hθ c r (1 : ℤ) x (P.base, 0)).2 = 0 := by
    have := hx χ
    simpa [χ] using this
  rw [mem_stab]
  have := P.ext_map θ hθ (Int.castAddHom (ZMod 2)) (c := c) (r := r) 1 (x : _) (P.base, (0 : ℤ))
  rw [key x 0, h0] at this
  simp only [Int.coe_castAddHom, Int.cast_one, Int.cast_zero, zero_add] at this
  exact this

variable {c r}

/-- Doubling keeps the paths that never rest, and lifts them to the first sheet. -/
theorem free_double : ∀ {ω : List S}, P.Free ω →
    (P.double θ hθ c r).Free ω ∧
      (P.double θ hθ c r).act (D.cox.wordProd ω) (P.double θ hθ c r).base =
        (P.act (D.cox.wordProd ω) P.base, 0)
  | [], _ => ⟨True.intro, by simp [double]; rfl⟩
  | s :: ω, ⟨h, hs⟩ => by
    obtain ⟨hf, he⟩ := free_double h
    rw [CoxeterSystem.wordProd_cons, map_mul, Equiv.Perm.mul_apply] at hs
    have e : (P.double θ hθ c r).act (D.cox.wordProd (s :: ω)) (P.double θ hθ c r).base =
        (P.act (D.cox.wordProd (s :: ω)) P.base, 0) := by
      rw [CoxeterSystem.wordProd_cons, map_mul, map_mul, Equiv.Perm.mul_apply, he,
        Equiv.Perm.mul_apply]
      refine (P.ext_simple θ hθ (1 : ZMod 2) s _).trans ?_
      have : ¬ (s = c ∧ P.act (D.cox.wordProd ω) P.base ∈ P.wall c r) := by
        rintro ⟨rfl, hw⟩; exact hs hw.1
      simp [extStep, this]
    refine ⟨⟨hf, fun hh => ?_⟩, e⟩
    rw [e, he] at hh
    rw [CoxeterSystem.wordProd_cons, map_mul, Equiv.Perm.mul_apply] at hh
    exact hs (congrArg Prod.fst hh)

/-- Doubling along the first resting step of a path makes that step move. -/
theorem free_double_cons {ω : List S} (h : P.Free ω)
    (hs : P.act (D.cox.simple c) (P.act (D.cox.wordProd ω) P.base) =
      P.act (D.cox.wordProd ω) P.base) :
    (P.double θ hθ c
      ((P.pos (P.act (D.cox.wordProd ω) P.base))⁻¹ * D.cox.simple c *
        P.pos (P.act (D.cox.wordProd ω) P.base))).Free (c :: ω) := by
  set r := (P.pos (P.act (D.cox.wordProd ω) P.base))⁻¹ * D.cox.simple c *
    P.pos (P.act (D.cox.wordProd ω) P.base) with hr
  obtain ⟨hf, he⟩ := P.free_double θ hθ (c := c) (r := r) h
  refine ⟨hf, fun hh => ?_⟩
  rw [CoxeterSystem.wordProd_cons, map_mul, Equiv.Perm.mul_apply, he] at hh
  have hw : P.act (D.cox.wordProd ω) P.base ∈ P.wall c r := ⟨hs, hr.symm⟩
  have e := (P.ext_simple θ hθ (c := c) (r := r) (1 : ZMod 2) c
    (P.act (D.cox.wordProd ω) P.base, 0)).symm.trans hh
  simp [extStep, hw] at e

end Double

end ChamberSystem

end SimpleGraph
