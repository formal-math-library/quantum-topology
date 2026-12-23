/-
Elements of a group up to common powers, and the classes with a large stabiliser.
-/
import Mathlib.Algebra.Group.Conj
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Fibre classes

Two elements of a group are in one class when they have a common power with exponents different from
`0`.  The group acts on the classes by conjugation.  A fibre class is a class, not that of the
identity, whose stabiliser is large: it contains squares whose commutators do not commute.  The
regular and the exceptional fibres of a Seifert piece of a three-manifold form one class, and the
stabiliser is the fundamental group of the piece.  No piece is needed to state this, so the Seifert
pieces of a closed three-manifold can be read from its fundamental group.

## Main definitions

* `UniversalPairing.PowerClass`: the classes, with the action by conjugation.
* `UniversalPairing.PowerClass.Meets`: classes with a member in a subgroup.
* `UniversalPairing.IsLarge`: large subgroups.
* `UniversalPairing.IsFibreClass`: the fibre classes.
* `UniversalPairing.FibreClass`: their set, with the action.

## Main results

* `UniversalPairing.PowerClass.mk_zpow`: a power is in the class of the element.
* `UniversalPairing.isFibreClass_map_equiv_iff`: isomorphisms match the fibre classes.
-/

open MulAction Function
open scoped commutatorElement

namespace UniversalPairing

variable (G : Type*) {H : Type*} [Group G] [Group H]

/-- Elements with a common power. -/
def powerSetoid : Setoid G where
  r h k := ∃ m n : ℤ, m ≠ 0 ∧ n ≠ 0 ∧ h ^ m = k ^ n
  iseqv :=
    { refl := fun h => ⟨1, 1, one_ne_zero, one_ne_zero, rfl⟩
      symm := fun ⟨m, n, hm, hn, e⟩ => ⟨n, m, hn, hm, e.symm⟩
      trans := fun {h k l} ⟨m, n, hm, hn, e⟩ ⟨p, q, hp, hq, e'⟩ =>
        ⟨m * p, q * n, mul_ne_zero hm hp, mul_ne_zero hq hn, by
          rw [zpow_mul, e, ← zpow_mul, mul_comm, zpow_mul, e', ← zpow_mul]⟩ }

/-- **The elements of a group up to common powers.** -/
def PowerClass : Type _ := Quotient (powerSetoid G)

variable {G}

namespace PowerClass

/-- The class of an element. -/
def mk (h : G) : PowerClass G := Quotient.mk _ h

theorem mk_surjective : Surjective (mk : G → PowerClass G) := Quotient.mk_surjective

theorem mk_eq_mk {h k : G} : mk h = mk k ↔ ∃ m n : ℤ, m ≠ 0 ∧ n ≠ 0 ∧ h ^ m = k ^ n :=
  Quotient.eq

/-- A power with exponent different from `0` is in the class of the element. -/
@[simp]
theorem mk_zpow (h : G) {m : ℤ} (hm : m ≠ 0) : mk (h ^ m) = mk h :=
  mk_eq_mk.2 ⟨1, m, one_ne_zero, hm, zpow_one _⟩

/-- The elements of finite order are in the class of the identity. -/
theorem mk_eq_mk_one {h : G} : mk h = mk 1 ↔ ∃ m : ℤ, m ≠ 0 ∧ h ^ m = 1 := by
  rw [mk_eq_mk]
  constructor
  · rintro ⟨m, n, hm, -, e⟩
    exact ⟨m, hm, e.trans (one_zpow n)⟩
  · rintro ⟨m, hm, e⟩
    exact ⟨m, 1, hm, one_ne_zero, e.trans (one_zpow 1).symm⟩

/-- The map of classes of a homomorphism. -/
def map (f : H →* G) : PowerClass H → PowerClass G :=
  Quotient.map f fun _ _ ⟨m, n, hm, hn, e⟩ =>
    ⟨m, n, hm, hn, by rw [← map_zpow, e, map_zpow]⟩

@[simp]
theorem map_mk (f : H →* G) (h : H) : map f (mk h) = mk (f h) := rfl

/-- An injective homomorphism is injective on classes. -/
theorem map_injective {f : H →* G} (hf : Injective f) : Injective (map f) := fun c d e => by
  obtain ⟨h, rfl⟩ := mk_surjective c
  obtain ⟨k, rfl⟩ := mk_surjective d
  obtain ⟨m, n, hm, hn, e⟩ := mk_eq_mk.1 e
  exact mk_eq_mk.2 ⟨m, n, hm, hn, hf (by rw [map_zpow, e, map_zpow])⟩

/-- The action by conjugation. -/
instance : MulAction G (PowerClass G) where
  smul g := map (MulAut.conj g).toMonoidHom
  one_smul c := by
    obtain ⟨h, rfl⟩ := mk_surjective c
    exact congrArg mk (by simp)
  mul_smul g k c := by
    obtain ⟨h, rfl⟩ := mk_surjective c
    exact congrArg mk (by simp)

@[simp]
theorem smul_mk (g h : G) : g • mk h = mk (g * h * g⁻¹) := rfl

/-- Homomorphisms respect the actions. -/
theorem map_smul (f : H →* G) (g : H) (c : PowerClass H) : map f (g • c) = f g • map f c := by
  obtain ⟨h, rfl⟩ := mk_surjective c
  simp

/-- A class meets a subgroup when it has a member there. -/
def Meets (c : PowerClass G) (K : Subgroup G) : Prop := ∃ h ∈ K, mk h = c

theorem meets_mk {h : G} {K : Subgroup G} : (mk h).Meets K ↔ ∃ m : ℤ, m ≠ 0 ∧ h ^ m ∈ K := by
  constructor
  · rintro ⟨k, hk, e⟩
    obtain ⟨m, n, hm, hn, e⟩ := mk_eq_mk.1 e
    exact ⟨n, hn, e ▸ K.zpow_mem hk m⟩
  · rintro ⟨m, hm, h'⟩
    exact ⟨_, h', mk_zpow h hm⟩

/-- A class that meets two subgroups has a common member in both. -/
theorem Meets.exists_mem_inf {c : PowerClass G} {K L : Subgroup G} (hK : c.Meets K)
    (hL : c.Meets L) : c.Meets (K ⊓ L) := by
  obtain ⟨h, hh, rfl⟩ := hK
  obtain ⟨m, hm, h'⟩ := meets_mk.1 hL
  exact ⟨_, ⟨K.zpow_mem hh m, h'⟩, mk_zpow h hm⟩

/-- The classes that meet the range of a homomorphism are the images of classes. -/
theorem meets_range {f : H →* G} {c : PowerClass G} : c.Meets f.range ↔ ∃ d, map f d = c := by
  constructor
  · rintro ⟨_, ⟨h, rfl⟩, rfl⟩
    exact ⟨mk h, rfl⟩
  · rintro ⟨d, rfl⟩
    obtain ⟨h, rfl⟩ := mk_surjective d
    exact ⟨_, ⟨h, rfl⟩, rfl⟩

/-- A class meets the stabiliser of a point when its translate meets that of the translate. -/
theorem meets_stabilizer_smul {V : Type*} [MulAction G V] {c : PowerClass G} {v : V} (g : G) :
    (g • c).Meets (stabilizer G (g • v)) ↔ c.Meets (stabilizer G v) := by
  obtain ⟨h, rfl⟩ := mk_surjective c
  rw [smul_mk, meets_mk, meets_mk]
  simp only [conj_zpow, mem_stabilizer_iff, mul_smul, inv_smul_smul, smul_left_cancel_iff]

/-- An element fixes its class. -/
theorem mem_stabilizer_self (h : G) : h ∈ stabilizer G (mk h) := by simp

/-- An element fixes a class when it conjugates a power of a member to another power. -/
theorem mem_stabilizer_mk {g h : G} :
    g ∈ stabilizer G (mk h) ↔ ∃ m n : ℤ, m ≠ 0 ∧ n ≠ 0 ∧ g * h ^ m * g⁻¹ = h ^ n := by
  rw [mem_stabilizer_iff, smul_mk, mk_eq_mk]
  simp only [conj_zpow]

end PowerClass

/-- **A large subgroup** contains squares whose commutators do not commute. -/
def IsLarge (K : Subgroup G) : Prop :=
  ∃ a ∈ K, ∃ b ∈ K, ∃ c ∈ K, ∃ d ∈ K, ¬ Commute ⁅a ^ 2, b ^ 2⁆ ⁅c ^ 2, d ^ 2⁆

/-- Larger subgroups are large. -/
theorem IsLarge.mono {K L : Subgroup G} (hK : IsLarge K) (h : K ≤ L) : IsLarge L := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, e⟩ := hK
  exact ⟨a, h ha, b, h hb, c, h hc, d, h hd, e⟩

/-- An injective homomorphism carries a subgroup to a large one exactly when it is large. -/
theorem isLarge_map_iff {f : H →* G} (hf : Injective f) {K : Subgroup H} :
    IsLarge (K.map f) ↔ IsLarge K := by
  have key : ∀ a b c d : H, Commute ⁅f a ^ 2, f b ^ 2⁆ ⁅f c ^ 2, f d ^ 2⁆ ↔
      Commute ⁅a ^ 2, b ^ 2⁆ ⁅c ^ 2, d ^ 2⁆ := fun a b c d => by
    simp only [← map_pow, ← map_commutatorElement, commute_iff_eq, ← map_mul, hf.eq_iff]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, _, ⟨c, hc, rfl⟩, _, ⟨d, hd, rfl⟩, e⟩
    exact ⟨a, ha, b, hb, c, hc, d, hd, (key a b c d).not.1 e⟩
  · rintro ⟨a, ha, b, hb, c, hc, d, hd, e⟩
    exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, _, ⟨c, hc, rfl⟩, _, ⟨d, hd, rfl⟩,
      (key a b c d).not.2 e⟩

/-- A large subgroup contains two squares that do not commute. -/
theorem IsLarge.exists_not_commute {K : Subgroup G} (hK : IsLarge K) :
    ∃ a ∈ K, ∃ b ∈ K, ¬ Commute (a * a) (b * b) := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, e⟩ := hK
  refine ⟨a, ha, b, hb, fun h => e ?_⟩
  rw [← pow_two, ← pow_two] at h
  rw [commutatorElement_eq_one_iff_commute.2 h]
  exact Commute.one_left _

/-- **A fibre class**: not the class of the identity, and with a large stabiliser. -/
structure IsFibreClass (c : PowerClass G) : Prop where
  /-- The members have infinite order. -/
  ne_one : c ≠ .mk 1
  /-- The stabiliser is large. -/
  isLarge : IsLarge (stabilizer G c)

/-- The action keeps fibre classes. -/
theorem IsFibreClass.smul {c : PowerClass G} (hc : IsFibreClass c) (g : G) :
    IsFibreClass (g • c) where
  ne_one h := hc.ne_one (by rw [← inv_smul_smul g c, h]; simp)
  isLarge := by
    rw [stabilizer_smul_eq_stabilizer_map_conj]
    exact (isLarge_map_iff (MulAut.conj g).injective).2 hc.isLarge

variable (G) in
/-- **The set of fibre classes.** -/
def FibreClass : Type _ := {c : PowerClass G // IsFibreClass c}

/-- The action by conjugation. -/
instance : MulAction G (FibreClass G) where
  smul g c := ⟨g • c.1, c.2.smul g⟩
  one_smul c := Subtype.ext (one_smul G c.1)
  mul_smul g k c := Subtype.ext (mul_smul g k c.1)

@[simp]
theorem FibreClass.coe_smul (g : G) (c : FibreClass G) : (g • c).1 = g • c.1 := rfl

/-- The stabiliser of the image of a class under an isomorphism. -/
theorem PowerClass.stabilizer_map_equiv (e : H ≃* G) (c : PowerClass H) :
    stabilizer G (map e.toMonoidHom c) = (stabilizer H c).map e.toMonoidHom := by
  ext g
  obtain ⟨k, rfl⟩ := e.surjective g
  have h := map_smul e.toMonoidHom k c
  constructor
  · intro hk
    exact ⟨k, map_injective e.injective (h.trans hk), rfl⟩
  · rintro ⟨k', hk', e'⟩
    obtain rfl := e.injective e'
    exact h.symm.trans (congrArg (map e.toMonoidHom) hk')

/-- **Isomorphisms match the fibre classes.** -/
theorem isFibreClass_map_equiv_iff (e : H ≃* G) {c : PowerClass H} :
    IsFibreClass (c.map e.toMonoidHom) ↔ IsFibreClass c := by
  have h1 : c.map e.toMonoidHom = .mk 1 ↔ c = .mk 1 := by
    rw [← (PowerClass.map_injective (f := e.toMonoidHom) e.injective).eq_iff (b := .mk 1)]
    simp
  constructor
  · rintro ⟨h, h'⟩
    rw [PowerClass.stabilizer_map_equiv, isLarge_map_iff (f := e.toMonoidHom) e.injective] at h'
    exact ⟨h1.not.1 h, h'⟩
  · rintro ⟨h, h'⟩
    refine ⟨h1.not.2 h, ?_⟩
    rw [PowerClass.stabilizer_map_equiv]
    exact (isLarge_map_iff (f := e.toMonoidHom) e.injective).2 h'

end UniversalPairing
