/-
The reduction of two forms that agree near a point.
-/
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Tactic.FieldSimp

/-!
# The reductions of two forms that agree near a point

Let `A` be a commutative algebra over a field `K`, with a map `ev : A → K` whose kernel is generated
by one element `t`, and let `L` and `P` be two `A`-subalgebras of an algebra. Suppose that every
element of one of them has a multiple in the other, by an element of `A` that `ev` does not send to
zero. Then a reduction of `L` modulo `t` gives one of `P`.

## Main definitions

* `FurtherNotions.FormReduction.near ev L`: the elements with such a multiple in `L`.

## Main results

* `FurtherNotions.FormReduction.exists_reduction`: the reduction of `P`.
* `FurtherNotions.FormReduction.surjective`: it is surjective.
* `FurtherNotions.FormReduction.apply_eq_zero_iff`: its kernel consists of the multiples of `t`.
-/

namespace FurtherNotions.FormReduction

variable {K A U B : Type*} [Field K] [CommRing A] [Algebra K A] [Ring U] [Algebra A U]
  {ev : A →ₐ[K] K}

/-- The elements with a multiple in a form, by a scalar that `ev` does not send to zero. -/
def near (ev : A →ₐ[K] K) (L : Subalgebra A U) : Subalgebra A U where
  carrier := {x | ∃ s : A, ev s ≠ 0 ∧ s • x ∈ L}
  mul_mem' := by
    rintro x y ⟨s, hs, hx⟩ ⟨r, hr, hy⟩
    refine ⟨s * r, by rw [map_mul]; exact mul_ne_zero hs hr, ?_⟩
    rw [← smul_mul_smul_comm]
    exact mul_mem hx hy
  add_mem' := by
    rintro x y ⟨s, hs, hx⟩ ⟨r, hr, hy⟩
    refine ⟨s * r, by rw [map_mul]; exact mul_ne_zero hs hr, ?_⟩
    rw [smul_add, mul_smul, mul_smul, smul_comm s]
    exact add_mem (L.smul_mem hx r) (L.smul_mem hy s)
  algebraMap_mem' a := ⟨1, by rw [map_one]; exact one_ne_zero, L.smul_mem (L.algebraMap_mem a) 1⟩

/-- A form lies in the algebra of the elements with a multiple in it. -/
theorem le_near (ev : A →ₐ[K] K) (L : Subalgebra A U) : L ≤ near ev L := fun x hx =>
  ⟨1, by rw [map_one]; exact one_ne_zero, L.smul_mem hx 1⟩

/-- A map that sends a form into the algebra of the elements near it preserves this algebra. -/
theorem map_mem_near {L : Subalgebra A U} (φ : U →ₐ[A] U) (h : ∀ x ∈ L, φ x ∈ near ev L) {x : U}
    (hx : x ∈ near ev L) : φ x ∈ near ev L := by
  obtain ⟨s, hs, hx⟩ := hx
  obtain ⟨r, hr, hr'⟩ := h _ hx
  refine ⟨r * s, by rw [map_mul]; exact mul_ne_zero hr hs, ?_⟩
  rwa [mul_smul, ← map_smul]

variable [Algebra K U] [IsScalarTower K A U] [Ring B] [Algebra K B] {L P : Subalgebra A U}
  {f : L →ₐ[K] B}

/-- **The reduction of `P`.** A reduction of `L` gives one of `P` if every element of `P` has a
multiple in `L` by an element that `ev` does not send to zero. -/
theorem exists_reduction (hf : ∀ (a : A) (x : L), f (a • x) = ev a • f x)
    (hP : P ≤ near ev L) :
    ∃ g : P →ₐ[K] B, ∀ (x : P) (s : A) (y : L), (y : U) = s • (x : U) → f y = ev s • g x := by
  choose s hs hsL using fun x : P => hP x.2
  let m : P → L := fun x => ⟨_, hsL x⟩
  have hm : ∀ x, (m x : U) = s x • (x : U) := fun _ => rfl
  let g : P → B := fun x => (ev (s x))⁻¹ • f (m x)
  have hg : ∀ x, ev (s x) • g x = f (m x) := fun x => smul_inv_smul₀ (hs x) _
  have key : ∀ (x : P) (a : A) (y : L), (y : U) = a • (x : U) → f y = ev a • g x := by
    intro x a y hy
    have h : s x • y = a • m x := Subtype.ext (by
      rw [Subalgebra.coe_smul, Subalgebra.coe_smul, hy, hm, smul_comm])
    have h' := congrArg f h
    rw [hf, hf, ← hg, smul_comm] at h'
    exact smul_right_injective B (hs x) h'
  have uniq : ∀ (x : P) (b : B) (a : A) (y : L), ev a ≠ 0 → (y : U) = a • (x : U) →
      f y = ev a • b → g x = b := fun x b a y ha hy hb =>
    smul_right_injective B ha ((key x a y hy).symm.trans hb)
  have hne : ∀ x y, ev (s x * s y) ≠ 0 := fun x y => by
    rw [map_mul]
    exact mul_ne_zero (hs x) (hs y)
  refine ⟨AlgHom.ofLinearMap
    { toFun := g
      map_add' := fun x y => uniq _ _ (s x * s y) (s y • m x + s x • m y) (hne x y) ?_ ?_
      map_smul' := fun c x => uniq _ _ (s x) (c • m x) (hs x) ?_ ?_ }
    (uniq _ _ 1 1 ?_ ?_ ?_)
    fun x y => uniq _ _ (s x * s y) (m x * m y) (hne x y) ?_ ?_, key⟩
  · rw [Subalgebra.coe_add, Subalgebra.coe_smul, Subalgebra.coe_smul, hm, hm, Subalgebra.coe_add,
      smul_add, smul_smul, smul_smul, mul_comm (s y)]
  · rw [map_add, hf, hf, ← hg x, ← hg y, map_mul, smul_add, mul_smul, mul_smul,
      smul_comm (ev (s y))]
  · rw [Subalgebra.coe_smul, Subalgebra.coe_smul, hm, smul_comm]
  · rw [map_smul, ← hg, smul_comm]
    rfl
  · rw [map_one]
    exact one_ne_zero
  · rw [one_smul]
    rfl
  · rw [map_one, map_one, one_smul]
  · rw [Subalgebra.coe_mul, hm, hm, smul_mul_smul_comm]
    rfl
  · rw [map_mul, map_mul, ← hg, ← hg, smul_mul_smul_comm]
    rfl

variable {g : P →ₐ[K] B}

/-- The reduction of `P` is surjective. -/
theorem surjective (hf : ∀ (a : A) (x : L), f (a • x) = ev a • f x)
    (hL : L ≤ near ev P) (hsurj : Function.Surjective f)
    (hg : ∀ (x : P) (s : A) (y : L), (y : U) = s • (x : U) → f y = ev s • g x) :
    Function.Surjective g := fun b => by
  obtain ⟨y, rfl⟩ := hsurj b
  obtain ⟨s, hs, hy⟩ := hL y.2
  refine ⟨(ev s)⁻¹ • ⟨_, hy⟩, ?_⟩
  have h := hg ⟨_, hy⟩ 1 (s • y) (one_smul A _).symm
  rw [hf, map_one, one_smul] at h
  rw [map_smul, ← h, inv_smul_smul₀ hs]

/-- **The kernel of the reduction of `P`** consists of the multiples of `t`, if that of `L` does. -/
theorem apply_eq_zero_iff {t : A} (ht : ev t = 0)
    (hev : ∀ a, ∃ b, a = algebraMap K A (ev a) + t * b)
    (hf : ∀ (a : A) (x : L), f (a • x) = ev a • f x) (hker : ∀ x, f x = 0 → ∃ y, x = t • y)
    (hP : P ≤ near ev L)
    (hL : L ≤ near ev P)
    (hg : ∀ (x : P) (s : A) (y : L), (y : U) = s • (x : U) → f y = ev s • g x) (x : P) :
    g x = 0 ↔ ∃ y, x = t • y := by
  constructor
  · intro hx
    obtain ⟨s, hs, hsx⟩ := hP x.2
    obtain ⟨y, hy⟩ := hker ⟨_, hsx⟩ (by rw [hg x s _ rfl, hx, smul_zero])
    obtain ⟨r, hr, hry⟩ := hL y.2
    obtain ⟨b, hb⟩ := hev (r * s)
    have hrs : ev (r * s) ≠ 0 := by
      rw [map_mul]
      exact mul_ne_zero hr hs
    have h1 : s • (x : U) = t • (y : U) := congrArg Subtype.val hy
    refine ⟨(ev (r * s))⁻¹ • (⟨_, hry⟩ - b • x), Subtype.ext ?_⟩
    have h2 : ev (r * s) • (x : U) = t • (r • (y : U) - b • (x : U)) := by
      have h3 := congrArg (fun a : A => a • (x : U)) hb
      rw [add_smul, algebraMap_smul, mul_smul, h1, mul_smul] at h3
      rw [smul_sub, smul_comm t r, ← eq_sub_iff_add_eq.mpr h3.symm]
    rw [Subalgebra.coe_smul, Subalgebra.coe_smul, smul_comm, Subalgebra.coe_sub,
      Subalgebra.coe_smul, ← h2, inv_smul_smul₀ hrs]
  · rintro ⟨y, rfl⟩
    obtain ⟨s, hs, hsy⟩ := hP y.2
    have h := hg (t • y) s (t • ⟨_, hsy⟩) (by
      rw [Subalgebra.coe_smul, Subalgebra.coe_smul, smul_comm])
    rw [hf, ht, zero_smul] at h
    exact (smul_eq_zero.mp h.symm).resolve_left hs

end FurtherNotions.FormReduction
