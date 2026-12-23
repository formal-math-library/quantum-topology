/-
The space of effective divisors on the sphere.
-/
import Canon.Topology.VectorBundle.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Maps.OpenQuotient

/-!
# Effective divisors on the sphere

An effective divisor of degree `r` on the sphere consists of the zeros of a polynomial
`∑ a_j z^j` of degree at most `r`, with `∞` for the missing degree.  The polynomial is unique up to
a factor, so these divisors form a projective space.  The multiplicative group moves them by the
maps `z ↦ t z`.

## Main definitions

* `GromovWitten.FormSpace r`: the space.
* `GromovWitten.NonzeroForm r`: the polynomials.
* `GromovWitten.FormSpace.mk`: the zeros of a polynomial.
* `GromovWitten.FormSpace.point`: the divisor `j [0] + (r - j) [∞]`.

## Main results

* `GromovWitten.FormSpace.exists_eq_point`: there are no other fixed divisors.
-/

open Set Topology
open scoped LinearAlgebra.Projectivization

noncomputable section

namespace GromovWitten

variable {r : ℕ}

/-- The polynomials `∑ a_j z^j` of degree at most `r`, other than zero, by their coefficients. -/
abbrev NonzeroForm (r : ℕ) : Type :=
  {a : Fin (r + 1) → ℂ // a ≠ 0}

/-- The pair `(t, s)` turns the polynomial `f(z)` into `s f(z / t)`. -/
abbrev nonzeroFormAction : MulAction ((Unit → ℂˣ) × ℂˣ) (NonzeroForm r) where
  smul g a := ⟨fun j => (g.2 * (g.1 ())⁻¹ ^ (j : ℕ)) • a.1 j, fun h => a.2 (funext fun j =>
    (smul_eq_zero_iff_eq _).1 (congrFun h j))⟩
  one_smul a := Subtype.ext (funext fun j => by
    change ((1 : ℂˣ) * (1 : ℂˣ)⁻¹ ^ (j : ℕ)) • a.1 j = a.1 j
    rw [inv_one, one_pow, one_mul, one_smul])
  mul_smul g g' a := Subtype.ext (funext fun j => by
    change (g.2 * g'.2 * (g.1 () * g'.1 ())⁻¹ ^ (j : ℕ)) • a.1 j =
      (g.2 * (g.1 ())⁻¹ ^ (j : ℕ)) • (g'.2 * (g'.1 ())⁻¹ ^ (j : ℕ)) • a.1 j
    rw [smul_smul, mul_inv, mul_pow, mul_mul_mul_comm])

attribute [local instance] nonzeroFormAction

/-- The coefficients of a moved polynomial. -/
theorem NonzeroForm.smul_val (g : (Unit → ℂˣ) × ℂˣ) (a : NonzeroForm r) (j : Fin (r + 1)) :
    (g • a).1 j = (g.2 * (g.1 ())⁻¹ ^ (j : ℕ)) • a.1 j :=
  rfl

instance : ContinuousSMul ((Unit → ℂˣ) × ℂˣ) (NonzeroForm r) where
  continuous_smul := by
    refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
    have h : Continuous fun p : ((Unit → ℂˣ) × ℂˣ) × NonzeroForm r => (p.1.1 ())⁻¹ :=
      ((continuous_apply ()).comp (continuous_fst.comp continuous_fst)).inv
    exact ((continuous_snd.comp continuous_fst).mul (h.pow _)).smul
      ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd))

/-- The effective divisors of degree `r` on the sphere: polynomials of degree at most `r` up to a
factor. -/
def FormSpace (r : ℕ) : Type :=
  ℙ ℂ (Fin (r + 1) → ℂ)

namespace FormSpace

instance : TopologicalSpace (FormSpace r) :=
  inferInstanceAs (TopologicalSpace (ℙ ℂ (Fin (r + 1) → ℂ)))

/-- The zeros of a polynomial. -/
def mk : C(NonzeroForm r, FormSpace r) :=
  ⟨Projectivization.mk' ℂ, continuous_quotient_mk'⟩

/-- Two polynomials have the same zeros when they differ by a factor. -/
theorem mk_eq_mk_iff {a b : NonzeroForm r} :
    mk a = mk b ↔ ∃ s : ℂˣ, ((1, s) : (Unit → ℂˣ) × ℂˣ) • b = a := by
  refine (Projectivization.mk_eq_mk_iff ℂ a.1 b.1 a.2 b.2).trans (exists_congr fun s => ?_)
  refine Iff.trans ?_ Subtype.ext_iff.symm
  refine Eq.congr_left (funext fun j => ?_)
  simp [NonzeroForm.smul_val]

/-- The map from the polynomials to the divisors is an open quotient. -/
theorem isOpenQuotientMap_mk : IsOpenQuotientMap (mk (r := r)) := by
  have hq : IsQuotientMap (mk (r := r)) :=
    isQuotientMap_quotient_mk' (s := projectivizationSetoid ℂ (Fin (r + 1) → ℂ))
  refine ⟨hq.surjective, hq.continuous, fun O hO => hq.isOpen_preimage.1 ?_⟩
  have h : mk ⁻¹' (mk '' O) = ⋃ s : ℂˣ, (((1, s) : (Unit → ℂˣ) × ℂˣ) • ·) ⁻¹' O := by
    ext a
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨b, hb, h⟩
      obtain ⟨s, rfl⟩ := mk_eq_mk_iff.1 h
      exact ⟨s, hb⟩
    · rintro ⟨s, hs⟩
      exact ⟨_, hs, mk_eq_mk_iff.2 ⟨s, rfl⟩⟩
  exact h ▸ isOpen_iUnion fun s => hO.preimage (continuous_const_smul _)

/-- The number `t` moves the divisors by `z ↦ t z`. -/
instance : SMul (Unit → ℂˣ) (FormSpace r) where
  smul t x := mk (((t, 1) : (Unit → ℂˣ) × ℂˣ) • ⟨Projectivization.rep x, x.rep_nonzero⟩)

/-- The action on the zeros of a polynomial. -/
theorem smul_mk (g : (Unit → ℂˣ) × ℂˣ) (a : NonzeroForm r) :
    g.1 • mk a = mk (g • a) := by
  obtain ⟨s, hs⟩ := mk_eq_mk_iff.1 (Projectivization.mk_rep (mk a))
  refine mk_eq_mk_iff.2 ⟨s * g.2⁻¹, ?_⟩
  rw [← hs, smul_smul, smul_smul]
  congr 1
  ext <;> simp

instance : MulAction (Unit → ℂˣ) (FormSpace r) where
  one_smul x := by
    obtain ⟨a, rfl⟩ := isOpenQuotientMap_mk.surjective x
    exact (smul_mk 1 a).trans (congrArg _ (one_smul _ a))
  mul_smul t t' x := by
    obtain ⟨a, rfl⟩ := isOpenQuotientMap_mk.surjective x
    rw [smul_mk (t', 1), smul_mk (t, 1), smul_smul, Prod.mk_mul_mk, mul_one,
      ← smul_mk]

instance : ContinuousSMul (Unit → ℂˣ) (FormSpace r) where
  continuous_smul := by
    refine (IsOpenQuotientMap.id.prodMap isOpenQuotientMap_mk).isQuotientMap.continuous_iff.2 ?_
    have h : Continuous fun p : (Unit → ℂˣ) × NonzeroForm r =>
        mk (((p.1, 1) : (Unit → ℂˣ) × ℂˣ) • p.2) := by fun_prop
    exact h.congr fun p => (smul_mk (p.1, 1) p.2).symm

/-- The divisor `j [0] + (r - j) [∞]`, the zeros of `z^j`. -/
def point (j : Fin (r + 1)) : FormSpace r :=
  mk ⟨Pi.single j 1, by simp⟩

/-- These divisors are fixed. -/
theorem smul_point (t : Unit → ℂˣ) (j : Fin (r + 1)) : t • point j = point j := by
  refine (smul_mk (t, t () ^ (j : ℕ)) _).trans
    (congrArg mk (Subtype.ext (funext fun i => ?_)))
  rcases eq_or_ne i j with rfl | h
  · simp [NonzeroForm.smul_val]
  · simp [NonzeroForm.smul_val, h]

/-- There are no other fixed divisors. -/
theorem exists_eq_point {x : FormSpace r} (h : ∀ t : Unit → ℂˣ, t • x = x) :
    ∃ j, x = point j := by
  obtain ⟨a, rfl⟩ := isOpenQuotientMap_mk.surjective x
  obtain ⟨j, hj⟩ := Function.ne_iff.1 a.2
  obtain ⟨s, hs⟩ := mk_eq_mk_iff.1
    ((smul_mk (fun _ => (Units.mk0 2 two_ne_zero)⁻¹, 1) a).symm.trans (h _))
  have h2 : ∀ i, a.1 i ≠ 0 → (s : ℂ) = 2 ^ (i : ℕ) := fun i hi => by
    simpa [NonzeroForm.smul_val, Units.smul_def, hi] using congrFun (congrArg Subtype.val hs) i
  refine ⟨j, mk_eq_mk_iff.2 ⟨Units.mk0 (a.1 j) hj, Subtype.ext (funext fun i => ?_)⟩⟩
  rcases eq_or_ne i j with rfl | hij
  · simp [NonzeroForm.smul_val, Units.smul_def]
  · by_cases hi : a.1 i = 0
    · simp [NonzeroForm.smul_val, hij, hi]
    · have h3 : (2 : ℂ) ^ (i : ℕ) = 2 ^ (j : ℕ) := (h2 i hi).symm.trans (h2 j hj)
      exact absurd (Fin.ext (Nat.pow_right_injective le_rfl (by exact_mod_cast h3))) hij

end FormSpace

end GromovWitten
