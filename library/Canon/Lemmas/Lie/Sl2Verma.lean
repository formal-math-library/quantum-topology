import Canon.Lemmas.Lie.EnvelopingCyclic
import Canon.Lemmas.Lie.Sl2Irrep
import Canon.Lemmas.Lie.Sl2Roots
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative

/-!
# The Verma modules of `sl₂`

For a field `K` and a scalar `μ`, the Verma module of highest weight `μ` of the Lie algebra `sl₂`
of `2 × 2` matrices of trace zero is the space of polynomials `K[X]` on which the Chevalley
generators act by

* `f p = X p`,
* `h p = μ p - 2 X p'`,
* `e p = μ p' - X p''`,

so that `h Xᵏ = (μ - 2 k) Xᵏ` and `e Xᵏ = k (μ - k + 1) Xᵏ⁻¹`. The quotient of the enveloping
algebra by a left ideal that contains `e` and `h - μ` and kills the polynomial `1` is this
module: the classes of the powers of `f` form a basis of it.

## Main definitions and results

* `LieAlgebra.Sl2Chevalley.ofTriple`: the homomorphism of Lie algebras from `sl₂` to an
  associative algebra given by three elements with the commutators of `e`, `f`, `h`.
* `LieAlgebra.Sl2Chevalley.vermaRep K μ`: the representation of `U(sl₂)` on `K[X]` above, and
  `LieAlgebra.Sl2Chevalley.lowestRep K μ`: the representation with `e p = X p`,
  `h p = μ p + 2 X p'`, `f p = -μ p' - X p''`, of lowest weight `μ`.
* `LieAlgebra.Sl2Chevalley.ι_smul_aeval_smul`: on a vector killed by `e` on which `h` is `μ`,
  the polynomials in `f` are acted on by `sl₂` as in the Verma module.
* `LieAlgebra.Sl2Chevalley.bijective_aeval_smul_mk`: modulo such an ideal every element is a
  polynomial in `f`, and a polynomial in `f` in the ideal is zero when the ideal is spanned by
  elements that kill `1`.
-/

noncomputable section

namespace LieAlgebra

namespace Sl2Chevalley

open SpecialLinear UniversalEnvelopingAlgebra Polynomial

attribute [local instance 100] LieRing.ofAssociativeRing

variable (K : Type*) [Field K]

section Triple

variable {A : Type*} [Ring A] [Algebra K A] (E F T : A) (hTE : T * E - E * T = (2 : K) • E)
  (hTF : T * F - F * T = -((2 : K) • F)) (hEF : E * F - F * E = T)

/-- The homomorphism of Lie algebras from `sl₂` to an associative algebra `A` that sends `e`, `f`,
`h` to three elements `E`, `F`, `T` of `A` with `[T, E] = 2 E`, `[T, F] = -2 F`, `[E, F] = T`. -/
def ofTriple : sl (Fin 2) K →ₗ⁅K⁆ A where
  toFun z := z.val 0 0 • T + z.val 0 1 • E + z.val 1 0 • F
  map_add' z w := by
    have h : ∀ i j, (z + w).val i j = z.val i j + w.val i j := fun i j => rfl
    rw [h, h, h]
    module
  map_smul' c z := by
    have h : ∀ i j, (c • z).val i j = c * z.val i j := fun i j => rfl
    rw [h, h, h, RingHom.id_apply]
    module
  map_lie' {z w} := by
    obtain ⟨h00, h01, h10⟩ := lie_val K z w
    have hTE' : T * E = E * T + (2 : K) • E := eq_add_of_sub_eq' hTE
    have hTF' : T * F = F * T - (2 : K) • F := by
      rw [sub_eq_iff_eq_add] at hTF
      rw [hTF]
      abel
    have hEF' : E * F = F * E + T := eq_add_of_sub_eq' hEF
    rw [h00, h01, h10, Ring.lie_def]
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, hTE', hTF', hEF']
    module

/-- `ofTriple` sends `e` to `E`. -/
theorem ofTriple_e : ofTriple K E F T hTE hTF hEF (e K) = E := by
  obtain ⟨h00, h01, h10⟩ := e_val K
  change (e K).val 0 0 • T + (e K).val 0 1 • E + (e K).val 1 0 • F = E
  rw [h00, h01, h10, zero_smul, one_smul, zero_smul, zero_add, add_zero]

/-- `ofTriple` sends `f` to `F`. -/
theorem ofTriple_f : ofTriple K E F T hTE hTF hEF (f K) = F := by
  obtain ⟨h00, h01, h10⟩ := f_val K
  change (f K).val 0 0 • T + (f K).val 0 1 • E + (f K).val 1 0 • F = F
  rw [h00, h01, h10, zero_smul, zero_smul, one_smul, zero_add, zero_add]

/-- `ofTriple` sends `h` to `T`. -/
theorem ofTriple_h : ofTriple K E F T hTE hTF hEF (h K) = T := by
  obtain ⟨h00, h01, h10⟩ := h_val K
  change (h K).val 0 0 • T + (h K).val 0 1 • E + (h K).val 1 0 • F = T
  rw [h00, h01, h10, one_smul, zero_smul, zero_smul, add_zero, add_zero]

end Triple

section Model

variable (μ : K)

/-- The operator `p ↦ X p` on polynomials: the action of `f` in the Verma module. -/
def vermaF : Module.End K K[X] := LinearMap.mulLeft K X

/-- The operator `p ↦ μ p - 2 X p'` on polynomials: the action of `h` in the Verma module. -/
def vermaH : Module.End K K[X] :=
  LinearMap.mulLeft K (C μ) - LinearMap.mulLeft K (2 * X) ∘ₗ derivative

/-- The operator `p ↦ μ p' - X p''` on polynomials: the action of `e` in the Verma module. -/
def vermaE : Module.End K K[X] :=
  LinearMap.mulLeft K (C μ) ∘ₗ derivative - LinearMap.mulLeft K X ∘ₗ derivative ∘ₗ derivative

theorem vermaF_apply (p : K[X]) : vermaF K p = X * p := rfl

theorem vermaH_apply (p : K[X]) : vermaH K μ p = C μ * p - 2 * X * derivative p := rfl

theorem vermaE_apply (p : K[X]) :
    vermaE K μ p = C μ * derivative p - X * derivative (derivative p) := rfl

/-- `[h, e] = 2 e` for the operators of the Verma module. -/
theorem vermaH_mul_vermaE :
    vermaH K μ * vermaE K μ - vermaE K μ * vermaH K μ = (2 : K) • vermaE K μ := by
  refine LinearMap.ext fun p => ?_
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, vermaH_apply,
    vermaE_apply, derivative_sub, derivative_add, derivative_mul, derivative_C, derivative_X,
    derivative_ofNat, derivative_one, map_zero, smul_eq_C_mul, map_ofNat]
  ring

/-- `[h, f] = -2 f` for the operators of the Verma module. -/
theorem vermaH_mul_vermaF :
    vermaH K μ * vermaF K - vermaF K * vermaH K μ = -((2 : K) • vermaF K) := by
  refine LinearMap.ext fun p => ?_
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, LinearMap.neg_apply,
    vermaH_apply, vermaF_apply, derivative_mul, derivative_X, smul_eq_C_mul, map_ofNat]
  ring

/-- `[e, f] = h` for the operators of the Verma module. -/
theorem vermaE_mul_vermaF :
    vermaE K μ * vermaF K - vermaF K * vermaE K μ = vermaH K μ := by
  refine LinearMap.ext fun p => ?_
  simp only [LinearMap.sub_apply, Module.End.mul_apply, vermaH_apply, vermaE_apply, vermaF_apply,
    derivative_mul, derivative_X, derivative_add, derivative_one]
  ring

/-- The Verma module of highest weight `μ` as a homomorphism of Lie algebras from `sl₂` to the
endomorphisms of `K[X]`. -/
def vermaHom : sl (Fin 2) K →ₗ⁅K⁆ Module.End K K[X] :=
  ofTriple K (vermaE K μ) (vermaF K) (vermaH K μ) (vermaH_mul_vermaE K μ) (vermaH_mul_vermaF K μ)
    (vermaE_mul_vermaF K μ)

theorem vermaHom_e : vermaHom K μ (e K) = vermaE K μ := ofTriple_e K _ _ _ _ _ _

theorem vermaHom_f : vermaHom K μ (f K) = vermaF K := ofTriple_f K _ _ _ _ _ _

theorem vermaHom_h : vermaHom K μ (h K) = vermaH K μ := ofTriple_h K _ _ _ _ _ _

/-- The value of the Verma module on the polynomial `1`. -/
theorem vermaHom_apply_one (z : sl (Fin 2) K) :
    vermaHom K μ z 1 = C (z.val 0 0 * μ) + C (z.val 1 0) * X := by
  change (z.val 0 0 • vermaH K μ + z.val 0 1 • vermaE K μ + z.val 1 0 • vermaF K) 1 = _
  simp only [LinearMap.add_apply, LinearMap.smul_apply, vermaH_apply, vermaE_apply, vermaF_apply,
    derivative_one, map_zero, mul_zero, sub_zero, mul_one, add_zero, smul_eq_C_mul, C_mul]

/-- The Verma module of highest weight `μ` of `sl₂` as a representation of the enveloping algebra
on `K[X]`. -/
def vermaRep : UniversalEnvelopingAlgebra K (sl (Fin 2) K) →ₐ[K] Module.End K K[X] :=
  lift K (vermaHom K μ)

theorem vermaRep_ι (z : sl (Fin 2) K) : vermaRep K μ (ι K z) = vermaHom K μ z :=
  lift_ι_apply K _ z

/-- In the Verma module the polynomials in `f` act on `1` by multiplication. -/
theorem vermaRep_aeval_one (p : K[X]) : vermaRep K μ (aeval (ι K (f K)) p) 1 = p := by
  rw [← aeval_algHom_apply, vermaRep_ι, vermaHom_f]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, LinearMap.add_apply, hp, hq]
  | monomial n a =>
    have hpow : ∀ k : ℕ, (vermaF K ^ k) 1 = X ^ k := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, vermaF_apply, ← pow_succ']
    rw [aeval_monomial, Module.End.mul_apply, hpow, Module.algebraMap_end_apply, smul_eq_C_mul,
      C_mul_X_pow_eq_monomial]

/-- In a ring, `(-a) b - b (-a) = -(a b - b a)`. -/
theorem neg_mul_sub_mul_neg {A : Type*} [Ring A] (a b : A) :
    -a * b - b * -a = -(a * b - b * a) := by
  rw [neg_mul, mul_neg, sub_neg_eq_add, neg_sub, neg_add_eq_sub]

/-- The module of lowest weight `μ` of `sl₂` on `K[X]`: `e` multiplies by `X`, and `f` and `h`
act by the operators of `e` and of `-h` in the Verma module of highest weight `-μ`. -/
def lowestHom : sl (Fin 2) K →ₗ⁅K⁆ Module.End K K[X] :=
  ofTriple K (vermaF K) (vermaE K (-μ)) (-vermaH K (-μ))
    ((neg_mul_sub_mul_neg _ _).trans (by rw [vermaH_mul_vermaF, neg_neg]))
    ((neg_mul_sub_mul_neg _ _).trans (by rw [vermaH_mul_vermaE]))
    (by rw [← neg_sub, vermaE_mul_vermaF])

theorem lowestHom_e : lowestHom K μ (e K) = vermaF K := ofTriple_e K _ _ _ _ _ _

theorem lowestHom_f : lowestHom K μ (f K) = vermaE K (-μ) := ofTriple_f K _ _ _ _ _ _

theorem lowestHom_h : lowestHom K μ (h K) = -vermaH K (-μ) := ofTriple_h K _ _ _ _ _ _

/-- The value of the module of lowest weight `μ` on the polynomial `1`. -/
theorem lowestHom_apply_one (z : sl (Fin 2) K) :
    lowestHom K μ z 1 = C (z.val 0 0 * μ) + C (z.val 0 1) * X := by
  change (z.val 0 0 • -vermaH K (-μ) + z.val 0 1 • vermaF K + z.val 1 0 • vermaE K (-μ)) 1 = _
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply, vermaH_apply,
    vermaE_apply, vermaF_apply, derivative_one, map_zero, mul_zero, sub_zero, mul_one, add_zero,
    smul_eq_C_mul, C_mul, C_neg]
  ring

/-- The module of lowest weight `μ` of `sl₂` as a representation of the enveloping algebra on
`K[X]`. -/
def lowestRep : UniversalEnvelopingAlgebra K (sl (Fin 2) K) →ₐ[K] Module.End K K[X] :=
  lift K (lowestHom K μ)

theorem lowestRep_ι (z : sl (Fin 2) K) : lowestRep K μ (ι K z) = lowestHom K μ z :=
  lift_ι_apply K _ z

/-- In the module of lowest weight `μ` the element `e` sends `1` to `X`. -/
theorem lowestRep_ι_e_apply_one (μ : K) : lowestRep K μ (ι K (e K)) 1 = X := by
  rw [lowestRep_ι, lowestHom_e, vermaF_apply, mul_one]

end Model

section Module

variable {K}
variable {V : Type*} [AddCommGroup V] [Module K V]
  [Module (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) V]
  [IsScalarTower K (UniversalEnvelopingAlgebra K (sl (Fin 2) K)) V]

/-- In the enveloping algebra, `x f = f x + [x, f]`. -/
theorem ι_mul_ι_f (x : sl (Fin 2) K) :
    ι K x * ι K (f K) = ι K (f K) * ι K x + ι K ⁅x, f K⁆ := by
  rw [LieHom.map_lie, Ring.lie_def]
  abel

/-- On a vector `v` with `e v = 0` and `h v = μ v`, an element `x` of `sl₂` acts on the
polynomials in `f` applied to `v` as it acts on polynomials in the Verma module of highest
weight `μ`. -/
theorem ι_smul_aeval_smul {μ : K} {v : V} (he : ι K (e K) • v = 0)
    (hh : ι K (h K) • v = μ • v) (p : K[X]) (x : sl (Fin 2) K) :
    ι K x • aeval (ι K (f K)) p • v = aeval (ι K (f K)) (vermaHom K μ x p) • v := by
  have step : ∀ q : K[X],
      (∀ y, ι K y • aeval (ι K (f K)) q • v = aeval (ι K (f K)) (vermaHom K μ y q) • v) →
        ∀ y, ι K y • aeval (ι K (f K)) (X * q) • v =
          aeval (ι K (f K)) (vermaHom K μ y (X * q)) • v := by
    intro q ih y
    have hρ : vermaHom K μ y (X * q) = X * vermaHom K μ y q + vermaHom K μ ⁅y, f K⁆ q := by
      have h1 : vermaHom K μ ⁅y, f K⁆ =
          vermaHom K μ y * vermaHom K μ (f K) - vermaHom K μ (f K) * vermaHom K μ y := by
        rw [LieHom.map_lie, Ring.lie_def]
      rw [h1, vermaHom_f, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
        vermaF_apply, vermaF_apply]
      abel
    rw [hρ, map_add, map_mul, map_mul, aeval_X, add_smul, mul_smul, mul_smul, ← ih y,
      ← ih ⁅y, f K⁆, ← mul_smul (ι K y), ι_mul_ι_f, add_smul, mul_smul]
  induction p using Polynomial.induction_on generalizing x with
  | C a =>
    have hl : ι K x • v = x.val 1 0 • ι K (f K) • v + x.val 0 0 • μ • v := by
      conv_lhs => rw [decomp K x]
      rw [map_add, map_add, map_smul, map_smul, map_smul, add_smul, add_smul, smul_assoc,
        smul_assoc, smul_assoc, he, hh, smul_zero, add_zero]
    have hx : ι K x • v = aeval (ι K (f K)) (vermaHom K μ x 1) • v := by
      rw [hl, vermaHom_apply_one]
      simp only [map_add, map_mul, aeval_C, aeval_X, add_smul, mul_smul, algebraMap_smul]
      rw [add_comm]
    have hC : (C a : K[X]) = a • (1 : K[X]) := by rw [smul_eq_C_mul, mul_one]
    rw [aeval_C, algebraMap_smul, smul_comm, hx, hC, map_smul, map_smul, smul_assoc]
  | add p q hp hq =>
    rw [map_add, add_smul, smul_add, hp, hq, map_add, map_add, add_smul]
  | monomial n a ih =>
    have hq : (C a * X ^ (n + 1) : K[X]) = X * (C a * X ^ n) := by ring
    rw [hq]
    exact step _ ih x

/-- On a vector `v` with `e v = 0` and `h v = μ v`, `h fᵏ v = (μ - 2 k) fᵏ v`. -/
theorem ι_h_smul_pow_smul {μ : K} {v : V} (he : ι K (e K) • v = 0)
    (hh : ι K (h K) • v = μ • v) (k : ℕ) :
    ι K (h K) • ι K (f K) ^ k • v = (μ - 2 * k) • ι K (f K) ^ k • v := by
  have h1 := ι_smul_aeval_smul he hh (X ^ k) (h K)
  have h2 : vermaHom K μ (h K) (X ^ k) = C (μ - 2 * k) * X ^ k := by
    rw [vermaHom_h, vermaH_apply, derivative_X_pow]
    rcases k with _ | k
    · simp
    · rw [Nat.add_sub_cancel, pow_succ, C_sub, C_mul, C_ofNat, C_eq_natCast]
      ring
  rwa [h2, map_mul, aeval_C, map_pow, aeval_X, mul_smul, algebraMap_smul] at h1

/-- On a vector `v` with `e v = 0` and `h v = μ v`, `e fᵏ⁺¹ v = (k + 1) (μ - k) fᵏ v`. -/
theorem ι_e_smul_pow_succ_smul {μ : K} {v : V} (he : ι K (e K) • v = 0)
    (hh : ι K (h K) • v = μ • v) (k : ℕ) :
    ι K (e K) • ι K (f K) ^ (k + 1) • v = ((k + 1) * (μ - k)) • ι K (f K) ^ k • v := by
  have h1 := ι_smul_aeval_smul he hh (X ^ (k + 1)) (e K)
  have h2 : vermaHom K μ (e K) (X ^ (k + 1)) = C ((k + 1) * (μ - k)) * X ^ k := by
    rw [vermaHom_e, vermaE_apply, derivative_X_pow, Nat.add_sub_cancel, derivative_mul,
      derivative_C, zero_mul, zero_add, derivative_X_pow]
    rcases k with _ | k
    · simp
    · rw [Nat.add_sub_cancel, pow_succ, C_mul, C_sub, C_add, C_1, C_eq_natCast, C_eq_natCast]
      push_cast
      ring
  rwa [h2, map_mul, aeval_C, map_pow, map_pow, aeval_X, mul_smul, algebraMap_smul] at h1

/-- On a vector `v` with `e v = 0` and `h v = μ v`, every element of the enveloping algebra acts
as a polynomial in `f`. -/
theorem exists_aeval_smul {μ : K} {v : V} (he : ι K (e K) • v = 0) (hh : ι K (h K) • v = μ • v)
    (u : UniversalEnvelopingAlgebra K (sl (Fin 2) K)) :
    ∃ p : K[X], u • v = aeval (ι K (f K)) p • v := by
  induction u using UniversalEnvelopingAlgebra.induction_left with
  | one => exact ⟨1, by rw [map_one]⟩
  | add a c ha hc =>
    obtain ⟨p, hp⟩ := ha
    obtain ⟨q, hq⟩ := hc
    exact ⟨p + q, by rw [add_smul, hp, hq, map_add, add_smul]⟩
  | smul c a ha =>
    obtain ⟨p, hp⟩ := ha
    exact ⟨c • p, by rw [smul_assoc, hp, map_smul, smul_assoc]⟩
  | ι_mul x a ha =>
    obtain ⟨p, hp⟩ := ha
    exact ⟨vermaHom K μ x p, by rw [mul_smul, hp, ι_smul_aeval_smul he hh]⟩

end Module

section Quotient

variable {K}

/-- A vector killed by a set of elements of the enveloping algebra in a representation is killed
by the left ideal that the set spans. -/
theorem apply_eq_zero_of_mem_span {L W : Type*} [LieRing L] [LieAlgebra K L] [AddCommGroup W]
    [Module K W] (ρ : UniversalEnvelopingAlgebra K L →ₐ[K] Module.End K W)
    {S : Set (UniversalEnvelopingAlgebra K L)} {w : W} (hS : ∀ s ∈ S, ρ s w = 0)
    {u : UniversalEnvelopingAlgebra K L} (hu : u ∈ Ideal.span S) : ρ u w = 0 := by
  induction hu using Submodule.span_induction with
  | mem s hs => exact hS s hs
  | zero => rw [map_zero, LinearMap.zero_apply]
  | add a c _ _ ha hc => rw [map_add, LinearMap.add_apply, ha, hc, add_zero]
  | smul a c _ hc => rw [smul_eq_mul, map_mul, Module.End.mul_apply, hc, map_zero]

/-- The left ideal spanned by a set of elements of the enveloping algebra that kill a nonzero
vector in a representation is proper. -/
theorem one_notMem_span {L W : Type*} [LieRing L] [LieAlgebra K L] [AddCommGroup W]
    [Module K W] (ρ : UniversalEnvelopingAlgebra K L →ₐ[K] Module.End K W)
    {S : Set (UniversalEnvelopingAlgebra K L)} {w : W} (hw : w ≠ 0) (hS : ∀ s ∈ S, ρ s w = 0) :
    (1 : UniversalEnvelopingAlgebra K L) ∉ Ideal.span S := fun h1 => by
  have h0 := apply_eq_zero_of_mem_span ρ hS h1
  rw [map_one] at h0
  exact hw h0

/-- In the quotient of the enveloping algebra by a left ideal `I`, an element of `I` kills the
class of `1`. -/
theorem smul_mk_one_of_mem {L : Type*} [LieRing L] [LieAlgebra K L]
    {I : Ideal (UniversalEnvelopingAlgebra K L)} {u : UniversalEnvelopingAlgebra K L}
    (hu : u ∈ I) : u • (Submodule.Quotient.mk 1 : UniversalEnvelopingAlgebra K L ⧸ I) = 0 := by
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  exact (Submodule.Quotient.mk_eq_zero _).2 hu

/-- In the quotient of the enveloping algebra by a left ideal that contains `u - c` for a scalar
`c`, the element `u` acts on the class of `1` by `c`. -/
theorem smul_mk_one_of_sub_mem {L : Type*} [LieRing L] [LieAlgebra K L]
    {I : Ideal (UniversalEnvelopingAlgebra K L)} {u : UniversalEnvelopingAlgebra K L} {c : K}
    (hu : u - algebraMap K _ c ∈ I) :
    u • (Submodule.Quotient.mk 1 : UniversalEnvelopingAlgebra K L ⧸ I) =
      c • (Submodule.Quotient.mk 1 : UniversalEnvelopingAlgebra K L ⧸ I) := by
  rw [← algebraMap_smul (UniversalEnvelopingAlgebra K L) c, ← Submodule.Quotient.mk_smul,
    ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, smul_eq_mul, mul_one]
  exact (Submodule.Quotient.eq _).2 hu

/-- The quotient of the enveloping algebra of `sl₂` by a left ideal that contains `e` and
`h - μ` and is spanned by elements that kill `1` in the Verma module of highest weight `μ`:
the polynomials in `f` applied to the class of `1` give each element exactly once. -/
theorem bijective_aeval_smul_mk {μ : K} {S : Set (UniversalEnvelopingAlgebra K (sl (Fin 2) K))}
    (hS : ∀ s ∈ S, vermaRep K μ s 1 = 0) (he : ι K (e K) ∈ Ideal.span S)
    (hh : ι K (h K) - algebraMap K _ μ ∈ Ideal.span S) :
    Function.Bijective fun p : K[X] => aeval (ι K (f K)) p •
      (Submodule.Quotient.mk 1 : UniversalEnvelopingAlgebra K (sl (Fin 2) K) ⧸ Ideal.span S) := by
  have hmk : ∀ u : UniversalEnvelopingAlgebra K (sl (Fin 2) K),
      u • (Submodule.Quotient.mk 1 : UniversalEnvelopingAlgebra K (sl (Fin 2) K) ⧸ Ideal.span S) =
        Submodule.Quotient.mk u := fun u => by
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  constructor
  · intro p q hpq
    simp only [hmk] at hpq
    have h0 := apply_eq_zero_of_mem_span (vermaRep K μ) hS ((Submodule.Quotient.eq _).1 hpq)
    rwa [map_sub, LinearMap.sub_apply, vermaRep_aeval_one, vermaRep_aeval_one, sub_eq_zero] at h0
  · intro m
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    obtain ⟨p, hp⟩ := exists_aeval_smul (smul_mk_one_of_mem he) (smul_mk_one_of_sub_mem hh) u
    refine ⟨p, ?_⟩
    change aeval (ι K (f K)) p • _ = _
    rw [← hp, hmk]

end Quotient

section Roots

variable [CharZero K]

open LieModule LieAlgebra.IsKilling

/-- The vectors of the root space of a function with the value `2` at `h` kill `1` in the Verma
module. -/
theorem vermaRep_ι_apply_one_of_mem_rootSpace (μ : K) {χ : cartan K → K}
    (hχ : χ (hCartan K) = 2) {x : sl (Fin 2) K} (hx : x ∈ rootSpace (cartan K) χ) :
    vermaRep K μ (ι K x) 1 = 0 := by
  have hx' := (mem_strictUpper_iff K x).1 (rootSpace_subset_strictUpper K hχ hx)
  rw [vermaRep_ι, vermaHom_apply_one, hx'.1, hx'.2, zero_mul, C_0, zero_mul, add_zero]

/-- A diagonal matrix `x` acts on `1` in the Verma module of highest weight `μ` by the scalar
`x₀₀ μ`. -/
theorem vermaRep_ι_sub_apply_one (μ : K) (x : cartan K) :
    vermaRep K μ (ι K (x : sl (Fin 2) K) - algebraMap K _ (x.1.val 0 0 * μ)) 1 = 0 := by
  rw [map_sub, LinearMap.sub_apply, vermaRep_ι, vermaHom_apply_one,
    ((mem_cartan_iff K _).1 x.2).2, C_0, zero_mul, add_zero, AlgHom.commutes,
    Module.algebraMap_end_apply, smul_eq_C_mul, mul_one, sub_self]

/-- The vectors of the root space of a function with the value `-2` at `h` kill `1` in the module
of lowest weight `μ`. -/
theorem lowestRep_ι_apply_one_of_mem_rootSpace (μ : K) {χ : cartan K → K}
    (hχ : χ (hCartan K) = -2) {x : sl (Fin 2) K} (hx : x ∈ rootSpace (cartan K) χ) :
    lowestRep K μ (ι K x) 1 = 0 := by
  have hx' := (mem_strictLower_iff K x).1 (rootSpace_subset_strictLower K hχ hx)
  rw [lowestRep_ι, lowestHom_apply_one, hx'.1, hx'.2, zero_mul, C_0, zero_mul, add_zero]

/-- A diagonal matrix `x` acts on `1` in the module of lowest weight `μ` by the scalar
`x₀₀ μ`. -/
theorem lowestRep_ι_sub_apply_one (μ : K) (x : cartan K) :
    lowestRep K μ (ι K (x : sl (Fin 2) K) - algebraMap K _ (x.1.val 0 0 * μ)) 1 = 0 := by
  rw [map_sub, LinearMap.sub_apply, lowestRep_ι, lowestHom_apply_one,
    ((mem_cartan_iff K _).1 x.2).1, C_0, zero_mul, add_zero, AlgHom.commutes,
    Module.algebraMap_end_apply, smul_eq_C_mul, mul_one, sub_self]

/-- Two roots of `sl₂` with the same value at `h` are equal. -/
theorem root_ext {α β : (cartan K).root} (hαβ : α.1 (hCartan K) = β.1 (hCartan K)) : α = β :=
  Subtype.ext (Weight.ext fun x => by rw [weight_apply K α.1 x, weight_apply K β.1 x, hαβ])

/-- When the positive roots of `sl₂` are those with the value `2` at `h`, their sum has the value
`2` at `h`. -/
theorem sum_root_apply_hCartan (b : (rootSystem (cartan K)).Base) [DecidablePred b.IsPos]
    (hb : ∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = 2) :
    (∑ α : (cartan K).root with b.IsPos α, (rootSystem (cartan K)).root α) (hCartan K) = 2 := by
  obtain ⟨α₀, hα₀⟩ := exists_root_apply_two K
  have hfilter : (Finset.univ.filter fun α : (cartan K).root => b.IsPos α) = {α₀} := by
    ext β
    rw [Finset.mem_filter, Finset.mem_singleton, hb]
    exact ⟨fun hβ => root_ext K (hβ.2.trans hα₀.symm), fun hβ => ⟨Finset.mem_univ _, hβ ▸ hα₀⟩⟩
  rw [hfilter, Finset.sum_singleton, rootSystem_root_apply]
  exact hα₀

/-- When the positive roots of `sl₂` are those with the value `-2` at `h`, their sum has the
value `-2` at `h`. -/
theorem sum_root_apply_hCartan_of_neg (b : (rootSystem (cartan K)).Base) [DecidablePred b.IsPos]
    (hb : ∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = -2) :
    (∑ α : (cartan K).root with b.IsPos α, (rootSystem (cartan K)).root α) (hCartan K) = -2 := by
  obtain ⟨α₀, hα₀⟩ := exists_root_apply_neg_two K
  have hfilter : (Finset.univ.filter fun α : (cartan K).root => b.IsPos α) = {α₀} := by
    ext β
    rw [Finset.mem_filter, Finset.mem_singleton, hb]
    exact ⟨fun hβ => root_ext K (hβ.2.trans hα₀.symm), fun hβ => ⟨Finset.mem_univ _, hβ ▸ hα₀⟩⟩
  rw [hfilter, Finset.sum_singleton, rootSystem_root_apply]
  exact hα₀

/-- There is a base of the root system of `sl₂` for which the positive roots are those with the
value `2` at `h`. -/
theorem exists_base_isPos_iff :
    ∃ b : (rootSystem (cartan K)).Base, ∀ α : (cartan K).root, b.IsPos α ↔ α.1 (hCartan K) = 2 := by
  obtain ⟨α₀, hα₀⟩ := exists_root_apply_two K
  have hsp : ∀ i, (rootSystem (cartan K)).root i ∈
        AddSubmonoid.closure ((rootSystem (cartan K)).root '' {α₀}) ∨
      -(rootSystem (cartan K)).root i ∈
        AddSubmonoid.closure ((rootSystem (cartan K)).root '' {α₀}) := by
    intro i
    rcases root_apply_hCartan K i with hi | hi
    · left
      rw [root_ext K (hi.trans hα₀.symm)]
      exact AddSubmonoid.subset_closure ⟨α₀, rfl, rfl⟩
    · right
      have hneg : -(rootSystem (cartan K)).root i = (rootSystem (cartan K)).root α₀ := by
        ext x
        rw [LinearMap.neg_apply, rootSystem_root_apply, rootSystem_root_apply]
        change -(i.1 x) = α₀.1 x
        rw [weight_apply K i.1 x, weight_apply K α₀.1 x, hi, hα₀]
        ring
      rw [hneg]
      exact AddSubmonoid.subset_closure ⟨α₀, rfl, rfl⟩
  let b : (rootSystem (cartan K)).Base :=
    RootPairing.Base.mk' (rootSystem (cartan K)) {α₀}
      (LinearIndepOn.singleton ((rootSystem (cartan K)).ne_zero α₀)) hsp
  have hpos : b.IsPos α₀ := b.isPos_of_mem_support (by simp [b, RootPairing.Base.mk'])
  refine ⟨b, ?_⟩
  rcases forall_isPos_iff K b with hb | hb
  · exact hb
  · have h2 := (hb α₀).1 hpos
    rw [hα₀] at h2
    exact absurd h2 (by norm_num)

end Roots

end Sl2Chevalley

end LieAlgebra

end
