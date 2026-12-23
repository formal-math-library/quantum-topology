import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The algebra of a crossing with a curl

When the upper left and the lower left mark of a crossing are one variable `t`, the
factorizations of its two resolutions are of rank two over the polynomial ring in `t` and in the
two remaining variables `u` (incoming) and `v` (outgoing).  Over the polynomial ring in `u` and
`v` alone the maps `χ₀` and `χ₁` between them split, and what is left is the factorization of an
arc with the parity shifted.  This file contains the maps of this splitting and the identities
between them, for an abstract commutative ring `R` with a subring of scalars `S` and a division
with remainder by a linear polynomial `t - c`; no factorizations occur here.

The elements of the modules of the two resolutions are written as functions on `Fin 2 ⊕ Fin 2`,
the first summand for the even and the second for the odd basis elements.

## Main definitions

* `KhovanovRozansky.Curl.LoopData`: the ring, the division with remainder by `t - c`, and the
  entries `g = π(t, t)`, `π = π(v, u)`, `u₁`, `u₂` and the quotient `q` of the matrices of a
  crossing at the variables `(t, v, u, t)`, with the two relations between them.
* `LoopData.dZero`, `LoopData.dOne`, `LoopData.chiZero`, `LoopData.chiOne`, `LoopData.dArc`: the
  differentials of the two resolutions, the maps `χ₀`, `χ₁`, and the differential of the shifted
  factorization of the arc from `u` to `v`.
* `LoopData.negIncl`, `LoopData.negProj`, `LoopData.negRetr`: for a negative crossing (`c = u`),
  the inclusion of the shifted arc, the projection onto it and the retraction of `χ₁`.
* `LoopData.TopCoeff`: a functional that vanishes on the multiples of `g` and is `1` on `u₂`.
* `LoopData.posIncl`, `LoopData.TopCoeff.proj`, `LoopData.TopCoeff.sect`, `LoopData.posHtpyArc`,
  `LoopData.TopCoeff.htpy`: for a positive crossing (`c = v`), the inclusion of the shifted arc, the
  projection onto it, the section of `χ₀` and the two homotopies.
-/

namespace KhovanovRozansky

namespace Curl

section Vec

variable {R : Type*}

/-- The vector with the given two even and two odd coordinates. -/
def vec (a b c d : R) : Fin 2 ⊕ Fin 2 → R :=
  Sum.elim ![a, b] ![c, d]

/-- The first even coordinate of `vec a b c d` is `a`. -/
@[simp]
theorem vec_inl_zero (a b c d : R) : vec a b c d (Sum.inl 0) = a :=
  rfl

/-- The second even coordinate of `vec a b c d` is `b`. -/
@[simp]
theorem vec_inl_one (a b c d : R) : vec a b c d (Sum.inl 1) = b :=
  rfl

/-- The first odd coordinate of `vec a b c d` is `c`. -/
@[simp]
theorem vec_inr_zero (a b c d : R) : vec a b c d (Sum.inr 0) = c :=
  rfl

/-- The second odd coordinate of `vec a b c d` is `d`. -/
@[simp]
theorem vec_inr_one (a b c d : R) : vec a b c d (Sum.inr 1) = d :=
  rfl

/-- Two vectors with the same four coordinates are equal. -/
theorem vec_ext {x y : Fin 2 ⊕ Fin 2 → R} (h₀ : x (Sum.inl 0) = y (Sum.inl 0))
    (h₁ : x (Sum.inl 1) = y (Sum.inl 1)) (h₂ : x (Sum.inr 0) = y (Sum.inr 0))
    (h₃ : x (Sum.inr 1) = y (Sum.inr 1)) : x = y := by
  funext i
  rcases i with i | i <;> fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

/-- Two pairs with the same two coordinates are equal. -/
theorem pair_ext {x y : Fin 2 → R} (h₀ : x 0 = y 0) (h₁ : x 1 = y 1) : x = y := by
  funext i
  fin_cases i
  · exact h₀
  · exact h₁

end Vec

variable {R S : Type*} [CommRing R] [CommRing S]

/-- A commutative ring `R` with a subring of scalars `S`, an element `t` and a scalar `c` such
that every element of `R` is, in one way, a multiple of `t - c` plus a scalar: `quot` is the
quotient and `eval` the remainder of the division by `t - c`.  With these, the entries of the
matrices of a crossing at the variables `(t, v, u, t)`: `g` for `π(t, t)`, `π` for `π(v, u)`,
`u₁`, `u₂` for the two polynomials of the wide edge and `cq` for the quotient that enters the
maps `χ₀` and `χ₁`, with the two relations that hold between them. -/
structure LoopData (R S : Type*) [CommRing R] [CommRing S] where
  /-- the inclusion of the scalars -/
  incl : S →+* R
  /-- the remainder of the division by `t - c`: the value at `t = c` -/
  eval : R →+* S
  /-- the quotient of the division by `t - c` -/
  quot : R →+ R
  /-- the variable at the two marks that are joined -/
  t : R
  /-- the scalar at which the division takes place -/
  c : S
  /-- the variable at the outgoing mark -/
  v : S
  /-- the variable at the incoming mark -/
  u : S
  /-- the polynomial `π(v, u)` of the arc from `u` to `v` -/
  π : S
  /-- the polynomial `π(t, t)` -/
  g : R
  /-- the first polynomial of the wide edge -/
  u₁ : R
  /-- the second polynomial of the wide edge -/
  u₂ : R
  /-- the quotient entering `χ₀` and `χ₁` -/
  cq : R
  spec : ∀ p, (t - incl c) * quot p + incl (eval p) = p
  eval_incl : ∀ s, eval (incl s) = s
  eval_t : eval t = c
  quot_lin_mul : ∀ p, quot ((t - incl c) * p) = p
  quot_incl_mul : ∀ s p, quot (incl s * p) = incl s * quot p
  rel₁ : u₁ + t * u₂ = incl π
  rel₂ : g = u₁ + incl u * u₂ + cq * (incl v - incl u)

namespace LoopData

variable (C : LoopData R S)

/-! ### Division with remainder -/

/-- The quotient of the division of `1` by `t - c` is `0`. -/
theorem quot_one : C.quot 1 = 0 := by
  have h := C.spec 1
  rw [C.eval.map_one, C.incl.map_one] at h
  have h' : (C.t - C.incl C.c) * C.quot 1 = 0 := by linear_combination h
  have h'' := C.quot_lin_mul (C.quot 1)
  rw [h', map_zero] at h''
  exact h''.symm

/-- The quotient of the division of a scalar by `t - c` is `0`. -/
theorem quot_incl (s : S) : C.quot (C.incl s) = 0 := by
  have h := C.quot_incl_mul s 1
  rwa [mul_one, C.quot_one, mul_zero] at h

/-- The quotient of the division of the variable `t` by `t - c` is `1`. -/
theorem quot_t : C.quot C.t = 1 := by
  have h := C.quot_lin_mul 1
  rw [mul_one, map_sub, C.quot_incl, sub_zero] at h
  exact h

/-- The quotient of a product: a rule of Leibniz. -/
theorem quot_mul (p q : R) : C.quot (p * q) = C.quot p * q + C.incl (C.eval p) * C.quot q := by
  have h : p * q = (C.t - C.incl C.c) * (C.quot p * q) + C.incl (C.eval p) * q := by
    linear_combination (-q) * C.spec p
  conv_lhs => rw [h]
  rw [map_add, C.quot_lin_mul, C.quot_incl_mul]

/-- Every element is a multiple of `t - c` plus a scalar. -/
theorem exists_eq (p : R) : ∃ (a : R) (s : S), p = (C.t - C.incl C.c) * a + C.incl s :=
  ⟨_, _, (C.spec p).symm⟩

/-! ### The differentials and the maps `χ₀`, `χ₁` -/

/-- The differential of the factorization of the oriented resolution at `(t, v, u, t)`. -/
def dZero (x : Fin 2 ⊕ Fin 2 → R) : Fin 2 ⊕ Fin 2 → R :=
  vec ((C.incl C.v - C.incl C.u) * x (Sum.inr 1))
    (C.incl C.π * x (Sum.inr 0) - C.g * x (Sum.inr 1))
    (C.g * x (Sum.inl 0) + (C.incl C.v - C.incl C.u) * x (Sum.inl 1))
    (C.incl C.π * x (Sum.inl 0))

/-- The differential of the factorization of the resolution with a wide edge at
`(t, v, u, t)`. -/
def dOne (y : Fin 2 ⊕ Fin 2 → R) : Fin 2 ⊕ Fin 2 → R :=
  vec ((C.incl C.v - C.incl C.u) * y (Sum.inr 0)
      + C.t * (C.incl C.v - C.incl C.u) * y (Sum.inr 1))
    (C.u₂ * y (Sum.inr 0) - C.u₁ * y (Sum.inr 1))
    (C.u₁ * y (Sum.inl 0) + C.t * (C.incl C.v - C.incl C.u) * y (Sum.inl 1))
    (C.u₂ * y (Sum.inl 0) - (C.incl C.v - C.incl C.u) * y (Sum.inl 1))

/-- The map `χ₀` at `(t, v, u, t)`, with parameter `0`. -/
def chiZero (x : Fin 2 ⊕ Fin 2 → R) : Fin 2 ⊕ Fin 2 → R :=
  vec ((C.t - C.incl C.v) * x (Sum.inl 0))
    ((C.cq - C.u₂) * x (Sum.inl 0) + x (Sum.inl 1))
    (C.t * x (Sum.inr 0) - C.incl C.v * x (Sum.inr 1))
    (x (Sum.inr 1) - x (Sum.inr 0))

/-- The map `χ₁` at `(t, v, u, t)`, with parameter `0`. -/
def chiOne (y : Fin 2 ⊕ Fin 2 → R) : Fin 2 ⊕ Fin 2 → R :=
  vec (y (Sum.inl 0))
    ((C.t - C.incl C.u) * y (Sum.inl 1) - C.cq * y (Sum.inl 0))
    (y (Sum.inr 0) + C.incl C.u * y (Sum.inr 1))
    (y (Sum.inr 0) + C.t * y (Sum.inr 1))

/-- The differential of the factorization of the arc from `u` to `v`, with the parity
shifted. -/
def dArc (z : Fin 2 → S) : Fin 2 → S :=
  ![-((C.v - C.u) * z 1), -(C.π * z 0)]

/-! ### A negative crossing: division by `t - u` -/

/-- The inclusion of the shifted factorization of the arc in the factorization of the oriented
resolution. -/
def negIncl (z : Fin 2 → S) : Fin 2 ⊕ Fin 2 → R :=
  vec 0 (-C.incl (z 1)) (C.incl (z 0)) 0

/-- The projection of the factorization of the oriented resolution onto the shifted
factorization of the arc. -/
def negProj (x : Fin 2 ⊕ Fin 2 → R) : Fin 2 → S :=
  ![C.eval (x (Sum.inr 0)) - C.eval (x (Sum.inr 1)),
    -C.eval (x (Sum.inl 0) * C.cq) - C.eval (x (Sum.inl 1))]

/-- The retraction of `χ₁`, from the factorization of the oriented resolution to that of the
resolution with a wide edge. -/
def negRetr (x : Fin 2 ⊕ Fin 2 → R) : Fin 2 ⊕ Fin 2 → R :=
  vec (x (Sum.inl 0))
    (C.quot (x (Sum.inl 0) * C.cq) + C.quot (x (Sum.inl 1)))
    (x (Sum.inr 1) + C.t * (C.quot (x (Sum.inr 0)) - C.quot (x (Sum.inr 1))))
    (C.quot (x (Sum.inr 1)) - C.quot (x (Sum.inr 0)))

/-- The polynomial `g` equals `incl π + (incl u - t) * u₂ + cq * (incl v - incl u)`. -/
theorem g_eq :
    C.g = C.incl C.π + (C.incl C.u - C.t) * C.u₂ + C.cq * (C.incl C.v - C.incl C.u) := by
  linear_combination C.rel₂ + C.rel₁

/-- The first polynomial of the wide edge is the polynomial of the arc minus `t` times the second
polynomial of the wide edge. -/
theorem u₁_eq : C.u₁ = C.incl C.π - C.t * C.u₂ := by
  linear_combination C.rel₁

/-- The inclusion `negIncl` is additive. -/
theorem negIncl_add (z z' : Fin 2 → S) : C.negIncl (z + z') = C.negIncl z + C.negIncl z' := by
  refine vec_ext ?_ ?_ ?_ ?_ <;> simp [negIncl, add_comm]

/-- The inclusion `negIncl` is linear over the scalars: `negIncl (s • z) = incl s • negIncl z`. -/
theorem negIncl_smul (s : S) (z : Fin 2 → S) : C.negIncl (s • z) = C.incl s • C.negIncl z := by
  refine vec_ext ?_ ?_ ?_ ?_ <;> simp [negIncl]

/-- The projection `negProj` is additive. -/
theorem negProj_add (x x' : Fin 2 ⊕ Fin 2 → R) :
    C.negProj (x + x') = C.negProj x + C.negProj x' := by
  refine pair_ext ?_ ?_ <;> simp [negProj, add_mul] <;> ring

/-- The projection `negProj` is linear over the scalars: `negProj (incl s • x) = s • negProj x`. -/
theorem negProj_smul (s : S) (x : Fin 2 ⊕ Fin 2 → R) :
    C.negProj (C.incl s • x) = s • C.negProj x := by
  refine pair_ext ?_ ?_ <;> simp [negProj, C.eval_incl, mul_assoc] <;> ring

/-- The retraction `negRetr` is additive. -/
theorem negRetr_add (x x' : Fin 2 ⊕ Fin 2 → R) :
    C.negRetr (x + x') = C.negRetr x + C.negRetr x' := by
  refine vec_ext ?_ ?_ ?_ ?_ <;> simp [negRetr, add_mul] <;> ring

/-- The retraction `negRetr` is linear over the scalars: `negRetr (incl s • x) = incl s • negRetr
x`. -/
theorem negRetr_smul (s : S) (x : Fin 2 ⊕ Fin 2 → R) :
    C.negRetr (C.incl s • x) = C.incl s • C.negRetr x := by
  refine vec_ext ?_ ?_ ?_ ?_ <;> simp [negRetr, C.quot_incl_mul, mul_assoc] <;> ring

/-- The projection `negProj` is a left inverse of the inclusion `negIncl`. -/
theorem negProj_negIncl (z : Fin 2 → S) : C.negProj (C.negIncl z) = z := by
  refine pair_ext ?_ ?_ <;> simp [negProj, negIncl, C.eval_incl]

/-- The inclusion `negIncl` is compatible with the differentials of the shifted arc and of the
oriented resolution: `dZero ∘ negIncl = negIncl ∘ dArc`. -/
theorem dZero_negIncl (z : Fin 2 → S) : C.dZero (C.negIncl z) = C.negIncl (C.dArc z) := by
  refine vec_ext ?_ ?_ ?_ ?_ <;> simp [dZero, negIncl, dArc]

/-- When the division takes place at the scalar `u`, the projection `negProj` is compatible with the
differentials of the oriented resolution and of the shifted arc: `negProj ∘ dZero = dArc ∘ negProj`.
-/
theorem negProj_dZero (hc : C.c = C.u) (x : Fin 2 ⊕ Fin 2 → R) :
    C.negProj (C.dZero x) = C.dArc (C.negProj x) := by
  refine pair_ext ?_ ?_ <;>
  simp only [negProj, dZero, dArc, vec_inl_zero, vec_inl_one, vec_inr_zero, vec_inr_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, C.g_eq, map_add, map_sub, map_mul,
    C.eval_incl, C.eval_t, hc] <;> ring

/-- When the division takes place at the scalar `u`, the projection `negProj` vanishes on the image
of `χ₁`. -/
theorem negProj_chiOne (hc : C.c = C.u) (y : Fin 2 ⊕ Fin 2 → R) :
    C.negProj (C.chiOne y) = 0 := by
  refine pair_ext ?_ ?_ <;>
  simp only [negProj, chiOne, vec_inl_zero, vec_inl_one, vec_inr_zero, vec_inr_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_sub, map_mul,
    C.eval_incl, C.eval_t, hc, Pi.zero_apply] <;> ring

/-- When the division takes place at the scalar `u`, the retraction `negRetr` is a left inverse of
`χ₁`. -/
theorem negRetr_chiOne (hc : C.c = C.u) (y : Fin 2 ⊕ Fin 2 → R) :
    C.negRetr (C.chiOne y) = y := by
  obtain ⟨a₀, s₀, h₀⟩ := C.exists_eq (y (Sum.inl 0))
  obtain ⟨a₁, s₁, h₁⟩ := C.exists_eq (y (Sum.inl 1))
  obtain ⟨a₂, s₂, h₂⟩ := C.exists_eq (y (Sum.inr 0))
  obtain ⟨a₃, s₃, h₃⟩ := C.exists_eq (y (Sum.inr 1))
  obtain ⟨q₁, q₀, hq⟩ := C.exists_eq C.cq
  refine vec_ext ?_ ?_ ?_ ?_ <;>
  simp only [negRetr, chiOne, vec_inl_zero, vec_inl_one, vec_inr_zero, vec_inr_one, ← hc,
    h₀, h₁, h₂, h₃, hq, map_add, map_sub, map_mul, C.quot_mul, C.quot_incl, C.quot_t,
    C.eval_t, C.eval_incl] <;> ring

/-- The composites `negIncl ∘ negProj` and `chiOne ∘ negRetr` add up to the identity when the
division takes place at the scalar `u`. -/
theorem negIncl_negProj_add (hc : C.c = C.u) (x : Fin 2 ⊕ Fin 2 → R) :
    C.negIncl (C.negProj x) + C.chiOne (C.negRetr x) = x := by
  obtain ⟨a₀, s₀, h₀⟩ := C.exists_eq (x (Sum.inl 0))
  obtain ⟨a₁, s₁, h₁⟩ := C.exists_eq (x (Sum.inl 1))
  obtain ⟨a₂, s₂, h₂⟩ := C.exists_eq (x (Sum.inr 0))
  obtain ⟨a₃, s₃, h₃⟩ := C.exists_eq (x (Sum.inr 1))
  obtain ⟨q₁, q₀, hq⟩ := C.exists_eq C.cq
  refine vec_ext ?_ ?_ ?_ ?_ <;>
  simp only [negIncl, negProj, negRetr, chiOne, vec_inl_zero, vec_inl_one, vec_inr_zero,
    vec_inr_one, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ← hc,
    h₀, h₁, h₂, h₃, hq, map_add, map_sub, map_mul, map_neg, C.quot_mul, C.quot_incl, C.quot_t,
    C.eval_t, C.eval_incl] <;> ring

/-- When the division takes place at the scalar `u`, the retraction `negRetr` is compatible with the
differentials of the oriented resolution and of the resolution with a wide edge: `negRetr ∘ dZero =
dOne ∘ negRetr`. -/
theorem negRetr_dZero (hc : C.c = C.u) (x : Fin 2 ⊕ Fin 2 → R) :
    C.negRetr (C.dZero x) = C.dOne (C.negRetr x) := by
  obtain ⟨a₀, s₀, h₀⟩ := C.exists_eq (x (Sum.inl 0))
  obtain ⟨a₁, s₁, h₁⟩ := C.exists_eq (x (Sum.inl 1))
  obtain ⟨a₂, s₂, h₂⟩ := C.exists_eq (x (Sum.inr 0))
  obtain ⟨a₃, s₃, h₃⟩ := C.exists_eq (x (Sum.inr 1))
  obtain ⟨q₁, q₀, hq⟩ := C.exists_eq C.cq
  obtain ⟨b₁, b₀, hb⟩ := C.exists_eq C.u₂
  refine vec_ext ?_ ?_ ?_ ?_ <;>
  simp only [negRetr, dZero, dOne, vec_inl_zero, vec_inl_one, vec_inr_zero,
    vec_inr_one, C.g_eq, C.u₁_eq, ← hc,
    h₀, h₁, h₂, h₃, hq, hb, map_add, map_sub, map_mul, C.quot_mul, C.quot_incl,
    C.quot_t, C.eval_t, C.eval_incl] <;> ring

/-! ### A positive crossing: division by `t - v` -/

/-- A functional on `R`, linear over the scalars, that vanishes on the multiples of `g` and
takes the value `1` at `u₂`; for polynomials, `g = (n + 1) tⁿ` and the functional is the
coefficient of `tⁿ⁻¹` divided by `-(n + 1)`. -/
structure TopCoeff where
  /-- the functional -/
  lam : R →+ S
  lam_incl_mul : ∀ s p, lam (C.incl s * p) = s * lam p
  lam_g_mul : ∀ p, lam (C.g * p) = 0
  lam_u₂ : lam C.u₂ = 1

variable {C}

/-- The projection of `R` along `u₂` onto the kernel of the functional. -/
def TopCoeff.pr (L : C.TopCoeff) (p : R) : R :=
  p - C.incl (L.lam p) * C.u₂

variable (C)

/-- The inclusion of the shifted factorization of the arc in the factorization of the oriented
resolution. -/
def posIncl (z : Fin 2 → S) : Fin 2 ⊕ Fin 2 → R :=
  vec 0 (-(C.u₂ * C.incl (z 1))) (C.u₂ * C.incl (z 0)) 0

/-- The homotopy from the composite of the inclusion of the shifted factorization of the arc
and `χ₀` to zero. -/
def posHtpyArc (z : Fin 2 → S) : Fin 2 ⊕ Fin 2 → R :=
  vec (-C.incl (z 0)) 0 (-C.incl (z 1)) 0

namespace TopCoeff

variable {C} (L : C.TopCoeff)

/-- The projection of the factorization of the oriented resolution onto the shifted
factorization of the arc. -/
def proj (x : Fin 2 ⊕ Fin 2 → R) : Fin 2 → S :=
  ![L.lam (x (Sum.inr 0)), -L.lam (x (Sum.inl 1))]

/-- The section of `χ₀` up to homotopy, from the factorization of the resolution with a wide
edge to that of the oriented resolution. -/
def sect (y : Fin 2 ⊕ Fin 2 → R) : Fin 2 ⊕ Fin 2 → R :=
  vec (C.quot (y (Sum.inl 0)))
    (L.pr (y (Sum.inl 1)) - L.pr (C.quot (y (Sum.inl 0)) * (C.cq - C.u₂)))
    (-L.pr (y (Sum.inr 1)) + L.pr (C.quot (y (Sum.inr 0) + C.t * y (Sum.inr 1))))
    (C.quot (y (Sum.inr 0) + C.t * y (Sum.inr 1)))

/-- The homotopy from `χ₀` after its section to the identity. -/
def htpy (y : Fin 2 ⊕ Fin 2 → R) : Fin 2 ⊕ Fin 2 → R :=
  vec (C.incl (L.lam (y (Sum.inr 1)) - L.lam (C.quot (y (Sum.inr 0) + C.t * y (Sum.inr 1)))))
    0
    (C.incl (L.lam (y (Sum.inl 1)) - L.lam (C.quot (y (Sum.inl 0)) * (C.cq - C.u₂))))
    0

end TopCoeff

end LoopData

end Curl

end KhovanovRozansky
