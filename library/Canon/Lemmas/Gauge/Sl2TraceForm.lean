/-
The trace form on a copy of `sl₂` in a matrix algebra.
-/
import Canon.Lemmas.Gauge.Sl2Span

/-!
# The trace form on the span of an `sl₂` triple

For an `sl₂` triple `(H, E, F)` of complex matrices, the bracket being the commutator, the trace
form `(X, Y) ↦ tr (X * Y)` on the span of `H`, `E`, `F` is a multiple of the trace form of the
`2 × 2` matrices of trace zero, and all `sl₂` triples in the span have the same `tr (h * h)`.

* `IsSl2Triple.trace_mul_of_smul`: the product of `a H + b E + c F` and `a' H + b' E + c' F` has
  trace `tr (E * F) * (2 a a' + b c' + c b')`, and `tr (H * H) = 2 tr (E * F)`.
* `IsSl2Triple.trace_mul_self_eq_of_mem_span`: an `sl₂` triple `(h, e, f)` with `h` and `e` in
  the span has `tr (h * h) = tr (H * H)`.
* `Gauge.sl2Traces_span_triple`: the set of the values `tr (h * h)` on the `sl₂` triples of the
  span has one element.
-/

open scoped Matrix.Norms.L2Operator
open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Gauge

variable {n : Type*} [Fintype n]

/-- The trace of `A * (A * B - B * A)` is zero. -/
theorem trace_mul_commutator_left (A B : Matrix n n ℂ) : (A * (A * B - B * A)).trace = 0 := by
  rw [mul_sub, trace_sub, trace_mul_comm A (A * B), mul_assoc, sub_self]

/-- The trace of `B * (A * B - B * A)` is zero. -/
theorem trace_mul_commutator_right (A B : Matrix n n ℂ) : (B * (A * B - B * A)).trace = 0 := by
  rw [mul_sub, trace_sub, trace_mul_comm B (B * A), mul_assoc, sub_self]

end Gauge

variable {n : Type*} [Fintype n] [DecidableEq n] {H E F : Matrix n n ℂ}

namespace IsSl2Triple

open Gauge

/-- In an `sl₂` triple of complex matrices, `H E - E H = 2 E`. -/
theorem mul_sub_mul_h_e (t : IsSl2Triple H E F) :
    H * E - E * H = (2 : ℂ) • E := by
  rw [← Ring.lie_def, t.lie_h_e_nsmul, ofNat_smul_eq_nsmul ℂ]

/-- In an `sl₂` triple of complex matrices, `H F - F H = -2 F`. -/
theorem mul_sub_mul_h_f (t : IsSl2Triple H E F) :
    H * F - F * H = (-2 : ℂ) • F := by
  rw [← Ring.lie_def, t.lie_h_f_nsmul, neg_smul, ofNat_smul_eq_nsmul ℂ]

/-- In an `sl₂` triple of complex matrices, `E F - F E = H`. -/
theorem mul_sub_mul_e_f (t : IsSl2Triple H E F) :
    E * F - F * E = H := by
  rw [← Ring.lie_def, t.lie_e_f]

/-- In an `sl₂` triple of complex matrices, `tr (H * E) = 0`. -/
theorem trace_h_mul_e (t : IsSl2Triple H E F) : (H * E).trace = 0 := by
  have h := trace_mul_commutator_left H E
  rw [t.mul_sub_mul_h_e, mul_smul_comm, trace_smul, smul_eq_mul] at h
  simpa using h

/-- In an `sl₂` triple of complex matrices, `tr (E * E) = 0`. -/
theorem trace_e_mul_e (t : IsSl2Triple H E F) : (E * E).trace = 0 := by
  have h := trace_mul_commutator_right H E
  rw [t.mul_sub_mul_h_e, mul_smul_comm, trace_smul, smul_eq_mul] at h
  simpa using h

/-- In an `sl₂` triple of complex matrices, `tr (H * F) = 0`. -/
theorem trace_h_mul_f (t : IsSl2Triple H E F) : (H * F).trace = 0 := by
  have h := trace_mul_commutator_left H F
  rw [t.mul_sub_mul_h_f, mul_smul_comm, trace_smul, smul_eq_mul] at h
  simpa using h

/-- In an `sl₂` triple of complex matrices, `tr (F * F) = 0`. -/
theorem trace_f_mul_f (t : IsSl2Triple H E F) : (F * F).trace = 0 := by
  have h := trace_mul_commutator_right H F
  rw [t.mul_sub_mul_h_f, mul_smul_comm, trace_smul, smul_eq_mul] at h
  simpa using h

/-- In an `sl₂` triple of complex matrices, `tr (H * H) = 2 tr (E * F)`. -/
theorem trace_h_mul_h (t : IsSl2Triple H E F) :
    (H * H).trace = 2 * (E * F).trace := by
  have h1 : (H * H).trace = (H * E * F).trace - (H * F * E).trace := by
    have h : (H * H).trace = (H * (E * F - F * E)).trace := by rw [t.mul_sub_mul_e_f]
    rw [h, mul_sub, trace_sub, ← mul_assoc, ← mul_assoc]
  have h2 : 2 * (E * F).trace = (H * E * F).trace - (E * H * F).trace := by
    rw [← smul_eq_mul, ← trace_smul, ← smul_mul_assoc, ← t.mul_sub_mul_h_e, sub_mul, trace_sub]
  rw [h1, h2, trace_mul_cycle H F E]

/-- The trace form on the span of an `sl₂` triple `(H, E, F)` of complex matrices: the product
of `a H + b E + c F` and `a' H + b' E + c' F` has trace `tr (E * F) * (2 a a' + b c' + c b')`,
the second factor being the trace of the product of the matrices `!![a, b; c, -a]` and
`!![a', b'; c', -a']`. -/
theorem trace_mul_of_smul (t : IsSl2Triple H E F) (a b c a' b' c' : ℂ) :
    ((a • H + b • E + c • F) * (a' • H + b' • E + c' • F)).trace =
      (E * F).trace * (2 * a * a' + b * c' + c * b') := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, trace_add, trace_smul, smul_eq_mul]
  rw [t.trace_h_mul_e, t.trace_h_mul_f, t.trace_e_mul_e, t.trace_f_mul_f, trace_mul_comm E H,
    trace_mul_comm F H, trace_mul_comm F E, t.trace_h_mul_e, t.trace_h_mul_f, t.trace_h_mul_h]
  ring

/-- An `sl₂` triple `(h, e, f)` with `h` and `e` in the span of an `sl₂` triple `(H, E, F)` of
complex matrices has `tr (h * h) = tr (H * H)`: for `h = a H + b E + c F` the equation
`h e - e h = 2 e` with `e ≠ 0` in the span gives `a ^ 2 + b c = 1`. -/
theorem trace_mul_self_eq_of_mem_span (t : IsSl2Triple H E F)
    {h e f : Matrix n n ℂ} (s : IsSl2Triple h e f) (hh : h ∈ Submodule.span ℂ {H, E, F})
    (he : e ∈ Submodule.span ℂ {H, E, F}) : (h * h).trace = (H * H).trace := by
  obtain ⟨a, b, c, rfl⟩ := Submodule.mem_span_triple.mp hh
  obtain ⟨a₁, b₁, c₁, rfl⟩ := Submodule.mem_span_triple.mp he
  obtain ⟨m, hm, hHH⟩ := t.exists_nat_trace_mul_self
  have hEF : (E * F).trace = m := by
    have := t.trace_h_mul_h
    rw [hHH] at this
    linear_combination (-1 / 2 : ℂ) * this
  have hm0 : (m : ℂ) ≠ 0 := by
    have : (m : ℂ) ≠ ((0 : ℕ) : ℂ) := fun h0 => by
      have := Nat.cast_injective h0
      omega
    simpa using this
  -- the bracket of the two elements, in the basis
  have hkey : (2 : ℂ) • (a₁ • H + b₁ • E + c₁ • F) =
      (a * b₁ - b * a₁) • ((2 : ℂ) • E) + (a * c₁ - c * a₁) • ((-2 : ℂ) • F) +
        (b * c₁ - c * b₁) • H := by
    have hexp : (a • H + b • E + c • F) * (a₁ • H + b₁ • E + c₁ • F) -
        (a₁ • H + b₁ • E + c₁ • F) * (a • H + b • E + c • F) =
        (a * b₁ - b * a₁) • (H * E - E * H) + (a * c₁ - c * a₁) • (H * F - F * H) +
          (b * c₁ - c * b₁) • (E * F - F * E) := by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
      module
    rw [← s.mul_sub_mul_h_e, hexp, t.mul_sub_mul_h_e, t.mul_sub_mul_h_f, t.mul_sub_mul_e_f]
  have e1 : b * c₁ - c * b₁ - 2 * a₁ = 0 := by
    have h := congrArg (fun Z => (H * Z).trace) hkey
    simp only [mul_add, mul_smul_comm, trace_add, trace_smul, smul_eq_mul, t.trace_h_mul_e,
      t.trace_h_mul_f, hHH] at h
    have h' : (b * c₁ - c * b₁ - 2 * a₁) * (m : ℂ) = 0 := by linear_combination (-1 / 2 : ℂ) * h
    exact (mul_eq_zero.mp h').resolve_right hm0
  have e2 : (a - 1) * b₁ - b * a₁ = 0 := by
    have h := congrArg (fun Z => (F * Z).trace) hkey
    simp only [mul_add, mul_smul_comm, trace_add, trace_smul, smul_eq_mul, t.trace_f_mul_f,
      trace_mul_comm F H, trace_mul_comm F E, t.trace_h_mul_f, hEF] at h
    have h' : ((a - 1) * b₁ - b * a₁) * (m : ℂ) = 0 := by linear_combination (-1 / 2 : ℂ) * h
    exact (mul_eq_zero.mp h').resolve_right hm0
  have e3 : (a + 1) * c₁ - c * a₁ = 0 := by
    have h := congrArg (fun Z => (E * Z).trace) hkey
    simp only [mul_add, mul_smul_comm, trace_add, trace_smul, smul_eq_mul, t.trace_e_mul_e,
      trace_mul_comm E H, t.trace_h_mul_e, hEF] at h
    have h' : ((a + 1) * c₁ - c * a₁) * (m : ℂ) = 0 := by linear_combination (1 / 2 : ℂ) * h
    exact (mul_eq_zero.mp h').resolve_right hm0
  have hdet : a * a + b * c = 1 := by
    by_contra hne
    have hne' : a * a + b * c - 1 ≠ 0 := sub_ne_zero.mpr hne
    have ha₁ : a₁ = 0 := by
      have : (a * a + b * c - 1) * a₁ = 0 := by
        linear_combination (-1 / 2 : ℂ) * ((a * a - 1) * e1 + c * (a + 1) * e2 - b * (a - 1) * e3)
      exact (mul_eq_zero.mp this).resolve_left hne'
    have hb₁ : b₁ = 0 := by
      have : (a * a + b * c - 1) * b₁ = 0 := by
        linear_combination (-1 / 2 : ℂ) *
          (b * (a + 1) * e1 + (b * c - 2 * (a + 1)) * e2 - b * b * e3)
      exact (mul_eq_zero.mp this).resolve_left hne'
    have hc₁ : c₁ = 0 := by
      have : (a * a + b * c - 1) * c₁ = 0 := by
        linear_combination (-1 / 2 : ℂ) *
          (c * (a - 1) * e1 + c * c * e2 + (-2 * (a - 1) - b * c) * e3)
      exact (mul_eq_zero.mp this).resolve_left hne'
    apply s.e_ne_zero
    rw [ha₁, hb₁, hc₁]
    simp
  rw [t.trace_mul_of_smul, hEF, hHH]
  linear_combination (2 * (m : ℂ)) * hdet

end IsSl2Triple

namespace Gauge

/-- The values `tr (h * h)` on the `sl₂` triples in the span of an `sl₂` triple `(H, E, F)` of
complex matrices are all equal to `tr (H * H)`. -/
theorem sl2Traces_span_triple (t : IsSl2Triple H E F) {r : ℝ} (hr : (H * H).trace = r) :
    sl2Traces (Submodule.span ℂ {H, E, F} : Set (Matrix n n ℂ)) = {r} := by
  ext x
  constructor
  · rintro ⟨h, hh, e, he, f, -, s, hx⟩
    rw [t.trace_mul_self_eq_of_mem_span s hh he, hr] at hx
    exact (Complex.ofReal_injective hx).symm
  · rintro rfl
    exact ⟨H, Submodule.subset_span (by simp), E, Submodule.subset_span (by simp), F,
      Submodule.subset_span (by simp), t, hr⟩

end Gauge
