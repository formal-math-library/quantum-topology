import Canon.Lemmas.FurtherNotions.WebsterAdjoint.Diagrams

/-!
# An exact periodic complex of diagrams

The diagrams with two red strands of weight `2` and two black strands have two elements `p` and `q`
with `p q = q p = 0`. When there are no relations between the diagrams but the listed ones, what one
of them kills is a multiple of the other, so they give a periodic exact complex.

## Main definitions

* `FurtherNotions.WebsterTwoTwo.Diagrams.p`, `FurtherNotions.WebsterTwoTwo.Diagrams.q`: the two maps.
* `FurtherNotions.WebsterTwoTwo.Diagrams.IsIndependent`: no other relations.

## Main results

* `FurtherNotions.WebsterTwoTwo.Diagrams.IsIndependent.exists_eq_q_mul`,
  `FurtherNotions.WebsterTwoTwo.Diagrams.IsIndependent.exists_eq_p_mul`: the complex is exact.
-/

namespace FurtherNotions.WebsterTwoTwo.Diagrams

variable {k A : Type*} [Field k] [Ring A] [Algebra k A] (D : Diagrams k A)

/-- The first black strand moves between the red ones after a crossing. -/
def g : A := D.u * D.c₀

/-- There are no relations between the multiples of one crossing by dots but the last. -/
structure IsIndependent : Prop where
  one : ∀ (α β γ δ : k) (m : A), α • D.g + β • (D.x * D.g) + γ • (D.y * D.g) +
    δ • (D.x * (D.y * D.g)) = D.f * m → α = 0 ∧ β = 0 ∧ γ = 0 ∧ δ = 0
  two : ∀ α β : k, α • (D.y * (D.y * D.g)) + β • (D.x * (D.y * (D.y * D.g))) = 0 → α = 0 ∧ β = 0

variable {D}

/-- The straight diagram `a 1` is idempotent. -/
theorem a_one_mul_a_one : D.a 1 * D.a 1 = D.a 1 := D.idem.idem 1

/-- The diagram `g` ends in `a 1`. -/
theorem a_g : D.a 1 * D.g = D.g := by rw [g, ← mul_assoc, D.a_u]

/-- Moving the first black strand between the red ones is impossible when it is there already. -/
theorem u_mul_of_a_one {z : A} (hz : D.a 1 * z = z) : D.u * z = 0 :=
  D.mul_eq_zero (by decide : (0 : Fin 3) ≠ 1) D.u_a hz

/-- The diagram `g` does not fit onto diagrams that end in `a 1`. -/
theorem g_mul_of_a_one {z : A} (hz : D.a 1 * z = z) : D.g * z = 0 :=
  D.mul_eq_zero (by decide : (0 : Fin 3) ≠ 1) (by rw [g, mul_assoc, D.c₀_a]) hz

/-- The crossing in `g` is undone by a dot and another crossing. -/
theorem g_mul_x_mul_c₀ : D.g * (D.x * D.c₀) = D.g := by
  have h := congrArg (D.u * · * D.c₀) D.c₀_x
  simp only [mul_add, add_mul, mul_assoc, D.c₀_c₀, mul_zero, zero_add, D.a_c₀] at h
  rw [g, mul_assoc, h]

/-- An element of `frameOne` is determined by its products with three diagrams. -/
theorem exists_coeff_one {s : A} (hs : s ∈ D.frameOne) : ∃ α β γ : k, s * D.g = α • D.g ∧
    s * D.c₀ = β • D.g ∧ s * (D.x * D.c₀) = β • (D.x * D.g) + γ • D.g ∧
      (α = 0 → β = 0 → γ = 0 → s = 0) := by
  obtain ⟨α, β, γ, rfl⟩ := Submodule.mem_span_triple.1 hs
  have h1 : D.a 1 * D.c₀ = 0 := D.mul_eq_zero (by decide : (1 : Fin 3) ≠ 0) a_one_mul_a_one D.a_c₀
  have h2 : D.u * (D.x * D.c₀) = D.x * D.g := by rw [← mul_assoc, D.u_x, mul_assoc, g]
  have h3 : D.a 1 * (D.x * D.c₀) = 0 := by rw [← mul_assoc, D.x_a, mul_assoc, h1, mul_zero]
  have hg : D.u * D.c₀ = D.g := rfl
  refine ⟨α, β, γ, ?_, ?_, ?_, by rintro rfl rfl rfl; simp⟩
  · simp only [add_mul, smul_mul_assoc, a_g, u_mul_of_a_one a_g, hg, g_mul_of_a_one a_g, smul_zero,
      add_zero]
  · simp only [add_mul, smul_mul_assoc, h1, mul_assoc, D.c₀_c₀, mul_zero, smul_zero, zero_add,
      add_zero, g]
  · simp only [add_mul, smul_mul_assoc, h3, h2, hg, g_mul_x_mul_c₀, smul_zero, zero_add]

/-- **Independence in the normal form of the diagrams that end in `a 1`.** -/
theorem IsIndependent.eq_zero_of_eq_f_mul (h : D.IsIndependent) {s t w r m : A}
    (hs : s ∈ D.frameOne) (ht : t ∈ D.frameOne) (hw : w ∈ D.frameOne) (hr : r ∈ D.frameOne)
    (e : s + D.x * t + D.y * w + D.x * (D.y * r) = D.f * m) : s = 0 ∧ t = 0 ∧ w = 0 ∧ r = 0 := by
  obtain ⟨s₁, s₂, s₃, s4, s5, s6, s7⟩ := exists_coeff_one hs
  obtain ⟨t₁, t₂, t₃, t4, t5, t6, t7⟩ := exists_coeff_one ht
  obtain ⟨w₁, w₂, w₃, w4, w5, w6, w7⟩ := exists_coeff_one hw
  obtain ⟨r₁, r₂, r₃, r4, r5, r6, r7⟩ := exists_coeff_one hr
  have e1 := congrArg (· * D.g) e
  have e2 := congrArg (· * D.c₀) e
  have e3 := congrArg (· * (D.x * D.c₀)) e
  simp only [add_mul, mul_assoc, s4, t4, w4, r4, mul_smul_comm] at e1
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h.one _ _ _ _ _ e1
  simp only [add_mul, mul_assoc, s5, t5, w5, r5, mul_smul_comm] at e2
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h.one _ _ _ _ _ e2
  simp only [add_mul, mul_assoc, s6, t6, w6, r6, mul_smul_comm, zero_smul, zero_add] at e3
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h.one _ _ _ _ _ e3
  exact ⟨s7 rfl rfl rfl, t7 rfl rfl rfl, w7 rfl rfl rfl, r7 rfl rfl rfl⟩

variable (D) in
/-- The crossing of the black strands behind the red ones, before both move between them. -/
def h : A := D.v * D.g

/-- The diagram `h` ends in `a 2`. -/
theorem a_h : D.a 2 * D.h = D.h := by rw [h, ← mul_assoc, D.a_v]

/-- A second crossing of the two black strands of `h` gives zero. -/
theorem c₂_h : D.c₂ * D.h = 0 := by
  rw [h, g, ← mul_assoc D.v, ← mul_assoc D.c₂, ← D.v_u_c₀, mul_assoc, mul_assoc, D.c₀_c₀, mul_zero,
    mul_zero]

/-- A dot between two crossings of the black strands of `h` cancels one of them. -/
theorem c₂_x_h : D.c₂ * (D.x * D.h) = D.h := by
  rw [← mul_assoc, D.c₂_x, add_mul, mul_assoc, c₂_h, mul_zero, zero_add, a_h]

/-- Moving the second black strand of `h` back leaves two dots on it. -/
theorem f_h : D.f * D.h = D.y * (D.y * D.g) := by
  rw [h, ← mul_assoc, D.f_v, mul_assoc, mul_assoc, a_g]

/-- An element of `frameTwo` is determined by its products with three diagrams. -/
theorem exists_coeff_two {s : A} (hs : s ∈ D.frameTwo) : ∃ α β γ : k, s * D.h = α • D.h ∧
    s * D.g = β • D.h ∧ s * D.c₀ = γ • D.h ∧ s * D.x = D.x * s ∧
      (α = 0 → β = 0 → γ = 0 → s = 0) := by
  obtain ⟨α, β, γ, rfl⟩ := Submodule.mem_span_triple.1 hs
  have h22 : D.a 2 * D.a 2 = D.a 2 := D.idem.idem 2
  have hvu : D.v * D.u * D.a 0 = D.v * D.u := by rw [mul_assoc, D.u_a]
  have h1 : D.a 2 * D.g = 0 := D.mul_eq_zero (by decide : (2 : Fin 3) ≠ 1) h22 a_g
  have h2 : D.a 2 * D.c₀ = 0 := D.mul_eq_zero (by decide : (2 : Fin 3) ≠ 0) h22 D.a_c₀
  have h3 : D.v * D.h = 0 := D.mul_eq_zero (by decide : (1 : Fin 3) ≠ 2) D.v_a a_h
  have h4 : D.v * D.c₀ = 0 := D.mul_eq_zero (by decide : (1 : Fin 3) ≠ 0) D.v_a D.a_c₀
  have h5 : D.v * D.u * D.h = 0 := D.mul_eq_zero (by decide : (0 : Fin 3) ≠ 2) hvu a_h
  have h6 : D.v * D.u * D.g = 0 := D.mul_eq_zero (by decide : (0 : Fin 3) ≠ 1) hvu a_g
  have h7 : D.v * D.g = D.h := rfl
  have h8 : D.v * D.u * D.c₀ = D.h := mul_assoc _ _ _
  refine ⟨α, β, γ, ?_, ?_, ?_, ?_, by rintro rfl rfl rfl; simp⟩
  · simp only [add_mul, smul_mul_assoc, a_h, h3, h5, smul_zero, add_zero]
  · simp only [add_mul, smul_mul_assoc, h1, h7, h6, smul_zero, add_zero, zero_add]
  · simp only [add_mul, smul_mul_assoc, h2, h4, h8, smul_zero, zero_add]
  · simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, D.x_a, D.v_x, mul_assoc, D.u_x]
    rw [← mul_assoc D.v, D.v_x, mul_assoc]

/-- **Independence in the normal form of the diagrams that end in `a 2`.** -/
theorem IsIndependent.a_two_mul_eq_zero (h : D.IsIndependent) {m : A} (hm : D.f * m = 0) :
    D.a 2 * m = 0 := by
  obtain ⟨s, hs, t, ht, w, hw, r, hr, e⟩ := D.a_two_mul_mem_formsTwo m
  have e' : D.f * (s + D.x * t + D.c₂ * w + D.x * (D.c₂ * r)) = 0 := by
    rw [← e, ← mul_assoc, D.f_a, hm]
  obtain ⟨s₁, s₂, s₃, s4, s5, s6, s7, s8⟩ := exists_coeff_two hs
  obtain ⟨t₁, t₂, t₃, t4, t5, t6, t7, t8⟩ := exists_coeff_two ht
  obtain ⟨w₁, w₂, w₃, w4, w5, w6, w7, w8⟩ := exists_coeff_two hw
  obtain ⟨r₁, r₂, r₃, r4, r5, r6, r7, r8⟩ := exists_coeff_two hr
  have key : ∀ {z : A} {α β γ δ : k}, s * z = α • D.h → t * z = β • D.h → w * z = γ • D.h →
      r * z = δ • D.h → α = 0 ∧ β = 0 ∧ γ = 0 ∧ δ = 0 := fun {z α β γ δ} h1 h2 h3 h4 => by
    have h5 := congrArg (· * z) e'
    have h6 := congrArg (· * (D.x * z)) e'
    have hx : ∀ {p : A} {c : k}, p * D.x = D.x * p → p * z = c • D.h →
        p * (D.x * z) = c • (D.x * D.h) := fun {p c} e1 e2 => by
      rw [← mul_assoc, e1, mul_assoc, e2, mul_smul_comm]
    have hf : D.f * (D.x * D.h) = D.x * (D.y * (D.y * D.g)) := by
      rw [← mul_assoc, D.f_x, mul_assoc, f_h]
    simp only [mul_assoc, add_mul, h1, h2, h3, h4, mul_smul_comm, c₂_h, mul_zero, smul_zero,
      add_zero, zero_mul, mul_add, f_h, hf] at h5
    obtain ⟨rfl, rfl⟩ := h.two _ _ h5
    simp only [mul_assoc, add_mul, hx s7 h1, hx t7 h2, hx w7 h3, hx r7 h4, mul_smul_comm, c₂_x_h,
      zero_smul, mul_zero, zero_add, zero_mul, mul_add, f_h, hf] at h6
    obtain ⟨rfl, rfl⟩ := h.two _ _ h6
    exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨rfl, rfl, rfl, rfl⟩ := key s4 t4 w4 r4
  obtain ⟨rfl, rfl, rfl, rfl⟩ := key s5 t5 w5 r5
  obtain ⟨rfl, rfl, rfl, rfl⟩ := key s6 t6 w6 r6
  rw [e, s8 rfl rfl rfl, t8 rfl rfl rfl, w8 rfl rfl rfl, r8 rfl rfl rfl]
  simp

variable (D) in
/-- The first map of the periodic complex. -/
def p : A := D.x * D.a 1 + D.y * D.a 1 + D.f + D.v - (D.x * D.a 2 + D.x * D.a 2)

variable (D) in
/-- The second map of the periodic complex. -/
def q : A := D.x * D.a 1 - D.y * D.a 1 + D.f + D.v

/-- The part of `p` that ends in `a 1`. -/
theorem a_one_mul_p : D.a 1 * D.p = D.x * D.a 1 + D.y * D.a 1 + D.f := by
  have h1 : D.a 1 * D.a 1 = D.a 1 := D.idem.idem 1
  have h2 : D.a 1 * D.v = 0 := D.mul_eq_zero (by decide : (1 : Fin 3) ≠ 2) h1 D.a_v
  have h3 : D.a 1 * D.a 2 = 0 := D.idem.ortho (by decide)
  simp only [p, mul_add, mul_sub, D.a_f, h2, ← mul_assoc, D.x_a, D.y_a]
  simp only [mul_assoc, h1, h3, mul_zero, add_zero, sub_zero]

/-- The part of `p` that ends in `a 2`. -/
theorem a_two_mul_p : D.a 2 * D.p = D.v - (D.x * D.a 2 + D.x * D.a 2) := by
  have h1 : D.a 2 * D.a 2 = D.a 2 := D.idem.idem 2
  have h2 : D.a 2 * D.f = 0 := D.mul_eq_zero (by decide : (2 : Fin 3) ≠ 1) h1 D.a_f
  have h3 : D.a 2 * D.a 1 = 0 := D.idem.ortho (by decide)
  simp only [p, mul_add, mul_sub, D.a_v, h2, ← mul_assoc, D.x_a, D.y_a]
  simp only [mul_assoc, h1, h3, mul_zero, add_zero, zero_add]

/-- The part of `q` that ends in `a 1`. -/
theorem a_one_mul_q : D.a 1 * D.q = D.x * D.a 1 - D.y * D.a 1 + D.f := by
  have h1 : D.a 1 * D.a 1 = D.a 1 := D.idem.idem 1
  have h2 : D.a 1 * D.v = 0 := D.mul_eq_zero (by decide : (1 : Fin 3) ≠ 2) h1 D.a_v
  simp only [q, mul_add, mul_sub, D.a_f, h2, ← mul_assoc, D.x_a, D.y_a]
  simp only [mul_assoc, h1, add_zero]

/-- The part of `q` that ends in `a 2`. -/
theorem a_two_mul_q : D.a 2 * D.q = D.v := by
  have h1 : D.a 2 * D.a 2 = D.a 2 := D.idem.idem 2
  have h2 : D.a 2 * D.f = 0 := D.mul_eq_zero (by decide : (2 : Fin 3) ≠ 1) h1 D.a_f
  have h3 : D.a 2 * D.a 1 = 0 := D.idem.ortho (by decide)
  simp only [q, mul_add, mul_sub, D.a_v, h2, ← mul_assoc, D.x_a, D.y_a]
  simp only [mul_assoc, h3, mul_zero, add_zero, zero_add, sub_zero]

/-- The product of `p` with a diagram, by where the diagram ends. -/
theorem p_mul (z : A) : D.p * z = D.x * (D.a 1 * z) + D.y * (D.a 1 * z) + D.f * (D.a 2 * z) +
    D.v * (D.a 1 * z) - (D.x * (D.a 2 * z) + D.x * (D.a 2 * z)) := by
  rw [← mul_assoc D.f, D.f_a, ← mul_assoc D.v, D.v_a, p]
  noncomm_ring

/-- The product of `q` with a diagram, by where the diagram ends. -/
theorem q_mul (z : A) : D.q * z = D.x * (D.a 1 * z) - D.y * (D.a 1 * z) + D.f * (D.a 2 * z) +
    D.v * (D.a 1 * z) := by
  rw [← mul_assoc D.f, D.f_a, ← mul_assoc D.v, D.v_a, q]
  noncomm_ring

/-- The map `p` ends in the diagrams with a black strand between the red ones. -/
theorem a_mul_p : (D.a 1 + D.a 2) * D.p = D.p := by
  rw [add_mul, a_one_mul_p, a_two_mul_p, p]
  abel

/-- The map `q` ends in the diagrams with a black strand between the red ones. -/
theorem a_mul_q : (D.a 1 + D.a 2) * D.q = D.q := by
  rw [add_mul, a_one_mul_q, a_two_mul_q, q]

/-- The dots on the two black strands of `f` have the sum zero. -/
theorem x_f_add_y_f : D.x * D.f + D.y * D.f = 0 := by
  have h := congrArg (D.f * ·) D.y_two
  simp only [← mul_assoc, D.f_y, mul_neg, D.f_x] at h
  rw [mul_assoc, D.f_a, mul_assoc, D.f_a] at h
  rw [h, add_neg_cancel]

/-- The dots on the two black strands of `v` have the sum zero. -/
theorem x_v_add_y_v : D.x * D.v + D.y * D.v = 0 := by
  rw [D.y_of_two D.a_v, add_neg_cancel]

/-- The composite of `q` followed by `p` is zero. -/
theorem p_mul_q : D.p * D.q = 0 := by
  have h1 : D.y * (D.x * D.a 1) = D.x * (D.y * D.a 1) := by rw [← mul_assoc, D.y_x, mul_assoc]
  have h2 : D.v * (D.x * D.a 1) = D.x * D.v := by rw [← mul_assoc, D.v_x, mul_assoc, D.v_a]
  have h3 : D.v * (D.y * D.a 1) = D.y * D.v := by rw [← mul_assoc, D.v_y, mul_assoc, D.v_a]
  rw [p_mul, a_one_mul_q, a_two_mul_q]
  simp only [mul_add, mul_sub, D.x_x_one, D.f_v, D.v_f, D.y_y_two, h1, h2, h3]
  linear_combination (norm := abel) x_f_add_y_f (D := D) - x_v_add_y_v (D := D)

/-- The composite of `p` followed by `q` is zero. -/
theorem q_mul_p : D.q * D.p = 0 := by
  have h1 : D.y * (D.x * D.a 1) = D.x * (D.y * D.a 1) := by rw [← mul_assoc, D.y_x, mul_assoc]
  have h2 : D.v * (D.x * D.a 1) = D.x * D.v := by rw [← mul_assoc, D.v_x, mul_assoc, D.v_a]
  have h3 : D.v * (D.y * D.a 1) = D.y * D.v := by rw [← mul_assoc, D.v_y, mul_assoc, D.v_a]
  have h4 : D.f * (D.x * D.a 2) = D.x * D.f := by rw [← mul_assoc, D.f_x, mul_assoc, D.f_a]
  rw [q_mul, a_one_mul_p, a_two_mul_p]
  simp only [mul_add, mul_sub, D.x_x_one, D.f_v, D.v_f, D.y_y_two, h1, h2, h3, h4]
  linear_combination (norm := abel) x_v_add_y_v (D := D) - x_f_add_y_f (D := D)

/-- The last term of `p` is the difference of the two dots between the red strands. -/
theorem p_eq : D.p = D.x * D.a 1 + D.y * D.a 1 + D.f + D.v - (D.x * D.a 2 - D.y * D.a 2) := by
  rw [D.y_two, sub_neg_eq_add, p]

/-- The difference in `p` cannot be replaced by the sum of the two dots, which is zero between the
red strands: the composite with `q` would not vanish. -/
theorem IsIndependent.q_mul_ne_zero (h : D.IsIndependent) (h2 : (2 : k) ≠ 0) :
    D.q * (D.x * D.a 1 + D.y * D.a 1 + D.f + D.v - (D.x * D.a 2 + D.y * D.a 2)) ≠ 0 := by
  have h1 : D.q * (D.x * D.a 2) = D.x * D.f := by
    have h3 : D.a 1 * (D.x * D.a 2) = 0 := by
      rw [← mul_assoc, D.x_a, mul_assoc, D.idem.ortho (by decide), mul_zero]
    have h4 : D.a 2 * (D.x * D.a 2) = D.x * D.a 2 := by
      rw [← mul_assoc, D.x_a, mul_assoc, (D.idem.idem 2).eq]
    rw [q_mul, h3, h4, ← mul_assoc D.f, D.f_x, mul_assoc, D.f_a]
    simp
  intro h5
  have h6 : D.x * D.f + D.x * D.f = 0 := by
    rw [D.y_two, add_neg_cancel, sub_zero] at h5
    rw [← h1, ← mul_add, ← h5, ← sub_eq_zero, ← neg_eq_zero, neg_sub, ← mul_sub]
    exact q_mul_p
  have h7 := congrArg (· * D.h) h6
  simp only [add_mul, mul_assoc, f_h, zero_mul] at h7
  exact h2 (h.two 0 2 (by rw [zero_smul, zero_add, two_smul, h7])).2

/-- The complex is exact where the second map arrives. -/
theorem IsIndependent.exists_eq_q_mul (h : D.IsIndependent) (z : A) (hz : D.p * z = 0) :
    ∃ z', (D.a 1 + D.a 2) * z = D.q * z' := by
  have e1 : D.x * (D.a 1 * z) + D.y * (D.a 1 * z) + D.f * z = 0 := by
    rw [← mul_zero (D.a 1), ← hz, ← mul_assoc (D.a 1) D.p, a_one_mul_p]
    noncomm_ring
  obtain ⟨s, hs, t, ht, w, hw, r, hr, m, e⟩ := D.a_one_mul_mem_formsOne z
  have ht' := D.a_mul_of_mem_frameOne ht
  have hw' := D.a_mul_of_mem_frameOne hw
  have hr' := D.a_mul_of_mem_frameOne hr
  rw [e, D.x_mul_form ht' hr', D.y_mul_form hw' hr'] at e1
  obtain ⟨-, rfl, -, h3⟩ := h.eq_zero_of_eq_f_mul (s := 0) (t := s) (w := s) (r := t + w)
    (m := -(D.x * m + (D.v * w + D.x * (D.v * r) + D.y * m) + z)) (zero_mem _) hs hs
    (add_mem ht hw) (by linear_combination (norm := noncomm_ring) e1)
  obtain rfl : t = -w := eq_neg_of_add_eq_zero_left h3
  have hxr : D.a 1 * (D.x * r) = D.x * r := by rw [← mul_assoc, D.x_a, mul_assoc, hr']
  have hy : D.a 1 * (-w - D.x * r) = -w - D.x * r := by rw [mul_sub, mul_neg, hw', hxr]
  have hv : D.v * (D.x * r) = D.x * (D.v * r) := by rw [← mul_assoc, D.v_x, mul_assoc]
  have hf : D.f * (D.x * m) + D.f * (D.y * m) = 0 := by
    rw [← mul_assoc, D.f_x, ← mul_assoc D.f, D.f_y, ← add_mul, x_f_add_y_f, zero_mul]
  have h4 : D.a 2 * (z - D.v * (-w - D.x * r)) = 0 := h.a_two_mul_eq_zero (by
    linear_combination (norm := noncomm_ring) e1 - hf + D.f * hv)
  rw [mul_sub, ← mul_assoc (D.a 2) D.v, D.a_v, sub_eq_zero] at h4
  have h12 : D.a 1 * (-w - D.x * r + D.a 2 * m) = -w - D.x * r := by
    rw [mul_add, hy, ← mul_assoc, D.idem.ortho (by decide), zero_mul, add_zero]
  have h21 : D.a 2 * (-w - D.x * r + D.a 2 * m) = D.a 2 * m := by
    rw [mul_add, ← mul_assoc, (D.idem.idem 2).eq, ← hy, ← mul_assoc, D.idem.ortho (by decide),
      zero_mul, zero_add]
  refine ⟨-w - D.x * r + D.a 2 * m, ?_⟩
  have h5 := D.x_x_of_one hr'
  have h6 : D.y * (D.x * r) = D.x * (D.y * r) := by rw [← mul_assoc, D.y_x, mul_assoc]
  rw [add_mul, e, h4, q_mul, h12, h21, ← mul_assoc D.f, D.f_a]
  linear_combination (norm := noncomm_ring) h5 - h6

/-- The complex is exact where the first map arrives. -/
theorem IsIndependent.exists_eq_p_mul (h : D.IsIndependent) (z : A) (hz : D.q * z = 0) :
    ∃ z', (D.a 1 + D.a 2) * z = D.p * z' := by
  have e1 : D.x * (D.a 1 * z) - D.y * (D.a 1 * z) + D.f * z = 0 := by
    rw [← mul_zero (D.a 1), ← hz, ← mul_assoc (D.a 1) D.q, a_one_mul_q]
    noncomm_ring
  obtain ⟨s, hs, t, ht, w, hw, r, hr, m, e⟩ := D.a_one_mul_mem_formsOne z
  have ht' := D.a_mul_of_mem_frameOne ht
  have hw' := D.a_mul_of_mem_frameOne hw
  have hr' := D.a_mul_of_mem_frameOne hr
  rw [e, D.x_mul_form ht' hr', D.y_mul_form hw' hr'] at e1
  obtain ⟨-, rfl, -, h3⟩ := h.eq_zero_of_eq_f_mul (s := 0) (t := s) (w := -s) (r := w - t)
    (m := -(D.x * m - (D.v * w + D.x * (D.v * r) + D.y * m) + z)) (zero_mem _) hs (neg_mem hs)
    (sub_mem hw ht) (by linear_combination (norm := noncomm_ring) e1)
  obtain rfl : w = t := sub_eq_zero.1 h3
  have hxr : D.a 1 * (D.x * r) = D.x * r := by rw [← mul_assoc, D.x_a, mul_assoc, hr']
  have hy : D.a 1 * (w + D.x * r) = w + D.x * r := by rw [mul_add, hw', hxr]
  have hv : D.v * (D.x * r) = D.x * (D.v * r) := by rw [← mul_assoc, D.v_x, mul_assoc]
  have h4 : D.a 2 * (z - D.v * (w + D.x * r) + (D.x * m - D.y * m)) = 0 := h.a_two_mul_eq_zero (by
    linear_combination (norm := noncomm_ring) e1 - D.f * hv)
  have h12 : D.a 1 * (w + D.x * r + D.a 2 * m) = w + D.x * r := by
    rw [mul_add, hy, ← mul_assoc, D.idem.ortho (by decide), zero_mul, add_zero]
  have h21 : D.a 2 * (w + D.x * r + D.a 2 * m) = D.a 2 * m := by
    rw [mul_add, ← mul_assoc, (D.idem.idem 2).eq, ← hy, ← mul_assoc, D.idem.ortho (by decide),
      zero_mul, zero_add]
  refine ⟨w + D.x * r + D.a 2 * m, ?_⟩
  have h5 := D.x_x_of_one hr'
  have h6 : D.y * (D.x * r) = D.x * (D.y * r) := by rw [← mul_assoc, D.y_x, mul_assoc]
  have h7 : D.a 2 * z = D.v * (w + D.x * r) - (D.x * (D.a 2 * m) + D.x * (D.a 2 * m)) := by
    have h8 : D.y * (D.a 2 * m) = -(D.x * (D.a 2 * m)) := D.y_of_two (by
      rw [← mul_assoc, (D.idem.idem 2).eq])
    rw [mul_add, mul_sub, mul_sub, ← mul_assoc (D.a 2) D.v, D.a_v, ← mul_assoc (D.a 2) D.x, D.x_a,
      ← mul_assoc (D.a 2) D.y, D.y_a, mul_assoc D.x, mul_assoc D.y, h8] at h4
    linear_combination (norm := noncomm_ring) h4
  rw [add_mul, e, h7, p_mul, h12, h21, ← mul_assoc D.f, D.f_a]
  linear_combination (norm := noncomm_ring) -h5 - h6

end FurtherNotions.WebsterTwoTwo.Diagrams
