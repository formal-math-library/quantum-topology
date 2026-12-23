/-
The trace of a generated tower is tracial.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Tower
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Tactic.LinearCombination

/-!
# The trace of a generated tower

In a tower of algebras with the relations of Tuba and Wenzl in which each level is spanned by the
products of the level below with `1`, the last crossing or the last cup over a cap, the iterated
expectation is a trace.

Turning an element `a` of a level between the crossing and the cup over a cap above it is a
bimodule map over the level below: it carries `1` to `r⁻¹`, the crossing to the cup over a cap and
the cup over a cap to the inverse crossing. It does not depend on the direction of the turn and is
symmetric for the trace, which moves the generators around by induction on the level.

* `FurtherTheory.AssociatedFusion.trace_comm`: the trace of a generated tower over a commutative
  bottom level is tracial.
-/

open TubaWenzl

namespace FurtherTheory.AssociatedFusion

universe u v

variable {k : Type u} [Field k] {P : Param k} {A : ℕ → Type v} [∀ n, Ring (A n)]
  [∀ n, Algebra k (A n)] (T : Tower P A)

/-- The expectation of `x a y` for an element `a` of the level below. -/
def sandwich (n : ℕ) (x y : A (n + 2)) : A (n + 1) →ₗ[k] A (n + 1) :=
  T.cond (n + 1) ∘ₗ LinearMap.mulLeft k x ∘ₗ LinearMap.mulRight k y ∘ₗ
    (T.incl (n + 1)).toLinearMap

theorem sandwich_apply (n : ℕ) (x y : A (n + 2)) (a : A (n + 1)) :
    sandwich T n x y a = T.cond (n + 1) (x * T.incl (n + 1) a * y) := by
  simp [sandwich, mul_assoc]

/-- The inverse crossing by the skein relation. -/
theorem coe_inv_g (n : ℕ) :
    (((T.g n)⁻¹ : (A (n + 2))ˣ) : A (n + 2)) = T.g n - P.eta • (1 - T.e n) := by
  rw [← T.skein n, sub_sub_cancel]

/-- The expectation of `1`. -/
theorem cond_one (n : ℕ) : T.cond n 1 = P.d • (1 : A n) := by
  have h := T.cond_incl n 1
  rwa [map_one] at h

/-- The expectation of the inverse crossing. -/
theorem cond_inv_g (n : ℕ) :
    T.cond (n + 1) (((T.g n)⁻¹ : (A (n + 2))ˣ) : A (n + 2)) = (P.r : k)⁻¹ • 1 := by
  have h := P.skein
  rw [coe_inv_g, map_sub, map_smul, map_sub, T.cond_g, T.cond_e, cond_one, smul_sub, smul_smul]
  have e : (P.r : k)⁻¹ = P.r - P.eta * P.d + P.eta := by
    rw [Param.eta]
    linear_combination -h
  rw [e, add_smul, sub_smul, sub_sub_eq_add_sub, add_sub_right_comm]

/-- The turn is a bimodule map over the level below. -/
theorem sandwich_mul_mul (n : ℕ) {x y : A (n + 3)}
    (hx : ∀ a, Commute x (T.incl (n + 2) (T.incl (n + 1) a)))
    (hy : ∀ a, Commute y (T.incl (n + 2) (T.incl (n + 1) a))) (a b : A (n + 1)) (z : A (n + 2)) :
    sandwich T (n + 1) x y (T.incl (n + 1) a * z * T.incl (n + 1) b) =
      T.incl (n + 1) a * sandwich T (n + 1) x y z * T.incl (n + 1) b := by
  rw [sandwich_apply, sandwich_apply, ← T.cond_mul_left (n + 2), ← T.cond_mul_right (n + 2)]
  refine congrArg (T.cond (n + 2)) ?_
  rw [map_mul (T.incl (n + 2)), map_mul (T.incl (n + 2)), ← mul_assoc, ← mul_assoc, (hx a).eq]
  simp only [mul_assoc]
  rw [(hy b).eq]

/-- The turns of the generators. -/
theorem sandwich_g_e (n : ℕ) :
    sandwich T (n + 1) (T.g (n + 1)) (T.e (n + 1)) 1 = (P.r : k)⁻¹ • 1 ∧
      sandwich T (n + 1) (T.g (n + 1)) (T.e (n + 1)) (T.g n) = T.e n ∧
      sandwich T (n + 1) (T.g (n + 1)) (T.e (n + 1)) (T.e n) = ((T.g n)⁻¹ : (A (n + 2))ˣ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sandwich_apply, map_one, mul_one, T.g_mul_e, map_smul, T.cond_e]
  · rw [sandwich_apply, T.g_g_e', T.cond_mul_left, T.cond_e, mul_one]
  · have h : (T.g (n + 1) : A (n + 3)) * T.incl (n + 2) (T.e n) * T.e (n + 1) =
        T.incl (n + 2) ((T.g n)⁻¹ : (A (n + 2))ˣ) * T.e (n + 1) := by
      conv_rhs => rw [← T.e_e_e n, ← T.g_g_e n]
      simp only [← mul_assoc]
      rw [← map_mul, Units.inv_mul, map_one, one_mul]
    rw [sandwich_apply, h, T.cond_mul_left, T.cond_e, mul_one]

/-- The turns of the generators in the other direction. -/
theorem sandwich_e_g (n : ℕ) :
    sandwich T (n + 1) (T.e (n + 1)) (T.g (n + 1)) 1 = (P.r : k)⁻¹ • 1 ∧
      sandwich T (n + 1) (T.e (n + 1)) (T.g (n + 1)) (T.g n) = T.e n ∧
      sandwich T (n + 1) (T.e (n + 1)) (T.g (n + 1)) (T.e n) = ((T.g n)⁻¹ : (A (n + 2))ˣ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sandwich_apply, map_one, mul_one, T.e_mul_g, map_smul, T.cond_e]
  · rw [sandwich_apply, T.e_g_g', T.cond_mul_right, T.cond_e, one_mul]
  · have h : T.e (n + 1) * T.incl (n + 2) (T.e n) * (T.g (n + 1) : A (n + 3)) =
        T.e (n + 1) * T.incl (n + 2) ((T.g n)⁻¹ : (A (n + 2))ˣ) := by
      conv_rhs => rw [← T.e_e_e n, mul_assoc (T.e (n + 1)), ← T.e_g_g n]
      simp only [mul_assoc]
      rw [← map_mul, Units.mul_inv, map_one, mul_one]
    rw [sandwich_apply, h, T.cond_mul_right, T.cond_e, one_mul]

/-- **Both turns agree.** Between the crossing and the cup over a cap an element has the same
expectation in both orders. -/
theorem sandwich_eq (hT : T.IsGenerated) (n : ℕ) :
    sandwich T n (T.g n) (T.e n) = sandwich T n (T.e n) (T.g n) := by
  rcases n with _ | n
  · ext a
    obtain ⟨a, rfl⟩ := hT.1 a
    rw [sandwich_apply, sandwich_apply, (T.commute_g 0 a).eq, (T.commute_e 0 a).eq, mul_assoc,
      mul_assoc, T.g_mul_e, T.e_mul_g]
  · obtain ⟨h₁, h₂, h₃⟩ := sandwich_g_e T n
    obtain ⟨k₁, k₂, k₃⟩ := sandwich_e_g T n
    refine LinearMap.ext_on (hT.2 n) ?_
    rintro _ ⟨a, b, rfl | rfl | rfl⟩
    · rw [← mul_one (T.incl (n + 1) a), sandwich_mul_mul _ _ (T.commute_g _) (T.commute_e _),
        sandwich_mul_mul _ _ (T.commute_e _) (T.commute_g _), h₁, k₁]
    · rw [sandwich_mul_mul _ _ (T.commute_g _) (T.commute_e _),
        sandwich_mul_mul _ _ (T.commute_e _) (T.commute_g _), h₂, k₂]
    · rw [sandwich_mul_mul _ _ (T.commute_g _) (T.commute_e _),
        sandwich_mul_mul _ _ (T.commute_e _) (T.commute_g _), h₃, k₃]

/-- The expectation of an element between two crossings. -/
theorem sandwich_g_g (n : ℕ) (a : A (n + 1)) :
    sandwich T n (T.g n) (T.g n) a =
      T.incl n (T.cond n a) + P.eta • ((P.r : k) • a - sandwich T n (T.g n) (T.e n) a) := by
  have h := T.cond_conj n a
  rw [coe_inv_g, mul_sub, mul_smul_comm, mul_sub, mul_one, map_sub, map_smul, map_sub,
    T.cond_mul_right, T.cond_g, smul_one_mul] at h
  rw [← h, sandwich_apply, sandwich_apply, sub_add_cancel]

/-- Conjugation by the inverse crossing. -/
theorem cond_conj_inv (hT : T.IsGenerated) (n : ℕ) (a : A (n + 1)) :
    T.cond (n + 1) (((T.g n)⁻¹ : (A (n + 2))ˣ) * T.incl (n + 1) a * T.g n) =
      T.incl n (T.cond n a) := by
  have h := sandwich_g_g T n a
  rw [sandwich_eq T hT, sandwich_apply, sandwich_apply] at h
  rw [coe_inv_g, sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, sub_mul, sub_mul, one_mul,
    map_sub, map_smul, map_sub, T.cond_mul_left, T.cond_g, mul_smul_one, h, add_sub_cancel_right]

/-- The pairs of a generator of a level and its turn. -/
def IsTurn (n : ℕ) (x y : A (n + 2)) : Prop :=
  x = 1 ∧ y = (P.r : k)⁻¹ • 1 ∨ x = T.g n ∧ y = T.e n ∨ x = T.e n ∧ y = ((T.g n)⁻¹ : (A (n + 2))ˣ)

/-- The products with the generators span a level. -/
theorem span_isTurn (hT : T.IsGenerated) (n : ℕ) :
    Submodule.span k {z : A (n + 2) | ∃ a b x y, IsTurn T n x y ∧
      z = T.incl (n + 1) a * x * T.incl (n + 1) b} = ⊤ := by
  rw [eq_top_iff, ← hT.2 n]
  refine Submodule.span_mono ?_
  rintro _ ⟨a, b, rfl | rfl | rfl⟩
  · exact ⟨a, b, _, _, Or.inl ⟨rfl, rfl⟩, by rw [mul_one]⟩
  · exact ⟨a, b, _, _, Or.inr (Or.inl ⟨rfl, rfl⟩), rfl⟩
  · exact ⟨a, b, _, _, Or.inr (Or.inr ⟨rfl, rfl⟩), rfl⟩

/-- The turn of a product with a generator. -/
theorem sandwich_of_isTurn {n : ℕ} {x y : A (n + 2)} (h : IsTurn T n x y) (a b : A (n + 1)) :
    sandwich T (n + 1) (T.g (n + 1)) (T.e (n + 1)) (T.incl (n + 1) a * x * T.incl (n + 1) b) =
      T.incl (n + 1) a * y * T.incl (n + 1) b := by
  obtain ⟨h₁, h₂, h₃⟩ := sandwich_g_e T n
  rw [sandwich_mul_mul _ _ (T.commute_g _) (T.commute_e _)]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [h₁]
  · rw [h₂]
  · rw [h₃]

/-- Of two generators either one can be turned. -/
theorem sandwich_isTurn (hT : T.IsGenerated) {n : ℕ} {x y z w : A (n + 2)} (h : IsTurn T n x y)
    (h' : IsTurn T n z w) (a : A (n + 1)) : sandwich T n y z a = sandwich T n x w a := by
  have hr := P.r.ne_zero
  have e := sandwich_eq T hT n
  have he : T.cond (n + 1) (T.e n * T.incl (n + 1) a * T.e n) = T.incl n (T.cond n a) := by
    rw [T.e_mul_mul_e, T.cond_mul_left, T.cond_e, mul_one]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [sandwich_apply, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
  · simp only [sandwich_apply, one_mul, smul_mul_assoc, map_smul, T.cond_mul_left, T.cond_g,
      T.cond_e, mul_smul_comm, mul_one, inv_smul_smul₀ hr]
  · simp only [sandwich_apply, one_mul, smul_mul_assoc, map_smul, T.cond_mul_left, cond_inv_g,
      T.cond_e, mul_smul_comm, mul_one]
  · simp only [sandwich_apply, mul_one, mul_smul_comm, map_smul, T.cond_mul_right, T.cond_g,
      T.cond_e, smul_mul_assoc, one_mul, inv_smul_smul₀ hr]
  · rw [e]
  · rw [sandwich_apply, sandwich_apply, he, T.cond_conj]
  · simp only [sandwich_apply, mul_one, mul_smul_comm, map_smul, T.cond_mul_right, cond_inv_g,
      T.cond_e, smul_mul_assoc, one_mul]
  · rw [sandwich_apply, sandwich_apply, he, cond_conj_inv T hT]
  · have e' := LinearMap.congr_fun e a
    rw [sandwich_apply, sandwich_apply] at e'
    simp only [sandwich_apply, coe_inv_g, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul,
      mul_one, map_sub, map_smul, he, e', T.cond_mul_left, T.cond_mul_right, T.cond_e]

/-- The trace of a product of two products with generators. -/
theorem trace_mul_mul {n : ℕ} (ih : ∀ a b, T.trace (n + 2) (a * b) = T.trace (n + 2) (b * a))
    (a b c d : A (n + 1)) (x y : A (n + 2)) :
    T.trace (n + 2) (T.incl (n + 1) a * x * T.incl (n + 1) b *
        (T.incl (n + 1) c * y * T.incl (n + 1) d)) =
      T.trace (n + 1) (sandwich T n x y (b * c) * (d * a)) := by
  have h : T.trace (n + 2) (x * T.incl (n + 1) (b * c) * y * T.incl (n + 1) (d * a)) =
      T.trace (n + 1) (sandwich T n x y (b * c) * (d * a)) := by
    rw [sandwich_apply, ← T.cond_mul_right]
    rfl
  rw [← h, mul_assoc, mul_assoc, ih, map_mul (T.incl (n + 1)), map_mul (T.incl (n + 1))]
  simp only [mul_assoc]

/-- **The turn is symmetric for the trace.** -/
theorem trace_sandwich (hT : T.IsGenerated) (n : ℕ)
    (ih : ∀ a b, T.trace (n + 1) (a * b) = T.trace (n + 1) (b * a)) (a b : A (n + 1)) :
    T.trace (n + 1) (sandwich T n (T.g n) (T.e n) a * b) =
      T.trace (n + 1) (a * sandwich T n (T.g n) (T.e n) b) := by
  rcases n with _ | n
  · have h : ∀ a, sandwich T 0 (T.g 0) (T.e 0) a = (P.r : k)⁻¹ • a := fun a => by
      obtain ⟨a, rfl⟩ := hT.1 a
      rw [sandwich_apply, (T.commute_g 0 a).eq, mul_assoc, T.g_mul_e, T.cond_mul_left, map_smul,
        T.cond_e, mul_smul_comm, mul_one]
    rw [h, h, smul_mul_assoc, mul_smul_comm]
  · let S := sandwich T (n + 1) (T.g (n + 1)) (T.e (n + 1))
    suffices h : ∀ a, T.trace (n + 2) ∘ₗ LinearMap.mulLeft k (S a) =
        T.trace (n + 2) ∘ₗ LinearMap.mulLeft k a ∘ₗ S from LinearMap.congr_fun (h a) b
    intro a
    refine LinearMap.ext_on (span_isTurn T hT n) ?_
    rintro _ ⟨c, d, z, w, hz, rfl⟩
    suffices h : T.trace (n + 2) ∘ₗ LinearMap.mulRight k (T.incl (n + 1) c * z * T.incl (n + 1) d) ∘ₗ
        S = T.trace (n + 2) ∘ₗ LinearMap.mulRight k (T.incl (n + 1) c * w * T.incl (n + 1) d) by
      have h' := LinearMap.congr_fun h a
      simp only [LinearMap.comp_apply, LinearMap.mulRight_apply] at h'
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
      rw [h', show S _ = _ from sandwich_of_isTurn T hz c d]
    refine LinearMap.ext_on (span_isTurn T hT n) ?_
    rintro _ ⟨a, b, x, y, hx, rfl⟩
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply]
    rw [show S _ = _ from sandwich_of_isTurn T hx a b, trace_mul_mul T ih, trace_mul_mul T ih,
      sandwich_isTurn T hT hx hz]

/-- **The trace of a generated tower is tracial.** -/
theorem trace_comm (hT : T.IsGenerated) (h0 : ∀ a b : A 0, a * b = b * a) :
    ∀ n (a b : A n), T.trace n (a * b) = T.trace n (b * a)
  | 0, a, b => h0 a b
  | 1, a, b => by
    obtain ⟨a, rfl⟩ := hT.1 a
    obtain ⟨b, rfl⟩ := hT.1 b
    rw [← map_mul, ← map_mul, h0]
  | n + 2, a, b => by
    have ih := trace_comm hT h0 (n + 1)
    have hc : ∀ x, T.trace (n + 2) x = T.trace (n + 1) (T.cond (n + 1) x) := fun x => rfl
    -- the elements that can be moved around
    let Z (z : A (n + 2)) : Prop := ∀ y, T.trace (n + 2) (z * y) = T.trace (n + 2) (y * z)
    have hmul : ∀ {x y}, Z x → Z y → Z (x * y) := fun {x y} hx hy w => by
      rw [mul_assoc, hx, mul_assoc, hy, mul_assoc]
    have hincl : ∀ a, Z (T.incl (n + 1) a) := fun a y => by
      rw [hc, hc, T.cond_mul_left, T.cond_mul_right, ih]
    have hlin : ∀ z : A (n + 2), (∀ x y, IsTurn T n x y → ∀ a b,
        T.trace (n + 1) (sandwich T n z x a * b) = T.trace (n + 1) (a * sandwich T n x z b)) →
        Z z := fun z h y => by
      refine LinearMap.congr_fun (f := T.trace (n + 2) ∘ₗ LinearMap.mulLeft k z)
        (g := T.trace (n + 2) ∘ₗ LinearMap.mulRight k z)
        (LinearMap.ext_on (span_isTurn T hT n) ?_) y
      rintro _ ⟨a, b, x, y, hx, rfl⟩
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
      have h' := h x y hx a b
      rw [sandwich_apply, sandwich_apply, ← T.cond_mul_right, ← T.cond_mul_left] at h'
      simpa only [hc, mul_assoc] using h'
    have hcond : ∀ a b, T.trace (n + 1) (T.incl n (T.cond n a) * b) =
        T.trace (n + 1) (a * T.incl n (T.cond n b)) := fun a b => by
      show T.trace n (T.cond n _) = T.trace n (T.cond n _)
      rw [T.cond_mul_left, T.cond_mul_right]
    have hs := trace_sandwich T hT n ih
    have e := sandwich_eq T hT n
    have hg : Z (T.g n) := hlin _ fun x y hx a b => by
      rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
      · simp only [sandwich_apply, mul_one, one_mul, T.cond_mul_left, T.cond_mul_right, T.cond_g,
          smul_mul_assoc, mul_smul_comm]
      · simp only [sandwich_g_g, add_mul, mul_add, map_add, hcond, smul_mul_assoc, mul_smul_comm,
          sub_mul, mul_sub, map_smul, map_sub, hs]
      · rw [← e, hs]
    have he : Z (T.e n) := hlin _ fun x y hx a b => by
      rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
      · simp only [sandwich_apply, mul_one, one_mul, T.cond_mul_left, T.cond_mul_right, T.cond_e]
      · rw [← e, hs]
      · simp only [sandwich_apply, T.e_mul_mul_e, T.cond_mul_left, T.cond_e, mul_one, hcond]
    refine LinearMap.congr_fun (f := T.trace (n + 2) ∘ₗ LinearMap.mulRight k b)
      (g := T.trace (n + 2) ∘ₗ LinearMap.mulLeft k b) (LinearMap.ext_on (span_isTurn T hT n) ?_) a
    rintro _ ⟨c, d, x, y, hx, rfl⟩
    have hx' : Z x := by
      rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact fun y => by rw [one_mul, mul_one]
      · exact hg
      · exact he
    exact hmul (hmul (hincl c) hx') (hincl d) b

end FurtherTheory.AssociatedFusion
