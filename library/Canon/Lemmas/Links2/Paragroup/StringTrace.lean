import Canon.Lemmas.Links2.Paragroup.StringAlgebra
import Mathlib.Algebra.BigOperators.Field

/-!
# The trace and the Jones projections of a string algebra

The trace of a string algebra is a faithful positive trace with value one at one, and the Jones
projections are projections with the Markov property.

## Main results

* `Published2.Paragroup.StringGraph.levelTrace_string`, `levelTrace_one`, `levelTrace_mul_comm`.
* `Published2.Paragroup.StringGraph.jonesProj_mul_self`, `star_jonesProj`.
* `Published2.Paragroup.StringGraph.levelTrace_incl_mul_jonesProj`: the Markov property.
-/

open Matrix
open scoped ComplexConjugate

namespace Published2.Paragroup.StringGraph

variable {V : Type} (Γ : StringGraph V)

theorem sum_start_pos : 0 < ∑ᶠ s : Σ v, Γ.Start v, Γ.weight s.1 := by
  have := Γ.finite_start
  have := Fintype.ofFinite (Σ v, Γ.Start v)
  have := Γ.nonempty_start
  rw [finsum_eq_sum_of_fintype]
  exact Finset.sum_pos (fun s _ => Γ.weight_pos _) Finset.univ_nonempty

/-- The trace has the value one at one. -/
theorem levelTrace_one (n : ℕ) : Γ.levelTrace n 1 = 1 := by
  induction n with
  | zero =>
    let f : (Σ v, Γ.Path 0 v) ≃ Σ v, Γ.Start v :=
      ⟨fun | ⟨v, .start s⟩ => ⟨v, s⟩, fun s => ⟨s.1, .start s.2⟩, fun | ⟨_, .start _⟩ => rfl,
        fun _ => rfl⟩
    have := Γ.finite_start
    have := Fintype.ofFinite (Σ v, Γ.Start v)
    have h : (∑ᶠ p : Σ v, Γ.Path 0 v, (Γ.weight p.1 * (1 : Γ.Level 0) p.1 p.2 p.2 : ℂ)) =
        (∑ᶠ s : Σ v, Γ.Start v, Γ.weight s.1 : ℝ) := by
      rw [← finsum_comp_equiv f.symm, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
      simp [f]
    simp only [levelTrace, LinearMap.coe_mk, AddHom.coe_mk]
    rw [h, pow_zero, one_mul, div_self (Complex.ofReal_ne_zero.2 Γ.sum_start_pos.ne')]
  | succ n ih => rw [← map_one (Γ.incl n), Γ.levelTrace_incl, ih]

open Classical in
/-- The trace of a string. -/
theorem levelTrace_string {n : ℕ} {v : V} (p q : Γ.Path n v) :
    Γ.levelTrace n (string p q) = if p = q then
      ((Γ.weight v / (Γ.eigenvalue ^ n * ∑ᶠ s : Σ v, Γ.Start v, Γ.weight s.1) : ℝ) : ℂ) else 0 := by
  have h : ∑ᶠ r : Σ v, Γ.Path n v, (Γ.weight r.1 * string p q r.1 r.2 r.2 : ℂ) =
      if p = q then (Γ.weight v : ℂ) else 0 := by
    rw [finsum_eq_single _ (⟨v, p⟩ : Σ v, Γ.Path n v)]
    · rw [string_apply_self, Matrix.single_apply]
      simp [eq_comm]
    · intro r hr
      rw [string_apply, if_neg fun h => hr h.1.symm, mul_zero]
  simp only [levelTrace, LinearMap.coe_mk, AddHom.coe_mk]
  rw [h]
  split_ifs <;> simp

/-- The weighted sum of the diagonal entries of a product of two families of matrices does not
depend on the order of the factors. -/
theorem finsum_mul_comm {m n : ℕ} (x : ∀ v, Matrix (Γ.Path m v) (Γ.Path n v) ℂ)
    (y : ∀ v, Matrix (Γ.Path n v) (Γ.Path m v) ℂ) :
    ∑ᶠ p : Σ v, Γ.Path m v, Γ.weight p.1 * (x p.1 * y p.1) p.2 p.2 =
      ∑ᶠ p : Σ v, Γ.Path n v, Γ.weight p.1 * (y p.1 * x p.1) p.2 p.2 := by
  have := Fintype.ofFinite (Σ v, Γ.Path m v)
  have := Fintype.ofFinite (Σ v, Γ.Path n v)
  let f : (Σ p : (Σ v, Γ.Path m v), Γ.Path n p.1) ≃ (Σ p : (Σ v, Γ.Path n v), Γ.Path m p.1) :=
    ⟨fun p => ⟨⟨p.1.1, p.2⟩, p.1.2⟩, fun p => ⟨⟨p.1.1, p.2⟩, p.1.2⟩, fun _ => rfl, fun _ => rfl⟩
  simp only [finsum_eq_sum_of_fintype, mul_apply, Finset.mul_sum]
  rw [← Fintype.sum_sigma (fun p : Σ p : (Σ v, Γ.Path m v), Γ.Path n p.1 =>
      (Γ.weight p.1.1 * (x p.1.1 p.1.2 p.2 * y p.1.1 p.2 p.1.2) : ℂ)),
    ← Fintype.sum_sigma (fun p : Σ p : (Σ v, Γ.Path n v), Γ.Path m p.1 =>
      (Γ.weight p.1.1 * (y p.1.1 p.1.2 p.2 * x p.1.1 p.2 p.1.2) : ℂ)), ← Equiv.sum_comp f]
  simp only [f, Equiv.coe_fn_mk, mul_comm (x _ _ _)]

/-- The trace does not depend on the order of two factors. -/
theorem levelTrace_mul_comm {n : ℕ} (x y : Γ.Level n) :
    Γ.levelTrace n (x * y) = Γ.levelTrace n (y * x) :=
  congrArg (· / _) (Γ.finsum_mul_comm x y)

/-- The trace is positive and faithful. -/
theorem levelTrace_star_mul_self {n : ℕ} (x : Γ.Level n) :
    ∃ r : ℝ, Γ.levelTrace n (star x * x) = r ∧ 0 ≤ r ∧ (r = 0 → x = 0) := by
  have := Fintype.ofFinite (Σ v, Γ.Path n v)
  have hpos : 0 < Γ.eigenvalue ^ n * ∑ᶠ s : Σ v, Γ.Start v, Γ.weight s.1 :=
    mul_pos (pow_pos Γ.eigenvalue_pos n) Γ.sum_start_pos
  have h0 (p : Σ v, Γ.Path n v) : 0 ≤ Γ.weight p.1 * ∑ q, Complex.normSq (x p.1 q p.2) :=
    mul_nonneg (Γ.weight_pos _).le (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
  refine ⟨(∑ p : Σ v, Γ.Path n v, Γ.weight p.1 * ∑ q, Complex.normSq (x p.1 q p.2)) /
    (Γ.eigenvalue ^ n * ∑ᶠ s : Σ v, Γ.Start v, Γ.weight s.1), ?_,
    div_nonneg (Finset.sum_nonneg fun p _ => h0 p) hpos.le, fun h => ?_⟩
  · simp only [levelTrace, LinearMap.coe_mk, AddHom.coe_mk]
    rw [finsum_eq_sum_of_fintype, Complex.ofReal_div, Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Pi.mul_apply, Pi.star_apply, star_eq_conjTranspose, mul_apply, Complex.ofReal_mul,
      Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [conjTranspose_apply, RCLike.star_def, Complex.normSq_eq_conj_mul_self]
  · rw [div_eq_zero_iff, or_iff_left hpos.ne', Finset.sum_eq_zero_iff_of_nonneg fun p _ => h0 p] at h
    ext v p q
    have h1 := (mul_eq_zero.1 (h ⟨v, q⟩ (Finset.mem_univ _))).resolve_left (Γ.weight_pos v).ne'
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Complex.normSq_nonneg _] at h1
    exact Complex.normSq_eq_zero.1 (h1 p (Finset.mem_univ _))

/-! ### Jones projections -/

variable {Γ}

theorem Path.detour_inj {n : ℕ} {v : V} {p q : Γ.Path n v} {e f : EdgeTo Γ.graph v} :
    p.detour e = q.detour f ↔ p = q ∧ e = f := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  obtain ⟨rfl, h⟩ := Path.snoc.inj h
  obtain ⟨-, h⟩ := Path.snoc.inj (eq_of_heq h)
  exact ⟨eq_of_heq h, rfl⟩

variable (Γ)

/-- The isometry onto whose range a Jones projection projects: a path goes to the combination of its
detours. -/
noncomputable def cup (n : ℕ) (v : V) : Matrix (Γ.Path (n + 2) v) (Γ.Path n v) ℂ :=
  of fun x p => ∑ e : EdgeTo Γ.graph v, if x = p.detour e then
    ((√(Γ.weight e.source) / √(Γ.eigenvalue * Γ.weight v) : ℝ) : ℂ) else 0

theorem jonesProj_eq (n : ℕ) (v : V) : Γ.jonesProj n v = Γ.cup n v * (Γ.cup n v)ᴴ := by
  ext x y
  have hv := mul_pos Γ.eigenvalue_pos (Γ.weight_pos v)
  rw [jonesProj, mul_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.sum_apply, conjTranspose_apply, cup, of_apply, of_apply, star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Matrix.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Matrix.single_apply]
  have hc : √(Γ.weight e.source * Γ.weight f.source) / (Γ.eigenvalue * Γ.weight v) =
      √(Γ.weight e.source) / √(Γ.eigenvalue * Γ.weight v) *
        (√(Γ.weight f.source) / √(Γ.eigenvalue * Γ.weight v)) := by
    rw [Real.sqrt_mul (Γ.weight_pos _).le, div_mul_div_comm, Real.mul_self_sqrt hv.le]
  rw [hc]
  by_cases h1 : x = p.detour e <;> by_cases h2 : y = p.detour f
  · rw [if_pos h1, if_pos h2, if_pos ⟨h1.symm, h2.symm⟩, RCLike.star_def, Complex.conj_ofReal,
      Complex.ofReal_mul]
  · rw [if_neg h2, star_zero, mul_zero, if_neg fun h => h2 h.2.symm]
  · rw [if_neg h1, zero_mul, if_neg fun h => h1 h.1.symm]
  · rw [if_neg h1, zero_mul, if_neg fun h => h1 h.1.symm]

theorem sum_cup_mul {n : ℕ} {v : V} (p : Γ.Path n v) (g : Γ.Path (n + 2) v → ℂ) :
    ∑ x, Γ.cup n v x p * g x = ∑ e : EdgeTo Γ.graph v,
      ((√(Γ.weight e.source) / √(Γ.eigenvalue * Γ.weight v) : ℝ) : ℂ) * g (p.detour e) := by
  simp only [cup, of_apply, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => by simp

theorem star_cup {n : ℕ} {v : V} (x : Γ.Path (n + 2) v) (p : Γ.Path n v) :
    star (Γ.cup n v x p) = Γ.cup n v x p := by
  simp only [cup, of_apply, star_sum, apply_ite star, star_zero, RCLike.star_def, Complex.conj_ofReal]

/-- A matrix between combinations of detours. -/
theorem conjTranspose_cup_mul {n : ℕ} {v : V} (x : Matrix (Γ.Path (n + 2) v) (Γ.Path (n + 2) v) ℂ)
    (p q : Γ.Path n v) : ((Γ.cup n v)ᴴ * (x * Γ.cup n v)) p q =
      ∑ e : EdgeTo Γ.graph v, ∑ f : EdgeTo Γ.graph v,
        ((√(Γ.weight e.source) / √(Γ.eigenvalue * Γ.weight v) : ℝ) : ℂ) *
          (((√(Γ.weight f.source) / √(Γ.eigenvalue * Γ.weight v) : ℝ) : ℂ) *
            x (p.detour e) (q.detour f)) := by
  simp only [mul_apply, conjTranspose_apply, star_cup, sum_cup_mul, mul_comm (x _ _)]
  simp only [Finset.mul_sum]

theorem weight_div {v : V} (e : EdgeTo Γ.graph v) :
    ((√(Γ.weight e.source) / √(Γ.eigenvalue * Γ.weight v) : ℝ) : ℂ) *
      ((√(Γ.weight e.source) / √(Γ.eigenvalue * Γ.weight v) : ℝ) : ℂ) =
        (Γ.weight e.source / (Γ.eigenvalue * Γ.weight v) : ℝ) := by
  rw [← Complex.ofReal_mul, div_mul_div_comm, Real.mul_self_sqrt (Γ.weight_pos _).le,
    Real.mul_self_sqrt (mul_pos Γ.eigenvalue_pos (Γ.weight_pos v)).le]

/-- The detours of different paths are orthogonal, and their combinations are unit vectors. -/
theorem conjTranspose_cup_mul_cup (n : ℕ) (v : V) : (Γ.cup n v)ᴴ * Γ.cup n v = 1 := by
  ext p q
  have h := Γ.sum_weight v
  rw [finsum_eq_sum_of_fintype] at h
  rw [← Matrix.one_mul (Γ.cup n v), conjTranspose_mul, conjTranspose_one, Matrix.mul_one,
    conjTranspose_cup_mul, one_apply]
  simp only [one_apply, Path.detour_inj, mul_ite, mul_one, mul_zero]
  split_ifs with hpq
  · simp only [hpq, true_and, Finset.sum_ite_eq, Finset.mem_univ, if_true, weight_div]
    rw [← Complex.ofReal_sum, ← Finset.sum_div, h,
      div_self (mul_pos Γ.eigenvalue_pos (Γ.weight_pos v)).ne', Complex.ofReal_one]
  · simp [hpq]

/-- A Jones projection is self-adjoint. -/
theorem star_jonesProj (n : ℕ) : star (Γ.jonesProj n) = Γ.jonesProj n := by
  ext v : 1
  rw [Pi.star_apply, jonesProj_eq, star_eq_conjTranspose, conjTranspose_mul,
    conjTranspose_conjTranspose]

/-- A Jones projection is idempotent. -/
theorem jonesProj_mul_self (n : ℕ) : Γ.jonesProj n * Γ.jonesProj n = Γ.jonesProj n := by
  ext v : 1
  rw [Pi.mul_apply, jonesProj_eq, Matrix.mul_assoc, ← Matrix.mul_assoc (Γ.cup n v)ᴴ,
    Γ.conjTranspose_cup_mul_cup, Matrix.one_mul]

/-- The Markov property of the Jones projections. -/
theorem levelTrace_incl_mul_jonesProj (n : ℕ) (x : Γ.Level (n + 1)) :
    Γ.levelTrace (n + 2) (Γ.incl (n + 1) x * Γ.jonesProj n) =
      Γ.levelTrace (n + 1) x / (Γ.eigenvalue : ℂ) ^ 2 := by
  have := Fintype.ofFinite (Σ v, Γ.Path n v)
  have key (p : Σ v, Γ.Path n v) : (Γ.weight p.1 : ℂ) * ((Γ.cup n p.1)ᴴ *
      (Γ.incl (n + 1) x p.1 * Γ.cup n p.1)) p.2 p.2 = ∑ e : EdgeTo Γ.graph p.1,
        (Γ.weight e.source / Γ.eigenvalue : ℂ) * x e.source (.snoc e.rev p.2) (.snoc e.rev p.2) := by
    have hp : (Γ.weight p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Γ.weight_pos _).ne'
    rw [conjTranspose_cup_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_eq_single e, ← mul_assoc _ _ (Γ.incl _ _ _ _ _), weight_div, Path.detour,
      incl_apply]
    · push_cast
      field_simp
    · intro f _ hf
      rw [Path.detour, Path.detour, incl_apply_of_ne _ hf.symm, mul_zero, mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  have h : ∑ᶠ p : Σ v, Γ.Path (n + 2) v,
      (Γ.weight p.1 * (Γ.incl (n + 1) x * Γ.jonesProj n) p.1 p.2 p.2 : ℂ) =
        (∑ᶠ p : Σ v, Γ.Path (n + 1) v, Γ.weight p.1 * x p.1 p.2 p.2) / Γ.eigenvalue := by
    calc _ = ∑ᶠ p : Σ v, Γ.Path (n + 2) v, (Γ.weight p.1 *
          ((Γ.incl (n + 1) x p.1 * Γ.cup n p.1) * (Γ.cup n p.1)ᴴ) p.2 p.2 : ℂ) :=
          finsum_congr fun p => by rw [Pi.mul_apply, jonesProj_eq, ← Matrix.mul_assoc]
      _ = ∑ᶠ p : Σ v, Γ.Path n v, (Γ.weight p.1 *
          ((Γ.cup n p.1)ᴴ * (Γ.incl (n + 1) x p.1 * Γ.cup n p.1)) p.2 p.2 : ℂ) :=
          Γ.finsum_mul_comm (fun v => Γ.incl (n + 1) x v * Γ.cup n v) fun v => (Γ.cup n v)ᴴ
      _ = _ := by
          rw [finsum_congr key, ← finsum_comp_equiv (Γ.pathEdgeEquiv n).symm,
            finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Fintype.sum_sigma, Finset.sum_div]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun e _ => div_mul_eq_mul_div _ _ _
  have h0 : (Γ.eigenvalue : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Γ.eigenvalue_pos.ne'
  simp only [levelTrace, LinearMap.coe_mk, AddHom.coe_mk]
  rw [h]
  push_cast
  field_simp
  ring

end Published2.Paragroup.StringGraph
