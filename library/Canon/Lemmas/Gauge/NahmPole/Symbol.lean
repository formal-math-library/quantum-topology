/-
The principal symbol of the gauge-fixed linearised Kapustin-Witten equations is invertible.
-/
import Canon.Gauge.KapustinWitten
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Matrix.PosDef

/-!
# The symbol of the linearised Kapustin–Witten equations

For a positive definite Gram matrix `g` and a covector `ξ ≠ 0` the symbol
`(a, ϕ) ↦ (ξ ∧ a + ⋆ (ξ ∧ ϕ), ⟨ξ, ϕ⟩, -⟨ξ, a⟩)` is injective: if it vanishes, `a` is orthogonal
to `ξ`, so `2 |ξ|² |a|² = |ξ ∧ a|²`, which is minus the pairing of `ξ ∧ a` with `⋆ (ξ ∧ ϕ)` and
hence zero, `ξ` occurring twice in a fully antisymmetric sum; then likewise for `ϕ`.  By counting
dimensions it maps the pairs with values in a finite dimensional space onto the skew two-forms
and pairs of scalars with values there.

## Main results

* `KapustinWitten.injective_linearisationSymbol`: the symbol has trivial kernel.
* `KapustinWitten.bijOn_linearisationSymbol`: it is bijective between the value spaces.
-/

open Matrix Module Set

noncomputable section

namespace KapustinWitten

section

variable {𝔸 : Type*} [AddCommGroup 𝔸] [Module ℝ 𝔸]

/-- The symbol `(a, ϕ) ↦ (ξ ∧ a + ⋆ (ξ ∧ ϕ), ⟨ξ, ϕ⟩, -⟨ξ, a⟩)` of the linearised equations. -/
def linearisationSymbol (g : Matrix (Fin 4) (Fin 4) ℝ) (ξ : Fin 4 → ℝ)
    (p : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) : Target 𝔸 :=
  (fun μ ν => ξ μ • p.1 ν - ξ ν • p.1 μ + (Real.sqrt g.det / 2) • ∑ γ, ∑ δ, ∑ κ, ∑ l,
      (leviCivita ![μ, ν, γ, δ] * g⁻¹ γ κ * g⁻¹ δ l) • (ξ κ • p.2 l - ξ l • p.2 κ),
    ∑ μ, ∑ ν, (g⁻¹ μ ν * ξ μ) • p.2 ν,
    -∑ μ, ∑ ν, (g⁻¹ μ ν * ξ μ) • p.1 ν)

theorem linearisationSymbol_add (g : Matrix (Fin 4) (Fin 4) ℝ) (ξ : Fin 4 → ℝ)
    (p q : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) :
    linearisationSymbol g ξ (p + q) = linearisationSymbol g ξ p + linearisationSymbol g ξ q := by
  refine Prod.ext (funext₂ fun μ ν => ?_) (Prod.ext ?_ ?_)
  · simp only [linearisationSymbol, Prod.fst_add, Prod.snd_add, Pi.add_apply, smul_add, smul_sub,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    abel
  all_goals
    simp only [linearisationSymbol, Prod.fst_add, Prod.snd_add, Pi.add_apply, smul_add,
      Finset.sum_add_distrib, neg_add]

theorem linearisationSymbol_smul (g : Matrix (Fin 4) (Fin 4) ℝ) (ξ : Fin 4 → ℝ) (r : ℝ)
    (p : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) :
    linearisationSymbol g ξ (r • p) = r • linearisationSymbol g ξ p := by
  refine Prod.ext (funext₂ fun μ ν => ?_) (Prod.ext ?_ ?_) <;>
    simp [linearisationSymbol, smul_sub, Finset.smul_sum, smul_comm r]

/-- A linear map applied to the components commutes with the symbol. -/
theorem map_linearisationSymbol {B : Type*} [AddCommGroup B] [Module ℝ B] (f : 𝔸 →ₗ[ℝ] B)
    (g : Matrix (Fin 4) (Fin 4) ℝ) (ξ : Fin 4 → ℝ) (p : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) :
    linearisationSymbol g ξ ((f ∘ p.1, f ∘ p.2) : (Fin 4 → B) × (Fin 4 → B)) =
      ((fun μ ν => f ((linearisationSymbol g ξ p).1 μ ν)), f (linearisationSymbol g ξ p).2.1,
        f (linearisationSymbol g ξ p).2.2) := by
  simp [linearisationSymbol]

end

/-- The antisymmetric symbol changes sign when two of its arguments are exchanged. -/
theorem leviCivita_comp_swap (s : Fin 4 → Fin 4) {i j : Fin 4} (h : i ≠ j) :
    leviCivita (s ∘ Equiv.swap i j) = -leviCivita s := by
  have h' := Matrix.det_permute (Equiv.swap i j) ((1 : Matrix (Fin 4) (Fin 4) ℝ).submatrix s id)
  simpa [leviCivita, Equiv.Perm.sign_swap h] using h'

theorem leviCivita_swap_first (a b c d : Fin 4) :
    leviCivita ![b, a, c, d] = -leviCivita ![a, b, c, d] := by
  rw [← leviCivita_comp_swap _ (show (0 : Fin 4) ≠ 1 by decide)]
  exact congrArg leviCivita (funext fun k => by fin_cases k <;> rfl)

theorem leviCivita_swap_last (a b c d : Fin 4) :
    leviCivita ![a, b, d, c] = -leviCivita ![a, b, c, d] := by
  rw [← leviCivita_comp_swap _ (show (2 : Fin 4) ≠ 3 by decide)]
  exact congrArg leviCivita (funext fun k => by fin_cases k <;> rfl)

theorem leviCivita_swap_middle (a b c d : Fin 4) :
    leviCivita ![c, b, a, d] = -leviCivita ![a, b, c, d] := by
  rw [← leviCivita_comp_swap _ (show (0 : Fin 4) ≠ 2 by decide)]
  exact congrArg leviCivita (funext fun k => by fin_cases k <;> rfl)

/-- A fully antisymmetric sum in which a vector occurs at the first and the third place is
zero. -/
theorem sum_leviCivita_mul_eq_zero (x y w : Fin 4 → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, leviCivita ![a, b, c, d] * (x a * y b * (x c * w d)) = 0 := by
  set S := ∑ a, ∑ b, ∑ c, ∑ d, leviCivita ![a, b, c, d] * (x a * y b * (x c * w d)) with hS
  have h : S = -S := by
    calc S = ∑ c, ∑ b, ∑ a, ∑ d, leviCivita ![a, b, c, d] * (x a * y b * (x c * w d)) := by
          rw [hS, Finset.sum_comm]
          conv_rhs => rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = -S := by
          simp only [hS, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
          rw [leviCivita_swap_middle a b c d]
          ring
  linarith

/-- The pairing of `x ∧ y` with the dual of `x ∧ w` is zero. -/
theorem sum_leviCivita_mul_wedge_eq_zero (x y w : Fin 4 → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d,
      leviCivita ![a, b, c, d] * ((x a * y b - x b * y a) * (x c * w d - x d * w c)) = 0 := by
  set T := fun a b c d : Fin 4 => leviCivita ![a, b, c, d] * (x a * y b * (x c * w d)) with hT
  have h : ∀ a b c d, leviCivita ![a, b, c, d] *
      ((x a * y b - x b * y a) * (x c * w d - x d * w c)) =
        T a b c d + T a b d c + T b a c d + T b a d c := by
    intro a b c d
    simp only [hT, leviCivita_swap_last a b c d, leviCivita_swap_first a b]
    ring
  have h1 := sum_leviCivita_mul_eq_zero x y w
  simp only [h, Finset.sum_add_distrib]
  have e1 : ∑ a, ∑ b, ∑ c, ∑ d, T a b d c = 0 := by
    rw [← h1]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
  have e2 : ∑ a, ∑ b, ∑ c, ∑ d, T b a c d = 0 := by
    rw [← h1, Finset.sum_comm]
  have e3 : ∑ a, ∑ b, ∑ c, ∑ d, T b a d c = 0 := by
    rw [← h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
  simp only [hT] at e1 e2 e3 h1 ⊢
  linarith

/-- The antisymmetric symbol vanishes on a repeated index. -/
theorem leviCivita_eq_zero_of_eq (s : Fin 4 → Fin 4) {i j : Fin 4} (h : i ≠ j) (hs : s i = s j) :
    leviCivita s = 0 :=
  Matrix.det_zero_of_row_eq h (funext fun k => congrArg (fun x => (1 : Matrix (Fin 4) (Fin 4) ℝ) x k) hs)

/-- The antisymmetric symbol does not vanish on a permutation. -/
theorem leviCivita_ne_zero {s : Fin 4 → Fin 4} (hs : Function.Bijective s) : leviCivita s ≠ 0 := by
  have h := Matrix.det_permute (Equiv.ofBijective s hs) (1 : Matrix (Fin 4) (Fin 4) ℝ)
  simp only [det_one, mul_one] at h
  rw [leviCivita]
  rw [show (Equiv.ofBijective s hs : Fin 4 → Fin 4) = s from rfl] at h
  rw [h]
  exact_mod_cast Units.ne_zero _

/-- A skew matrix annihilated by the antisymmetric symbol is zero. -/
theorem eq_zero_of_sum_leviCivita_mul {V : Fin 4 → Fin 4 → ℝ} (hV : ∀ c d, V d c = -V c d)
    (h : ∀ a b, ∑ c, ∑ d, leviCivita ![a, b, c, d] * V c d = 0) : ∀ c d, V c d = 0 := by
  intro c d
  obtain rfl | hcd := eq_or_ne c d
  · linarith [hV c c]
  obtain ⟨a, b, hab⟩ : ∃ a b, Function.Injective ![a, b, c, d] := by
    revert hcd; revert c d; decide
  have huniq : ∀ c' d', (c', d') ≠ (c, d) → (c', d') ≠ (d, c) →
      leviCivita ![a, b, c', d'] * V c' d' = 0 := by
    intro c' d' h1 h2
    obtain ⟨i, j, hij, hs⟩ : ∃ i j, i ≠ j ∧ ![a, b, c', d'] i = ![a, b, c', d'] j := by
      by_contra hne
      push Not at hne
      have hin : Function.Injective ![a, b, c', d'] := fun i j h => by_contra fun hn => hne i j hn h
      have key : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c → ∀ d, a ≠ d → b ≠ d → c ≠ d →
          ∀ c', a ≠ c' → b ≠ c' → ∀ d', a ≠ d' → b ≠ d' → c' ≠ d' →
            (c', d') = (c, d) ∨ (c', d') = (d, c) := by decide
      exact (key a b c (hab.ne (show (0 : Fin 4) ≠ 1 by decide))
        (hab.ne (show (0 : Fin 4) ≠ 2 by decide)) (hab.ne (show (1 : Fin 4) ≠ 2 by decide)) d
        (hab.ne (show (0 : Fin 4) ≠ 3 by decide)) (hab.ne (show (1 : Fin 4) ≠ 3 by decide))
        (hab.ne (show (2 : Fin 4) ≠ 3 by decide)) c' (hin.ne (show (0 : Fin 4) ≠ 2 by decide))
        (hin.ne (show (1 : Fin 4) ≠ 2 by decide)) d' (hin.ne (show (0 : Fin 4) ≠ 3 by decide))
        (hin.ne (show (1 : Fin 4) ≠ 3 by decide))
        (hin.ne (show (2 : Fin 4) ≠ 3 by decide))).elim h1 h2
    rw [leviCivita_eq_zero_of_eq _ hij hs, zero_mul]
  have h' := h a b
  rw [← Fintype.sum_prod_type', Fintype.sum_eq_add (c, d) (d, c)
    (fun e => hcd (congrArg Prod.fst e)) fun p hp => huniq p.1 p.2 hp.1 hp.2] at h'
  simp only [leviCivita_swap_last a b c d, hV c d] at h'
  have hne := leviCivita_ne_zero (Finite.injective_iff_bijective.1 hab)
  exact (mul_eq_zero.1 (show leviCivita ![a, b, c, d] * V c d = 0 by linarith)).resolve_left hne

variable {g : Matrix (Fin 4) (Fin 4) ℝ}

/-- The square norm of the wedge of two covectors of which one is orthogonal to the other. -/
theorem sum_wedge_sq (hg : g.PosDef) (ξ a : Fin 4 → ℝ) (ho : ξ ⬝ᵥ (g⁻¹ *ᵥ a) = 0) :
    ∑ α, ∑ β, (ξ α * a β - ξ β * a α) *
        ((g⁻¹ *ᵥ ξ) α * (g⁻¹ *ᵥ a) β - (g⁻¹ *ᵥ ξ) β * (g⁻¹ *ᵥ a) α) =
      2 * ((ξ ⬝ᵥ (g⁻¹ *ᵥ ξ)) * (a ⬝ᵥ (g⁻¹ *ᵥ a))) := by
  have hs : g⁻¹ᵀ = g⁻¹ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hg.inv.1.eq
  have ho' : a ⬝ᵥ (g⁻¹ *ᵥ ξ) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs, dotProduct_comm, ho]
  simp only [dotProduct, Fin.sum_univ_four] at ho ho' ⊢
  linear_combination (2 * ((g⁻¹ *ᵥ ξ) 0 * a 0 + (g⁻¹ *ᵥ ξ) 1 * a 1 + (g⁻¹ *ᵥ ξ) 2 * a 2 +
    (g⁻¹ *ᵥ ξ) 3 * a 3)) * (-1 : ℝ) * ho + (0 : ℝ) * ho'

/-- A covector orthogonal to `ξ ≠ 0` whose wedge with `ξ` has zero norm is zero. -/
theorem eq_zero_of_sum_wedge_sq_eq_zero (hg : g.PosDef) {ξ a : Fin 4 → ℝ} (hξ : ξ ≠ 0)
    (ho : ξ ⬝ᵥ (g⁻¹ *ᵥ a) = 0)
    (h : ∑ α, ∑ β, (ξ α * a β - ξ β * a α) *
        ((g⁻¹ *ᵥ ξ) α * (g⁻¹ *ᵥ a) β - (g⁻¹ *ᵥ ξ) β * (g⁻¹ *ᵥ a) α) = 0) : a = 0 := by
  rw [sum_wedge_sq hg ξ a ho] at h
  by_contra ha
  have h1 := hg.inv.dotProduct_mulVec_pos hξ
  have h2 := hg.inv.dotProduct_mulVec_pos ha
  simp only [star_trivial] at h1 h2
  have := mul_pos h1 h2
  linarith

/-- The scalar symbol has trivial kernel. -/
theorem eq_zero_of_linearisationSymbol_eq_zero_scalar (hg : g.PosDef) {ξ : Fin 4 → ℝ}
    (hξ : ξ ≠ 0) {a ϕ : Fin 4 → ℝ} (h : linearisationSymbol g ξ (a, ϕ) = 0) :
    a = 0 ∧ ϕ = 0 := by
  simp only [linearisationSymbol, Prod.mk_eq_zero, smul_eq_mul, funext_iff, Pi.zero_apply,
    neg_eq_zero] at h
  obtain ⟨h2, hdp, hda⟩ := h
  have hs : ∀ i j, g⁻¹ i j = g⁻¹ j i := fun i j => by simpa using hg.inv.1.apply j i
  have horth : ∀ q : Fin 4 → ℝ, ∑ μ, ∑ ν, g⁻¹ μ ν * ξ μ * q ν = 0 →
      ξ ⬝ᵥ (g⁻¹ *ᵥ q) = 0 := fun q hq => by
    rw [← hq]
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
  have hV : ∀ γ δ, ∑ κ, ∑ l, g⁻¹ γ κ * g⁻¹ δ l * (ξ κ * ϕ l - ξ l * ϕ κ) =
      (g⁻¹ *ᵥ ξ) γ * (g⁻¹ *ᵥ ϕ) δ - (g⁻¹ *ᵥ ξ) δ * (g⁻¹ *ᵥ ϕ) γ := by
    intro γ δ
    simp only [mulVec, dotProduct, Fin.sum_univ_four]
    ring
  have hstar : ∀ α β, ξ α * a β - ξ β * a α = -(Real.sqrt g.det / 2 * ∑ γ, ∑ δ,
      leviCivita ![α, β, γ, δ] *
        ((g⁻¹ *ᵥ ξ) γ * (g⁻¹ *ᵥ ϕ) δ - (g⁻¹ *ᵥ ξ) δ * (g⁻¹ *ᵥ ϕ) γ)) := by
    intro α β
    rw [eq_neg_iff_add_eq_zero, ← h2 α β]
    simp only [← hV, Finset.mul_sum, mul_assoc]
  have ha : a = 0 := by
    refine eq_zero_of_sum_wedge_sq_eq_zero hg hξ (horth a hda) ?_
    calc _ = -(Real.sqrt g.det / 2) * ∑ α, ∑ β, ∑ γ, ∑ δ, leviCivita ![α, β, γ, δ] *
          (((g⁻¹ *ᵥ ξ) α * (g⁻¹ *ᵥ a) β - (g⁻¹ *ᵥ ξ) β * (g⁻¹ *ᵥ a) α) *
            ((g⁻¹ *ᵥ ξ) γ * (g⁻¹ *ᵥ ϕ) δ - (g⁻¹ *ᵥ ξ) δ * (g⁻¹ *ᵥ ϕ) γ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [hstar α β]
          simp only [Finset.mul_sum, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => by ring
      _ = 0 := by rw [sum_leviCivita_mul_wedge_eq_zero, mul_zero]
  have hsqrt : Real.sqrt g.det / 2 ≠ 0 := by
    have := Real.sqrt_pos.2 (Matrix.PosDef.det_pos hg)
    positivity
  have hzero := eq_zero_of_sum_leviCivita_mul
    (V := fun γ δ => (g⁻¹ *ᵥ ξ) γ * (g⁻¹ *ᵥ ϕ) δ - (g⁻¹ *ᵥ ξ) δ * (g⁻¹ *ᵥ ϕ) γ)
    (fun γ δ => by ring) fun α β => by
      simpa [ha, hsqrt] using (hstar α β).symm
  exact ⟨ha, eq_zero_of_sum_wedge_sq_eq_zero hg hξ (horth ϕ hdp) (by simp [hzero])⟩

variable {𝔸 : Type*} [AddCommGroup 𝔸] [Module ℝ 𝔸]

/-- **The symbol has trivial kernel** for a positive definite Gram matrix and `ξ ≠ 0`. -/
theorem injective_linearisationSymbol (hg : g.PosDef) {ξ : Fin 4 → ℝ} (hξ : ξ ≠ 0) :
    Function.Injective (linearisationSymbol (𝔸 := 𝔸) g ξ) := by
  intro p q hpq
  rw [← sub_eq_zero]
  set r := p - q with hr
  have h0 : linearisationSymbol g ξ r = 0 := by
    have := linearisationSymbol_add g ξ r q
    rw [hr, sub_add_cancel, hpq] at this
    exact right_eq_add.1 this
  refine Prod.ext (funext fun ν => ?_) (funext fun ν => ?_) <;>
    refine (Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun f => ?_ <;>
    have h := eq_zero_of_linearisationSymbol_eq_zero_scalar hg hξ
      (a := f ∘ r.1) (ϕ := f ∘ r.2) (by rw [map_linearisationSymbol, h0]; ext <;> simp)
  · exact congrFun h.1 ν
  · exact congrFun h.2 ν

/-- The symbol keeps the values in a subspace and gives skew two-forms. -/
theorem linearisationSymbol_mem (L : Submodule ℝ 𝔸) (g : Matrix (Fin 4) (Fin 4) ℝ)
    (ξ : Fin 4 → ℝ) {p : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)} (hp : ∀ ν, p.1 ν ∈ L ∧ p.2 ν ∈ L) :
    (∀ μ ν, (linearisationSymbol g ξ p).1 ν μ = -(linearisationSymbol g ξ p).1 μ ν ∧
      (linearisationSymbol g ξ p).1 μ ν ∈ L) ∧
    (linearisationSymbol g ξ p).2.1 ∈ L ∧ (linearisationSymbol g ξ p).2.2 ∈ L := by
  refine ⟨fun μ ν => ⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [linearisationSymbol, leviCivita_swap_first μ ν, neg_mul, neg_smul,
      Finset.sum_neg_distrib, smul_neg]
    abel
  · refine add_mem (sub_mem (L.smul_mem _ (hp ν).1) (L.smul_mem _ (hp μ).1)) (L.smul_mem _ ?_)
    exact sum_mem fun γ _ => sum_mem fun δ _ => sum_mem fun κ _ => sum_mem fun l _ =>
      L.smul_mem _ (sub_mem (L.smul_mem _ (hp l).2) (L.smul_mem _ (hp κ).2))
  · simp only [linearisationSymbol]
    exact sum_mem fun μ _ => sum_mem fun ν _ => L.smul_mem _ (hp ν).2
  · simp only [linearisationSymbol]
    exact neg_mem (sum_mem fun μ _ => sum_mem fun ν _ => L.smul_mem _ (hp ν).1)

/-- **The symbol is bijective** from the pairs with values in a finite dimensional subspace onto
the skew two-forms and two scalars with values there. -/
theorem bijOn_linearisationSymbol (hg : g.PosDef) {ξ : Fin 4 → ℝ} (hξ : ξ ≠ 0)
    (L : Submodule ℝ 𝔸) [FiniteDimensional ℝ L] :
    BijOn (linearisationSymbol g ξ) {p | ∀ ν, p.1 ν ∈ L ∧ p.2 ν ∈ L}
      {v | (∀ μ ν, v.1 ν μ = -v.1 μ ν ∧ v.1 μ ν ∈ L) ∧ v.2.1 ∈ L ∧ v.2.2 ∈ L} := by
  have hinj := injective_linearisationSymbol (𝔸 := L) hg hξ
  have hmap : ∀ p : (Fin 4 → L) × (Fin 4 → L),
      linearisationSymbol g ξ ((L.subtype ∘ p.1, L.subtype ∘ p.2) : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) =
        ((fun μ ν => L.subtype ((linearisationSymbol g ξ p).1 μ ν)),
          L.subtype (linearisationSymbol g ξ p).2.1, L.subtype (linearisationSymbol g ξ p).2.2) :=
    fun p => map_linearisationSymbol L.subtype g ξ p
  let r : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
  have hskew : ∀ {B : Type _} [AddCommGroup B] [Module ℝ B] (v w : Fin 4 → Fin 4 → B),
      (∀ μ ν, v ν μ = -v μ ν) → (∀ μ ν, w ν μ = -w μ ν) →
      (∀ k, v (r k).1 (r k).2 = w (r k).1 (r k).2) → v = w := by
    intro B _ _ v w hv hw hk
    have hdiag : ∀ (u : Fin 4 → Fin 4 → B), (∀ μ ν, u ν μ = -u μ ν) → ∀ μ, u μ μ = 0 :=
      fun u hu μ => by
        have h2 : (2 : ℝ) • u μ μ = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 (hu μ μ)
        exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
    have h0 := hk 0
    have h1 := hk 1
    have h2 := hk 2
    have h3 := hk 3
    have h4 := hk 4
    have h5 := hk 5
    simp only [r, Matrix.cons_val] at h0 h1 h2 h3 h4 h5
    funext μ ν
    fin_cases μ <;> fin_cases ν <;>
      first
        | assumption
        | (rw [hdiag v hv, hdiag w hw])
        | (rw [hv, hw]; exact congrArg Neg.neg ‹_›)
  let Φ : ((Fin 4 → L) × (Fin 4 → L)) →ₗ[ℝ] (Fin 6 → L) × L × L :=
    { toFun := fun p => ((fun k => (linearisationSymbol g ξ p).1 (r k).1 (r k).2),
        (linearisationSymbol g ξ p).2)
      map_add' := fun p q => by rw [linearisationSymbol_add]; rfl
      map_smul' := fun c p => by rw [linearisationSymbol_smul]; rfl }
  have hΦ : Function.Injective Φ := fun p q hpq => hinj <| by
    refine Prod.ext (hskew _ _ ?_ ?_ (congrFun (congrArg Prod.fst hpq))) (congrArg Prod.snd hpq :)
    · exact fun μ ν => ((linearisationSymbol_mem ⊤ g ξ (p := p) fun _ => ⟨trivial, trivial⟩).1 μ ν).1
    · exact fun μ ν => ((linearisationSymbol_mem ⊤ g ξ (p := q) fun _ => ⟨trivial, trivial⟩).1 μ ν).1
  have hsurj : Function.Surjective Φ := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hΦ
    simp only [Module.finrank_prod, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    ring
  refine ⟨fun p hp => linearisationSymbol_mem L g ξ hp,
    (injective_linearisationSymbol hg hξ).injOn, fun v hv => ?_⟩
  obtain ⟨hv1, hv2, hv3⟩ := hv
  obtain ⟨p, hp⟩ := hsurj (fun k => ⟨v.1 (r k).1 (r k).2, (hv1 _ _).2⟩, ⟨v.2.1, hv2⟩, ⟨v.2.2, hv3⟩)
  refine ⟨(L.subtype ∘ p.1, L.subtype ∘ p.2), fun ν => ⟨(p.1 ν).2, (p.2 ν).2⟩, ?_⟩
  rw [hmap p]
  refine Prod.ext (hskew _ _ (fun μ ν => ?_) (fun μ ν => (hv1 μ ν).1) fun k => ?_) ?_
  · simp only
    rw [((linearisationSymbol_mem ⊤ g ξ (p := p) fun _ => ⟨trivial, trivial⟩).1 μ ν).1]
    exact map_neg _ _
  · exact congrArg Subtype.val (congrFun (congrArg Prod.fst hp) k)
  · exact Prod.ext (congrArg (fun w => (w.2.1 : 𝔸)) hp) (congrArg (fun w => (w.2.2 : 𝔸)) hp)

end KapustinWitten

end
