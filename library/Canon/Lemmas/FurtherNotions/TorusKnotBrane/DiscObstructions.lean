/-
The obstructions of an invariant disc as a representation of the circle.
-/
import Canon.Lemmas.FurtherNotions.TorusKnotBrane.SectionModes
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The obstructions of a disc

A section over the punctured disc is trivial in the obstructions exactly if one complex number,
made of its modes `k` and `-k`, vanishes for each `k` strictly between `max (Pμ) (Qμ)` and
`(P + Q)μ`.  So these are the weights of the circle on the obstructions.

## Main results

* `FurtherNotions.TorusKnotBrane.finrank_weightPart_discH1`: the weights.
* `FurtherNotions.TorusKnotBrane.finrank_discH1`: the dimension.
-/

noncomputable section

namespace FurtherNotions.TorusKnotBrane

open Complex ComplexConjugate GromovWitten.TorusKnotBrane

/-- Modes that are tangent, from those that cannot be changed.  The modes `A k` with `k < -a`, the
modes `B k` with `k < -b` and all modes `C k` are given. -/
theorem exists_tangent_modes {α β κ₀ κ₁ : ℝ} (hα : α ≠ 0) (hκ : κ₀ ≠ 0) {a b N : ℤ} (hb : 0 ≤ b)
    (hab : b ≤ a) (A B C : ℤ → ℂ)
    (h : ∀ k, -N < k → k < -a → α * (2 * A k - α / κ₀ * (C k + conj (C (-k)))) +
      β * (2 * B k - β / κ₀ * (C k + conj (C (-k)))) + κ₁ * (C k - conj (C (-k))) = 0) :
    ∃ A' B' : ℤ → ℂ, (∀ k, -N < k → k < -a → A' k = A k) ∧ (∀ k, k < -b → B' k = B k) ∧
      ∀ k, κ₀ * (A' k + conj (A' (-k))) = α * (C k + conj (C (-k))) ∧
        κ₀ * (B' k + conj (B' (-k))) = β * (C k + conj (C (-k))) ∧
        α * (A' k - conj (A' (-k))) + β * (B' k - conj (B' (-k))) +
          κ₁ * (C k - conj (C (-k))) = 0 := by
  have hα' : (α : ℂ) ≠ 0 := ofReal_ne_zero.2 hα
  have hκ' : (κ₀ : ℂ) ≠ 0 := ofReal_ne_zero.2 hκ
  have h2 : conj (2 : ℂ) = 2 := map_ofNat _ 2
  set S : ℤ → ℂ := fun k => C k + conj (C (-k)) with hS
  have hS' (k : ℤ) : conj (S (-k)) = S k := by simp [hS, add_comm]
  set T : ℤ → ℂ := fun k => C k - conj (C (-k)) with hT
  have hT' (k : ℤ) : conj (T (-k)) = -T k := by simp [hT]
  -- the antisymmetric part of the modes `B`
  set Y : ℤ → ℂ := fun k => if k < -b then B k - β / (2 * κ₀) * S k else
    if b < k then -conj (B (-k) - β / (2 * κ₀) * S (-k)) else 0 with hY
  have hY' (k : ℤ) : conj (Y (-k)) = -Y k := by
    simp only [hY]
    by_cases h1 : k < -b
    · have h2 : ¬-k < -b := by omega
      have h3 : b < -k := by omega
      simp [h1, h2, h3]
    · by_cases h4 : b < k
      · have h5 : -k < -b := by omega
        simp [h1, h4, h5]
      · have h6 : ¬-k < -b := by omega
        have h7 : ¬b < -k := by omega
        simp [h1, h4, h6, h7]
  set X : ℤ → ℂ := fun k => -(2 * β * Y k + κ₁ * T k) / (2 * α) with hX
  have hX' (k : ℤ) : conj (X (-k)) = -X k := by
    simp [hX, hY', hT', h2]
    ring
  refine ⟨fun k => α / (2 * κ₀) * S k + X k, fun k => β / (2 * κ₀) * S k + Y k, ?_, ?_, ?_⟩
  · intro k h1 h2
    have h3 := h k h1 h2
    have h4 : Y k = B k - β / (2 * κ₀) * S k := if_pos (by omega)
    simp only [hX, h4]
    change α * (2 * A k - α / κ₀ * S k) + β * (2 * B k - β / κ₀ * S k) + κ₁ * T k = 0 at h3
    field_simp
    field_simp at h3
    linear_combination -h3
  · intro k h1
    simp [hY, h1]
  · intro k
    change κ₀ * (α / (2 * κ₀) * S k + X k + conj (α / (2 * κ₀) * S (-k) + X (-k))) = α * S k ∧
      κ₀ * (β / (2 * κ₀) * S k + Y k + conj (β / (2 * κ₀) * S (-k) + Y (-k))) = β * S k ∧
      α * (α / (2 * κ₀) * S k + X k - conj (α / (2 * κ₀) * S (-k) + X (-k))) +
        β * (β / (2 * κ₀) * S k + Y k - conj (β / (2 * κ₀) * S (-k) + Y (-k))) + κ₁ * T k = 0
    simp only [map_add, map_mul, map_div₀, conj_ofReal, h2, hS', hX', hY']
    refine ⟨?_, ?_, ?_⟩
    · field_simp
      ring
    · field_simp
      ring
    · simp only [hX]
      field_simp
      ring

/-- The obstruction in the modes `k` and `-k` to completing a section to one with tangent boundary
values. -/
def obstruction (P Q μ : ℕ) (κ₀ κ₁ : ℝ) (k : ℤ) : puncturedSections →ₗ[ℝ] ℂ where
  toFun s := -P * (2 * sectionMode P Q μ 0 k s - -P / κ₀ *
      (sectionMode P Q μ 2 k s + conj (sectionMode P Q μ 2 (-k) s))) +
    Q * (2 * sectionMode P Q μ 1 k s - Q / κ₀ *
      (sectionMode P Q μ 2 k s + conj (sectionMode P Q μ 2 (-k) s))) +
    κ₁ * (sectionMode P Q μ 2 k s - conj (sectionMode P Q μ 2 (-k) s))
  map_add' s t := by
    simp only [map_add]
    ring
  map_smul' a s := by
    simp only [map_smul, real_smul, map_mul, conj_ofReal, RingHom.id_apply]
    ring

/-- The obstructions vanish on the sections that extend to one of the sets of the cover. -/
theorem obstruction_eq_zero {P Q μ : ℕ} {ε κ₀ κ₁ : ℝ} (hκ : κ₀ ≠ 0)
    (hT : ∀ v : Fin 3 → ℂ, v ∈ braneTangent P Q ε ![1, 1, 0] ↔
      κ₀ * (v 0).re = -P * (v 2).re ∧ κ₀ * (v 1).re = Q * (v 2).re ∧
        -P * (v 0).im + Q * (v 1).im + κ₁ * (v 2).im = 0)
    {s : puncturedSections}
    (hs : s ∈ (interiorSections P Q μ).toSubmodule ⊔ (boundarySections P Q ε μ).toSubmodule)
    {k : ℤ} (h1 : -((P + Q) * μ : ℤ) < k) (h2 : k < -(P * μ : ℤ)) (h3 : k < -(Q * μ : ℤ)) :
    obstruction P Q μ κ₀ κ₁ k s = 0 := by
  obtain ⟨r, hr, t, ht, rfl⟩ := Submodule.mem_sup.1 hs
  rw [map_add]
  have hr' : obstruction P Q μ κ₀ κ₁ k r = 0 := by
    have e0 : sectionMode P Q μ 0 k r = 0 := sectionMode_eq_zero hr (by simp [discWeight]; omega)
    have e1 : sectionMode P Q μ 1 k r = 0 := sectionMode_eq_zero hr (by simp [discWeight]; omega)
    have e2 : sectionMode P Q μ 2 k r = 0 := sectionMode_eq_zero hr (by
      have h4 : (0 : ℤ) ≤ P * μ := by positivity
      have h5 : (0 : ℤ) ≤ Q * μ := by positivity
      simp [discWeight]
      linarith)
    have e3 : sectionMode P Q μ 2 (-k) r = 0 :=
      sectionMode_eq_zero hr (by simp [discWeight]; linarith)
    change -P * (2 * sectionMode P Q μ 0 k r - -P / κ₀ *
      (sectionMode P Q μ 2 k r + conj (sectionMode P Q μ 2 (-k) r))) +
    Q * (2 * sectionMode P Q μ 1 k r - Q / κ₀ *
      (sectionMode P Q μ 2 k r + conj (sectionMode P Q μ 2 (-k) r))) +
    κ₁ * (sectionMode P Q μ 2 k r - conj (sectionMode P Q μ 2 (-k) r)) = 0
    simp [e0, e1, e2, e3]
  have ht' : obstruction P Q μ κ₀ κ₁ k t = 0 := by
    obtain ⟨e1, e2, e3⟩ := sectionMode_tangent hT ht k
    have hκ' : (κ₀ : ℂ) ≠ 0 := ofReal_ne_zero.2 hκ
    change -P * (2 * sectionMode P Q μ 0 k t - -P / κ₀ *
      (sectionMode P Q μ 2 k t + conj (sectionMode P Q μ 2 (-k) t))) +
    Q * (2 * sectionMode P Q μ 1 k t - Q / κ₀ *
      (sectionMode P Q μ 2 k t + conj (sectionMode P Q μ 2 (-k) t))) +
    κ₁ * (sectionMode P Q μ 2 k t - conj (sectionMode P Q μ 2 (-k) t)) = 0
    rw [div_mul_eq_mul_div, ← e1, div_mul_eq_mul_div, ← e2, mul_div_cancel_left₀ _ hκ',
      mul_div_cancel_left₀ _ hκ']
    linear_combination e3
  rw [hr', ht', add_zero]

/-- **The obstructions decide** whether a section is the sum of one that extends to the disc and one
with tangent boundary values. -/
theorem mem_of_obstruction_eq_zero {P Q μ : ℕ} (hP : 0 < P) (hQ : 0 < Q) (hμ : 0 < μ)
    {ε κ₀ κ₁ : ℝ} (hκ : κ₀ ≠ 0)
    (hT : ∀ v : Fin 3 → ℂ, v ∈ braneTangent P Q ε ![1, 1, 0] ↔
      κ₀ * (v 0).re = -P * (v 2).re ∧ κ₀ * (v 1).re = Q * (v 2).re ∧
        -P * (v 0).im + Q * (v 1).im + κ₁ * (v 2).im = 0)
    {s : puncturedSections}
    (h : ∀ k : ℤ, -((P + Q) * μ : ℤ) < k → k < -(P * μ : ℤ) → k < -(Q * μ : ℤ) →
      obstruction P Q μ κ₀ κ₁ k s = 0) :
    s ∈ (interiorSections P Q μ).toSubmodule ⊔ (boundarySections P Q ε μ).toSubmodule := by
  obtain ⟨c, hc⟩ := exists_sub_modeSection_mem hP hQ hμ ε s
  have hP' : (0 : ℤ) < P * μ := by positivity
  have hQ' : (0 : ℤ) < Q * μ := by positivity
  have h' (k : ℤ) (h1 : -((P + Q) * μ : ℤ) < k) (h2 : k < -(P * μ : ℤ)) (h3 : k < -(Q * μ : ℤ)) :
      -P * (2 * c 0 k - -P / κ₀ * (c 2 k + conj (c 2 (-k)))) +
        Q * (2 * c 1 k - Q / κ₀ * (c 2 k + conj (c 2 (-k)))) +
        κ₁ * (c 2 k - conj (c 2 (-k))) = 0 := by
    have h4 := obstruction_eq_zero hκ hT hc h1 h2 h3
    rw [map_sub, h k h1 h2 h3, zero_sub, neg_eq_zero] at h4
    have h5 : k ∈ Finset.Ioo (-((P + Q) * μ : ℤ)) ((P + Q) * μ) :=
      Finset.mem_Ioo.2 ⟨h1, by linarith⟩
    have h6 : -k ∈ Finset.Ioo (-((P + Q) * μ : ℤ)) ((P + Q) * μ) :=
      Finset.mem_Ioo.2 ⟨by linarith, by linarith⟩
    rw [← sectionMode_modeSection P Q μ c 0 h5, ← sectionMode_modeSection P Q μ c 1 h5,
      ← sectionMode_modeSection P Q μ c 2 h5, ← sectionMode_modeSection P Q μ c 2 h6]
    exact h4
  obtain ⟨A, B, hA, hB, hAB⟩ : ∃ A B : ℤ → ℂ,
      (∀ k, -((P + Q) * μ : ℤ) < k → k < -(Q * μ : ℤ) → A k = c 0 k) ∧
      (∀ k, -((P + Q) * μ : ℤ) < k → k < -(P * μ : ℤ) → B k = c 1 k) ∧
      ∀ k, κ₀ * (A k + conj (A (-k))) = -P * (c 2 k + conj (c 2 (-k))) ∧
        κ₀ * (B k + conj (B (-k))) = Q * (c 2 k + conj (c 2 (-k))) ∧
        -P * (A k - conj (A (-k))) + Q * (B k - conj (B (-k))) +
          κ₁ * (c 2 k - conj (c 2 (-k))) = 0 := by
    rcases le_total (P * μ : ℤ) (Q * μ) with hPQ | hPQ
    · obtain ⟨A, B, hA, hB, hAB⟩ := exists_tangent_modes (α := -P) (β := Q) (κ₀ := κ₀) (κ₁ := κ₁)
        (by simp [hP.ne']) hκ (N := (P + Q) * μ) hP'.le hPQ (c 0) (c 1) (c 2) fun k h1 h2 => by
          simpa using h' k h1 (by linarith) h2
      exact ⟨A, B, hA, fun k _ => hB k, fun k => by simpa using hAB k⟩
    · obtain ⟨B, A, hB, hA, hAB⟩ := exists_tangent_modes (α := Q) (β := -P) (κ₀ := κ₀) (κ₁ := κ₁)
        (by simp [hQ.ne']) hκ (N := (P + Q) * μ) hQ'.le hPQ (c 1) (c 0) (c 2) fun k h1 h2 => by
          have := h' k h1 h2 (by linarith)
          simp
          linear_combination this
      refine ⟨A, B, fun k _ => hA k, hB, fun k => ?_⟩
      obtain ⟨e1, e2, e3⟩ := hAB k
      exact ⟨by simpa using e2, by simpa using e1, by simp at e3; linear_combination e3⟩
  have hb : modeSection P Q μ ![A, B, c 2] ∈ (boundarySections P Q ε μ).toSubmodule :=
    modeSection_mem_boundarySections hT hAB
  have hi : modeSection P Q μ (c - ![A, B, c 2]) ∈ (interiorSections P Q μ).toSubmodule := by
    refine modeSection_mem_interiorSections fun i k hk hi => ?_
    rw [Finset.mem_Ioo] at hk
    fin_cases i
    · simp [discWeight] at hi
      simp [hA k hk.1 (by linarith)]
    · simp [discWeight] at hi
      simp [hB k hk.1 (by linarith)]
    · simp
  rw [modeSection_sub] at hi
  have := Submodule.add_mem _ hc (Submodule.add_mem _ (Submodule.mem_sup_left hi)
    (Submodule.mem_sup_right hb))
  rwa [sub_add_cancel, sub_add_cancel] at this

/-- Characters of the circle of different non-negative degrees have different real parts. -/
theorem exists_re_pow_ne {j k : ℕ} (h : j ≠ k) :
    ∃ a : Circle, ((a : ℂ) ^ j).re ≠ ((a : ℂ) ^ k).re := by
  set θ : ℝ := 1 / (j + k + 1)
  have h1 (n : ℕ) : ((Circle.exp θ : ℂ) ^ n).re = Real.cos (n * θ) := by
    rw [Circle.coe_exp, ← Complex.exp_nat_mul, ← mul_assoc, ← ofReal_natCast, ← ofReal_mul,
      exp_ofReal_mul_I_re]
  have hθ : 0 < θ := by positivity
  have h2 {n : ℕ} (hn : n ≤ j + k) : (n * θ) ∈ Set.Icc 0 Real.pi := by
    refine ⟨by positivity, le_trans ?_ (by linarith [Real.two_le_pi] : (1 : ℝ) ≤ Real.pi)⟩
    rw [mul_one_div, div_le_one (by positivity)]
    exact_mod_cast hn.trans (Nat.le_succ _)
  refine ⟨Circle.exp θ, fun h3 => h ?_⟩
  rw [h1, h1] at h3
  have h4 := Real.injOn_cos (h2 (Nat.le_add_right j k)) (h2 (Nat.le_add_left k j)) h3
  exact_mod_cast mul_right_cancel₀ hθ.ne' h4

/-- The vectors of weight `k` in a representation inside a sum of characters of the circle. -/
theorem mem_weightPart_iff {V K : Type*} [AddCommGroup V] [Module ℝ V]
    {ρ : Representation ℝ Circle V} {L : V →ₗ[ℝ] (K → ℂ)} (hL : Function.Injective L) {n : K → ℕ}
    (hρ : ∀ (a : Circle) v j, L (ρ a v) j = (a : ℂ) ^ n j * L v j) {k : ℕ} {v : V} :
    v ∈ weightPart ρ k ↔ ∀ j, n j ≠ k → L v j = 0 := by
  have h1 (a : Circle) (j : K) :
      L (ρ a v + ρ a⁻¹ v) j = (2 * ((a : ℂ) ^ n j).re : ℝ) * L v j := by
    rw [map_add, Pi.add_apply, hρ, hρ, ← add_mul, Circle.coe_inv_eq_conj, ← map_pow, add_conj]
  constructor
  · intro hv j hj
    obtain ⟨a, ha⟩ := exists_re_pow_ne hj
    have h2 := h1 a j
    rw [hv a, map_smul, Pi.smul_apply, real_smul, ← sub_eq_zero, ← sub_mul, ← ofReal_sub,
      ← mul_sub] at h2
    exact (mul_eq_zero.1 h2).resolve_left
      (ofReal_ne_zero.2 (mul_ne_zero two_ne_zero (sub_ne_zero.2 ha.symm)))
  · intro hv a
    refine hL (funext fun j => ?_)
    rw [h1, map_smul, Pi.smul_apply, real_smul]
    by_cases hj : n j = k
    · rw [hj]
    · rw [hv j hj, mul_zero, mul_zero]

/-- The weights of a representation that is a sum of characters of the circle. -/
theorem finrank_weightPart_of_equiv {V K : Type*} [AddCommGroup V] [Module ℝ V] [Fintype K]
    [DecidableEq K] (ρ : Representation ℝ Circle V) (L : V ≃ₗ[ℝ] (K → ℂ)) (n : K → ℕ)
    (hn : Function.Injective n) (hL : ∀ (a : Circle) v j, L (ρ a v) j = (a : ℂ) ^ n j * L v j)
    (k : ℕ) [Decidable (∃ j, n j = k)] :
    Module.finrank ℝ (weightPart ρ k) = if ∃ j, n j = k then 2 else 0 := by
  have h (v : V) : v ∈ weightPart ρ k ↔ ∀ j, n j ≠ k → L v j = 0 :=
    mem_weightPart_iff (L := L.toLinearMap) L.injective hL
  split_ifs with hk
  · obtain ⟨j, rfl⟩ := hk
    let f : weightPart ρ (n j) →ₗ[ℝ] ℂ := (LinearMap.proj j ∘ₗ L.toLinearMap).domRestrict _
    have hf : Function.Bijective f := by
      refine ⟨(injective_iff_map_eq_zero f).2 fun v hv => ?_, fun z => ?_⟩
      · refine Subtype.ext (L.injective (funext fun i => ?_))
        rw [Submodule.coe_zero, map_zero, Pi.zero_apply]
        by_cases hi : i = j
        · rw [hi]
          exact hv
        · exact (h _).1 v.2 i (hn.ne hi)
      · refine ⟨⟨L.symm (Pi.single j z), (h _).2 fun i hi => ?_⟩, ?_⟩
        · rw [L.apply_symm_apply, Pi.single_eq_of_ne fun e => hi (congrArg n e)]
        · change L (L.symm (Pi.single j z)) j = z
          rw [L.apply_symm_apply, Pi.single_eq_same]
    rw [(LinearEquiv.ofBijective f hf).finrank_eq, Complex.finrank_real_complex]
  · have : weightPart ρ k = ⊥ := (Submodule.eq_bot_iff _).2 fun v hv =>
      L.injective (funext fun j => by
        rw [(h v).1 hv j fun e => hk ⟨j, e⟩, map_zero, Pi.zero_apply])
    rw [this, finrank_bot]

/-- The circle acts on the obstructions by characters. -/
theorem obstruction_sectionRotation (P Q μ : ℕ) (κ₀ κ₁ : ℝ) (k : ℤ) (a : Circle)
    (s : puncturedSections) : obstruction P Q μ κ₀ κ₁ k (sectionRotation P Q μ a s) =
      (a : ℂ) ^ (-k) * obstruction P Q μ κ₀ κ₁ k s := by
  have h : conj ((a : ℂ) ^ (- -k)) = (a : ℂ) ^ (-k) := by
    rw [map_zpow₀, ← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_zpow', neg_neg]
  simp only [obstruction, LinearMap.coe_mk, AddHom.coe_mk, sectionMode_sectionRotation, map_mul, h]
  ring

/-- **The obstructions of a disc** are given by those of the single modes, for the weights strictly
between `max (Pμ) (Qμ)` and `(P + Q)μ`. -/
theorem exists_equiv_discH1_mk {P Q μ : ℕ} (hP : 0 < P) (hQ : 0 < Q) (hμ : 0 < μ) (ε : ℝ) :
    ∃ (κ₀ κ₁ : ℝ) (L : discH1 P Q ε μ ≃ₗ[ℝ]
        (Finset.Ioo (max (P * μ) (Q * μ)) ((P + Q) * μ) → ℂ)),
      ∀ (s : puncturedSections) j,
        L (Submodule.Quotient.mk s) j = obstruction P Q μ κ₀ κ₁ (-(j : ℕ)) s := by
  obtain ⟨κ₀, h0, κ₁, h1, hT⟩ := exists_mem_braneTangent_iff hP hQ ε
  let Φ : puncturedSections →ₗ[ℝ] (Finset.Ioo (max (P * μ) (Q * μ)) ((P + Q) * μ) → ℂ) :=
    LinearMap.pi fun j => obstruction P Q μ κ₀ κ₁ (-(j : ℕ))
  have hker : LinearMap.ker Φ =
      (interiorSections P Q μ ⊔ boundarySections P Q ε μ).toSubmodule := by
    ext s
    rw [LinearMap.mem_ker]
    constructor
    · intro hs
      refine mem_of_obstruction_eq_zero hP hQ hμ h0.ne' hT fun k e1 e2 e3 => ?_
      obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (a := -k) (by
        have : (0 : ℤ) ≤ P * μ := by positivity
        linarith)
      obtain rfl : k = -(j : ℤ) := by linarith
      exact congrFun hs ⟨j, Finset.mem_Ioo.2 ⟨max_lt (by zify; linarith) (by zify; linarith),
        by zify; linarith⟩⟩
    · intro hs
      ext j
      obtain ⟨e1, e2⟩ := Finset.mem_Ioo.1 j.2
      obtain ⟨e3, e4⟩ := max_lt_iff.1 e1
      zify at e2 e3 e4
      exact obstruction_eq_zero h0.ne' hT hs (by linarith) (by linarith) (by linarith)
  have hsurj : Function.Surjective Φ := by
    intro v
    refine ⟨modeSection P Q μ ![fun k => if h : (-k).toNat ∈
      Finset.Ioo (max (P * μ) (Q * μ)) ((P + Q) * μ) then -v ⟨_, h⟩ / (2 * P) else 0, 0, 0], ?_⟩
    ext j
    obtain ⟨e1, e2⟩ := Finset.mem_Ioo.1 j.2
    zify at e2
    have h5 : -((j : ℕ) : ℤ) ∈ Finset.Ioo (-((P + Q) * μ : ℤ)) ((P + Q) * μ) :=
      Finset.mem_Ioo.2 ⟨by linarith, by linarith⟩
    have h6 : - -((j : ℕ) : ℤ) ∈ Finset.Ioo (-((P + Q) * μ : ℤ)) ((P + Q) * μ) :=
      Finset.mem_Ioo.2 ⟨by linarith, by linarith⟩
    have h7 : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
    have h8 : (- -((j : ℕ) : ℤ)).toNat ∈ Finset.Ioo (max (P * μ) (Q * μ)) ((P + Q) * μ) := by
      rw [neg_neg, Int.toNat_natCast]
      exact j.2
    have h9 : v ⟨_, h8⟩ = v j := congrArg v (Subtype.ext (by simp))
    simp only [Φ, LinearMap.pi_apply, obstruction, LinearMap.coe_mk, AddHom.coe_mk]
    rw [sectionMode_modeSection P Q μ _ 0 h5, sectionMode_modeSection P Q μ _ 1 h5,
      sectionMode_modeSection P Q μ _ 2 h5, sectionMode_modeSection P Q μ _ 2 h6]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply, map_zero,
      dif_pos h8, h9]
    field_simp
    ring
  exact ⟨κ₀, κ₁, (Submodule.quotEquivOfEq _ _ hker.symm).trans (Φ.quotKerEquivOfSurjective hsurj),
    fun _ _ => rfl⟩

/-- **The weights of the obstructions** of a disc: those strictly between `max (Pμ) (Qμ)` and
`(P + Q)μ`, each once. -/
theorem exists_equiv_discH1 {P Q μ : ℕ} (hP : 0 < P) (hQ : 0 < Q) (hμ : 0 < μ) (ε : ℝ) :
    ∃ L : discH1 P Q ε μ ≃ₗ[ℝ] (Finset.Ioo (max (P * μ) (Q * μ)) ((P + Q) * μ) → ℂ),
      ∀ a v j, L ((discH1 P Q ε μ).ρ a v) j = (a : ℂ) ^ (j : ℕ) * L v j := by
  obtain ⟨κ₀, κ₁, L, hL⟩ := exists_equiv_discH1_mk hP hQ hμ ε
  refine ⟨L, fun a v j => ?_⟩
  obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  refine (hL _ j).trans ((obstruction_sectionRotation P Q μ κ₀ κ₁ (-(j : ℕ)) a s).trans ?_)
  rw [neg_neg, zpow_natCast]
  exact congrArg _ (hL s j).symm

/-- **The weights of the circle on the obstructions of a disc.** -/
theorem finrank_weightPart_discH1 {P Q μ : ℕ} (hP : 0 < P) (hQ : 0 < Q) (hμ : 0 < μ)
    (ε : ℝ) (k : ℕ) :
    Module.finrank ℝ (weightPart (discH1 P Q ε μ).ρ k) =
      if max (P * μ) (Q * μ) < k ∧ k < (P + Q) * μ then 2 else 0 := by
  obtain ⟨L, hL⟩ := exists_equiv_discH1 hP hQ hμ ε
  have h := finrank_weightPart_of_equiv (discH1 P Q ε μ).ρ L (fun j => j)
    Subtype.val_injective hL k
  rw [h]
  refine if_congr ?_ rfl rfl
  rw [← Finset.mem_Ioo]
  exact ⟨fun ⟨j, hj⟩ => hj ▸ j.2, fun hk => ⟨⟨k, hk⟩, rfl⟩⟩

/-- The dimension of the space of obstructions of a disc. -/
theorem finrank_discH1 {P Q μ : ℕ} (hP : 0 < P) (hQ : 0 < Q) (hμ : 0 < μ) (ε : ℝ) :
    Module.finrank ℝ (discH1 P Q ε μ) = 2 * (min P Q * μ - 1) := by
  obtain ⟨L, -⟩ := exists_equiv_discH1 hP hQ hμ ε
  rw [L.finrank_eq, Module.finrank_pi_fintype]
  simp only [Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    Nat.card_Ioo, smul_eq_mul]
  rw [mul_comm]
  congr 1
  rcases le_total P Q with h | h
  · rw [min_eq_left h, max_eq_right (Nat.mul_le_mul_right μ h), add_mul]
    omega
  · rw [min_eq_right h, max_eq_left (Nat.mul_le_mul_right μ h), add_mul]
    omega

end FurtherNotions.TorusKnotBrane
