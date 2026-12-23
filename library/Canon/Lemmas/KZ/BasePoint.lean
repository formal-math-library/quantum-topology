import Canon.Lemmas.KZ.TransportSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The monodromy at another base point

The counterclockwise half-turns at any configuration `x 0 < x 1 < … < x (n - 1)` of real points
are deformations of the half-turns at `0, 1, …, n - 1`, the end points moving along one path for
all generators. Flatness makes the transports round these deformations agree, so one series
conjugates all generators of the monodromy at the one base point into those at the other.

## Main definitions

* `KZ.turnAt`: the half-turn of two neighbours in a configuration of real points.

## Main results

* `KZ.isFormalHorizontal_reindex`: the equations are equivariant for the permutations.
* `KZ.exists_conj_turnAt`, `KZ.exists_conj_turnAt_complex`: the monodromy at the base point `x`,
  for formal and for complex parameter, is conjugate to the one at `0, 1, …, n - 1`.
-/

namespace KZ

open scoped TensorProduct
open Finset Function

variable {n : ℕ}

/-- The half-turn at the real configuration `x`: the points `i` and `i + 1` turn counterclockwise
about their midpoint by the angle `π s` at time `s`, and the other points stay fixed. -/
noncomputable def turnAt (x : Fin n → ℝ) (i : Fin (n - 1)) (s : ℝ) (k : Fin n) : ℂ :=
  let p := x ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩
  let q := x ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩
  if k.val = i.val then (p + q) / 2 - (q - p) / 2 * Complex.exp (Real.pi * Complex.I * s)
  else if k.val = i.val + 1 then
    (p + q) / 2 + (q - p) / 2 * Complex.exp (Real.pi * Complex.I * s)
  else x k

/-- At the configuration `0, 1, …, n - 1` the half-turns are those of the definition. -/
theorem turnAt_natCast (i : Fin (n - 1)) : turnAt (fun k : Fin n => (k : ℝ)) i = halfTurn i := by
  funext s k
  simp only [turnAt, halfTurn]
  split_ifs <;> push_cast <;> ring

/-- A half-turn starts at its configuration. -/
theorem turnAt_zero (x : Fin n → ℝ) (i : Fin (n - 1)) (k : Fin n) : turnAt x i 0 k = x k := by
  simp only [turnAt]
  split_ifs with h₁ h₂
  · rw [show k = ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ from Fin.ext h₁]
    push_cast
    simp
    ring
  · rw [show k = ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ from Fin.ext h₂]
    push_cast
    simp
    ring
  · rfl

/-- A half-turn ends at its configuration with the two neighbours exchanged. -/
theorem turnAt_one (x : Fin n → ℝ) (i : Fin (n - 1)) (k : Fin n) :
    turnAt x i 1 k = x (Equiv.swap (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ : Fin n)
      ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ k) := by
  simp only [turnAt, Complex.ofReal_one, mul_one, Complex.exp_pi_mul_I]
  split_ifs with h₁ h₂
  · rw [show k = ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ from Fin.ext h₁,
      Equiv.swap_apply_left]
    ring
  · rw [show k = ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ from Fin.ext h₂,
      Equiv.swap_apply_right]
    ring
  · rw [Equiv.swap_apply_of_ne_of_ne (fun h => h₁ (congrArg Fin.val h))
      fun h => h₂ (congrArg Fin.val h)]

/-- In an increasing configuration the points of a half-turn are distinct at every time. -/
theorem turnAt_injective {x : Fin n → ℝ} (hx : StrictMono x) (i : Fin (n - 1)) (s : ℝ) :
    Injective (turnAt x i s) := by
  set a : Fin n := ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ with ha
  set b : Fin n := ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ with hb
  set e := Complex.exp (Real.pi * Complex.I * s) with he
  have hab : x a < x b := hx (by simp [ha, hb])
  have hr : ((x b : ℂ) - x a) / 2 ≠ 0 :=
    div_ne_zero (sub_ne_zero.2 fun h => hab.ne' (Complex.ofReal_inj.1 h)) two_ne_zero
  have ea : ∀ k, k.val = i.val → turnAt x i s k =
      (x a + x b) / 2 - ((x b : ℂ) - x a) / 2 * e := fun k h => if_pos h
  have eb : ∀ k, k.val = i.val + 1 → turnAt x i s k =
      (x a + x b) / 2 + ((x b : ℂ) - x a) / 2 * e := fun k h =>
    (if_neg (by omega)).trans (if_pos h)
  have eo : ∀ k, k.val ≠ i.val → k.val ≠ i.val + 1 → turnAt x i s k = x k := fun k h h' =>
    (if_neg h).trans (if_neg h')
  have hne : e ≠ 0 := Complex.exp_ne_zero _
  have hn : ‖e‖ = 1 := by simp [he, Complex.norm_exp]
  have fixed : ∀ k, k.val ≠ i.val → k.val ≠ i.val + 1 →
      ‖((x k : ℂ) - (x a + x b) / 2)‖ ≠ ‖((x b : ℂ) - x a) / 2 * e‖ := by
    intro k h h' hk
    rw [norm_mul, hn, mul_one,
      show (x k : ℂ) - (x a + x b) / 2 = ((x k - (x a + x b) / 2 : ℝ) : ℂ) by push_cast; ring,
      show ((x b : ℂ) - x a) / 2 = (((x b - x a) / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_eq_abs] at hk
    rcases hk with hk | hk
    · exact h' (congrArg Fin.val (hx.injective (show x k = x b by linarith)))
    · exact h (congrArg Fin.val (hx.injective (show x k = x a by linarith)))
  intro k l hkl
  by_cases k₁ : k.val = i.val
  · by_cases l₁ : l.val = i.val
    · exact Fin.ext (k₁.trans l₁.symm)
    rw [ea k k₁] at hkl
    by_cases l₂ : l.val = i.val + 1
    · rw [eb l l₂] at hkl
      exact absurd (by linear_combination (-1 / 2 : ℂ) * hkl) (mul_ne_zero hr hne)
    rw [eo l l₁ l₂] at hkl
    refine absurd ?_ (fixed l l₁ l₂)
    rw [← hkl, sub_sub_cancel_left, norm_neg]
  by_cases k₂ : k.val = i.val + 1
  · by_cases l₂ : l.val = i.val + 1
    · exact Fin.ext (k₂.trans l₂.symm)
    rw [eb k k₂] at hkl
    by_cases l₁ : l.val = i.val
    · rw [ea l l₁] at hkl
      exact absurd (by linear_combination (1 / 2 : ℂ) * hkl) (mul_ne_zero hr hne)
    rw [eo l l₁ l₂] at hkl
    refine absurd ?_ (fixed l l₁ l₂)
    rw [← hkl, add_sub_cancel_left]
  rw [eo k k₁ k₂] at hkl
  by_cases l₁ : l.val = i.val
  · rw [ea l l₁] at hkl
    refine absurd ?_ (fixed k k₁ k₂)
    rw [hkl, sub_sub_cancel_left, norm_neg]
  by_cases l₂ : l.val = i.val + 1
  · rw [eb l l₂] at hkl
    refine absurd ?_ (fixed k k₁ k₂)
    rw [hkl, add_sub_cancel_left]
  rw [eo l l₁ l₂] at hkl
  exact hx.injective (Complex.ofReal_inj.1 hkl)

/-- The configuration at the parameter `u` on the way from `0, 1, …, n - 1` to `x`. -/
noncomputable def baseMove (x : Fin n → ℝ) (u : ℝ) (k : Fin n) : ℝ :=
  (1 - Real.sin (Real.pi / 2 * u) ^ 2) * k + Real.sin (Real.pi / 2 * u) ^ 2 * x k

/-- The configurations on the way are increasing. -/
theorem strictMono_baseMove {x : Fin n → ℝ} (hx : StrictMono x) (u : ℝ) :
    StrictMono (baseMove x u) := by
  intro k l hkl
  have h1 : (0 : ℝ) < l - k := sub_pos.2 (Nat.cast_lt.2 hkl)
  have h2 : 0 < x l - x k := sub_pos.2 (hx hkl)
  set c := Real.sin (Real.pi / 2 * u) ^ 2 with hc
  have c0 : 0 ≤ c := sq_nonneg _
  have c1 : c ≤ 1 := Real.sin_sq_le_one _
  refine sub_pos.1 ?_
  rw [baseMove, baseMove, ← hc,
    show (1 - c) * (l : ℝ) + c * x l - ((1 - c) * k + c * x k) =
      (1 - c) * ((l : ℝ) - k) + c * (x l - x k) by ring]
  rcases c0.eq_or_lt with h | h
  · simpa [← h] using h1
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) h1.le) (mul_pos h h2)

/-- Each point moves smoothly. -/
theorem contDiff_baseMove (x : Fin n → ℝ) (k : Fin n) :
    ContDiff ℝ 2 fun u => ((baseMove x u k : ℝ) : ℂ) := by
  have : ContDiff ℝ 2 fun u => baseMove x u k :=
    ((contDiff_const.sub ((contDiff_const.mul contDiff_id).sin.pow 2)).mul contDiff_const).add
      (((contDiff_const.mul contDiff_id).sin.pow 2).mul contDiff_const)
  exact Complex.ofRealCLM.contDiff.comp this

/-- The deformation of a half-turn at `0, 1, …, n - 1` into the half-turn at `x` is a square of
configurations. -/
theorem isConfigSquare_turnAt {x : Fin n → ℝ} (hx : StrictMono x) (i : Fin (n - 1)) :
    IsConfigSquare fun p : ℝ × ℝ => turnAt (baseMove x p.1) i p.2 := by
  refine ⟨fun k => ?_, fun p => turnAt_injective (strictMono_baseMove hx _) _ _⟩
  have h : ∀ j, ContDiff ℝ 2 fun p : ℝ × ℝ => ((baseMove x p.1 j : ℝ) : ℂ) := fun j =>
    (contDiff_baseMove x j).comp contDiff_fst
  have he : ContDiff ℝ 2 fun p : ℝ × ℝ => Complex.exp (Real.pi * Complex.I * p.2) :=
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)).cexp
  simp only [turnAt]
  split_ifs
  · exact (((h _).add (h _)).div_const _).sub ((((h _).sub (h _)).div_const _).mul he)
  · exact (((h _).add (h _)).div_const _).add ((((h _).sub (h _)).div_const _).mul he)
  · exact h k

section Monodromy

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule 𝔤 V] [LieModule ℂ 𝔤 V]

/-- A permutation of the factors carries the horizontal sections along a permuted path to those
along the path. -/
theorem isFormalHorizontal_reindex (σ : Equiv.Perm (Fin n)) {t : 𝔤 ⊗[ℂ] 𝔤}
    {γ : ℝ → Fin n → ℂ} {G : ℕ → ℝ → ⨂[ℂ]^n V}
    (h : IsFormalHorizontal V t (fun s a => γ s (σ a)) G) :
    IsFormalHorizontal V t γ
      fun m s => PiTensorProduct.reindex ℂ (fun _ : Fin n => V) σ (G m s) := by
  intro φ s
  set P := (PiTensorProduct.reindex ℂ (fun _ : Fin n => V) σ).toLinearMap
  refine ⟨(h (φ.comp P) s).1, fun m => ((h (φ.comp P) s).2 m).congr_deriv ?_⟩
  refine congrArg φ ?_
  simp only [P, pathOperator, LinearEquiv.coe_coe, LinearMap.coe_sum, Finset.sum_apply, map_sum,
    LinearMap.smul_apply, map_smul, reindex_leg]
  refine (Finset.sum_congr rfl fun p _ => ?_).trans ((σ.prodCongr σ).sum_comp
    fun p => pathCoeff γ p s • leg V t p.1 p.2
      (PiTensorProduct.reindex ℂ (fun _ : Fin n => V) σ (G m s)))
  simp [pathCoeff]

omit [LieRingModule 𝔤 V] in
/-- The exchange of two neighbouring factors is an involution. -/
theorem swapLeg_mul_swapLeg (i : Fin (n - 1)) : swapLeg V i * swapLeg V i = 1 :=
  PiTensorProduct.ext (MultilinearMap.ext fun f => by
    simp [swapLeg, PiTensorProduct.reindex_tprod])

/-- For a complex parameter, a permutation of the factors carries the horizontal sections along a
permuted path to those along the path. -/
theorem isHorizontal_reindex (σ : Equiv.Perm (Fin n)) {ħ : ℂ} {t : 𝔤 ⊗[ℂ] 𝔤}
    {γ : ℝ → Fin n → ℂ} {G : ℝ → ⨂[ℂ]^n V}
    (h : IsHorizontal V ħ t (fun s a => γ s (σ a)) G) :
    IsHorizontal V ħ t γ fun s => PiTensorProduct.reindex ℂ (fun _ : Fin n => V) σ (G s) := by
  intro φ s
  refine (h (φ.comp (PiTensorProduct.reindex ℂ (fun _ : Fin n => V) σ).toLinearMap) s).congr_deriv ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, map_smul, pathOperator, LinearMap.coe_sum,
    Finset.sum_apply, map_sum, LinearMap.smul_apply, reindex_leg]
  congr 1
  refine (Finset.sum_congr rfl fun p _ => ?_).trans ((σ.prodCongr σ).sum_comp
    fun p => pathCoeff γ p s • φ (leg V t p.1 p.2
      (PiTensorProduct.reindex ℂ (fun _ : Fin n => V) σ (G s))))
  simp [pathCoeff]

variable [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
/-- The transport along a path followed with the two neighbours exchanged is the conjugate of
the transport along the path by the exchange. -/
theorem formalTransport_swap {t : 𝔤 ⊗[ℂ] 𝔤} {γ : ℝ → Fin n → ℂ}
    {A : PowerSeries (Module.End ℂ (⨂[ℂ]^n V))} (hA : IsFormalTransportSeries t γ A)
    (i : Fin (n - 1)) :
    IsFormalTransportSeries t (fun s a => γ s (Equiv.swap
        (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ : Fin n)
        ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ a))
      (PowerSeries.C (swapLeg V i) * A * PowerSeries.C (swapLeg V i)) := by
  set σ := Equiv.swap (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ : Fin n)
    ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩
  have hP : ∀ y, swapLeg V i y = PiTensorProduct.reindex ℂ (fun _ : Fin n => V) σ y :=
    fun y => rfl
  have hinv : ∀ y, swapLeg V i (swapLeg V i y) = y := fun y =>
    LinearMap.congr_fun (swapLeg_mul_swapLeg i) y
  refine ⟨fun v => ?_, fun G hG m => ?_⟩
  · obtain ⟨G, hG, h0, hs⟩ := hA.1 (swapLeg V i v)
    refine ⟨fun m s => swapLeg V i (G m s), ?_, by simp [h0, hinv], fun m => by simp [hs m]⟩
    refine isFormalHorizontal_reindex σ (γ := fun s a => γ s (σ a)) ?_
    simpa [σ] using hG
  · have e := hA.2 _ (isFormalHorizontal_reindex σ hG) m
    simp only [← hP] at e
    rw [← hinv (G m 1), e, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [Module.End.mul_apply]

/-- The formal monodromy representation at the base point `0, 1, …, n - 1` is conjugate, by one
series for all generators, to the monodromy along the half-turns at any increasing real
configuration `x`. -/
theorem exists_conj_turnAt {t : 𝔤 ⊗[ℂ] 𝔤}
    {ρ : Braid.BraidGroup n →* (PowerSeries (Module.End ℂ (⨂[ℂ]^n V)))ˣ}
    (h : IsFormalMonodromyRep V t n ρ) {x : Fin n → ℝ} (hx : StrictMono x) :
    ∃ Q : (PowerSeries (Module.End ℂ (⨂[ℂ]^n V)))ˣ, PowerSeries.coeff 0 Q.val = 1 ∧
      ∀ i : Fin (n - 1),
        (∀ v, ∃ G, IsFormalHorizontal V t (turnAt x i) G ∧ G 0 0 = v ∧ ∀ m, G (m + 1) 0 = 0) ∧
        ∀ G, IsFormalHorizontal V t (turnAt x i) G → (∀ m, G (m + 1) 0 = 0) → ∀ m,
          PowerSeries.coeff m (Q * ρ (Braid.BraidGroup.σ i) * Q⁻¹).val (G 0 0) =
            swapLeg V i (G m 1) := by
  obtain ⟨Q, hQ, hQ0⟩ := exists_formalTransport (V := V) h.1
    (γ := fun u a => ((baseMove x u a : ℝ) : ℂ)) (contDiff_baseMove x)
    fun u => Complex.ofReal_injective.comp (strictMono_baseMove hx u).injective
  refine ⟨Q, hQ0, fun i => ?_⟩
  set H := fun p : ℝ × ℝ => turnAt (baseMove x p.1) i p.2 with hH
  have sq : IsConfigSquare H := isConfigSquare_turnAt hx i
  have side : ∀ u, ∃ A : (PowerSeries (Module.End ℂ (⨂[ℂ]^n V)))ˣ,
      IsFormalTransportSeries t (fun s => H (u, s)) A.val ∧ PowerSeries.coeff 0 A.val = 1 :=
    fun u => exists_formalTransport h.1
      (fun a => (sq.1 a).comp (contDiff_const.prodMk contDiff_id)) fun s => sq.2 (u, s)
  obtain ⟨L, hL, -⟩ := side 0
  obtain ⟨R, hR, -⟩ := side 1
  have h0 : baseMove x 0 = fun k : Fin n => (k : ℝ) := by funext k; simp [baseMove]
  have h1 : baseMove x 1 = x := by funext k; simp [baseMove]
  have eL : (fun s => H (0, s)) = halfTurn i := by simp only [hH, h0, turnAt_natCast]
  have eR : (fun s => H (1, s)) = turnAt x i := by simp only [hH, h1]
  have hB : IsFormalTransportSeries t (fun u => H (u, 0)) Q.val := by
    have e : (fun u => H (u, 0)) = fun u a => ((baseMove x u a : ℝ) : ℂ) := by
      funext u a
      exact turnAt_zero _ i a
    rwa [e]
  have hT : IsFormalTransportSeries t (fun u => H (u, 1))
      (PowerSeries.C (swapLeg V i) * Q.val * PowerSeries.C (swapLeg V i)) := by
    have e : (fun u => H (u, 1)) = fun u a => ((baseMove x u (Equiv.swap
        (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ : Fin n)
        ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ a) : ℝ) : ℂ) := by
      funext u a
      exact turnAt_one _ i a
    rw [e]
    exact formalTransport_swap hQ i
  have single : ∀ (A : PowerSeries (Module.End ℂ (⨂[ℂ]^n V))) (G : ℕ → ℝ → ⨂[ℂ]^n V),
      (∀ m, G (m + 1) 0 = 0) → ∀ m,
      ∑ p ∈ antidiagonal m, PowerSeries.coeff p.1 A (G p.2 0) =
        PowerSeries.coeff m A (G 0 0) := by
    intro A G hs m
    rw [Finset.sum_eq_single (m, 0)]
    · rintro ⟨a, b⟩ hab hne
      cases b with
      | zero => simp only [mem_antidiagonal] at hab; simp_all
      | succ b => simp [hs b]
    · simp
  have hρ : (ρ (Braid.BraidGroup.σ i)).val = PowerSeries.C (swapLeg V i) * L.val := by
    refine PowerSeries.ext fun m => LinearMap.ext fun v => ?_
    rw [eL] at hL
    obtain ⟨G, hG, rfl, hs⟩ := hL.1 v
    rw [(h.2 i).2 G hG hs m, hL.2 G hG m, single _ G hs m, PowerSeries.coeff_C_mul,
      Module.End.mul_apply]
  have hS : PowerSeries.C (swapLeg V i) * PowerSeries.C (swapLeg V i) = 1 := by
    rw [← map_mul, swapLeg_mul_swapLeg, map_one]
  have key : (Q * ρ (Braid.BraidGroup.σ i) * Q⁻¹).val =
      PowerSeries.C (swapLeg V i) * R.val := by
    rw [Units.val_mul, Units.mul_inv_eq_iff_eq_mul, Units.val_mul, hρ, mul_assoc,
      formalTransport_square h.1 sq hL hR hB hT]
    simp only [← mul_assoc, hS, one_mul]
  rw [eR] at hR
  refine ⟨hR.1, fun G hG hs m => ?_⟩
  rw [key, PowerSeries.coeff_C_mul, Module.End.mul_apply, hR.2 G hG m, single _ G hs m]

/-- For a complex parameter `ħ` the monodromy representation at the base point `0, 1, …, n - 1`
is conjugate, by one operator for all generators, to the monodromy along the half-turns at any
increasing real configuration `x`. -/
theorem exists_conj_turnAt_complex {ħ : ℂ} {t : 𝔤 ⊗[ℂ] 𝔤}
    {ρ : Braid.BraidGroup n →* (Module.End ℂ (⨂[ℂ]^n V))ˣ}
    (h : IsMonodromyRep V ħ t n ρ) {x : Fin n → ℝ} (hx : StrictMono x) :
    ∃ Q : (Module.End ℂ (⨂[ℂ]^n V))ˣ, ∀ i : Fin (n - 1),
      (∀ v, ∃ G, IsHorizontal V ħ t (turnAt x i) G ∧ G 0 = v) ∧
        ∀ G, IsHorizontal V ħ t (turnAt x i) G →
          (Q * ρ (Braid.BraidGroup.σ i) * Q⁻¹).val (G 0) = swapLeg V i (G 1) := by
  have inj : ∀ u, Injective fun a => ((baseMove x u a : ℝ) : ℂ) := fun u =>
    Complex.ofReal_injective.comp (strictMono_baseMove hx u).injective
  obtain ⟨q, hq, -⟩ := exists_transport (V := V) h.1 ħ
    (γ := fun u a => ((baseMove x u a : ℝ) : ℂ)) (contDiff_baseMove x) inj
  obtain ⟨q', hq', -⟩ := exists_transport (V := V) h.1 ħ
    (γ := fun u a => ((baseMove x (1 - u) a : ℝ) : ℂ))
    (fun a => (contDiff_baseMove x a).comp (contDiff_const.sub contDiff_id)) fun u => inj _
  obtain ⟨Q, hQ⟩ : IsUnit q := by
    rw [Module.End.isUnit_iff]
    have hq'q : q' * q = 1 := by
      refine LinearMap.ext fun v => ?_
      obtain ⟨G, hG, rfl⟩ := hq.1 v
      have hrev : IsHorizontal V ħ t (fun u a => ((baseMove x (1 - u) a : ℝ) : ℂ))
          fun u => G (1 - u) := by
        intro φ u
        refine (((hG φ (1 - u)).scomp u ((hasDerivAt_id' u).const_sub 1))).congr_deriv ?_
        have hc : ∀ p, pathCoeff (fun u a => ((baseMove x (1 - u) a : ℝ) : ℂ)) p u =
            -pathCoeff (fun u a => ((baseMove x u a : ℝ) : ℂ)) p (1 - u) := fun p => by
          simp only [pathCoeff]
          split_ifs with hp
          · simp
          · rw [deriv_comp_const_sub (f := fun u => ((baseMove x u p.1 : ℝ) : ℂ))]
            ring
        simp [pathOperator, hc, Finset.sum_neg_distrib]
      have e₁ := hq.2 G hG
      have e₂ := hq'.2 _ hrev
      simp only [sub_self, sub_zero, e₁] at e₂
      exact e₂.symm
    have hinj : Injective q :=
      LeftInverse.injective (g := q') fun v => LinearMap.congr_fun hq'q v
    exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  refine ⟨Q, fun i => ?_⟩
  set H := fun p : ℝ × ℝ => turnAt (baseMove x p.1) i p.2 with hH
  have sq : IsConfigSquare H := isConfigSquare_turnAt hx i
  have side : ∀ u, ∃ P : Module.End ℂ (⨂[ℂ]^n V), IsTransport ħ t (fun s => H (u, s)) P := fun u =>
    have ⟨P, hP, _⟩ := exists_transport (V := V) h.1 ħ
      (fun a => (sq.1 a).comp (contDiff_const.prodMk contDiff_id)) fun s => sq.2 (u, s)
    ⟨P, hP⟩
  obtain ⟨L, hL⟩ := side 0
  obtain ⟨R, hR⟩ := side 1
  set S := swapLeg V i
  have hinv : ∀ y, S (S y) = y := fun y => LinearMap.congr_fun (swapLeg_mul_swapLeg i) y
  have hB : IsTransport ħ t (fun u => H (u, 0)) q := by
    have e : (fun u => H (u, 0)) = fun u a => ((baseMove x u a : ℝ) : ℂ) := by
      funext u a
      exact turnAt_zero _ i a
    rwa [e]
  have hT : IsTransport ħ t (fun u => H (u, 1)) (S * q * S) := by
    set σ := Equiv.swap (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ : Fin n)
      ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩
    have e : (fun u => H (u, 1)) = fun u a => ((baseMove x u (σ a) : ℝ) : ℂ) := by
      funext u a
      exact turnAt_one _ i a
    rw [e]
    refine ⟨fun v => ?_, fun G hG => ?_⟩
    · obtain ⟨G, hG, h0⟩ := hq.1 (S v)
      refine ⟨fun u => S (G u), ?_, by simp only [h0, hinv]⟩
      refine isHorizontal_reindex σ (γ := fun u a => ((baseMove x u (σ a) : ℝ) : ℂ)) ?_
      simpa [σ] using hG
    · have e := hq.2 _ (isHorizontal_reindex σ
        (γ := fun u a => ((baseMove x u a : ℝ) : ℂ)) hG)
      change S (G 1) = q (S (G 0)) at e
      rw [← hinv (G 1), e]
      rfl
  have h0 : baseMove x 0 = fun k : Fin n => (k : ℝ) := by funext k; simp [baseMove]
  have h1 : baseMove x 1 = x := by funext k; simp [baseMove]
  have eL : (fun s => H (0, s)) = halfTurn i := by simp only [hH, h0, turnAt_natCast]
  have eR : (fun s => H (1, s)) = turnAt x i := by simp only [hH, h1]
  have hρ : (ρ (Braid.BraidGroup.σ i)).val = S * L := by
    refine LinearMap.ext fun v => ?_
    rw [eL] at hL
    obtain ⟨G, hG, rfl⟩ := hL.1 v
    rw [(h.2 i).2 G hG, hL.2 G hG]
    rfl
  have hS : S * S = 1 := swapLeg_mul_swapLeg i
  have key : (Q * ρ (Braid.BraidGroup.σ i) * Q⁻¹).val = S * R := by
    rw [Units.val_mul, Units.mul_inv_eq_iff_eq_mul, Units.val_mul, hρ, hQ, mul_assoc S R q,
      transport_square h.1 sq hL hR hB hT]
    simp only [← mul_assoc, hS, one_mul]
  rw [eR] at hR
  refine ⟨hR.1, fun G hG => ?_⟩
  rw [key, Module.End.mul_apply, hR.2 G hG]

end Monodromy

end KZ
