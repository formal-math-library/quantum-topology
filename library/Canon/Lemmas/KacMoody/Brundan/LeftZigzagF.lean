/-
The zigzag identity on `F_i` of the second duality in Rouquier's 2-category.
-/
import Canon.Lemmas.KacMoody.Brundan.LeftZigzag

/-!
# The second zigzag identity of the second duality in Rouquier's 2-category

In Rouquier's 2-category let `η'`, `ε'` be the images of the cup and the cap of the second
duality (`KacMoody.ZlunitA`, `KacMoody.ZlcounitA`), for a colour `i` with `Q_ii = 0`,
`⟨h_i, α_i⟩ = 2` and bubble parameters that do not change along `α_i`. This file proves the
zigzag identity on `F_i`, as an equality of operators with arbitrary words on both sides:

* `KacMoody.ZlunitA_ZlcounitA'`: `(F η'_μ) ; (ε'_{μ - α_i} F) = 1` on `F_i 1_μ`.

The identity is equivalent to each of its two mates under the first duality. For
`⟨h_i, μ⟩ ≤ 1` the mate `(E F η'_μ) ; (E ε'_{μ - α_i} F) ; ε_μ = ε_μ`
(`KacMoody.ZlunitA_ZlcounitA_Zcounit`) is tested against `ψ` and `φ_0`; for `⟨h_i, μ⟩ ≥ 2`
the mate `η ; (F η'_μ E) ; (ε'_{μ - α_i} F E) = η` (`KacMoody.Zunit_ZlunitA_ZlcounitA`) is
tested against `ψ`. The tests use the pitchforks of
`Canon.Lemmas.KacMoody.Brundan.LeftPitchfork`, one more pitchfork for `⟨h_i, ν⟩ = 1`
(`KacMoody.Zpsi_ZlcounitA_of_eq_one`), and formulas for `ψ ; ε` and `η ; ψ` in terms of the
other generators (`KacMoody.Zpsi_Zcounit_of_neg`, `KacMoody.Zunit_Zpsi_of_pos`).
-/

universe u v w

open PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {Q : I → I → MvPolynomial (Fin 2) k} {h : I → X →+ ℤ}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X (InvGen h)))}
  {c : X → I → kˣ}

/-- Over a weight with `j < -⟨h_i, μ⟩`, the composite `σ ; x^n ; χ_j` with `n ≤ j` dots is
zero. -/
theorem Zsigma_Zdots_Zchi_of_le [HasCoreRel α Q R] [HasInvRel α h R] (a : X)
    (ur : List (Letter I)) (i : I) (v : List (Letter I)) {n j : ℕ}
    (hj : j < (-h i (wordAct (act α) v a)).toNat) (hn : n ≤ j)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zsigma a ur i i v ((Zdot a ((-1, i) :: ur) i v ^ n) (Zchi a ur i j v f)) = 0 := by
  have e := Zdots_Zsigma a ur i v n (Zchi a ur i j v f)
  rw [Zsigma_Zchi, map_zero, Finset.sum_eq_zero, sub_zero] at e
  · exact e.symm
  · intro s hs
    rw [Finset.mem_range] at hs
    rw [Zunit_Zdot_Zchi_of_ne a ur i v (by omega) (by omega), map_zero, map_zero]

/-- Over a weight with `j < -⟨h_i, μ⟩`, the composite `σ ; x^(j+1) ; χ_j` is the counit. -/
theorem Zsigma_Zdots_Zchi [HasCoreRel α Q R] [HasInvRel α h R] (a : X)
    (ur : List (Letter I)) (i : I) (v : List (Letter I)) {j : ℕ}
    (hj : j < (-h i (wordAct (act α) v a)).toNat)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zsigma a ur i i v ((Zdot a ((-1, i) :: ur) i v ^ (j + 1)) (Zchi a ur i j v f)) =
      Zcounit a ur i v f := by
  have e := Zdots_Zsigma a ur i v (j + 1) (Zchi a ur i j v f)
  rw [Zsigma_Zchi, map_zero, Finset.sum_eq_single 0] at e
  · rw [Nat.add_sub_cancel, Nat.sub_zero, Zunit_Zdot_Zchi a ur i v hj, pow_zero,
      Module.End.one_apply, Zcounit_P a _ _ _ _ _ (by simp)] at e
    exact (sub_eq_zero.1 e.symm)
  · intro s hs hs0
    rw [Finset.mem_range] at hs
    rw [Zunit_Zdot_Zchi_of_ne a ur i v (by omega) (by omega), map_zero, map_zero]
  · intro h1
    exact absurd (Finset.mem_range.2 (by omega)) h1

/-- Over a weight with `j < ⟨h_i, μ⟩`, the composite `φ_j ; x^n ; σ` with `n ≤ j` dots is
zero. -/
theorem Zphi_Zdots_Zsigma_of_le [HasCoreRel α Q R] [HasInvRel α h R] (a : X)
    (ur : List (Letter I)) (i : I) (v : List (Letter I)) {n j : ℕ}
    (hj : j < (h i (wordAct (act α) v a)).toNat) (hn : n ≤ j)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zphi a ur i j v ((Zdot a ur i ((-1, i) :: v) ^ n) (Zsigma a ur i i v f)) = 0 := by
  rw [Zdots_Zsigma, map_sub, Zphi_Zsigma, zero_sub, neg_eq_zero, map_sum]
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [Finset.mem_range] at hs
  rw [Zphi_Zdot_Zcounit_of_ne a ur i v (by omega) (by omega)]

/-- Over a weight with `j < ⟨h_i, μ⟩`, the composite `φ_j ; x^(j+1) ; σ` is minus the unit. -/
theorem Zphi_Zdots_Zsigma [HasCoreRel α Q R] [HasInvRel α h R] (a : X)
    (ur : List (Letter I)) (i : I) (v : List (Letter I)) {j : ℕ}
    (hj : j < (h i (wordAct (act α) v a)).toNat)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zphi a ur i j v ((Zdot a ur i ((-1, i) :: v) ^ (j + 1)) (Zsigma a ur i i v f)) =
      -(Zunit a ur i v f) := by
  rw [Zdots_Zsigma, map_sub, Zphi_Zsigma, zero_sub, map_sum, Finset.sum_eq_single j]
  · rw [Zphi_Zdot_Zcounit a ur i v hj, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
      Module.End.one_apply, P_Zunit a _ _ _ _ _ (by simp)]
  · intro s hs hsj
    rw [Finset.mem_range] at hs
    rw [Zphi_Zdot_Zcounit_of_ne a ur i v (by omega) hsj]
  · intro h1
    exact absurd (Finset.mem_range.2 (by omega)) h1

/-- Over a weight with `N = -⟨h_i, μ⟩ > 0`, the composite `ψ ; ε` from `F_i E_i` to the
identity is `x^N ; χ_{N-1} - ∑_{n < N} (η ; x^N ; χ_n) ; x^n ; χ_{N-1}`, with the bubbles
`η ; x^N ; χ_n` drawn on the right. -/
theorem Zpsi_Zcounit_of_neg [HasCoreRel α Q R] [HasInvRel α h R] (a : X)
    (ur : List (Letter I)) (i : I) (v : List (Letter I)) {M : ℕ}
    (hM : (M : ℤ) + 1 = -h i (wordAct (act α) v a))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zpsi a ur i i v (Zcounit a ur i v f) =
      (Zdot a ((-1, i) :: ur) i v ^ (M + 1)) (Zchi a ur i M v f) -
        ∑ n ∈ Finset.range (M + 1),
          Zunit a ((1, i) :: (-1, i) :: ur) i v
            ((Zdot a ((-1, i) :: (1, i) :: (-1, i) :: ur) i v ^ (M + 1))
              (Zchi a ((1, i) :: (-1, i) :: ur) i n v
                ((Zdot a ((-1, i) :: ur) i v ^ n) (Zchi a ur i M v f)))) := by
  have hN : (-h i (wordAct (act α) v a)).toNat = M + 1 := by omega
  refine (eq_of_Zsigma_of_Zunit a ur i v
    (Zpsi a ur i i v * Zcounit a ur i v)
    (Zdot a ((-1, i) :: ur) i v ^ (M + 1) * Zchi a ur i M v -
      ∑ n ∈ Finset.range (M + 1), Zunit a ((1, i) :: (-1, i) :: ur) i v *
        Zdot a ((-1, i) :: (1, i) :: (-1, i) :: ur) i v ^ (M + 1) *
        Zchi a ((1, i) :: (-1, i) :: ur) i n v * Zdot a ((-1, i) :: ur) i v ^ n *
        Zchi a ur i M v)
    ?_ ?_ ?_ ?_ f).trans ?_
  · intro g
    simp only [Module.End.mul_apply]
    rw [P_Zpsi a _ _ _ _ _ _ (by simp)]
  · intro g
    simp only [LinearMap.sub_apply, LinearMap.sum_apply, Module.End.mul_apply, map_sub, map_sum]
    rw [P_Zdot_pow a _ _ _ _ _ (by simp), P_Zchi a _ _ _ _ _ _ (by simp)]
    refine congrArg _ (Finset.sum_congr rfl fun n _ => ?_)
    rw [P_Zunit a _ _ _ _ _ (by simp)]
  · intro g
    simp only [LinearMap.sub_apply, LinearMap.sum_apply, Module.End.mul_apply, map_sub, map_sum]
    have e := Zsigma_Zpsi a ur i v (Zcounit a ur i v g)
    rw [show (h i (wordAct (act α) v a)).toNat = 0 by omega, Finset.sum_range_zero, add_zero,
      P_Zcounit a _ _ _ _ _ (by simp)] at e
    rw [e, Zsigma_Zdots_Zchi a ur i v (by omega), Finset.sum_eq_zero, sub_zero]
    intro n hn
    rw [Finset.mem_range] at hn
    rw [sw_sigma_unit_0, sw_sigma_dots_1, sw_sigma_chi_0,
      Zsigma_Zdots_Zchi_of_le a ur i v (by omega) (by omega), map_zero, map_zero, map_zero]
  · intro m hm g
    simp only [LinearMap.sub_apply, LinearMap.sum_apply, Module.End.mul_apply, map_sub, map_sum]
    rw [Zunit_Zdot_Zpsi a ur i v hm]
    symm
    rw [sub_eq_zero]
    have e := Zpsi_Zsigma a ur i v ((Zdot a ((-1, i) :: ur) i v ^ m) (Zchi a ur i M v g))
    rw [Zsigma_Zdots_Zchi_of_le a ur i v (by omega) (by omega), map_zero, zero_add, hN] at e
    rw [pow_apply_pow, add_comm m (M + 1), ← pow_apply_pow (Zdot a ((-1, i) :: ur) i v) (M + 1) m,
      ← Zunit_P a ur ur i v ((-1, i) :: (1, i) :: v) rfl, P_Zdot_pow a _ _ _ _ _ (by simp), ← e,
      map_sum, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [sw_dots_unit_0, sw_dots_dots_1, sw_dots_chi_0, sw_unit_unit_0, sw_unit_dots_1,
      sw_unit_chi_0, pow_apply_pow, pow_apply_pow, Nat.add_comm n m]
  · simp only [LinearMap.sub_apply, LinearMap.sum_apply, Module.End.mul_apply]

/-- Over a weight with `D = ⟨h_i, μ⟩ > 0`, the composite `η ; ψ` from the identity to
`E_i F_i` is `∑_{n < D} φ_{D-1} ; x^n ; (φ_n ; x^D ; ε) - φ_{D-1} ; x^D`, with the bubbles
`φ_n ; x^D ; ε` drawn on the left. -/
theorem Zunit_Zpsi_of_pos [HasCoreRel α Q R] [HasInvRel α h R] (a : X)
    (ur : List (Letter I)) (i : I) (v : List (Letter I)) {M : ℕ}
    (hM : (M : ℤ) + 1 = h i (wordAct (act α) v a))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zunit a ur i v (Zpsi a ur i i v f) =
      ∑ n ∈ Finset.range (M + 1),
        Zphi a ur i M v ((Zdot a ur i ((-1, i) :: v) ^ n)
          (Zphi a ur i n ((1, i) :: (-1, i) :: v)
            ((Zdot a ur i ((-1, i) :: (1, i) :: (-1, i) :: v) ^ (M + 1))
              (Zcounit a ur i ((1, i) :: (-1, i) :: v) f)))) -
      Zphi a ur i M v ((Zdot a ur i ((-1, i) :: v) ^ (M + 1)) f) := by
  have hD : (h i (wordAct (act α) v a)).toNat = M + 1 := by omega
  refine (eq_of_Zsigma_of_Zcounit a ur i v
    (Zunit a ur i v * Zpsi a ur i i v)
    (∑ n ∈ Finset.range (M + 1), Zphi a ur i M v * Zdot a ur i ((-1, i) :: v) ^ n *
        Zphi a ur i n ((1, i) :: (-1, i) :: v) *
        Zdot a ur i ((-1, i) :: (1, i) :: (-1, i) :: v) ^ (M + 1) *
        Zcounit a ur i ((1, i) :: (-1, i) :: v) -
      Zphi a ur i M v * Zdot a ur i ((-1, i) :: v) ^ (M + 1))
    ?_ ?_ ?_ ?_ f).trans ?_
  · intro g
    simp only [Module.End.mul_apply]
    rw [Zpsi_P a _ _ _ _ _ _ (by simp)]
  · intro g
    simp only [LinearMap.sub_apply, LinearMap.sum_apply, Module.End.mul_apply]
    rw [← P_Zdot_pow a _ _ _ _ _ (by simp), Zphi_P a _ _ _ _ _ _ (by simp)]
    refine congrArg₂ _ (Finset.sum_congr rfl fun n _ => ?_) rfl
    rw [Zcounit_P a _ _ _ _ _ (by simp)]
  · intro g
    simp only [LinearMap.sub_apply, LinearMap.sum_apply, Module.End.mul_apply]
    have e := Zpsi_Zsigma a ur i v g
    rw [show (-h i (wordAct (act α) v a)).toNat = 0 by omega, Finset.sum_range_zero,
      add_zero] at e
    rw [e, Zunit_P a _ _ _ _ _ (by simp), Zphi_Zdots_Zsigma a ur i v (by omega),
      sub_neg_eq_add, Finset.sum_eq_zero, zero_add]
    intro n hn
    rw [Finset.mem_range] at hn
    rw [sw_counit_sigma_0, sw_dots_sigma_1, sw_phi_sigma_0,
      Zphi_Zdots_Zsigma_of_le a ur i v (by omega) (by omega)]
  · intro m hm g
    simp only [LinearMap.sub_apply, LinearMap.sum_apply, Module.End.mul_apply]
    rw [Zpsi_Zdot_Zcounit a ur i v hm, map_zero]
    symm
    rw [sub_eq_zero]
    have e := Zsigma_Zpsi a ur i v ((Zdot a ur i ((-1, i) :: v) ^ (M + 1)) (Zcounit a ur i v g))
    rw [hD, P_Zdot_pow a _ _ _ _ _ (by simp), P_Zcounit a _ _ _ _ _ (by simp)] at e
    rw [pow_apply_pow, add_comm (M + 1) m,
      ← pow_apply_pow (Zdot a ur i ((-1, i) :: v)) m (M + 1)]
    conv_rhs => rw [← e]
    rw [map_add, map_add, Zphi_Zdots_Zsigma_of_le a ur i v (by omega) (by omega), zero_add,
      map_sum, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [sw_counit_dots_0, sw_dots_dots_1, sw_phi_dots_0, sw_counit_counit_0, sw_dots_counit_1,
      sw_phi_counit_0, pow_apply_pow, pow_apply_pow, Nat.add_comm n m]
  · simp only [LinearMap.sub_apply, LinearMap.sum_apply, Module.End.mul_apply]

/-- Over a weight `ν` with `⟨h_i, ν⟩ = 1`, the composite `(σ_ν E) ; (F τ) ; (ε'_ν E)` is
`c⁻¹ (ε_ν E) - (E ε'_{ν - α_i})`. -/
theorem Zsigma_Zcross_ZlcounitA_of_eq_one [HasCoreRel α Q R] [HasInvRel α h R]
    (hQ₀ : ∀ i, Q i i = 0) {i : I} (hα : h i (α i) = 2)
    (hc : ∀ lam, c (lam + α i) i = c lam i) (a : X) (ur v : List (Letter I))
    (hd : h i (wordAct (act α) ((1, i) :: v) a) = 1)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zsigma a ur i i ((1, i) :: v) (Zcross a ((-1, i) :: ur) i i v
        (ZlcounitA c a ur i ((1, i) :: v) f)) =
      (((c (wordAct (act α) v a) i)⁻¹ : kˣ) : k) • Zcounit a ur i ((1, i) :: v) f -
        ZlcounitA c a ((1, i) :: ur) i v f := by
  have hE := coroot_wordAct_cons_E hα v a
  have hcE := param_wordAct_cons_E hc v a
  refine eq_of_Zsigma_of_Zunit a ((1, i) :: ur) i v
    (Zsigma a ur i i ((1, i) :: v) * Zcross a ((-1, i) :: ur) i i v *
      ZlcounitA c a ur i ((1, i) :: v))
    ((((c (wordAct (act α) v a) i)⁻¹ : kˣ) : k) • Zcounit a ur i ((1, i) :: v) -
      ZlcounitA c a ((1, i) :: ur) i v) ?_ ?_ ?_ ?_ f
  · intro g
    simp only [Module.End.mul_apply]
    rw [P_Zsigma a _ _ _ _ _ _ (by simp)]
  · intro g
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul]
    rw [P_Zcounit a _ _ _ _ _ (by simp), P_ZlcounitA a _ _ _ _ _ (by simp)]
  · intro g
    simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_sub,
      map_smul]
    rw [← Zcross_Zsigma_Zsigma_self hQ₀, Zsigma_ZlcounitA_of_nonneg a ur i _ (by omega),
      Zsigma_ZlcounitA_of_neg a _ i v (by omega), sub_zero, hd, hcE, Zsigma_Zcounit]
    simp only [Int.toNat_one, Finset.sum_range_one, pow_one, pow_zero, Module.End.one_apply,
      map_smul, map_sub]
    rw [← sw_dot_sigma_0, Zsigma_Zcounit, Zsigma_Zcounit, Zdot_Zcross, map_add,
      Zcross_Zcross_self (hQ₀ i), Zcross_Zcross_self (hQ₀ i), Zcross_P a _ _ _ _ _ _ (by simp),
      zero_add, sub_zero]
  · intro n hn g
    obtain rfl : n = 0 := by omega
    have e0 := Zunit_Zdots_ZlcounitA (c := c) a ((1, i) :: ur) i v (m := 0) (by omega) g
    rw [pow_zero, Module.End.one_apply] at e0
    simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_sub,
      map_smul, pow_zero, Module.End.one_apply]
    rw [Zunit_Zsigma, Zcross_Zcross_self (hQ₀ i), map_zero, Zunit_Zcounit, e0, P_cons, sub_self]

/-- A pitchfork for the cap of the second duality over a weight `ν` with `⟨h_i, ν⟩ = 1`:
`(ψ_ν E) ; (E ε'_{ν - α_i}) = -(F τ) ; (ε'_ν E)`. -/
theorem Zpsi_ZlcounitA_of_eq_one [HasCoreRel α Q R] [HasInvRel α h R] (hQ₀ : ∀ i, Q i i = 0)
    {i : I} (hα : h i (α i) = 2) (hc : ∀ lam, c (lam + α i) i = c lam i) (a : X)
    (ur v : List (Letter I)) (hd : h i (wordAct (act α) ((1, i) :: v) a) = 1)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zpsi a ur i i ((1, i) :: v) (ZlcounitA c a ((1, i) :: ur) i v f) =
      -(Zcross a ((-1, i) :: ur) i i v (ZlcounitA c a ur i ((1, i) :: v) f)) := by
  have e := Zpsi_Zsigma a ur i ((1, i) :: v)
    (Zcross a ((-1, i) :: ur) i i v (ZlcounitA c a ur i ((1, i) :: v) f))
  have e0 := Zpsi_Zdot_Zcounit a ur i ((1, i) :: v) (n := 0) (by omega) f
  rw [pow_zero, Module.End.one_apply] at e0
  rw [show (-h i (wordAct (act α) ((1, i) :: v) a)).toNat = 0 by omega, Finset.sum_range_zero,
    add_zero, P_Zcross a _ _ _ _ _ _ (by simp),
    Zsigma_Zcross_ZlcounitA_of_eq_one hQ₀ hα hc a ur v hd, map_sub, map_smul, e0, smul_zero,
    zero_sub] at e
  rw [← e, neg_neg]

/-- Passing a strand `E_i` and a strand `F_i` does not change the pairing of the weight with
`h_i`. -/
theorem coroot_wordAct_cons_E_cons_F {i : I} (hα : h i (α i) = 2) (v : List (Letter I))
    (a : X) :
    h i (wordAct (act α) ((1, i) :: (-1, i) :: v) a) = h i (wordAct (act α) v a) := by
  rw [coroot_wordAct_cons_E hα, coroot_wordAct_cons_F hα]
  ring

/-- Bubble parameters of colour `i` that do not change along `α_i` are the same on the two
sides of a pair of strands `E_i F_i`. -/
theorem param_wordAct_cons_E_cons_F {i : I} (hc : ∀ lam, c (lam + α i) i = c lam i)
    (v : List (Letter I)) (a : X) :
    c (wordAct (act α) ((1, i) :: (-1, i) :: v) a) i = c (wordAct (act α) v a) i := by
  rw [param_wordAct_cons_E hc, param_wordAct_cons_F hc]

/-- The second zigzag identity of the second duality over a weight `μ` with `⟨h_i, μ⟩ ≤ 1`,
after the counit: `(E F η'_μ) ; (E ε'_{μ - α_i} F) ; ε_μ = ε_μ`. -/
theorem ZlunitA_ZlcounitA_Zcounit [HasCoreRel α Q R] [HasInvRel α h R] (hQ₀ : ∀ i, Q i i = 0)
    {i : I} (hα : h i (α i) = 2) (hc : ∀ lam, c (lam + α i) i = c lam i) (a : X)
    (ur v : List (Letter I)) (hd : h i (wordAct (act α) v a) ≤ 1)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZlunitA c a ((-1, i) :: (1, i) :: ur) i v
        (ZlcounitA c a ((1, i) :: ur) i ((-1, i) :: v) (Zcounit a ur i v f)) =
      Zcounit a ur i v f := by
  have hEF := coroot_wordAct_cons_E_cons_F hα v a
  have hcEF := param_wordAct_cons_E_cons_F hc v a
  refine eq_of_Zpsi_of_Zphi a ur i v
    (ZlunitA c a ((-1, i) :: (1, i) :: ur) i v * ZlcounitA c a ((1, i) :: ur) i ((-1, i) :: v) *
      Zcounit a ur i v) (Zcounit a ur i v) ?_ ?_ ?_ ?_ f
  · intro g
    simp only [Module.End.mul_apply]
    rw [P_ZlunitA a _ _ _ _ _ (by simp)]
  · intro g
    rw [P_Zcounit a _ _ _ _ _ (by simp)]
  · intro g
    simp only [Module.End.mul_apply]
    have hCa : Zpsi a ur i i ((1, i) :: (-1, i) :: v)
        (ZlcounitA c a ((1, i) :: ur) i ((-1, i) :: v) (Zcounit a ur i v g)) =
        -(Zcross a ((-1, i) :: ur) i i ((-1, i) :: v)
          (ZlcounitA c a ur i ((1, i) :: (-1, i) :: v) (Zcounit a ur i v g))) := by
      rcases hd.eq_or_lt with h1 | h1
      · exact Zpsi_ZlcounitA_of_eq_one hQ₀ hα hc a ur _ (by omega) _
      · exact Zpsi_ZlcounitA hQ₀ hα hc a ur _ (by omega) _
    rw [sw_psi_lunit_0, hCa, map_neg, sw_lcounit_counit_0]
    rcases lt_trichotomy (h i (wordAct (act α) v a)) 0 with hneg | h0 | hpos
    · obtain ⟨M, hM⟩ : ∃ M : ℕ, (M : ℤ) + 1 = -h i (wordAct (act α) v a) :=
        ⟨(-h i (wordAct (act α) v a)).toNat - 1, by omega⟩
      have hN : (-h i (wordAct (act α) v a)).toNat = M + 1 := by omega
      have hK : ∀ m : ℕ, ∀ z : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
          (Gen.cod (invCod h)) R a, Zunit a ((1, i) :: (-1, i) :: ur) i v
            ((Zdot a ((-1, i) :: (1, i) :: (-1, i) :: ur) i v ^ m)
              (Zcounit a ((-1, i) :: ur) i ((1, i) :: v) z)) =
          P a ((-1, i) :: ur) ((1, i) :: v) ((Zdot a ((-1, i) :: ur) i v ^ m) z) := by
        intro m z
        rw [← sw_counit_dots_0, Zunit_Zcounit]
      rw [← Zsigma_Zcounit, ZlunitA_Zsigma_of_nonpos a _ i v hneg.le, hN,
        Zpsi_Zcounit_of_neg a ur i v hM, ZlcounitA_of_neg a ur i v hneg, hN,
        Nat.add_sub_cancel, hK]
      simp only [hK, map_smul, smul_sub, Finset.smul_sum, smul_smul, Units.mul_inv,
        one_smul, neg_sub, Zchi_P a ((1, i) :: (-1, i) :: ur) ((-1, i) :: ur) i _ v
          ((1, i) :: v) (by simp)]
      rw [P_Zdot_pow a _ _ _ _ _ (by simp), P_Zchi a _ _ _ _ _ _ (by simp)]
    · have e0 := ZlcounitA_of_nonneg (c := c) a ur i v h0.ge g
      rw [h0, Int.toNat_zero, pow_zero, Module.End.one_apply] at e0
      rw [ZlunitA_Zcross_Zcounit_of_eq_zero a _ i v h0, neg_neg,
        P_ZlcounitA a _ _ _ _ _ (by simp), e0, smul_smul, Units.mul_inv, one_smul]
    · have e0 := Zpsi_Zdot_Zcounit a ur i v (n := 0) (by omega) g
      rw [pow_zero, Module.End.one_apply] at e0
      rw [ZlunitA_Zcross_Zcounit_of_pos a _ i v hpos, neg_zero, e0]
  · intro n hn g
    obtain rfl : n = 0 := by omega
    simp only [Module.End.mul_apply]
    have hd1 : h i (wordAct (act α) v a) = 1 := by omega
    have z1 := ZlunitA_ZlcounitA hQ₀ hα hc a ur ((-1, i) :: v) (Zcounit a ur i v g)
    rw [ZlunitA_of_pos a ur i _ (by omega),
      show (h i (wordAct (act α) ((1, i) :: (-1, i) :: v) a)).toNat - 1 = 0 by omega,
      P_Zcounit a _ _ _ _ _ (by simp), hcEF] at z1
    have e0 := Zphi_Zdot_Zcounit a ur i v (n := 0) (by omega) g
    rw [pow_zero, Module.End.one_apply] at e0
    have e1 := ZlunitA_of_pos (c := c) a ur i v (by omega) (Zcounit a ur i v g)
    rw [show (h i (wordAct (act α) v a)).toNat - 1 = 0 by omega, e0] at e1
    have e2 := congrArg (fun y => (((c (wordAct (act α) v a) i)⁻¹ : kˣ) : k) • y) z1
    simp only [smul_smul, Units.inv_mul, one_smul] at e2
    rw [sw_phi_lunit_0, e2, map_smul, e1, smul_smul, Units.inv_mul, one_smul, e0]

/-- The second zigzag identity of the second duality over a weight `μ` with
`⟨h_i, μ - α_i⟩ ≥ 0`, before the unit: `η_{μ - α_i} ; (F η'_μ E) ; (ε'_{μ - α_i} F E) =
η_{μ - α_i}`. -/
theorem Zunit_ZlunitA_ZlcounitA [HasCoreRel α Q R] [HasInvRel α h R] (hQ₀ : ∀ i, Q i i = 0)
    {i : I} (hα : h i (α i) = 2) (hc : ∀ lam, c (lam + α i) i = c lam i) (a : X)
    (ur v : List (Letter I)) (hd : 0 ≤ h i (wordAct (act α) v a))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zunit a ur i v (ZlunitA c a ((-1, i) :: ur) i ((1, i) :: v)
        (ZlcounitA c a ur i ((-1, i) :: (1, i) :: v) f)) =
      Zunit a ur i v f := by
  have hEF := coroot_wordAct_cons_E_cons_F hα v a
  have hcEF := param_wordAct_cons_E_cons_F hc v a
  refine eq_of_Zpsi_of_Zchi a ur i v
    (Zunit a ur i v * ZlunitA c a ((-1, i) :: ur) i ((1, i) :: v) *
      ZlcounitA c a ur i ((-1, i) :: (1, i) :: v)) (Zunit a ur i v) ?_ ?_ ?_ ?_ f
  · intro g
    simp only [Module.End.mul_apply]
    rw [ZlcounitA_P a _ _ _ _ _ (by simp)]
  · intro g
    rw [Zunit_P a _ _ _ _ _ (by simp)]
  · intro g
    simp only [Module.End.mul_apply]
    rw [sw_lcounit_psi_0, ZlunitA_Zpsi hQ₀ hα hc a _ v hd, map_neg, sw_unit_lunit_0]
    rcases hd.eq_or_lt with h0 | hpos
    · have e0 := ZlunitA_of_nonpos (c := c) a ur i v h0.symm.le g
      rw [← h0, neg_zero, Int.toNat_zero, pow_zero, Module.End.one_apply] at e0
      rw [Zunit_Zcross_ZlcounitA_of_eq_zero a ur i _ (by omega), map_smul,
        ZlunitA_P a _ _ _ _ _ (by simp), e0, hcEF, smul_neg, neg_neg, smul_smul,
        Units.inv_mul, one_smul]
    · obtain ⟨M, hM⟩ : ∃ M : ℕ, (M : ℤ) + 1 = h i (wordAct (act α) v a) :=
        ⟨(h i (wordAct (act α) v a)).toNat - 1, by omega⟩
      have hD : (h i (wordAct (act α) v a)).toNat = M + 1 := by omega
      have hK : ∀ m : ℕ, ∀ z : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
          (Gen.cod (invCod h)) R a, Zunit a ((1, i) :: ur) i ((-1, i) :: v)
            ((Zdot a ur i ((-1, i) :: (1, i) :: (-1, i) :: v) ^ m)
              (Zcounit a ur i ((1, i) :: (-1, i) :: v) z)) =
          (Zdot a ur i ((-1, i) :: v) ^ m) (P a ur ((1, i) :: (-1, i) :: v) z) := by
        intro m z
        rw [← sw_dots_unit_0, Zunit_Zcounit]
      have hP : ∀ m : ℕ, ∀ z : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
          (Gen.cod (invCod h)) R a, Zphi a ur i M v ((Zdot a ur i ((-1, i) :: v) ^ m)
            (P a ur ((1, i) :: (-1, i) :: v) z)) =
          Zphi a ur i M v ((Zdot a ur i ((-1, i) :: v) ^ m) z) := by
        intro m z
        rw [← P_Zdot_pow a _ _ _ _ _ (by simp), Zphi_P a _ _ _ _ _ _ (by simp)]
      rw [← Zunit_Zsigma, Zsigma_ZlcounitA_of_nonneg a ur i _ (by omega), hEF, hD, hcEF,
        Zunit_Zpsi_of_pos a ur i v hM, ZlunitA_of_pos a ur i v hpos, hD, Nat.add_sub_cancel]
      simp only [hK, hP, map_smul, map_sum, map_sub, smul_sub, Finset.smul_sum, smul_smul,
        Units.mul_inv, one_smul, neg_sub]
  · intro n hn g
    omega

/-- The second zigzag identity of the second duality: `(F η'_μ) ; (ε'_{μ - α_i} F) = 1` on
`F_i 1_μ`. -/
theorem ZlunitA_ZlcounitA' [HasCoreRel α Q R] [HasInvRel α h R] (hQ₀ : ∀ i, Q i i = 0)
    {i : I} (hα : h i (α i) = 2) (hc : ∀ lam, c (lam + α i) i = c lam i) (a : X)
    (ur v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZlunitA c a ((-1, i) :: ur) i v (ZlcounitA c a ur i ((-1, i) :: v) f) =
      P a ur ((-1, i) :: v) f := by
  have hF := coroot_wordAct_cons_F hα v a
  by_cases hd : h i (wordAct (act α) v a) ≤ 1
  · rw [← ZlcounitA_P a ur ur i ((-1, i) :: v) ((-1, i) :: v) rfl, ← Zunit_Zcounit',
      ← sw_unit_lcounit_0, ← sw_unit_lunit_1,
      ZlunitA_ZlcounitA_Zcounit hQ₀ hα hc a _ v hd, Zunit_Zcounit']
  · rw [← P_ZlunitA a ((-1, i) :: ur) ur i v ((-1, i) :: v) (by simp), ← Zunit_Zcounit',
      ← sw_lunit_counit_0, ← sw_lcounit_counit_1,
      Zunit_ZlunitA_ZlcounitA hQ₀ hα hc a ur _ (by omega), Zunit_Zcounit']

end KacMoody
