/-
Pitchforks for the cups and caps of the second duality in Rouquier's 2-category.
-/
import Canon.Lemmas.KacMoody.Brundan.Curl
import Canon.Lemmas.KacMoody.Brundan.RhoTest

/-!
# Pitchforks for the cups and caps of the second duality

In Rouquier's 2-category let `η'`, `ε'` be the images of the cup and the cap of the second
duality (`KacMoody.ZlunitA`, `KacMoody.ZlcounitA`), for a colour `i` with `Q_ii = 0`,
`⟨h_i, α_i⟩ = 2` and bubble parameters that do not change along `α_i`. This file proves, as
equalities of operators with arbitrary words on both sides:

* `KacMoody.ZlunitA_Zcross_Zsigma_self`: over a weight `μ` with `⟨h_i, μ⟩ ≥ 0`,
  `(E η'_μ) ; (τ F) ; (E σ_μ) = -(η'_{μ + α_i} E)`;
* `KacMoody.ZlunitA_Zpsi`: over such a weight, `(η'_{μ + α_i} E) ; (E ψ_μ) = -(E η'_μ) ; (τ F)`;
* `KacMoody.Zsigma_Zcross_ZlcounitA_self`: over a weight `ν` with `⟨h_i, ν⟩ ≤ 0`,
  `(σ_ν E) ; (F τ) ; (ε'_ν E) = -(E ε'_{ν - α_i})`;
* `KacMoody.Zpsi_ZlcounitA`: over such a weight,
  `(ψ_ν E) ; (E ε'_{ν - α_i}) = -(F τ) ; (ε'_ν E)`.

Each is proved by testing against the inverted maps
(`KacMoody.eq_of_Zsigma_of_Zcounit`, `KacMoody.eq_of_Zsigma_of_Zunit`), using the braid
relation for the sideways crossing, the bubbles of low degree and the dotted curls.
-/

universe u v w

open PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {Q : I → I → MvPolynomial (Fin 2) k} {h : I → X →+ ℤ}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X (InvGen h)))}
  {c : X → I → kˣ}

/-- Passing a strand `E_i` raises the pairing of the weight with `h_i` by two. -/
theorem coroot_wordAct_cons_E {i : I} (hα : h i (α i) = 2) (v : List (Letter I)) (a : X) :
    h i (wordAct (act α) ((1, i) :: v) a) = h i (wordAct (act α) v a) + 2 := by
  simp [hα]

/-- Passing a strand `F_i` lowers the pairing of the weight with `h_i` by two. -/
theorem coroot_wordAct_cons_F {i : I} (hα : h i (α i) = 2) (v : List (Letter I)) (a : X) :
    h i (wordAct (act α) ((-1, i) :: v) a) = h i (wordAct (act α) v a) - 2 := by
  simp [hα]

/-- Bubble parameters of colour `i` that do not change along `α_i` are the same on the two
sides of a strand `E_i`. -/
theorem param_wordAct_cons_E {i : I} (hc : ∀ lam, c (lam + α i) i = c lam i)
    (v : List (Letter I)) (a : X) :
    c (wordAct (act α) ((1, i) :: v) a) i = c (wordAct (act α) v a) i := by
  simp [hc]

/-- Bubble parameters of colour `i` that do not change along `α_i` are the same on the two
sides of a strand `F_i`. -/
theorem param_wordAct_cons_F {i : I} (hc : ∀ lam, c (lam + α i) i = c lam i)
    (v : List (Letter I)) (a : X) :
    c (wordAct (act α) ((-1, i) :: v) a) i = c (wordAct (act α) v a) i := by
  have e := hc (wordAct (act α) v a - α i)
  rw [sub_add_cancel] at e
  simp [e]

/-- In a right curl the dots on the first strand after the crossing can be moved out of the
curl. -/
theorem ZlunitA_Zcross_Zdots_Zdots_Zcounit (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I)) (s m : ℕ)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZlunitA c a ((1, i) :: ur) i v (Zcross a ur i i ((-1, i) :: v)
        ((Zdot a ur i ((1, i) :: (-1, i) :: v) ^ s)
          ((Zdot a ((1, i) :: ur) i ((-1, i) :: v) ^ m)
            (P a ur ((1, i) :: (1, i) :: (-1, i) :: v) (Zcounit a ((1, i) :: ur) i v f))))) =
      ZlunitA c a ((1, i) :: ur) i v (Zcross a ur i i ((-1, i) :: v)
        ((Zdot a ((1, i) :: ur) i ((-1, i) :: v) ^ m)
          (Zcounit a ((1, i) :: ur) i v ((Zdot a ur i v ^ s) f)))) := by
  rw [P_Zcounit a _ _ _ _ _ (by simp), sw_dots_dots_0, sw_dots_counit_0]

/-- A pitchfork for the cup of the second duality: over a weight `μ` with `⟨h_i, μ⟩ ≥ 0`,
`(E η'_μ) ; (τ F) ; (E σ_μ) = -(η'_{μ + α_i} E)`. -/
theorem ZlunitA_Zcross_Zsigma_self [HasCoreRel α Q R] [HasInvRel α h R] (hQ₀ : ∀ i, Q i i = 0)
    {i : I} (hα : h i (α i) = 2) (hc : ∀ lam, c (lam + α i) i = c lam i) (a : X)
    (ur v : List (Letter I)) (hd : 0 ≤ h i (wordAct (act α) v a))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZlunitA c a ((1, i) :: ur) i v (Zcross a ur i i ((-1, i) :: v)
        (Zsigma a ((1, i) :: ur) i i v f)) =
      -(ZlunitA c a ur i ((1, i) :: v) f) := by
  have hE := coroot_wordAct_cons_E hα v a
  refine eq_of_Zsigma_of_Zcounit a ur i ((1, i) :: v)
    (ZlunitA c a ((1, i) :: ur) i v * Zcross a ur i i ((-1, i) :: v) *
      Zsigma a ((1, i) :: ur) i i v)
    (-ZlunitA c a ur i ((1, i) :: v)) ?_ ?_ ?_ ?_ f
  · intro g
    simp only [Module.End.mul_apply]
    rw [Zsigma_P a _ _ _ _ _ _ (by simp)]
  · intro g
    simp only [LinearMap.neg_apply]
    rw [ZlunitA_P a _ _ _ _ _ (by simp)]
  · intro g
    simp only [Module.End.mul_apply, LinearMap.neg_apply]
    rw [Zcross_Zsigma_Zsigma_self hQ₀, ZlunitA_Zsigma_of_pos a ur i _ (by omega), neg_zero]
    rcases hd.eq_or_lt with h0 | hpos
    · rw [ZlunitA_Zsigma_of_nonpos a _ i v h0.symm.le, ← h0]
      simp [Zunit_Zsigma, Zcross_Zcross_self (hQ₀ i)]
    · rw [ZlunitA_Zsigma_of_pos a _ i v hpos]
  · intro n hn g
    simp only [Module.End.mul_apply, LinearMap.neg_apply]
    rw [← sw_dots_sigma_0, Zsigma_Zcounit, Zdots_Zcross, map_add,
      Zcross_Zcross_self (hQ₀ i), zero_add, map_sum, map_sum]
    by_cases hnd : (n : ℤ) ≤ h i (wordAct (act α) v a)
    · rw [ZlunitA_Zdots_Zcounit_of_lt a ur i _ (by omega), neg_zero]
      refine Finset.sum_eq_zero fun s hs => ?_
      rw [Finset.mem_range] at hs
      rw [ZlunitA_Zcross_Zdots_Zdots_Zcounit,
        ZlunitA_Zcross_Zdots_Zcounit_of_lt a ur i v (by omega)]
    · rw [ZlunitA_Zdots_Zcounit a ur i _ (by omega), param_wordAct_cons_E hc,
        Finset.sum_eq_single 0]
      · rw [ZlunitA_Zcross_Zdots_Zdots_Zcounit,
          ZlunitA_Zcross_Zdots_Zcounit a ur i v (by omega), pow_zero, Module.End.one_apply]
      · intro s hs hs0
        rw [Finset.mem_range] at hs
        rw [ZlunitA_Zcross_Zdots_Zdots_Zcounit,
          ZlunitA_Zcross_Zdots_Zcounit_of_lt a ur i v (by omega)]
      · intro h1
        exact absurd (Finset.mem_range.2 (by omega)) h1

/-- A pitchfork for the cup of the second duality: over a weight `μ` with `⟨h_i, μ⟩ ≥ 0`,
`(η'_{μ + α_i} E) ; (E ψ_μ) = -(E η'_μ) ; (τ F)`. -/
theorem ZlunitA_Zpsi [HasCoreRel α Q R] [HasInvRel α h R] (hQ₀ : ∀ i, Q i i = 0)
    {i : I} (hα : h i (α i) = 2) (hc : ∀ lam, c (lam + α i) i = c lam i) (a : X)
    (ur v : List (Letter I)) (hd : 0 ≤ h i (wordAct (act α) v a))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZlunitA c a ur i ((1, i) :: v) (Zpsi a ((1, i) :: ur) i i v f) =
      -(ZlunitA c a ((1, i) :: ur) i v (Zcross a ur i i ((-1, i) :: v) f)) := by
  refine eq_of_Zsigma_of_Zcounit a ((1, i) :: ur) i v
    (ZlunitA c a ur i ((1, i) :: v) * Zpsi a ((1, i) :: ur) i i v)
    (-(ZlunitA c a ((1, i) :: ur) i v * Zcross a ur i i ((-1, i) :: v))) ?_ ?_ ?_ ?_ f
  · intro g
    simp only [Module.End.mul_apply]
    rw [Zpsi_P a _ _ _ _ _ _ (by simp)]
  · intro g
    simp only [LinearMap.neg_apply, Module.End.mul_apply]
    rw [Zcross_P a _ _ _ _ _ _ (by simp)]
  · intro g
    simp only [Module.End.mul_apply, LinearMap.neg_apply]
    have e := Zpsi_Zsigma a ((1, i) :: ur) i v g
    rw [show (-h i (wordAct (act α) v a)).toNat = 0 by omega, Finset.sum_range_zero,
      add_zero] at e
    rw [e, ZlunitA_P a _ _ _ _ _ (by simp), ZlunitA_Zcross_Zsigma_self hQ₀ hα hc a ur v hd,
      neg_neg]
  · intro n hn g
    simp only [Module.End.mul_apply, LinearMap.neg_apply]
    rw [Zpsi_Zdot_Zcounit a _ i v hn, map_zero,
      ZlunitA_Zcross_Zdots_Zcounit_of_lt a ur i v (by omega), neg_zero]

/-- In a left curl the dots on the second strand before the crossing can be moved out of the
curl. -/
theorem Zunit_Zdots_Zdots_Zcross_ZlcounitA (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I)) (s m : ℕ)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zunit a ur i ((1, i) :: v) ((Zdot a ((-1, i) :: ur) i ((1, i) :: v) ^ s)
        ((Zdot a ((1, i) :: (-1, i) :: ur) i v ^ m)
          (P a ((-1, i) :: ur) ((1, i) :: (1, i) :: v)
            (Zcross a ((-1, i) :: ur) i i v (ZlcounitA c a ur i ((1, i) :: v) f))))) =
      (Zdot a ur i v ^ m) (Zunit a ur i ((1, i) :: v)
        ((Zdot a ((-1, i) :: ur) i ((1, i) :: v) ^ s)
          (Zcross a ((-1, i) :: ur) i i v (ZlcounitA c a ur i ((1, i) :: v) f)))) := by
  rw [P_Zcross a _ _ _ _ _ _ (by simp), sw_dots_dots_0, sw_unit_dots_0]

/-- A pitchfork for the cap of the second duality: over a weight `ν` with `⟨h_i, ν⟩ ≤ 0`,
`(σ_ν E) ; (F τ) ; (ε'_ν E) = -(E ε'_{ν - α_i})`. -/
theorem Zsigma_Zcross_ZlcounitA_self [HasCoreRel α Q R] [HasInvRel α h R] (hQ₀ : ∀ i, Q i i = 0)
    {i : I} (hα : h i (α i) = 2) (hc : ∀ lam, c (lam + α i) i = c lam i) (a : X)
    (ur v : List (Letter I)) (hd : h i (wordAct (act α) ((1, i) :: v) a) ≤ 0)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zsigma a ur i i ((1, i) :: v) (Zcross a ((-1, i) :: ur) i i v
        (ZlcounitA c a ur i ((1, i) :: v) f)) =
      -(ZlcounitA c a ((1, i) :: ur) i v f) := by
  have hE := coroot_wordAct_cons_E hα v a
  refine eq_of_Zsigma_of_Zunit a ((1, i) :: ur) i v
    (Zsigma a ur i i ((1, i) :: v) * Zcross a ((-1, i) :: ur) i i v *
      ZlcounitA c a ur i ((1, i) :: v))
    (-ZlcounitA c a ((1, i) :: ur) i v) ?_ ?_ ?_ ?_ f
  · intro g
    simp only [Module.End.mul_apply]
    rw [P_Zsigma a _ _ _ _ _ _ (by simp)]
  · intro g
    simp only [LinearMap.neg_apply, map_neg]
    rw [P_ZlcounitA a _ _ _ _ _ (by simp)]
  · intro g
    simp only [Module.End.mul_apply, LinearMap.neg_apply, map_neg]
    rw [← Zcross_Zsigma_Zsigma_self hQ₀, Zsigma_ZlcounitA_of_neg a _ i v (by omega), neg_zero]
    rcases hd.eq_or_lt with h0 | hneg
    · rw [Zsigma_ZlcounitA_of_nonneg a ur i _ h0.ge, h0]
      simp [Zsigma_Zcounit, Zcross_Zcross_self (hQ₀ i)]
    · rw [Zsigma_ZlcounitA_of_neg a ur i _ hneg, map_zero, map_zero]
  · intro n hn g
    simp only [Module.End.mul_apply, LinearMap.neg_apply, map_neg]
    have e := Zdots_Zcross a ((-1, i) :: ur) i v n
      (Zcross a ((-1, i) :: ur) i i v (ZlcounitA c a ur i ((1, i) :: v) g))
    rw [Zcross_Zcross_self (hQ₀ i), map_zero] at e
    rw [← sw_sigma_dots_0, Zunit_Zsigma, eq_neg_of_add_eq_zero_left e.symm, map_neg, map_sum]
    by_cases hnd : (n : ℤ) ≤ -h i (wordAct (act α) ((1, i) :: v) a)
    · rw [Zunit_Zdots_ZlcounitA_of_lt a _ i v (by omega), neg_zero, neg_eq_zero]
      refine Finset.sum_eq_zero fun s hs => ?_
      rw [Finset.mem_range] at hs
      rw [Zunit_Zdots_Zdots_Zcross_ZlcounitA,
        Zunit_Zdots_Zcross_ZlcounitA_of_lt a ur i v (by omega), map_zero]
    · rw [Zunit_Zdots_ZlcounitA a _ i v (by omega), ← param_wordAct_cons_E hc,
        Finset.sum_eq_single (n - 1)]
      · rw [Zunit_Zdots_Zdots_Zcross_ZlcounitA,
          Zunit_Zdots_Zcross_ZlcounitA a ur i v (by omega),
          show n - 1 - (n - 1) = 0 by omega, pow_zero, Module.End.one_apply, P_cons]
      · intro s hs hs0
        rw [Finset.mem_range] at hs
        rw [Zunit_Zdots_Zdots_Zcross_ZlcounitA,
          Zunit_Zdots_Zcross_ZlcounitA_of_lt a ur i v (by omega), map_zero]
      · intro h1
        exact absurd (Finset.mem_range.2 (by omega)) h1

/-- A pitchfork for the cap of the second duality: over a weight `ν` with `⟨h_i, ν⟩ ≤ 0`,
`(ψ_ν E) ; (E ε'_{ν - α_i}) = -(F τ) ; (ε'_ν E)`. -/
theorem Zpsi_ZlcounitA [HasCoreRel α Q R] [HasInvRel α h R] (hQ₀ : ∀ i, Q i i = 0)
    {i : I} (hα : h i (α i) = 2) (hc : ∀ lam, c (lam + α i) i = c lam i) (a : X)
    (ur v : List (Letter I)) (hd : h i (wordAct (act α) ((1, i) :: v) a) ≤ 0)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zpsi a ur i i ((1, i) :: v) (ZlcounitA c a ((1, i) :: ur) i v f) =
      -(Zcross a ((-1, i) :: ur) i i v (ZlcounitA c a ur i ((1, i) :: v) f)) := by
  refine eq_of_Zsigma_of_Zunit a ur i ((1, i) :: v)
    (Zpsi a ur i i ((1, i) :: v) * ZlcounitA c a ((1, i) :: ur) i v)
    (-(Zcross a ((-1, i) :: ur) i i v * ZlcounitA c a ur i ((1, i) :: v))) ?_ ?_ ?_ ?_ f
  · intro g
    simp only [Module.End.mul_apply]
    rw [P_Zpsi a _ _ _ _ _ _ (by simp)]
  · intro g
    simp only [LinearMap.neg_apply, Module.End.mul_apply, map_neg]
    rw [P_Zcross a _ _ _ _ _ _ (by simp)]
  · intro g
    simp only [Module.End.mul_apply, LinearMap.neg_apply, map_neg]
    have e := Zsigma_Zpsi a ur i ((1, i) :: v) (ZlcounitA c a ((1, i) :: ur) i v g)
    rw [show (h i (wordAct (act α) ((1, i) :: v) a)).toNat = 0 by omega, Finset.sum_range_zero,
      add_zero] at e
    rw [e, P_ZlcounitA a _ _ _ _ _ (by simp), Zsigma_Zcross_ZlcounitA_self hQ₀ hα hc a ur v hd,
      neg_neg]
  · intro n hn g
    simp only [Module.End.mul_apply, LinearMap.neg_apply, map_neg]
    rw [Zunit_Zdot_Zpsi a ur i _ hn,
      Zunit_Zdots_Zcross_ZlcounitA_of_lt a ur i v (by omega), neg_zero]

end KacMoody
