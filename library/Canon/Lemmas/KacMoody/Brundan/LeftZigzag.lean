/-
The zigzag identities of the second duality in Rouquier's 2-category.
-/
import Canon.Lemmas.KacMoody.Brundan.LeftPitchfork

/-!
# The zigzag identities of the second duality in Rouquier's 2-category

In Rouquier's 2-category let `η'`, `ε'` be the images of the cup and the cap of the second
duality (`KacMoody.ZlunitA`, `KacMoody.ZlcounitA`), for a colour `i` with `Q_ii = 0`,
`⟨h_i, α_i⟩ = 2` and bubble parameters that do not change along `α_i`. This file proves the
zigzag identity on `E_i`, as an equality of operators with arbitrary words on both sides:

* `KacMoody.ZlunitA_ZlcounitA`: `(η'_{μ + α_i} E) ; (E ε'_μ) = 1` on `E_i 1_μ`.

For `⟨h_i, μ⟩ ≥ 0` and for `⟨h_i, μ⟩ ≤ -2` it follows from a pitchfork and a dotted curl; for
`⟨h_i, μ⟩ = -1` it is the identity `(φ_0 E) ; (E χ_0) = 1` (`KacMoody.Zphi_Zchi`). The zigzag
identity on `F_i` is in `Canon.Lemmas.KacMoody.Brundan.LeftZigzagF`.
-/

universe u v w

open PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {Q : I → I → MvPolynomial (Fin 2) k} {h : I → X →+ ℤ}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X (InvGen h)))}
  {c : X → I → kˣ}

/-- Over a weight `μ` with `⟨h_i, μ⟩ = -1`, the composite `(φ_0 E) ; (E ψ_μ) ; (τ F)` is
zero. -/
theorem Zphi_Zpsi_Zcross [HasCoreRel α Q R] [HasInvRel α h R] (hQ₀ : ∀ i, Q i i = 0)
    {i : I} (hα : h i (α i) = 2) (a : X) (ur v : List (Letter I))
    (hd : h i (wordAct (act α) v a) = -1)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zphi a ur i 0 ((1, i) :: v) (Zpsi a ((1, i) :: ur) i i v
      (Zcross a ur i i ((-1, i) :: v) f)) = 0 := by
  have hE := coroot_wordAct_cons_E hα v a
  have hΘ : ∀ g : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
      R a, Zphi a ur i 0 ((1, i) :: v) (Zpsi a ((1, i) :: ur) i i v
        (Zcross a ur i i ((-1, i) :: v) (Zsigma a ((1, i) :: ur) i i v g))) = 0 := by
    intro g
    refine eq_of_Zsigma_of_Zcounit a ur i ((1, i) :: v)
      (Zphi a ur i 0 ((1, i) :: v) * Zpsi a ((1, i) :: ur) i i v *
        Zcross a ur i i ((-1, i) :: v) * Zsigma a ((1, i) :: ur) i i v) 0 ?_ ?_ ?_ ?_ g
    · intro g
      simp only [Module.End.mul_apply]
      rw [Zsigma_P a _ _ _ _ _ _ (by simp)]
    · intro g
      simp
    · intro g
      simp only [Module.End.mul_apply, LinearMap.zero_apply]
      have e := Zpsi_Zsigma a ((1, i) :: ur) i v
        (Zsigma a ur i i ((1, i) :: v) (Zcross a ((-1, i) :: ur) i i v g))
      rw [show (-h i (wordAct (act α) v a)).toNat = 1 by omega, Finset.sum_range_one, pow_zero,
        Module.End.one_apply, Zunit_Zsigma, Zcross_Zcross_self (hQ₀ i), map_zero, map_zero,
        add_zero] at e
      rw [Zcross_Zsigma_Zsigma_self hQ₀, e, Zphi_P a _ _ _ _ _ _ (by simp), Zphi_Zsigma]
    · intro n hn g
      obtain rfl : n = 0 := by omega
      simp only [Module.End.mul_apply, LinearMap.zero_apply]
      rw [pow_zero, Module.End.one_apply, Zsigma_Zcounit, Zcross_Zcross_self (hQ₀ i), map_zero,
        map_zero]
  have e := Zsigma_Zpsi a ((1, i) :: ur) i v f
  rw [show (h i (wordAct (act α) v a)).toNat = 0 by omega, Finset.sum_range_zero, add_zero] at e
  have e2 := hΘ (Zpsi a ((1, i) :: ur) i i v f)
  rw [e, Zcross_P a _ _ _ _ _ _ (by simp)] at e2
  exact e2

/-- Over a weight `μ` with `⟨h_i, μ⟩ = -1`, the generators `φ_0` over `μ + α_i` and `χ_0` over
`μ` satisfy the zigzag identity `(φ_0 E) ; (E χ_0) = 1` on `E_i 1_μ`. -/
theorem Zphi_Zchi [HasCoreRel α Q R] [HasInvRel α h R] (hQ₀ : ∀ i, Q i i = 0)
    {i : I} (hα : h i (α i) = 2) (a : X) (ur v : List (Letter I))
    (hd : h i (wordAct (act α) v a) = -1)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zphi a ur i 0 ((1, i) :: v) (Zchi a ((1, i) :: ur) i 0 v f) = P a ur ((1, i) :: v) f := by
  have hE := coroot_wordAct_cons_E hα v a
  have e := congrArg (Zphi a ur i 0 ((1, i) :: v))
    (Zpsi_Zsigma a ((1, i) :: ur) i v (Zcounit a ur i ((1, i) :: v) f))
  have e0 := Zphi_Zdot_Zcounit a ur i ((1, i) :: v) (n := 0) (by omega) f
  rw [pow_zero, Module.End.one_apply] at e0
  rw [show (-h i (wordAct (act α) v a)).toNat = 1 by omega, Finset.sum_range_one, pow_zero,
    Module.End.one_apply, map_add, Zsigma_Zcounit, Zphi_Zpsi_Zcross hQ₀ hα a ur v hd, zero_add,
    Zunit_Zcounit, Zchi_P a _ _ _ _ _ _ (by simp), Zphi_P a _ _ _ _ _ _ (by simp), e0] at e
  exact e

/-- The first zigzag identity of the second duality: `(η'_{μ + α_i} E) ; (E ε'_μ) = 1` on
`E_i 1_μ`. -/
theorem ZlunitA_ZlcounitA [HasCoreRel α Q R] [HasInvRel α h R] (hQ₀ : ∀ i, Q i i = 0)
    {i : I} (hα : h i (α i) = 2) (hc : ∀ lam, c (lam + α i) i = c lam i) (a : X)
    (ur v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZlunitA c a ur i ((1, i) :: v) (ZlcounitA c a ((1, i) :: ur) i v f) =
      P a ur ((1, i) :: v) f := by
  have hE := coroot_wordAct_cons_E hα v a
  have hcE := param_wordAct_cons_E hc v a
  by_cases h0 : 0 ≤ h i (wordAct (act α) v a)
  · rw [ZlcounitA_of_nonneg a _ i v h0, map_smul, ZlunitA_Zpsi hQ₀ hα hc a ur v h0,
      ZlunitA_Zcross_Zdots_Zcounit a ur i v (by omega), neg_neg, smul_smul, Units.inv_mul,
      one_smul]
  · by_cases h1 : h i (wordAct (act α) v a) = -1
    · rw [ZlunitA_of_pos a ur i _ (by omega), ZlcounitA_of_neg a _ i v (by omega), map_smul,
        show (h i (wordAct (act α) ((1, i) :: v) a)).toNat - 1 = 0 by omega,
        show (-h i (wordAct (act α) v a)).toNat - 1 = 0 by omega,
        Zphi_Zchi hQ₀ hα a ur v h1, smul_smul, hcE, Units.mul_inv, one_smul]
    · rw [ZlunitA_of_nonpos a ur i _ (by omega), Zpsi_ZlcounitA hQ₀ hα hc a ur v (by omega),
        map_neg, map_neg, smul_neg, neg_neg, Zunit_Zdots_Zcross_ZlcounitA a ur i v (by omega),
        smul_smul, Units.mul_inv, one_smul]

end KacMoody
