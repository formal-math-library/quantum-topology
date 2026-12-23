/-
Bubbles and curls of the second duality in Rouquier's 2-category.
-/
import Canon.Lemmas.KacMoody.Brundan.CalcLeftSwap
import Canon.Lemmas.KacMoody.Brundan.Pitchfork

/-!
# Bubbles and curls of the second duality in Rouquier's 2-category

The images `η'`, `ε'` in Rouquier's 2-category of the cup and the cap of the second duality
(`KacMoody.ZlunitA`, `KacMoody.ZlcounitA`) are entries of the inverses of the inverted maps.
This file computes, as equalities of operators with arbitrary words on both sides and with
`d = ⟨h_i, μ⟩` for the weight `μ` of the region of the cup or cap:

* the bubbles of low degree: `η' ; x^m ; ε` is `0` for `m < d - 1` and `c` for `m = d - 1`
  (`KacMoody.ZlunitA_Zdots_Zcounit_of_lt`, `KacMoody.ZlunitA_Zdots_Zcounit`), and
  `η ; x^m ; ε'` is `0` for `m < -d - 1` and `c⁻¹` for `m = -d - 1`;
* the composites `η' ; σ` and `σ ; ε'` with the sideways crossing
  (`KacMoody.ZlunitA_Zsigma_of_pos` to `KacMoody.Zsigma_ZlcounitA_of_nonneg`);
* the dotted curls: for `d ≥ 0` the right curl `(E η') ; (τ F) ; (E x^n F) ; (E ε)` is `0` for
  `n < d` and `-c` for `n = d` (`KacMoody.ZlunitA_Zcross_Zdots_Zcounit_of_lt`,
  `KacMoody.ZlunitA_Zcross_Zdots_Zcounit`), and for `d ≤ 0` the left curl
  `(η E) ; (F x^n E) ; (F τ) ; (ε' E)` is `0` for `n < -d` and `c⁻¹` for `n = -d`.

The file also has the rule for moving a power of a dot through a crossing of two strands of
the same colour (`KacMoody.Zdots_Zcross`).
-/

universe u v w w'

open PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {Q : I → I → MvPolynomial (Fin 2) k}

section Core

variable {Ex : Type w'} {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}

/-- The square of the crossing of two strands of a colour `i` with `Q_ii = 0` is zero. -/
theorem Zcross_Zcross_self [HasCoreRel α Q R] {i : I} (hQ₀ : Q i i = 0) (a : X)
    (ur v : List (Letter I))
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    Zcross a ur i i v (Zcross a ur i i v f) = 0 := by
  rw [Zcross_Zcross, hQ₀]
  simp [KLRAlgebra.evalTwo]

/-- A power of a dot on the first strand passes through a crossing of two strands of the same
colour up to the sum of all ways of distributing one dot less over the two strands:
`x₁^n ; τ = τ ; x₂^n + ∑_{s < n} x₁^s ; x₂^(n-1-s)`. -/
theorem Zdots_Zcross [HasCoreRel α Q R] (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I)) (n : ℕ)
    (f : Fam k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R a) :
    (Zdot a ur i ((1, i) :: v) ^ n) (Zcross a ur i i v f) =
      Zcross a ur i i v ((Zdot a ((1, i) :: ur) i v ^ n) f) +
        ∑ s ∈ Finset.range n, (Zdot a ur i ((1, i) :: v) ^ s)
          ((Zdot a ((1, i) :: ur) i v ^ (n - 1 - s)) (P a ur ((1, i) :: (1, i) :: v) f)) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have e : ∀ s ∈ Finset.range n, (Zdot a ur i ((1, i) :: v) ^ s)
        ((Zdot a ((1, i) :: ur) i v ^ (n - 1 - s))
          (P a ur ((1, i) :: (1, i) :: v) (Zdot a ((1, i) :: ur) i v f))) =
        (Zdot a ur i ((1, i) :: v) ^ s)
          ((Zdot a ((1, i) :: ur) i v ^ (n + 1 - 1 - s))
            (P a ur ((1, i) :: (1, i) :: v) f)) := by
      intro s hs
      rw [Finset.mem_range] at hs
      rw [show n + 1 - 1 - s = n - 1 - s + 1 by omega, pow_succ, Module.End.mul_apply,
        P_Zdot a _ _ _ _ _ (by simp), Zdot_P a _ _ _ _ _ (by simp)]
    rw [pow_succ, Module.End.mul_apply, Zdot_Zcross, map_add, ih, Finset.sum_congr rfl e,
      Finset.sum_range_succ, pow_succ, Module.End.mul_apply,
      show n + 1 - 1 - n = 0 by omega, pow_zero, Module.End.one_apply]
    abel

end Core

variable {h : I → X →+ ℤ}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X (InvGen h)))}
  {c : X → I → kˣ}

/-- A clockwise bubble `η' ; x^m ; ε` with `m < ⟨h_i, μ⟩ - 1` dots is zero. -/
theorem ZlunitA_Zdots_Zcounit_of_lt [HasInvRel α h R] (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I)) {m : ℕ} (hm : (m : ℤ) + 1 < h i (wordAct (act α) v a))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZlunitA c a ur i v ((Zdot a ur i ((-1, i) :: v) ^ m) (Zcounit a ur i v f)) = 0 := by
  rw [ZlunitA_of_pos a ur i v (by omega),
    Zphi_Zdot_Zcounit_of_ne a ur i v (by omega) (by omega), smul_zero]

/-- The clockwise bubble `η' ; x^m ; ε` with `m = ⟨h_i, μ⟩ - 1` dots is the scalar `c`. -/
theorem ZlunitA_Zdots_Zcounit [HasInvRel α h R] (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I)) {m : ℕ} (hm : (m : ℤ) + 1 = h i (wordAct (act α) v a))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZlunitA c a ur i v ((Zdot a ur i ((-1, i) :: v) ^ m) (Zcounit a ur i v f)) =
      (c (wordAct (act α) v a) i : k) • P a ur v f := by
  have e : (h i (wordAct (act α) v a)).toNat - 1 = m := by omega
  rw [ZlunitA_of_pos a ur i v (by omega), e, Zphi_Zdot_Zcounit a ur i v (by omega)]

/-- A counterclockwise bubble `η ; x^m ; ε'` with `m < -⟨h_i, μ⟩ - 1` dots is zero. -/
theorem Zunit_Zdots_ZlcounitA_of_lt [HasInvRel α h R] (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I)) {m : ℕ} (hm : (m : ℤ) + 1 < -h i (wordAct (act α) v a))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zunit a ur i v ((Zdot a ((-1, i) :: ur) i v ^ m) (ZlcounitA c a ur i v f)) = 0 := by
  rw [ZlcounitA_of_neg a ur i v (by omega), map_smul, map_smul,
    Zunit_Zdot_Zchi_of_ne a ur i v (by omega) (by omega), smul_zero]

/-- The counterclockwise bubble `η ; x^m ; ε'` with `m = -⟨h_i, μ⟩ - 1` dots is the scalar
`c⁻¹`. -/
theorem Zunit_Zdots_ZlcounitA [HasInvRel α h R] (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I)) {m : ℕ} (hm : (m : ℤ) + 1 = -h i (wordAct (act α) v a))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zunit a ur i v ((Zdot a ((-1, i) :: ur) i v ^ m) (ZlcounitA c a ur i v f)) =
      (((c (wordAct (act α) v a) i)⁻¹ : kˣ) : k) • P a ur v f := by
  have e : (-h i (wordAct (act α) v a)).toNat - 1 = m := by omega
  rw [ZlcounitA_of_neg a ur i v (by omega), e, map_smul, map_smul,
    Zunit_Zdot_Zchi a ur i v (by omega)]

/-- Over a weight with `⟨h_i, μ⟩ > 0` the cup `η'` followed by the sideways crossing is
zero. -/
theorem ZlunitA_Zsigma_of_pos [HasInvRel α h R] (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I)) (hd : 0 < h i (wordAct (act α) v a))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZlunitA c a ur i v (Zsigma a ur i i v f) = 0 := by
  rw [ZlunitA_of_pos a ur i v hd, Zphi_Zsigma, smul_zero]

/-- Over a weight with `N = -⟨h_i, μ⟩ ≥ 0` the cup `η'` followed by the sideways crossing is
`c (∑_{n < N} (η ; x^N ; χ_n) ; η ; x^n - η ; x^N)`. -/
theorem ZlunitA_Zsigma_of_nonpos [HasInvRel α h R] (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I)) (hd : h i (wordAct (act α) v a) ≤ 0)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZlunitA c a ur i v (Zsigma a ur i i v f) =
      (c (wordAct (act α) v a) i : k) •
        (∑ n ∈ Finset.range (-h i (wordAct (act α) v a)).toNat,
          Zunit a ur i v ((Zdot a ((-1, i) :: ur) i v ^ (-h i (wordAct (act α) v a)).toNat)
            (Zchi a ur i n v (Zunit a ur i v ((Zdot a ((-1, i) :: ur) i v ^ n) f)))) -
          Zunit a ur i v ((Zdot a ((-1, i) :: ur) i v ^ (-h i (wordAct (act α) v a)).toNat)
            f)) := by
  rw [ZlunitA_of_nonpos a ur i v hd, eq_sub_of_add_eq (Zpsi_Zsigma a ur i v f), map_sub,
    map_sub, map_sum, map_sum, ← P_Zdot_pow a _ _ _ _ _ (by simp),
    Zunit_P a _ _ _ _ _ (by simp), ← smul_neg, neg_sub]

/-- Over a weight with `⟨h_i, μ⟩ < 0` the sideways crossing followed by the cap `ε'` is
zero. -/
theorem Zsigma_ZlcounitA_of_neg [HasInvRel α h R] (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I)) (hd : h i (wordAct (act α) v a) < 0)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zsigma a ur i i v (ZlcounitA c a ur i v f) = 0 := by
  rw [ZlcounitA_of_neg a ur i v hd, map_smul, Zsigma_Zchi, smul_zero]

/-- Over a weight with `D = ⟨h_i, μ⟩ ≥ 0` the sideways crossing followed by the cap `ε'` is
`c⁻¹ (x^D ; ε - ∑_{n < D} x^n ; ε ; (φ_n ; x^D ; ε))`. -/
theorem Zsigma_ZlcounitA_of_nonneg [HasInvRel α h R] (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I)) (hd : 0 ≤ h i (wordAct (act α) v a))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zsigma a ur i i v (ZlcounitA c a ur i v f) =
      (((c (wordAct (act α) v a) i)⁻¹ : kˣ) : k) •
        ((Zdot a ur i ((-1, i) :: v) ^ (h i (wordAct (act α) v a)).toNat) (Zcounit a ur i v f) -
          ∑ n ∈ Finset.range (h i (wordAct (act α) v a)).toNat,
            (Zdot a ur i ((-1, i) :: v) ^ n) (Zcounit a ur i v (Zphi a ur i n v
              ((Zdot a ur i ((-1, i) :: v) ^ (h i (wordAct (act α) v a)).toNat)
                (Zcounit a ur i v f))))) := by
  rw [ZlcounitA_of_nonneg a ur i v hd, map_smul, eq_sub_of_add_eq (Zsigma_Zpsi a ur i v _),
    P_Zdot_pow a _ _ _ _ _ (by simp), P_Zcounit a _ _ _ _ _ (by simp)]

/-- Over a weight with `⟨h_i, μ⟩ > 0` the right curl `(E η') ; (τ F) ; (E ε)` without dots is
zero. -/
theorem ZlunitA_Zcross_Zcounit_of_pos [HasCoreRel α Q R] [HasInvRel α h R] (a : X)
    (ur : List (Letter I)) (i : I) (v : List (Letter I)) (hd : 0 < h i (wordAct (act α) v a))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZlunitA c a ((1, i) :: ur) i v (Zcross a ur i i ((-1, i) :: v)
      (Zcounit a ((1, i) :: ur) i v f)) = 0 := by
  rw [← Zsigma_Zcounit, ZlunitA_Zsigma_of_pos a _ i v hd]

/-- Over a weight with `⟨h_i, μ⟩ = 0` the right curl `(E η') ; (τ F) ; (E ε)` without dots is
the scalar `-c`. -/
theorem ZlunitA_Zcross_Zcounit_of_eq_zero [HasCoreRel α Q R] [HasInvRel α h R] (a : X)
    (ur : List (Letter I)) (i : I) (v : List (Letter I)) (hd : h i (wordAct (act α) v a) = 0)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZlunitA c a ((1, i) :: ur) i v (Zcross a ur i i ((-1, i) :: v)
      (Zcounit a ((1, i) :: ur) i v f)) =
      -((c (wordAct (act α) v a) i : k) • P a ur ((1, i) :: v) f) := by
  rw [← Zsigma_Zcounit, ZlunitA_Zsigma_of_nonpos a _ i v hd.le, hd]
  simp [Zunit_Zcounit]

/-- Moving the dots of a dotted right curl: the dots on the first strand leave the curl, the
dots on the second strand stay in its bubble. -/
theorem ZlunitA_Zdots_Zdots_Zcounit (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I)) (s m : ℕ)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZlunitA c a ((1, i) :: ur) i v ((Zdot a ur i ((1, i) :: (-1, i) :: v) ^ s)
        ((Zdot a ((1, i) :: ur) i ((-1, i) :: v) ^ m)
          (P a ur ((1, i) :: (1, i) :: (-1, i) :: v) (Zcounit a ((1, i) :: ur) i v f)))) =
      (Zdot a ur i v ^ s) (ZlunitA c a ((1, i) :: ur) i v
        ((Zdot a ((1, i) :: ur) i ((-1, i) :: v) ^ m) (Zcounit a ((1, i) :: ur) i v f))) := by
  rw [P_Zcounit a _ _ _ _ _ (by simp), sw_dots_lunit_0]

/-- Over a weight with `⟨h_i, μ⟩ ≥ 0` the right curl `(E η') ; (τ F) ; (E x^n F) ; (E ε)` with
`n < ⟨h_i, μ⟩` dots is zero. -/
theorem ZlunitA_Zcross_Zdots_Zcounit_of_lt [HasCoreRel α Q R] [HasInvRel α h R] (a : X)
    (ur : List (Letter I)) (i : I) (v : List (Letter I)) {n : ℕ}
    (hn : (n : ℤ) < h i (wordAct (act α) v a))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZlunitA c a ((1, i) :: ur) i v (Zcross a ur i i ((-1, i) :: v)
      ((Zdot a ((1, i) :: ur) i ((-1, i) :: v) ^ n) (Zcounit a ((1, i) :: ur) i v f))) = 0 := by
  rw [eq_sub_of_add_eq (Zdots_Zcross a ur i ((-1, i) :: v) n _).symm, map_sub, map_sum,
    ← sw_dots_lunit_0, ZlunitA_Zcross_Zcounit_of_pos a ur i v (by omega), map_zero, zero_sub,
    neg_eq_zero]
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [Finset.mem_range] at hs
  rw [ZlunitA_Zdots_Zdots_Zcounit, ZlunitA_Zdots_Zcounit_of_lt a _ i v (by omega), map_zero]

/-- Over a weight with `⟨h_i, μ⟩ ≥ 0` the right curl `(E η') ; (τ F) ; (E x^n F) ; (E ε)` with
`n = ⟨h_i, μ⟩` dots is the scalar `-c`. -/
theorem ZlunitA_Zcross_Zdots_Zcounit [HasCoreRel α Q R] [HasInvRel α h R] (a : X)
    (ur : List (Letter I)) (i : I) (v : List (Letter I)) {n : ℕ}
    (hn : (n : ℤ) = h i (wordAct (act α) v a))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZlunitA c a ((1, i) :: ur) i v (Zcross a ur i i ((-1, i) :: v)
      ((Zdot a ((1, i) :: ur) i ((-1, i) :: v) ^ n) (Zcounit a ((1, i) :: ur) i v f))) =
      -((c (wordAct (act α) v a) i : k) • P a ur ((1, i) :: v) f) := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    rw [pow_zero, Module.End.one_apply,
      ZlunitA_Zcross_Zcounit_of_eq_zero a ur i v (by omega)]
  · rw [eq_sub_of_add_eq (Zdots_Zcross a ur i ((-1, i) :: v) n _).symm, map_sub, map_sum,
      ← sw_dots_lunit_0, ZlunitA_Zcross_Zcounit_of_pos a ur i v (by omega), map_zero, zero_sub,
      Finset.sum_eq_single 0]
    · rw [ZlunitA_Zdots_Zdots_Zcounit, ZlunitA_Zdots_Zcounit a _ i v (by omega), pow_zero,
        Module.End.one_apply, P_cons]
    · intro s hs hs0
      rw [Finset.mem_range] at hs
      rw [ZlunitA_Zdots_Zdots_Zcounit, ZlunitA_Zdots_Zcounit_of_lt a _ i v (by omega),
        map_zero]
    · intro h1
      exact absurd (Finset.mem_range.2 h0) h1

/-- Over a weight with `⟨h_i, μ⟩ < 0` the left curl `(η E) ; (F τ) ; (ε' E)` without dots is
zero. -/
theorem Zunit_Zcross_ZlcounitA_of_neg [HasCoreRel α Q R] [HasInvRel α h R] (a : X)
    (ur : List (Letter I)) (i : I) (v : List (Letter I))
    (hd : h i (wordAct (act α) ((1, i) :: v) a) < 0)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zunit a ur i ((1, i) :: v) (Zcross a ((-1, i) :: ur) i i v
      (ZlcounitA c a ur i ((1, i) :: v) f)) = 0 := by
  rw [← Zunit_Zsigma, Zsigma_ZlcounitA_of_neg a ur i _ hd, map_zero]

/-- Over a weight with `⟨h_i, μ⟩ = 0` the left curl `(η E) ; (F τ) ; (ε' E)` without dots is
the scalar `c⁻¹`. -/
theorem Zunit_Zcross_ZlcounitA_of_eq_zero [HasCoreRel α Q R] [HasInvRel α h R] (a : X)
    (ur : List (Letter I)) (i : I) (v : List (Letter I))
    (hd : h i (wordAct (act α) ((1, i) :: v) a) = 0)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zunit a ur i ((1, i) :: v) (Zcross a ((-1, i) :: ur) i i v
      (ZlcounitA c a ur i ((1, i) :: v) f)) =
      (((c (wordAct (act α) ((1, i) :: v) a) i)⁻¹ : kˣ) : k) • P a ur ((1, i) :: v) f := by
  rw [← Zunit_Zsigma, Zsigma_ZlcounitA_of_nonneg a ur i _ hd.ge, hd]
  simp [Zunit_Zcounit]

/-- Moving the dots of a dotted left curl: the dots on the second strand leave the curl, the
dots on the first strand stay in its bubble. -/
theorem Zunit_Zdots_Zdots_ZlcounitA (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I)) (s m : ℕ)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zunit a ur i ((1, i) :: v) ((Zdot a ((-1, i) :: ur) i ((1, i) :: v) ^ s)
        ((Zdot a ((1, i) :: (-1, i) :: ur) i v ^ m)
          (P a ((-1, i) :: ur) ((1, i) :: (1, i) :: v) (ZlcounitA c a ur i ((1, i) :: v) f)))) =
      Zunit a ur i ((1, i) :: v) ((Zdot a ((-1, i) :: ur) i ((1, i) :: v) ^ s)
        (ZlcounitA c a ur i ((1, i) :: v) ((Zdot a ur i v ^ m) f))) := by
  rw [P_ZlcounitA a _ _ _ _ _ (by simp), sw_lcounit_dots_0]

/-- Over a weight with `⟨h_i, μ⟩ ≤ 0` the left curl `(η E) ; (F x^n E) ; (F τ) ; (ε' E)` with
`n < -⟨h_i, μ⟩` dots is zero. -/
theorem Zunit_Zdots_Zcross_ZlcounitA_of_lt [HasCoreRel α Q R] [HasInvRel α h R] (a : X)
    (ur : List (Letter I)) (i : I) (v : List (Letter I)) {n : ℕ}
    (hn : (n : ℤ) < -h i (wordAct (act α) ((1, i) :: v) a))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zunit a ur i ((1, i) :: v) ((Zdot a ((-1, i) :: ur) i ((1, i) :: v) ^ n)
      (Zcross a ((-1, i) :: ur) i i v (ZlcounitA c a ur i ((1, i) :: v) f))) = 0 := by
  rw [Zdots_Zcross a ((-1, i) :: ur) i v n, map_add, map_sum, ← sw_lcounit_dots_0,
    Zunit_Zcross_ZlcounitA_of_neg a ur i v (by omega), zero_add]
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [Finset.mem_range] at hs
  rw [Zunit_Zdots_Zdots_ZlcounitA, Zunit_Zdots_ZlcounitA_of_lt a ur i _ (by omega)]

/-- Over a weight with `⟨h_i, μ⟩ ≤ 0` the left curl `(η E) ; (F x^n E) ; (F τ) ; (ε' E)` with
`n = -⟨h_i, μ⟩` dots is the scalar `c⁻¹`. -/
theorem Zunit_Zdots_Zcross_ZlcounitA [HasCoreRel α Q R] [HasInvRel α h R] (a : X)
    (ur : List (Letter I)) (i : I) (v : List (Letter I)) {n : ℕ}
    (hn : (n : ℤ) = -h i (wordAct (act α) ((1, i) :: v) a))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zunit a ur i ((1, i) :: v) ((Zdot a ((-1, i) :: ur) i ((1, i) :: v) ^ n)
      (Zcross a ((-1, i) :: ur) i i v (ZlcounitA c a ur i ((1, i) :: v) f))) =
      (((c (wordAct (act α) ((1, i) :: v) a) i)⁻¹ : kˣ) : k) • P a ur ((1, i) :: v) f := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    rw [pow_zero, Module.End.one_apply,
      Zunit_Zcross_ZlcounitA_of_eq_zero a ur i v (by omega)]
  · rw [Zdots_Zcross a ((-1, i) :: ur) i v n, map_add, map_sum, ← sw_lcounit_dots_0,
      Zunit_Zcross_ZlcounitA_of_neg a ur i v (by omega), zero_add,
      Finset.sum_eq_single (n - 1)]
    · rw [Zunit_Zdots_Zdots_ZlcounitA, Zunit_Zdots_ZlcounitA a ur i _ (by omega),
        show n - 1 - (n - 1) = 0 by omega, pow_zero, Module.End.one_apply]
    · intro s hs hs0
      rw [Finset.mem_range] at hs
      rw [Zunit_Zdots_Zdots_ZlcounitA, Zunit_Zdots_ZlcounitA_of_lt a ur i _ (by omega)]
    · intro h1
      exact absurd (Finset.mem_range.2 (by omega)) h1

end KacMoody
