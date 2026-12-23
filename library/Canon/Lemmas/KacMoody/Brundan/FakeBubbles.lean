/-
Operators of the bubbles of Khovanov and Lauda in Rouquier's 2-category, and their inversion.
-/
import Canon.Lemmas.KacMoody.Brundan.Bubbles
import Canon.Lemmas.KacMoody.Brundan.InvSeries
import Canon.Lemmas.KacMoody.Brundan.CalcLeftSwap

/-!
# Bubbles in Rouquier's 2-category

The substitution `KacMoody.imgUA` sends the bubbles of the 2-category of Khovanov and Lauda,
real or fake, to endomorphisms of identity 1-morphisms of Rouquier's 2-category. This file
names their operators between two words, in the calculus of `Canon.Lemmas.KacMoody.Calc`:
`KacMoody.ZbubbleCW`, `KacMoody.ZbubbleCCW` for the bubbles with a given number of dots and
`KacMoody.ZcwBubble`, `KacMoody.ZccwBubble` for the bubbles of a given degree, which are fake
when the number of dots would be negative.

* `KacMoody.rep_whisk_subst_imgUA_cwBubble`, `KacMoody.rep_whisk_subst_imgUA_ccwBubble`: these
  are the operators of the images of `KacMoody.cwBubble` and `KacMoody.ccwBubble`.
* `KacMoody.sum_ZccwBubble_mul_ZbubbleCW`, `KacMoody.sum_ZbubbleCCW_mul_ZcwBubble`: the fake
  bubbles are orthogonal to the real bubbles of the other orientation.
* `KacMoody.sum_ZccwBubble_mul_ZbubbleCW_eq_smul`, `KacMoody.sum_ZbubbleCCW_mul_ZcwBubble_eq_smul`:
  the recursion for the fake bubbles of positive degree.
* `KacMoody.commute_P_ZcwBubble`, `KacMoody.commute_P_ZccwBubble`,
  `KacMoody.commute_Zdot_ZcwBubble`, `KacMoody.commute_Zdot_ZccwBubble`: the bubbles commute
  with the projection onto their word, and the fake bubbles with a dot on a strand next to
  them.
-/

universe u v w

open PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {c : X → I → kˣ}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X (InvGen h)))}

/-- The operator, between the words `ur.reverse` and `v`, of the image in Rouquier's 2-category
of the clockwise bubble with `m` dots: the cup `η'`, then `m` dots, then the cap `ε`. -/
noncomputable def ZbubbleCW (c : X → I → kˣ) (a : X) (ur : List (Letter I)) (i : I) (m : ℕ)
    (v : List (Letter I)) :
    Module.End k (Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
      R a) :=
  ZlunitA c a ur i v * Zdot a ur i ((-1, i) :: v) ^ m * Zcounit a ur i v

/-- The operator, between the words `ur.reverse` and `v`, of the image in Rouquier's 2-category
of the counterclockwise bubble with `m` dots: the cup `η`, then `m` dots, then the cap `ε'`. -/
noncomputable def ZbubbleCCW (c : X → I → kˣ) (a : X) (ur : List (Letter I)) (i : I) (m : ℕ)
    (v : List (Letter I)) :
    Module.End k (Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
      R a) :=
  Zunit a ur i v * Zdot a ((-1, i) :: ur) i v ^ m * ZlcounitA c a ur i v

/-- The operator, between the words `ur.reverse` and `v`, of the image of the clockwise bubble
of degree `n` in the region `μ = v · a`: the bubble with `⟨h_i, μ⟩ - 1 + n` dots, or the fake
bubble when this number is negative. -/
noncomputable def ZcwBubble (c : X → I → kˣ) (a : X) (ur : List (Letter I)) (i : I) (n : ℕ)
    (v : List (Letter I)) :
    Module.End k (Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
      R a) :=
  if 0 ≤ h i (wordAct (act α) v a) - 1 + n then
    ZbubbleCW c a ur i (h i (wordAct (act α) v a) - 1 + n).toNat v
  else invSeries k (c (wordAct (act α) v a) i : k)
    (fun b => ZbubbleCCW c a ur i (-h i (wordAct (act α) v a) - 1 + b).toNat v) (n + 1) n

/-- The operator, between the words `ur.reverse` and `v`, of the image of the counterclockwise
bubble of degree `n` in the region `μ = v · a`: the bubble with `-⟨h_i, μ⟩ - 1 + n` dots, or
the fake bubble when this number is negative. -/
noncomputable def ZccwBubble (c : X → I → kˣ) (a : X) (ur : List (Letter I)) (i : I) (n : ℕ)
    (v : List (Letter I)) :
    Module.End k (Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
      R a) :=
  if 0 ≤ -h i (wordAct (act α) v a) - 1 + n then
    ZbubbleCCW c a ur i (-h i (wordAct (act α) v a) - 1 + n).toNat v
  else invSeries k (((c (wordAct (act α) v a) i)⁻¹ : kˣ) : k)
    (fun b => ZbubbleCW c a ur i (h i (wordAct (act α) v a) - 1 + b).toNat v) (n + 1) n

/-- The operator of a clockwise bubble, applied to a family. -/
theorem ZbubbleCW_apply (a : X) (ur : List (Letter I)) (i : I) (m : ℕ) (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZbubbleCW c a ur i m v f =
      ZlunitA c a ur i v ((Zdot a ur i ((-1, i) :: v) ^ m) (Zcounit a ur i v f)) :=
  rfl

/-- The operator of a counterclockwise bubble, applied to a family. -/
theorem ZbubbleCCW_apply (a : X) (ur : List (Letter I)) (i : I) (m : ℕ) (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZbubbleCCW c a ur i m v f =
      Zunit a ur i v ((Zdot a ((-1, i) :: ur) i v ^ m) (ZlcounitA c a ur i v f)) :=
  rfl

section Rep

variable (k α c)

/-- The operator of the image of a clockwise bubble over the weight `v · a`, with the words
`u` and `v` written around it. -/
theorem rep_whisk_subst_imgUA_bubbleCW (a lam : X) (u v : List (Letter I)) (i : I) (m : ℕ)
    (hlam : wordAct (act α) v a = lam) :
    rep k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a
        (whisk k u v (subst (imgUA k α h c) (bubbleCW k α lam i m))) =
      ZbubbleCW c a u.reverse i m v := by
  simp only [bubbleCW, map_mul, map_pow]
  rw [rep_whisk_subst_imgUA_gen_lunit k α c a lam u v [] [] i hlam,
    rep_whisk_subst_imgUA_gen_dot k α c a lam u v [] [(-1, i)] i hlam,
    rep_whisk_subst_imgUA_gen_counit k α c a lam u v [] [] i hlam]
  rfl

/-- The operator of the image of a counterclockwise bubble over the weight `v · a`, with the
words `u` and `v` written around it. -/
theorem rep_whisk_subst_imgUA_bubbleCCW (a lam : X) (u v : List (Letter I)) (i : I) (m : ℕ)
    (hlam : wordAct (act α) v a = lam) :
    rep k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a
        (whisk k u v (subst (imgUA k α h c) (bubbleCCW k α lam i m))) =
      ZbubbleCCW c a u.reverse i m v := by
  simp only [bubbleCCW, map_mul, map_pow]
  rw [rep_whisk_subst_imgUA_gen_unit k α c a lam u v [] [] i hlam,
    rep_whisk_subst_imgUA_gen_dot k α c a lam u v [(-1, i)] [] i hlam,
    rep_whisk_subst_imgUA_gen_lcounit k α c a lam u v [] [] i hlam]
  rfl

/-- The operator of the image of the clockwise bubble of degree `n`, real or fake, over the
weight `v · a`, with the words `u` and `v` written around it. -/
theorem rep_whisk_subst_imgUA_cwBubble (a lam : X) (u v : List (Letter I)) (i : I) (n : ℕ)
    (hlam : wordAct (act α) v a = lam) :
    rep k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a
        (whisk k u v (subst (imgUA k α h c) (cwBubble k α h c lam i n))) =
      ZcwBubble c a u.reverse i n v := by
  subst hlam
  rw [cwBubble, ZcwBubble]
  split_ifs with hd
  · exact rep_whisk_subst_imgUA_bubbleCW k α c a _ u v i _ rfl
  · rw [map_invSeries, map_invSeries, map_invSeries]
    congr 1
    funext b
    exact rep_whisk_subst_imgUA_bubbleCCW k α c a _ u v i _ rfl

/-- The operator of the image of the counterclockwise bubble of degree `n`, real or fake, over
the weight `v · a`, with the words `u` and `v` written around it. -/
theorem rep_whisk_subst_imgUA_ccwBubble (a lam : X) (u v : List (Letter I)) (i : I) (n : ℕ)
    (hlam : wordAct (act α) v a = lam) :
    rep k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a
        (whisk k u v (subst (imgUA k α h c) (ccwBubble k α h c lam i n))) =
      ZccwBubble c a u.reverse i n v := by
  subst hlam
  rw [ccwBubble, ZccwBubble]
  split_ifs with hd
  · exact rep_whisk_subst_imgUA_bubbleCCW k α c a _ u v i _ rfl
  · rw [map_invSeries, map_invSeries, map_invSeries]
    congr 1
    funext b
    exact rep_whisk_subst_imgUA_bubbleCW k α c a _ u v i _ rfl

/-- The operator of the image of the clockwise bubble of degree `n` over the base weight. -/
theorem rep_subst_imgUA_cwBubble (a : X) (i : I) (n : ℕ) :
    rep k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a
        (subst (imgUA k α h c) (cwBubble k α h c a i n)) = ZcwBubble c a [] i n [] := by
  have e := rep_whisk_subst_imgUA_cwBubble (R := R) k α c a a [] [] i n rfl
  rwa [whisk_nil, List.reverse_nil] at e

/-- The operator of the image of the counterclockwise bubble of degree `n` over the base
weight. -/
theorem rep_subst_imgUA_ccwBubble (a : X) (i : I) (n : ℕ) :
    rep k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a
        (subst (imgUA k α h c) (ccwBubble k α h c a i n)) = ZccwBubble c a [] i n [] := by
  have e := rep_whisk_subst_imgUA_ccwBubble (R := R) k α c a a [] [] i n rfl
  rwa [whisk_nil, List.reverse_nil] at e

end Rep

/-- A clockwise bubble commutes with the projection onto the entries at its word. -/
theorem commute_P_ZbubbleCW (a : X) (ur ur' : List (Letter I)) (i : I) (m : ℕ)
    (v w' : List (Letter I)) (hw : ur'.reverse ++ w' = ur.reverse ++ v) :
    Commute (P a ur' w' : Module.End k (Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
      (Gen.cod (invCod h)) R a)) (ZbubbleCW c a ur i m v) :=
  LinearMap.ext fun f => by
    rw [Module.End.mul_apply, Module.End.mul_apply, ZbubbleCW_apply, ZbubbleCW_apply,
      P_ZlunitA a ur ur' i v w' hw, Zcounit_P a ur ur' i v w' hw]

/-- A counterclockwise bubble commutes with the projection onto the entries at its word. -/
theorem commute_P_ZbubbleCCW (a : X) (ur ur' : List (Letter I)) (i : I) (m : ℕ)
    (v w' : List (Letter I)) (hw : ur'.reverse ++ w' = ur.reverse ++ v) :
    Commute (P a ur' w' : Module.End k (Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
      (Gen.cod (invCod h)) R a)) (ZbubbleCCW c a ur i m v) :=
  LinearMap.ext fun f => by
    rw [Module.End.mul_apply, Module.End.mul_apply, ZbubbleCCW_apply, ZbubbleCCW_apply,
      P_Zunit a ur ur' i v w' hw, ZlcounitA_P a ur ur' i v w' hw]

/-- A clockwise bubble of given degree, real or fake, commutes with the projection onto the
entries at its word. -/
theorem commute_P_ZcwBubble (a : X) (ur ur' : List (Letter I)) (i : I) (n : ℕ)
    (v w' : List (Letter I)) (hw : ur'.reverse ++ w' = ur.reverse ++ v) :
    Commute (P a ur' w' : Module.End k (Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
      (Gen.cod (invCod h)) R a)) (ZcwBubble c a ur i n v) := by
  rw [ZcwBubble]
  split_ifs
  · exact commute_P_ZbubbleCW a ur ur' i _ v w' hw
  · exact commute_invSeries _ (fun b => commute_P_ZbubbleCCW a ur ur' i _ v w' hw) _ _

/-- A counterclockwise bubble of given degree, real or fake, commutes with the projection onto
the entries at its word. -/
theorem commute_P_ZccwBubble (a : X) (ur ur' : List (Letter I)) (i : I) (n : ℕ)
    (v w' : List (Letter I)) (hw : ur'.reverse ++ w' = ur.reverse ++ v) :
    Commute (P a ur' w' : Module.End k (Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
      (Gen.cod (invCod h)) R a)) (ZccwBubble c a ur i n v) := by
  rw [ZccwBubble]
  split_ifs
  · exact commute_P_ZbubbleCCW a ur ur' i _ v w' hw
  · exact commute_invSeries _ (fun b => commute_P_ZbubbleCW a ur ur' i _ v w' hw) _ _

/-- A dot on a strand commutes with a counterclockwise bubble on the right of the strand. -/
theorem commute_Zdot_ZbubbleCCW (a : X) (ur : List (Letter I)) (j i : I) (m : ℕ)
    (v : List (Letter I)) :
    Commute (Zdot a ur j v : Module.End k (Fam k (act α) (Gen.reg (invReg h))
      (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a)) (ZbubbleCCW c a ((1, j) :: ur) i m v) :=
  LinearMap.ext fun f => by
    rw [Module.End.mul_apply, Module.End.mul_apply, ZbubbleCCW_apply, ZbubbleCCW_apply,
      sw_dot_unit_0, sw_dot_dots_1, sw_dot_lcounit_0]

/-- A dot on a strand commutes with a clockwise bubble on the left of the strand. -/
theorem commute_Zdot_ZbubbleCW (a : X) (ur : List (Letter I)) (i j : I) (m : ℕ)
    (v : List (Letter I)) :
    Commute (Zdot a ur j v : Module.End k (Fam k (act α) (Gen.reg (invReg h))
      (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a)) (ZbubbleCW c a ur i m ((1, j) :: v)) :=
  LinearMap.ext fun f => by
    rw [Module.End.mul_apply, Module.End.mul_apply, ZbubbleCW_apply, ZbubbleCW_apply,
      ← sw_lunit_dot_0, ← sw_dots_dot_1, ← sw_counit_dot_0]

/-- A dot on a strand commutes with a fake clockwise bubble on the right of the strand. -/
theorem commute_Zdot_ZcwBubble (a : X) (ur : List (Letter I)) (j i : I) {n : ℕ}
    (v : List (Letter I)) (hn : h i (wordAct (act α) v a) - 1 + n < 0) :
    Commute (Zdot a ur j v : Module.End k (Fam k (act α) (Gen.reg (invReg h))
      (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a)) (ZcwBubble c a ((1, j) :: ur) i n v) := by
  rw [ZcwBubble, if_neg (not_le.2 hn)]
  exact commute_invSeries _ (fun b => commute_Zdot_ZbubbleCCW a ur j i _ v) _ _

/-- A dot on a strand commutes with a fake counterclockwise bubble on the left of the
strand. -/
theorem commute_Zdot_ZccwBubble (a : X) (ur : List (Letter I)) (i j : I) {n : ℕ}
    (v : List (Letter I)) (hn : -h i (wordAct (act α) ((1, j) :: v) a) - 1 + n < 0) :
    Commute (Zdot a ur j v : Module.End k (Fam k (act α) (Gen.reg (invReg h))
      (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a)) (ZccwBubble c a ur i n ((1, j) :: v)) := by
  rw [ZccwBubble, if_neg (not_le.2 hn)]
  exact commute_invSeries _ (fun b => commute_Zdot_ZbubbleCW a ur i j _ v) _ _

/-- In a region with `⟨h_i, μ⟩ ≤ 0` the clockwise bubble of degree zero is the scalar
`c μ i`. -/
theorem ZcwBubble_zero (a : X) (ur : List (Letter I)) (i : I) (v : List (Letter I))
    (hd : h i (wordAct (act α) v a) ≤ 0) :
    (ZcwBubble c a ur i 0 v : Module.End k (Fam k (act α) (Gen.reg (invReg h))
      (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a)) = (c (wordAct (act α) v a) i : k) • 1 := by
  rw [ZcwBubble, if_neg (by omega), invSeries_one_zero, Algebra.algebraMap_eq_smul_one]

/-- In a region with `⟨h_i, μ⟩ ≥ 0` the counterclockwise bubble of degree zero is the scalar
`(c μ i)⁻¹`. -/
theorem ZccwBubble_zero (a : X) (ur : List (Letter I)) (i : I) (v : List (Letter I))
    (hd : 0 ≤ h i (wordAct (act α) v a)) :
    (ZccwBubble c a ur i 0 v : Module.End k (Fam k (act α) (Gen.reg (invReg h))
      (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a)) =
      (((c (wordAct (act α) v a) i)⁻¹ : kˣ) : k) • 1 := by
  rw [ZccwBubble, if_neg (by omega), invSeries_one_zero, Algebra.algebraMap_eq_smul_one]

/-- In a region with `⟨h_i, μ⟩ = -N < 0` the clockwise bubbles of degree at most `N` are fake:
coefficients of the inverse of the series of the counterclockwise bubbles. -/
theorem ZcwBubble_eq_invSeries (a : X) (ur : List (Letter I)) (i : I) (v : List (Letter I))
    (hd : h i (wordAct (act α) v a) < 0) {n : ℕ} (hn : n ≤ (-h i (wordAct (act α) v a)).toNat) :
    (ZcwBubble c a ur i n v : Module.End k (Fam k (act α) (Gen.reg (invReg h))
      (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a)) =
      invSeries k (c (wordAct (act α) v a) i : k)
        (fun b => ZbubbleCCW c a ur i ((-h i (wordAct (act α) v a)).toNat - 1
            + b) v) (n + 1) n := by
  rw [ZcwBubble, if_neg (by omega)]
  congr 1
  funext b
  have e : (-h i (wordAct (act α) v a) - 1 + (b : ℤ)).toNat =
      (-h i (wordAct (act α) v a)).toNat - 1 + b := by omega
  rw [e]

/-- In a region with `⟨h_i, μ⟩ = N > 0` the counterclockwise bubbles of degree at most `N` are
fake: coefficients of the inverse of the series of the clockwise bubbles. -/
theorem ZccwBubble_eq_invSeries (a : X) (ur : List (Letter I)) (i : I) (v : List (Letter I))
    (hd : 0 < h i (wordAct (act α) v a)) {n : ℕ} (hn : n ≤ (h i (wordAct (act α) v a)).toNat) :
    (ZccwBubble c a ur i n v : Module.End k (Fam k (act α) (Gen.reg (invReg h))
      (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a)) =
      invSeries k (((c (wordAct (act α) v a) i)⁻¹ : kˣ) : k)
        (fun b => ZbubbleCW c a ur i ((h i (wordAct (act α) v a)).toNat - 1 + b) v) (n + 1) n := by
  rw [ZccwBubble, if_neg (by omega)]
  congr 1
  funext b
  have e : (h i (wordAct (act α) v a) - 1 + (b : ℤ)).toNat =
      (h i (wordAct (act α) v a)).toNat - 1 + b := by omega
  rw [e]

/-- Orthogonality of the fake counterclockwise bubbles and the clockwise bubbles in a region
with `⟨h_i, μ⟩ = N > 0`: for `t, s < N`, the sum over `f < N - t` of the fake bubble of degree
`f` followed by the clockwise bubble with `N - 1 - t - f + s` dots is `δ_{ts}`. -/
theorem sum_ZccwBubble_mul_ZbubbleCW [HasInvRel α h R] (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I)) {t s : ℕ} (ht : t < (h i (wordAct (act α) v a)).toNat)
    (hs : s < (h i (wordAct (act α) v a)).toNat) :
    ∑ f ∈ Finset.range ((h i (wordAct (act α) v a)).toNat - t),
        ZccwBubble c a ur i f v *
          ZbubbleCW c a ur i ((h i (wordAct (act α) v a)).toNat - 1 - t - f + s) v =
      if t = s then (P a ur v : Module.End k (Fam k (act α) (Gen.reg (invReg h))
        (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a)) else 0 := by
  have hd : 0 < h i (wordAct (act α) v a) := by omega
  have key := sum_invSeries_mul_eq_ite (k := k)
    (fun m => (ZbubbleCW c a ur i m v : Module.End k (Fam k (act α) (Gen.reg (invReg h))
      (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a))) (P a ur v)
    (h i (wordAct (act α) v a)).toNat (c (wordAct (act α) v a) i : k)
    (((c (wordAct (act α) v a) i)⁻¹ : kˣ) : k) (Units.mul_inv _)
    (fun m hm => LinearMap.ext fun f => ZlunitA_Zdot_Zcounit_of_lt a ur i v (by omega) f)
    (fun _ => LinearMap.ext fun f => ZlunitA_Zdot_Zcounit_of_eq a ur i v (by omega) f)
    (fun m => (commute_P_ZbubbleCW a ur ur i m v v rfl).eq.symm.trans
      (LinearMap.ext fun f => P_ZlunitA a ur ur i v v rfl _)) ht hs
  rw [← key]
  refine Finset.sum_congr rfl fun f hf => ?_
  have hf' := Finset.mem_range.1 hf
  rw [ZccwBubble_eq_invSeries a ur i v hd (by omega)]

/-- The recursion for the fake counterclockwise bubbles in a region with `⟨h_i, μ⟩ = N > 0`:
for `0 < j ≤ N`, the sum over `f < j` of the fake bubble of degree `f` followed by the
clockwise bubble with `N - 1 + j - f` dots is `-c μ i` times the fake bubble of degree `j`. -/
theorem sum_ZccwBubble_mul_ZbubbleCW_eq_smul (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I)) (hd : 0 < h i (wordAct (act α) v a)) {j : ℕ} (hj0 : j ≠ 0)
    (hj : j ≤ (h i (wordAct (act α) v a)).toNat) :
    ∑ f ∈ Finset.range j, ZccwBubble c a ur i f v *
        ZbubbleCW c a ur i ((h i (wordAct (act α) v a)).toNat - 1 + (j - f)) v =
      -((c (wordAct (act α) v a) i : k) •
        (ZccwBubble c a ur i j v : Module.End k (Fam k (act α) (Gen.reg (invReg h))
          (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a))) := by
  rw [ZccwBubble_eq_invSeries a ur i v hd hj, invSeries_succ_self k _ _ hj0, smul_neg, neg_neg,
    smul_smul, Units.mul_inv, one_smul]
  refine Finset.sum_congr rfl fun f hf => ?_
  have hf' := Finset.mem_range.1 hf
  rw [ZccwBubble_eq_invSeries a ur i v hd (by omega)]

/-- Orthogonality of the counterclockwise bubbles and the fake clockwise bubbles in a region
with `⟨h_i, μ⟩ = -N < 0`: for `t, s < N`, the sum over `g < N - t` of the counterclockwise
bubble with `N - 1 - t - g + s` dots followed by the fake bubble of degree `g` is `δ_{ts}`. -/
theorem sum_ZbubbleCCW_mul_ZcwBubble [HasInvRel α h R] (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I)) {t s : ℕ} (ht : t < (-h i (wordAct (act α) v a)).toNat)
    (hs : s < (-h i (wordAct (act α) v a)).toNat) :
    ∑ g ∈ Finset.range ((-h i (wordAct (act α) v a)).toNat - t),
        ZbubbleCCW c a ur i ((-h i (wordAct (act α) v a)).toNat - 1 - t - g + s) v *
          ZcwBubble c a ur i g v =
      if t = s then (P a ur v : Module.End k (Fam k (act α) (Gen.reg (invReg h))
        (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a)) else 0 := by
  have hd : h i (wordAct (act α) v a) < 0 := by omega
  have key := sum_mul_invSeries_eq_ite (k := k)
    (fun m => (ZbubbleCCW c a ur i m v : Module.End k (Fam k (act α) (Gen.reg (invReg h))
      (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a))) (P a ur v)
    (-h i (wordAct (act α) v a)).toNat (((c (wordAct (act α) v a) i)⁻¹ : kˣ) : k)
    (c (wordAct (act α) v a) i : k) (Units.inv_mul _)
    (fun m hm => LinearMap.ext fun f => Zunit_Zdot_ZlcounitA_of_lt a ur i v (by omega) f)
    (fun _ => LinearMap.ext fun f => Zunit_Zdot_ZlcounitA_of_eq a ur i v (by omega) f)
    (fun m => LinearMap.ext fun f => P_Zunit a ur ur i v v rfl _) ht hs
  rw [← key]
  refine Finset.sum_congr rfl fun g hg => ?_
  have hg' := Finset.mem_range.1 hg
  rw [ZcwBubble_eq_invSeries a ur i v hd (by omega)]

/-- The recursion for the fake clockwise bubbles in a region with `⟨h_i, μ⟩ = -N < 0`, with
the products in the other order: for `0 < j ≤ N`, the sum over `g < j` of the counterclockwise
bubble with `N - 1 + j - g` dots followed by the fake bubble of degree `g` is `-(c μ i)⁻¹`
times the fake bubble of degree `j`. -/
theorem sum_ZbubbleCCW_mul_ZcwBubble_eq_smul (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I)) (hd : h i (wordAct (act α) v a) < 0) {j : ℕ} (hj0 : j ≠ 0)
    (hj : j ≤ (-h i (wordAct (act α) v a)).toNat) :
    ∑ g ∈ Finset.range j,
        ZbubbleCCW c a ur i ((-h i (wordAct (act α) v a)).toNat - 1 + (j - g)) v *
          ZcwBubble c a ur i g v =
      -((((c (wordAct (act α) v a) i)⁻¹ : kˣ) : k) •
        (ZcwBubble c a ur i j v : Module.End k (Fam k (act α) (Gen.reg (invReg h))
          (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a))) := by
  rw [ZcwBubble_eq_invSeries a ur i v hd hj,
    invSeries_succ_self_right (((c (wordAct (act α) v a) i)⁻¹ : kˣ) : k)
      (c (wordAct (act α) v a) i : k) (Units.inv_mul _) _ hj0, smul_neg, neg_neg,
    smul_smul, Units.inv_mul, one_smul]
  refine Finset.sum_congr rfl fun g hg => ?_
  have hg' := Finset.mem_range.1 hg
  rw [ZcwBubble_eq_invSeries a ur i v hd (by omega)]

end KacMoody
