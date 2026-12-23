/-
The curl relations of Khovanov and Lauda hold in Rouquier's 2-category.
-/
import Canon.Lemmas.KacMoody.Brundan.PhiChi

/-!
# Curls in Rouquier's 2-category

The images in Rouquier's 2-category `KacMoody.A` of the cups and caps of the second duality of
Khovanov and Lauda satisfy the two curl relations, the eleventh and twelfth families of
`KacMoody.extendedRel`. On a strand `E_i` with the weight `μ` on its right and `d = ⟨h_i, μ⟩`:

* `KacMoody.ZlunitA_Zcross_Zcounit`: the right curl `(E_i η') ; (τ F_i) ; (E_i ε)` is minus the
  sum over `f ≤ -d` of `-d - f` dots followed by the fake clockwise bubble of degree `f` on the
  right of the strand (and zero when `d > 0`);
* `KacMoody.Zunit_Zcross_ZlcounitA`: with `d' = ⟨h_i, μ + α_i⟩`, the left curl
  `(η E_i) ; (F_i τ) ; (ε' E_i)` is the sum over `g ≤ d'` of the fake counterclockwise bubble
  of degree `g` on the left of the strand followed by `d' - g` dots (and zero when `d' < 0`).

Both are stated as equalities of operators with arbitrary words on both sides, and as
memberships of the images of the relations in the relations of `A`
(`KacMoody.A.subst_imgUA_rightCurl_mem_rel`, `KacMoody.A.subst_imgUA_leftCurl_mem_rel`).
-/

universe u v w

open PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {c : X → I → kˣ} {Q : I → I → MvPolynomial (Fin 2) k}

section Operators

variable {R : X → List (Letter I) → List (Letter I) → Set
    (PreCell k (Letter I) (Gen I X (InvGen h)))}

/-- The right curl: on a strand `E_i` with the weight `μ` on its right and `d = ⟨h_i, μ⟩`, the
composite `(E_i η') ; (τ F_i) ; (E_i ε)` is minus the sum over `g < 1 - d` of `-d - g` dots
followed by the fake clockwise bubble of degree `g` in the region `μ`. -/
theorem ZlunitA_Zcross_Zcounit [HasCoreRel α Q R] [HasInvRel α h R] (a : X)
    (ur : List (Letter I)) (i : I) (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZlunitA c a ((1, i) :: ur) i v
        (Zcross a ur i i ((-1, i) :: v) (Zcounit a ((1, i) :: ur) i v f)) =
      -∑ g ∈ Finset.range (1 - h i (wordAct (act α) v a)).toNat,
        (Zdot a ur i v ^ ((1 - h i (wordAct (act α) v a)).toNat - 1 - g))
          (ZcwBubble c a ((1, i) :: ur) i g v (P a ur ((1, i) :: v) f)) := by
  rw [← Zsigma_Zcounit]
  by_cases hd : 0 < h i (wordAct (act α) v a)
  · have e : (1 - h i (wordAct (act α) v a)).toNat = 0 := by omega
    rw [ZlunitA_of_pos a _ i v hd, Zphi_Zsigma, smul_zero, e, Finset.sum_range_zero, neg_zero]
  · have hd' : h i (wordAct (act α) v a) ≤ 0 := not_lt.1 hd
    have e : (1 - h i (wordAct (act α) v a)).toNat = (-h i (wordAct (act α) v a)).toNat + 1 := by
      omega
    -- a cup on the right of the strand, dots, and the cap on the left: the zigzag relation
    have hy : ∀ n : ℕ, Zunit a ((1, i) :: ur) i v ((Zdot a ((-1, i) :: (1, i) :: ur) i v ^ n)
        (Zcounit a ur i ((1, i) :: v) f)) = P a ur ((1, i) :: v) ((Zdot a ur i v ^ n) f) :=
      fun n => by rw [← sw_counit_dots_0, Zunit_Zcounit]
    -- the closed diagrams `η ; x^N ; χ_n` are fake bubbles
    have hB : ∀ n ∈ Finset.range (-h i (wordAct (act α) v a)).toNat,
        Zunit a ((1, i) :: ur) i v
          ((Zdot a ((-1, i) :: (1, i) :: ur) i v ^ (-h i (wordAct (act α) v a)).toNat)
            (Zchi a ((1, i) :: ur) i n v (Zunit a ((1, i) :: ur) i v
              ((Zdot a ((-1, i) :: (1, i) :: ur) i v ^ n) (Zcounit a ur i ((1, i) :: v) f))))) =
          -((((c (wordAct (act α) v a) i)⁻¹ : kˣ) : k) •
            ZcwBubble c a ((1, i) :: ur) i ((-h i (wordAct (act α) v a)).toNat - n) v
              (P a ur ((1, i) :: v) ((Zdot a ur i v ^ n) f))) := fun n hn => by
      have hn' := Finset.mem_range.1 hn
      have key := LinearMap.congr_fun (sum_ZbubbleCCW_mul_ZcwBubble_eq_smul (c := c) (R := R) a
        ((1, i) :: ur) i v (by omega) (j := (-h i (wordAct (act α) v a)).toNat - n) (by omega)
        (by omega)) (P a ur ((1, i) :: v) ((Zdot a ur i v ^ n) f))
      rw [LinearMap.sum_apply, LinearMap.neg_apply, LinearMap.smul_apply] at key
      rw [hy, ← sum_Zdot_ZlcounitA_ZcwBubble (Q := Q) (c := c) a ((1, i) :: ur) i v hn', map_sum,
        map_sum, ← key]
      refine Finset.sum_congr rfl fun g hg => ?_
      have hg' := Finset.mem_range.1 hg
      rw [pow_apply_pow, Module.End.mul_apply, ZbubbleCCW_apply,
        show (-h i (wordAct (act α) v a)).toNat + ((-h i (wordAct (act α) v a)).toNat - 1 - n - g) =
          (-h i (wordAct (act α) v a)).toNat - 1 + ((-h i (wordAct (act α) v a)).toNat - n - g) by
          omega]
    -- dots on the strand commute with the fake bubbles on its right
    have hR : ∀ m g : ℕ, g ≤ (-h i (wordAct (act α) v a)).toNat →
        (Zdot a ur i v ^ m) (ZcwBubble c a ((1, i) :: ur) i g v (P a ur ((1, i) :: v) f)) =
          ZcwBubble c a ((1, i) :: ur) i g v (P a ur ((1, i) :: v) ((Zdot a ur i v ^ m) f)) :=
      fun m g hg => by
        have e1 := LinearMap.congr_fun ((commute_Zdot_ZcwBubble (c := c) (R := R) a ur i i v
          (n := g) (by omega)).pow_left m).eq (P a ur ((1, i) :: v) f)
        rw [Module.End.mul_apply, Module.End.mul_apply] at e1
        rw [e1, P_Zdot_pow a ur ur i v _ rfl]
    have hsum : ∑ g ∈ Finset.range ((-h i (wordAct (act α) v a)).toNat + 1),
        (Zdot a ur i v ^ ((-h i (wordAct (act α) v a)).toNat + 1 - 1 - g))
          (ZcwBubble c a ((1, i) :: ur) i g v (P a ur ((1, i) :: v) f)) =
        ∑ n ∈ Finset.range (-h i (wordAct (act α) v a)).toNat,
          ZcwBubble c a ((1, i) :: ur) i ((-h i (wordAct (act α) v a)).toNat - n) v
            (P a ur ((1, i) :: v) ((Zdot a ur i v ^ n) f)) +
          (c (wordAct (act α) v a) i : k) •
            P a ur ((1, i) :: v) ((Zdot a ur i v ^ (-h i (wordAct (act α) v a)).toNat) f) := by
      rw [Finset.sum_range_succ', hR _ 0 (by omega), ZcwBubble_zero a _ i v hd',
        LinearMap.smul_apply, Module.End.one_apply,
        ← Finset.sum_range_reflect (fun n => ZcwBubble c a ((1, i) :: ur) i
          ((-h i (wordAct (act α) v a)).toNat - n) v
            (P a ur ((1, i) :: v) ((Zdot a ur i v ^ n) f)))]
      congr 1
      refine Finset.sum_congr rfl fun g hg => ?_
      have hg' := Finset.mem_range.1 hg
      rw [hR _ (g + 1) (by omega),
        show (-h i (wordAct (act α) v a)).toNat - ((-h i (wordAct (act α) v a)).toNat - 1 - g) =
          g + 1 by omega,
        show (-h i (wordAct (act α) v a)).toNat + 1 - 1 - (g + 1) =
          (-h i (wordAct (act α) v a)).toNat - 1 - g by omega]
    rw [ZlunitA_of_nonpos a _ i v hd', eq_sub_of_add_eq (Zpsi_Zsigma a ((1, i) :: ur) i v _),
      map_sub, map_sub, map_sum, map_sum, P_Zcounit a ur _ i _ _ (by simp), hy,
      Finset.sum_congr rfl hB, e, hsum, smul_sub, Finset.smul_sum]
    simp only [smul_neg, smul_smul, Units.mul_inv, one_smul, Finset.sum_neg_distrib,
      sub_neg_eq_add]
    rw [add_comm]

/-- The left curl: on a strand `E_i` with the weight `μ + α_i` on its left and
`d' = ⟨h_i, μ + α_i⟩`, the composite `(η E_i) ; (F_i τ) ; (ε' E_i)` is the sum over
`g < d' + 1` of the fake counterclockwise bubble of degree `g` in the region `μ + α_i`
followed by `d' - g` dots. -/
theorem Zunit_Zcross_ZlcounitA [HasCoreRel α Q R] [HasInvRel α h R] (a : X)
    (ur : List (Letter I)) (i : I) (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zunit a ur i ((1, i) :: v)
        (Zcross a ((-1, i) :: ur) i i v (ZlcounitA c a ur i ((1, i) :: v) f)) =
      ∑ g ∈ Finset.range (h i (wordAct (act α) ((1, i) :: v) a) + 1).toNat,
        ZccwBubble c a ur i g ((1, i) :: v)
          ((Zdot a ur i v ^ ((h i (wordAct (act α) ((1, i) :: v) a) + 1).toNat - 1 - g))
            (P a ur ((1, i) :: v) f)) := by
  rw [← Zunit_Zsigma]
  by_cases hd : h i (wordAct (act α) ((1, i) :: v) a) < 0
  · have e : (h i (wordAct (act α) ((1, i) :: v) a) + 1).toNat = 0 := by omega
    rw [ZlcounitA_of_neg a ur i _ hd, map_smul, map_smul, Zsigma_Zchi, map_zero, smul_zero, e,
      Finset.sum_range_zero]
  · have hd' : 0 ≤ h i (wordAct (act α) ((1, i) :: v) a) := not_lt.1 hd
    have e : (h i (wordAct (act α) ((1, i) :: v) a) + 1).toNat =
        (h i (wordAct (act α) ((1, i) :: v) a)).toNat + 1 := by omega
    -- a cup on the right of the strand, dots on the strand, and the cap on the left
    have hy : ∀ (n : ℕ) (g : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
        (Gen.cod (invCod h)) R a), Zunit a ((1, i) :: ur) i v
          ((Zdot a ur i ((-1, i) :: (1, i) :: v) ^ n) (Zcounit a ur i ((1, i) :: v) g)) =
        (Zdot a ur i v ^ n) (P a ur ((1, i) :: v) g) :=
      fun n g => by rw [← sw_dots_unit_0, Zunit_Zcounit]
    -- the closed diagrams `φ_n ; x^N ; ε` are fake bubbles
    have hB : ∀ n ∈ Finset.range (h i (wordAct (act α) ((1, i) :: v) a)).toNat,
        Zphi a ur i n ((1, i) :: v) ((Zdot a ur i ((-1, i) :: (1, i) :: v) ^
            (h i (wordAct (act α) ((1, i) :: v) a)).toNat) (Zcounit a ur i ((1, i) :: v) f)) =
          -((c (wordAct (act α) ((1, i) :: v) a) i : k) •
            ZccwBubble c a ur i ((h i (wordAct (act α) ((1, i) :: v) a)).toNat - n)
              ((1, i) :: v) f) := fun n hn => by
      have hn' := Finset.mem_range.1 hn
      have key := LinearMap.congr_fun (sum_ZccwBubble_mul_ZbubbleCW_eq_smul (c := c) (R := R) a
        ur i ((1, i) :: v) (by omega)
        (j := (h i (wordAct (act α) ((1, i) :: v) a)).toNat - n) (by omega) (by omega)) f
      rw [LinearMap.sum_apply, LinearMap.neg_apply, LinearMap.smul_apply] at key
      rw [← sum_ZccwBubble_ZlunitA_Zdot (Q := Q) (c := c) a ur i ((1, i) :: v) hn', ← key]
      refine Finset.sum_congr rfl fun g hg => ?_
      have hg' := Finset.mem_range.1 hg
      rw [pow_apply_pow, Module.End.mul_apply, ZbubbleCW_apply,
        show (h i (wordAct (act α) ((1, i) :: v) a)).toNat - 1 - n - g +
            (h i (wordAct (act α) ((1, i) :: v) a)).toNat =
          (h i (wordAct (act α) ((1, i) :: v) a)).toNat - 1 +
            ((h i (wordAct (act α) ((1, i) :: v) a)).toNat - n - g) by omega]
    -- dots on the strand and the projection commute with the fake bubbles on its left
    have hR : ∀ m g : ℕ, g ≤ (h i (wordAct (act α) ((1, i) :: v) a)).toNat →
        (Zdot a ur i v ^ m) (P a ur ((1, i) :: v) (ZccwBubble c a ur i g ((1, i) :: v) f)) =
          ZccwBubble c a ur i g ((1, i) :: v) ((Zdot a ur i v ^ m) (P a ur ((1, i) :: v) f)) :=
      fun m g hg => by
        have e1 := LinearMap.congr_fun ((commute_Zdot_ZccwBubble (c := c) (R := R) a ur i i v
          (n := g) (by omega)).pow_left m).eq (P a ur ((1, i) :: v) f)
        have e2 := LinearMap.congr_fun (commute_P_ZccwBubble (c := c) (R := R) a ur ur i g
          ((1, i) :: v) ((1, i) :: v) rfl).eq f
        rw [Module.End.mul_apply, Module.End.mul_apply] at e1 e2
        rw [e2, e1]
    have hsum : ∑ g ∈ Finset.range ((h i (wordAct (act α) ((1, i) :: v) a)).toNat + 1),
        ZccwBubble c a ur i g ((1, i) :: v)
          ((Zdot a ur i v ^ ((h i (wordAct (act α) ((1, i) :: v) a)).toNat + 1 - 1 - g))
            (P a ur ((1, i) :: v) f)) =
        ∑ n ∈ Finset.range (h i (wordAct (act α) ((1, i) :: v) a)).toNat,
          (Zdot a ur i v ^ n) (P a ur ((1, i) :: v)
            (ZccwBubble c a ur i ((h i (wordAct (act α) ((1, i) :: v) a)).toNat - n)
              ((1, i) :: v) f)) +
          (((c (wordAct (act α) ((1, i) :: v) a) i)⁻¹ : kˣ) : k) •
            (Zdot a ur i v ^ (h i (wordAct (act α) ((1, i) :: v) a)).toNat)
              (P a ur ((1, i) :: v) f) := by
      rw [Finset.sum_range_succ', ZccwBubble_zero a ur i _ hd', LinearMap.smul_apply,
        Module.End.one_apply,
        ← Finset.sum_range_reflect (fun n => (Zdot a ur i v ^ n) (P a ur ((1, i) :: v)
          (ZccwBubble c a ur i ((h i (wordAct (act α) ((1, i) :: v) a)).toNat - n)
            ((1, i) :: v) f)))]
      congr 1
      refine Finset.sum_congr rfl fun g hg => ?_
      have hg' := Finset.mem_range.1 hg
      rw [hR _ _ (by omega),
        show (h i (wordAct (act α) ((1, i) :: v) a)).toNat -
            ((h i (wordAct (act α) ((1, i) :: v) a)).toNat - 1 - g) = g + 1 by omega,
        show (h i (wordAct (act α) ((1, i) :: v) a)).toNat + 1 - 1 - (g + 1) =
          (h i (wordAct (act α) ((1, i) :: v) a)).toNat - 1 - g by omega]
    have hC : ∀ n ∈ Finset.range (h i (wordAct (act α) ((1, i) :: v) a)).toNat,
        Zunit a ((1, i) :: ur) i v ((Zdot a ur i ((-1, i) :: (1, i) :: v) ^ n)
          (Zcounit a ur i ((1, i) :: v) (Zphi a ur i n ((1, i) :: v)
            ((Zdot a ur i ((-1, i) :: (1, i) :: v) ^
              (h i (wordAct (act α) ((1, i) :: v) a)).toNat) (Zcounit a ur i ((1, i) :: v) f))))) =
          -((c (wordAct (act α) ((1, i) :: v) a) i : k) • (Zdot a ur i v ^ n)
            (P a ur ((1, i) :: v) (ZccwBubble c a ur i
              ((h i (wordAct (act α) ((1, i) :: v) a)).toNat - n) ((1, i) :: v) f))) :=
      fun n hn => by rw [hy, hB n hn, map_neg, map_smul, map_neg, map_smul]
    rw [ZlcounitA_of_nonneg a ur i _ hd', map_smul, map_smul,
      eq_sub_of_add_eq (Zsigma_Zpsi a ur i ((1, i) :: v) _), map_sub, map_sum,
      Zunit_P a _ ur i v _ (by simp), hy, Finset.sum_congr rfl hC, e, hsum, smul_sub,
      Finset.smul_sum]
    simp only [smul_neg, smul_smul, Units.inv_mul, one_smul, Finset.sum_neg_distrib,
      sub_neg_eq_add]
    rw [add_comm]

end Operators

variable (k α h c Q)

/-- The image of the right curl relation of Khovanov and Lauda, the eleventh family of
`KacMoody.extendedRel`, is a relation of `A`. -/
theorem A.subst_imgUA_rightCurl_mem_rel (lam : X) (i : I) :
    subst (imgUA k α h c)
        (gen k α lam [(1, i)] (Gen.lunit i) [] * gen k α lam [] (Gen.cross i i) [(-1, i)] *
            gen k α lam [(1, i)] (Gen.counit i) [] +
          ∑ f ∈ Finset.range (1 - h i lam).toNat,
            gen k α lam [] (Gen.dot i) [] ^ ((1 - h i lam).toNat - 1 - f) *
              whisk k [(1, i)] [] (cwBubble k α h c lam i f)) ∈
      A.rel α h k Q lam [(1, i)] [(1, i)] := by
  refine A.subst_imgUA_mem_rel_of_P_rep (extendedRel_subset_cells h c lam _ _
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨i, rfl, rfl, rfl⟩)))))))))))) fun f => ?_
  have e1 := ZlunitA_Zcross_Zcounit (Q := Q) (c := c) lam [] i [] f
  simp only [wordAct_nil] at e1
  have e2 : ∀ g : ℕ, rep k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
      (fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y) lam
      (whisk k [(1, i)] [] (subst (imgUA k α h c) (cwBubble k α h c lam i g))) =
      ZcwBubble c lam [(1, i)] i g [] := fun g =>
    rep_whisk_subst_imgUA_cwBubble k α c lam lam [(1, i)] [] i g rfl
  simp only [map_add, map_mul, map_sum, map_pow, subst_whisk, e2, rep_subst_imgUA_gen_lunit,
    rep_subst_imgUA_gen_cross, rep_subst_imgUA_gen_counit, rep_subst_imgUA_gen_dot,
    LinearMap.add_apply, LinearMap.sum_apply, Module.End.mul_apply, List.reverse_nil,
    List.reverse_cons, List.nil_append]
  rw [e1, map_neg, map_sum, neg_add_eq_zero]
  refine Finset.sum_congr rfl fun g _ => ?_
  have e3 := LinearMap.congr_fun (commute_P_ZcwBubble (α := α) (c := c)
    (R := fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y) lam [(1, i)] [] i g []
    [(1, i)] rfl).eq
  simp only [Module.End.mul_apply] at e3
  rw [P_Zdot_pow lam [] [] i [] _ rfl, P_Zdot_pow lam [] [] i [] _ rfl, e3, e3, P_P]

/-- The image of the left curl relation of Khovanov and Lauda, the twelfth family of
`KacMoody.extendedRel`, is a relation of `A`. -/
theorem A.subst_imgUA_leftCurl_mem_rel (lam : X) (i : I) :
    subst (imgUA k α h c)
        (gen k α lam [] (Gen.unit i) [(1, i)] * gen k α lam [(-1, i)] (Gen.cross i i) [] *
            gen k α lam [] (Gen.lcounit i) [(1, i)] -
          ∑ g ∈ Finset.range (h i (act α (1, i) lam) + 1).toNat,
            whisk k [] [(1, i)] (ccwBubble k α h c (act α (1, i) lam) i g) *
              gen k α lam [] (Gen.dot i) [] ^ ((h i (act α (1, i) lam) + 1).toNat - 1 - g)) ∈
      A.rel α h k Q lam [(1, i)] [(1, i)] := by
  refine A.subst_imgUA_mem_rel_of_P_rep (extendedRel_subset_cells h c lam _ _
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨i, rfl, rfl, rfl⟩))))))))))))) fun f => ?_
  have e1 := Zunit_Zcross_ZlcounitA (Q := Q) (c := c) lam [] i [] f
  simp only [wordAct_cons, wordAct_nil] at e1
  have e2 : ∀ g : ℕ, rep k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
      (fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y) lam
      (whisk k [] [(1, i)] (subst (imgUA k α h c) (ccwBubble k α h c (act α (1, i) lam) i g))) =
      ZccwBubble c lam [] i g [(1, i)] := fun g =>
    rep_whisk_subst_imgUA_ccwBubble k α c lam _ [] [(1, i)] i g rfl
  simp only [map_sub, map_mul, map_sum, map_pow, subst_whisk, e2, rep_subst_imgUA_gen_unit,
    rep_subst_imgUA_gen_cross, rep_subst_imgUA_gen_lcounit, rep_subst_imgUA_gen_dot,
    LinearMap.sub_apply, LinearMap.sum_apply, Module.End.mul_apply, List.reverse_nil,
    List.reverse_cons, List.nil_append]
  rw [e1, map_sum, sub_eq_zero]
  refine Finset.sum_congr rfl fun g _ => ?_
  have e3 := LinearMap.congr_fun (commute_P_ZccwBubble (α := α) (c := c)
    (R := fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y) lam [] [] i g [(1, i)]
    [(1, i)] rfl).eq
  simp only [Module.End.mul_apply] at e3
  rw [e3, e3, P_Zdot_pow lam [] [] i [] _ rfl, P_Zdot_pow lam [] [] i [] _ rfl, P_P]

end KacMoody
