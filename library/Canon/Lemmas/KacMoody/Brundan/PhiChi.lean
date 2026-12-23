/-
The generators `φ` and `χ` of Rouquier's 2-category in terms of the cups, caps and fake bubbles
of Khovanov and Lauda.
-/
import Canon.Lemmas.KacMoody.Brundan.FakeBubbles
import Canon.Lemmas.KacMoody.Brundan.RhoTest
import Canon.Lemmas.KacMoody.Brundan.Pitchfork

/-!
# The further generators `φ_n`, `χ_n` are images

In Rouquier's 2-category, over a weight `μ` with `⟨h_i, μ⟩ = N > 0`, the generator `φ_n` is
the sum over `f < N - n` of a fake counterclockwise bubble of degree `f`, the cup `η'` and
`N - 1 - n - f` dots (`KacMoody.sum_ZccwBubble_ZlunitA_Zdot`); over a weight with
`⟨h_i, μ⟩ = -N < 0`, the generator `χ_n` is the sum over `g < N - n` of `N - 1 - n - g` dots,
the cap `ε'` and a fake clockwise bubble of degree `g`
(`KacMoody.sum_Zdot_ZlcounitA_ZcwBubble`). Both are proved by testing against the inverted
maps (`KacMoody.eq_of_Zsigma_of_Zcounit`, `KacMoody.eq_of_Zsigma_of_Zunit`).

Consequently the composite of the substitutions `KacMoody.imgAU` and `KacMoody.imgUA` fixes
the generators `φ_n` and `χ_n` up to the relations of `KacMoody.A`
(`KacMoody.A.subst_imgUA_imgAU_phi_sub_mem_rel`, `KacMoody.A.subst_imgUA_imgAU_chi_sub_mem_rel`).
-/

universe u v w

open PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {c : X → I → kˣ} {Q : I → I → MvPolynomial (Fin 2) k}

section Operators

variable {R : X → List (Letter I) → List (Letter I) → Set
    (PreCell k (Letter I) (Gen I X (InvGen h)))}

/-- Over a weight with `⟨h_i, μ⟩ = N > 0`, the cup `η'` followed by `m < N` dots and the
sideways crossing is zero. -/
theorem ZlunitA_Zdot_Zsigma [HasCoreRel α Q R] [HasInvRel α h R] (a : X) (ur : List (Letter I))
    (i : I) (v : List (Letter I)) {m : ℕ} (hm : m < (h i (wordAct (act α) v a)).toNat)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZlunitA c a ur i v ((Zdot a ur i ((-1, i) :: v) ^ m) (Zsigma a ur i i v f)) = 0 := by
  rw [ZlunitA_of_pos a ur i v (by omega), Zdots_Zsigma, map_sub, Zphi_Zsigma, zero_sub, map_sum,
    Finset.sum_eq_zero, neg_zero, smul_zero]
  intro s hs
  have hs' := Finset.mem_range.1 hs
  rw [Zphi_Zdot_Zcounit_of_ne a ur i v (by omega) (by omega)]

/-- Over a weight with `⟨h_i, μ⟩ = -N < 0`, the sideways crossing followed by `m < N` dots and
the cap `ε'` is zero. -/
theorem Zsigma_Zdot_ZlcounitA [HasCoreRel α Q R] [HasInvRel α h R] (a : X)
    (ur : List (Letter I)) (i : I) (v : List (Letter I)) {m : ℕ}
    (hm : m < (-h i (wordAct (act α) v a)).toNat)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zsigma a ur i i v ((Zdot a ((-1, i) :: ur) i v ^ m) (ZlcounitA c a ur i v f)) = 0 := by
  have e := Zdots_Zsigma (Q := Q) a ur i v m (ZlcounitA c a ur i v f)
  rw [sub_eq_iff_eq_add.1 e.symm, ZlcounitA_of_neg a ur i v (by omega), map_smul, Zsigma_Zchi,
    smul_zero, map_zero, zero_add]
  refine Finset.sum_eq_zero fun s hs => ?_
  have hs' := Finset.mem_range.1 hs
  rw [map_smul, map_smul, Zunit_Zdot_Zchi_of_ne a ur i v (by omega) (by omega), smul_zero,
    map_zero, map_zero]

/-- Over a weight `μ` with `⟨h_i, μ⟩ = N > 0`, the generator `φ_n` is the sum over `f < N - n`
of the fake counterclockwise bubble of degree `f`, the cup `η'` and `N - 1 - n - f` dots. -/
theorem sum_ZccwBubble_ZlunitA_Zdot [HasCoreRel α Q R] [HasInvRel α h R] (a : X)
    (ur : List (Letter I)) (i : I) (v : List (Letter I)) {n : ℕ}
    (hn : n < (h i (wordAct (act α) v a)).toNat)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ∑ f' ∈ Finset.range ((h i (wordAct (act α) v a)).toNat - n),
        ZccwBubble c a ur i f' v (ZlunitA c a ur i v
          ((Zdot a ur i ((-1, i) :: v) ^ ((h i (wordAct (act α) v a)).toNat - 1 - n - f')) f)) =
      Zphi a ur i n v f := by
  let G : Module.End k (Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
      (Gen.cod (invCod h)) R a) :=
    ∑ f' ∈ Finset.range ((h i (wordAct (act α) v a)).toNat - n),
      ZccwBubble c a ur i f' v * ZlunitA c a ur i v *
        Zdot a ur i ((-1, i) :: v) ^ ((h i (wordAct (act α) v a)).toNat - 1 - n - f')
  have hG : ∀ g, G (P a ur ((1, i) :: (-1, i) :: v) g) = G g := fun g => by
    simp only [G, LinearMap.sum_apply, Module.End.mul_apply]
    refine Finset.sum_congr rfl fun f' _ => ?_
    rw [← P_Zdot_pow a ur ur i ((-1, i) :: v) _ rfl, ZlunitA_P a ur ur i v _ rfl]
  have h1 : ∀ g, G (Zsigma a ur i i v g) = Zphi a ur i n v (Zsigma a ur i i v g) := fun g => by
    simp only [G, LinearMap.sum_apply, Module.End.mul_apply]
    rw [Zphi_Zsigma]
    refine Finset.sum_eq_zero fun f' hf' => ?_
    have hf'' := Finset.mem_range.1 hf'
    rw [ZlunitA_Zdot_Zsigma (Q := Q) a ur i v (by omega), map_zero]
  have h2 : ∀ m, m < (h i (wordAct (act α) v a)).toNat → ∀ g,
      G ((Zdot a ur i ((-1, i) :: v) ^ m) (Zcounit a ur i v g)) =
        Zphi a ur i n v ((Zdot a ur i ((-1, i) :: v) ^ m) (Zcounit a ur i v g)) := fun m hm g => by
    have e : G ((Zdot a ur i ((-1, i) :: v) ^ m) (Zcounit a ur i v g)) =
        (∑ f' ∈ Finset.range ((h i (wordAct (act α) v a)).toNat - n),
          ZccwBubble c a ur i f' v *
            ZbubbleCW c a ur i ((h i (wordAct (act α) v a)).toNat - 1 - n - f' + m) v :
          Module.End k (Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
            (Gen.cod (invCod h)) R a)) g := by
      simp only [G, LinearMap.sum_apply, Module.End.mul_apply]
      refine Finset.sum_congr rfl fun f' _ => ?_
      rw [pow_apply_pow, ZbubbleCW_apply]
    rw [e, sum_ZccwBubble_mul_ZbubbleCW a ur i v hn hm]
    by_cases hnm : n = m
    · subst hnm
      rw [if_pos rfl, Zphi_Zdot_Zcounit a ur i v hn]
    · rw [if_neg hnm, Zphi_Zdot_Zcounit_of_ne a ur i v hm (Ne.symm hnm)]
      rfl
  have key := eq_of_Zsigma_of_Zcounit a ur i v G (Zphi a ur i n v) hG
    (fun g => Zphi_P a ur ur i n v _ rfl g) h1 h2 f
  simpa only [G, LinearMap.sum_apply, Module.End.mul_apply] using key

/-- Over a weight `μ` with `⟨h_i, μ⟩ = -N < 0`, the generator `χ_n` is the sum over
`g < N - n` of `N - 1 - n - g` dots, the cap `ε'` and the fake clockwise bubble of
degree `g`. -/
theorem sum_Zdot_ZlcounitA_ZcwBubble [HasCoreRel α Q R] [HasInvRel α h R] (a : X)
    (ur : List (Letter I)) (i : I) (v : List (Letter I)) {n : ℕ}
    (hn : n < (-h i (wordAct (act α) v a)).toNat)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ∑ g ∈ Finset.range ((-h i (wordAct (act α) v a)).toNat - n),
        (Zdot a ((-1, i) :: ur) i v ^ ((-h i (wordAct (act α) v a)).toNat - 1 - n - g))
          (ZlcounitA c a ur i v (ZcwBubble c a ur i g v f)) =
      Zchi a ur i n v f := by
  let G : Module.End k (Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
      (Gen.cod (invCod h)) R a) :=
    ∑ g ∈ Finset.range ((-h i (wordAct (act α) v a)).toNat - n),
      Zdot a ((-1, i) :: ur) i v ^ ((-h i (wordAct (act α) v a)).toNat - 1 - n - g) *
        ZlcounitA c a ur i v * ZcwBubble c a ur i g v
  have hG : ∀ f', P a ur ((-1, i) :: (1, i) :: v) (G f') = G f' := fun f' => by
    simp only [G, LinearMap.sum_apply, Module.End.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [P_Zdot_pow a ((-1, i) :: ur) ur i v _ (by simp), P_ZlcounitA a ur ur i v _ rfl]
  have h1 : ∀ f', Zsigma a ur i i v (G f') = Zsigma a ur i i v (Zchi a ur i n v f') := fun f' => by
    simp only [G, LinearMap.sum_apply, Module.End.mul_apply, map_sum]
    rw [Zsigma_Zchi]
    refine Finset.sum_eq_zero fun g hg => ?_
    have hg' := Finset.mem_range.1 hg
    rw [Zsigma_Zdot_ZlcounitA (Q := Q) a ur i v (by omega)]
  have h2 : ∀ m, m < (-h i (wordAct (act α) v a)).toNat → ∀ f',
      Zunit a ur i v ((Zdot a ((-1, i) :: ur) i v ^ m) (G f')) =
        Zunit a ur i v ((Zdot a ((-1, i) :: ur) i v ^ m) (Zchi a ur i n v f')) := fun m hm f' => by
    have e : Zunit a ur i v ((Zdot a ((-1, i) :: ur) i v ^ m) (G f')) =
        (∑ g ∈ Finset.range ((-h i (wordAct (act α) v a)).toNat - n),
          ZbubbleCCW c a ur i ((-h i (wordAct (act α) v a)).toNat - 1 - n - g + m) v *
            ZcwBubble c a ur i g v :
          Module.End k (Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
            (Gen.cod (invCod h)) R a)) f' := by
      simp only [G, LinearMap.sum_apply, Module.End.mul_apply, map_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [pow_apply_pow, ZbubbleCCW_apply, add_comm m]
    rw [e, sum_ZbubbleCCW_mul_ZcwBubble a ur i v hn hm]
    by_cases hnm : n = m
    · subst hnm
      rw [if_pos rfl, Zunit_Zdot_Zchi a ur i v hn]
    · rw [if_neg hnm, Zunit_Zdot_Zchi_of_ne a ur i v hm (Ne.symm hnm)]
      rfl
  have key := eq_of_Zsigma_of_Zunit a ur i v G (Zchi a ur i n v) hG
    (fun f' => P_Zchi a ur ur i n v _ rfl f') h1 h2 f
  simpa only [G, LinearMap.sum_apply, Module.End.mul_apply] using key

end Operators

variable (k α h c Q)

/-- The composite of the substitutions along `imgAU` and `imgUA` fixes the generator
`φ_{i,λ,n}` up to the relations of `A`. -/
theorem A.subst_imgUA_imgAU_phi_sub_mem_rel (lam : X) (i : I) (n : Fin (h i lam).toNat) :
    subst (imgUA k α h c) (imgAU k α h c (Gen.extra (Sum.inr (Sum.inl ⟨(i, lam), n⟩)))) -
        phi k h lam i n ∈ A.rel α h k Q lam [] [(1, i), (-1, i)] := by
  have hm : imgAU k α h c (Gen.extra (Sum.inr (Sum.inl ⟨(i, lam), n⟩))) ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam []
        [(1, i), (-1, i)] :=
    imgAU_mem_cells k α h c (Gen.extra (Sum.inr (Sum.inl ⟨(i, lam), n⟩)))
  have hm' := subst_mem_cells (imgUA_mem_cells k α h c) hm
  refine A.mem_rel_of_P_rep (sub_mem hm' (phi_mem_cells h lam i n)) fun f => ?_
  have e1 := sum_ZccwBubble_ZlunitA_Zdot (Q := Q) (c := c) lam [] i [] n.2 f
  simp only [wordAct_nil] at e1
  have e2 := rep_whisk_phi (R := fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y)
    k α lam lam [] [] i n rfl
  rw [whisk_nil, List.reverse_nil] at e2
  rw [map_sub, LinearMap.sub_apply, e2, imgAU_phi, map_sum, map_sum, LinearMap.sum_apply]
  simp only [map_mul, map_pow, rep_subst_imgUA_ccwBubble, rep_subst_imgUA_gen_lunit,
    rep_subst_imgUA_gen_dot, Module.End.mul_apply, List.reverse_nil]
  rw [← e1, sub_self, map_zero]

/-- The composite of the substitutions along `imgAU` and `imgUA` fixes the generator
`χ_{i,λ,n}` up to the relations of `A`. -/
theorem A.subst_imgUA_imgAU_chi_sub_mem_rel (lam : X) (i : I) (n : Fin (-h i lam).toNat) :
    subst (imgUA k α h c) (imgAU k α h c (Gen.extra (Sum.inr (Sum.inr ⟨(i, lam), n⟩)))) -
        chi k h lam i n ∈ A.rel α h k Q lam [(-1, i), (1, i)] [] := by
  have hm : imgAU k α h c (Gen.extra (Sum.inr (Sum.inr ⟨(i, lam), n⟩))) ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
        [(-1, i), (1, i)] [] :=
    imgAU_mem_cells k α h c (Gen.extra (Sum.inr (Sum.inr ⟨(i, lam), n⟩)))
  have hm' := subst_mem_cells (imgUA_mem_cells k α h c) hm
  refine A.mem_rel_of_P_rep (sub_mem hm' (chi_mem_cells h lam i n)) fun f => ?_
  have e1 := sum_Zdot_ZlcounitA_ZcwBubble (Q := Q) (c := c) lam [] i [] n.2 f
  simp only [wordAct_nil] at e1
  have e2 := rep_whisk_chi (R := fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y)
    k α lam lam [] [] i n rfl
  rw [whisk_nil, List.reverse_nil] at e2
  rw [map_sub, LinearMap.sub_apply, e2, imgAU_chi, map_sum, map_sum, LinearMap.sum_apply]
  simp only [map_mul, map_pow, rep_subst_imgUA_cwBubble, rep_subst_imgUA_gen_lcounit,
    rep_subst_imgUA_gen_dot, Module.End.mul_apply, List.reverse_nil, List.reverse_cons,
    List.nil_append]
  rw [← e1, sub_self, map_zero]

end KacMoody
