/-
The bubble relations and the first duality of Khovanov and Lauda hold in Rouquier's 2-category.
-/
import Canon.Lemmas.KacMoody.Brundan.CalcLeft

/-!
# Bubbles of the second duality in Rouquier's 2-category

The images in Rouquier's 2-category `KacMoody.A` of the bubbles of the 2-category of Khovanov
and Lauda satisfy the bubble relations: a clockwise bubble `η' ; x^m ; ε` in a region `μ`
vanishes for `m < ⟨h_i, μ⟩ - 1` and is the scalar `c μ i` for `m = ⟨h_i, μ⟩ - 1`
(`KacMoody.ZlunitA_Zdot_Zcounit_of_lt`, `KacMoody.ZlunitA_Zdot_Zcounit_of_eq`), and
symmetrically for the counterclockwise bubbles `η ; x^m ; ε'`
(`KacMoody.Zunit_Zdot_ZlcounitA_of_lt`, `KacMoody.Zunit_Zdot_ZlcounitA_of_eq`). These are
the fifth to eighth families of `KacMoody.extendedRel`. The first duality is one of the common
relations.
-/

universe u v w

open PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}

/-- A span of diagrams of `U` from `x` to `y` whose image has an operator vanishing on the
entries at `x` is sent to a relation of `A`. -/
theorem A.subst_imgUA_mem_rel_of_P_rep {lam : X} {x y : List (Letter I)}
    {ρ : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hρ : ρ ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam x y)
    (hf : ∀ f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
        (fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y) lam,
      P lam [] x (rep k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
        (fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y) lam
        (subst (imgUA k α h c) ρ) f) = 0) :
    subst (imgUA k α h c) ρ ∈ A.rel α h k Q lam x y :=
  A.mem_rel_of_P_rep (subst_mem_cells (imgUA_mem_cells k α h c) hρ) hf

section Operators

variable {R : X → List (Letter I) → List (Letter I) → Set
    (PreCell k (Letter I) (Gen I X (InvGen h)))}

/-- A clockwise bubble `η' ; x^m ; ε` with `m < ⟨h_i, μ⟩ - 1` dots vanishes. -/
theorem ZlunitA_Zdot_Zcounit_of_lt [HasInvRel α h R] (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I)) {m : ℕ} (hm : (m : ℤ) < h i (wordAct (act α) v a) - 1)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZlunitA c a ur i v ((Zdot a ur i ((-1, i) :: v) ^ m) (Zcounit a ur i v f)) = 0 := by
  rw [ZlunitA_of_pos a ur i v (by omega),
    Zphi_Zdot_Zcounit_of_ne a ur i v (by omega) (by omega), smul_zero]

/-- A clockwise bubble `η' ; x^m ; ε` with `m = ⟨h_i, μ⟩ - 1` dots is the scalar `c μ i`. -/
theorem ZlunitA_Zdot_Zcounit_of_eq [HasInvRel α h R] (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I)) {m : ℕ} (hm : (m : ℤ) = h i (wordAct (act α) v a) - 1)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZlunitA c a ur i v ((Zdot a ur i ((-1, i) :: v) ^ m) (Zcounit a ur i v f)) =
      (c (wordAct (act α) v a) i : k) • P a ur v f := by
  have e : (h i (wordAct (act α) v a)).toNat - 1 = m := by omega
  rw [ZlunitA_of_pos a ur i v (by omega), e, Zphi_Zdot_Zcounit a ur i v (by omega)]

/-- A counterclockwise bubble `η ; x^m ; ε'` with `m < -⟨h_i, μ⟩ - 1` dots vanishes. -/
theorem Zunit_Zdot_ZlcounitA_of_lt [HasInvRel α h R] (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I)) {m : ℕ} (hm : (m : ℤ) < -h i (wordAct (act α) v a) - 1)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zunit a ur i v ((Zdot a ((-1, i) :: ur) i v ^ m) (ZlcounitA c a ur i v f)) = 0 := by
  rw [ZlcounitA_of_neg a ur i v (by omega), map_smul, map_smul,
    Zunit_Zdot_Zchi_of_ne a ur i v (by omega) (by omega), smul_zero]

/-- A counterclockwise bubble `η ; x^m ; ε'` with `m = -⟨h_i, μ⟩ - 1` dots is the inverse of
the scalar `c μ i`. -/
theorem Zunit_Zdot_ZlcounitA_of_eq [HasInvRel α h R] (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I)) {m : ℕ} (hm : (m : ℤ) = -h i (wordAct (act α) v a) - 1)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    Zunit a ur i v ((Zdot a ((-1, i) :: ur) i v ^ m) (ZlcounitA c a ur i v f)) =
      (((c (wordAct (act α) v a) i)⁻¹ : kˣ) : k) • P a ur v f := by
  have e : (-h i (wordAct (act α) v a)).toNat - 1 = m := by omega
  rw [ZlcounitA_of_neg a ur i v (by omega), map_smul, map_smul, e,
    Zunit_Zdot_Zchi a ur i v (by omega)]

end Operators

variable (Q)

/-- The image of a clockwise bubble with `m < ⟨h_i, λ⟩ - 1` dots is a relation of `A`. -/
theorem subst_imgUA_bubbleCW_mem_rel_of_lt (lam : X) (i : I) {m : ℕ}
    (hm : (m : ℤ) < h i lam - 1) :
    subst (imgUA k α h c) (bubbleCW k α lam i m) ∈ A.rel α h k Q lam [] [] := by
  refine A.subst_imgUA_mem_rel_of_P_rep (bubbleCW_mem_cells lam i m) fun f => ?_
  simp only [bubbleCW, map_mul, map_pow, rep_subst_imgUA_gen_lunit, rep_subst_imgUA_gen_dot,
    rep_subst_imgUA_gen_counit, Module.End.mul_apply, List.reverse_nil]
  rw [ZlunitA_Zdot_Zcounit_of_lt lam [] i [] hm, map_zero]

/-- The image of the clockwise bubble with `⟨h_i, λ⟩ - 1` dots is `c lam i` up to a relation
of `A`. -/
theorem subst_imgUA_bubbleCW_sub_mem_rel (lam : X) (i : I) {m : ℕ}
    (hm : (m : ℤ) = h i lam - 1) :
    subst (imgUA k α h c) (bubbleCW k α lam i m - algebraMap k _ (c lam i : k)) ∈
      A.rel α h k Q lam [] [] := by
  refine A.subst_imgUA_mem_rel_of_P_rep
    (sub_mem (bubbleCW_mem_cells lam i m) (algebraMap_mem_cells _ _ _)) fun f => ?_
  simp only [bubbleCW, map_sub, map_mul, map_pow, AlgHom.commutes, rep_subst_imgUA_gen_lunit,
    rep_subst_imgUA_gen_dot, rep_subst_imgUA_gen_counit, LinearMap.sub_apply,
    Module.End.mul_apply, List.reverse_nil]
  rw [ZlunitA_Zdot_Zcounit_of_eq lam [] i [] hm, Algebra.algebraMap_eq_smul_one,
    LinearMap.smul_apply, Module.End.one_apply, map_smul, map_smul, P_P]
  exact sub_self _

/-- The image of a counterclockwise bubble with `m < -⟨h_i, λ⟩ - 1` dots is a relation of
`A`. -/
theorem subst_imgUA_bubbleCCW_mem_rel_of_lt (lam : X) (i : I) {m : ℕ}
    (hm : (m : ℤ) < -h i lam - 1) :
    subst (imgUA k α h c) (bubbleCCW k α lam i m) ∈ A.rel α h k Q lam [] [] := by
  refine A.subst_imgUA_mem_rel_of_P_rep (bubbleCCW_mem_cells lam i m) fun f => ?_
  simp only [bubbleCCW, map_mul, map_pow, rep_subst_imgUA_gen_lcounit, rep_subst_imgUA_gen_dot,
    rep_subst_imgUA_gen_unit, Module.End.mul_apply, List.reverse_nil, List.reverse_cons,
    List.nil_append]
  rw [Zunit_Zdot_ZlcounitA_of_lt lam [] i [] hm, map_zero]

/-- The image of the counterclockwise bubble with `-⟨h_i, λ⟩ - 1` dots is the inverse of
`c lam i` up to a relation of `A`. -/
theorem subst_imgUA_bubbleCCW_sub_mem_rel (lam : X) (i : I) {m : ℕ}
    (hm : (m : ℤ) = -h i lam - 1) :
    subst (imgUA k α h c)
        (bubbleCCW k α lam i m - algebraMap k _ (((c lam i)⁻¹ : kˣ) : k)) ∈
      A.rel α h k Q lam [] [] := by
  refine A.subst_imgUA_mem_rel_of_P_rep
    (sub_mem (bubbleCCW_mem_cells lam i m) (algebraMap_mem_cells _ _ _)) fun f => ?_
  simp only [bubbleCCW, map_sub, map_mul, map_pow, AlgHom.commutes, rep_subst_imgUA_gen_lcounit,
    rep_subst_imgUA_gen_dot, rep_subst_imgUA_gen_unit, LinearMap.sub_apply,
    Module.End.mul_apply, List.reverse_nil, List.reverse_cons, List.nil_append]
  rw [Zunit_Zdot_ZlcounitA_of_eq lam [] i [] hm, Algebra.algebraMap_eq_smul_one,
    LinearMap.smul_apply, Module.End.one_apply, map_smul, map_smul, P_P]
  exact sub_self _

end KacMoody
