/-
The leftward crossing of two strands of one colour in Rouquier's 2-category.
-/
import Canon.Lemmas.KacMoody.Brundan.LeftZigzagF

/-!
# The sideways crossing of one colour

In Rouquier's 2-category let `η'`, `ε'` be the images of the cup and the cap of the second
duality of the 2-category of Khovanov and Lauda (`KacMoody.ZlunitA`, `KacMoody.ZlcounitA`), for
a colour `i` with `Q_ii = 0`, `⟨h_i, α_i⟩ = 2` and bubble parameters that do not change along
`α_i`. The image `σ'_ii = (F E η') ; (F τ F) ; (ε' E F)` of the leftward crossing is then the
negative of the generator `ψ_ii` (`KacMoody.ZlunitA_Zcross_ZlcounitA_self`): over a weight `μ`
with `⟨h_i, μ⟩ ≥ 0` the pitchfork `KacMoody.ZlunitA_Zpsi` moves the crossing off the cup, over
a weight with `⟨h_i, μ⟩ ≤ 0` the pitchfork `KacMoody.Zpsi_ZlcounitA` moves it off the cap, and
in both cases the zigzag identity `KacMoody.ZlunitA_ZlcounitA'` removes what is left.

Hence the round trip from Rouquier's 2-category to that of Khovanov and Lauda and back fixes
`ψ_ii` up to the relations of Rouquier's 2-category
(`KacMoody.subst_imgUA_imgAU_psi_sub_mem_rel_self`).
-/

universe u v w

open PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {Q : I → I → MvPolynomial (Fin 2) k} {h : I → X →+ ℤ}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X (InvGen h)))}
  {c : X → I → kˣ}

/-- The image `(F_i E_i η'_i) ; (F_i τ_ii F_i) ; (ε'_i E_i F_i)` of the leftward crossing
`σ'_ii` of two strands of one colour is the negative of the generator `ψ_ii`. -/
theorem ZlunitA_Zcross_ZlcounitA_self [HasCoreRel α Q R] [HasInvRel α h R]
    (hQ₀ : ∀ i, Q i i = 0) {i : I} (hα : h i (α i) = 2)
    (hc : ∀ lam, c (lam + α i) i = c lam i) (a : X) (ur v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZlunitA c a ((1, i) :: (-1, i) :: ur) i v (Zcross a ((-1, i) :: ur) i i ((-1, i) :: v)
      (ZlcounitA c a ur i ((1, i) :: (-1, i) :: v) f)) = -(Zpsi a ur i i v f) := by
  by_cases hd : 0 ≤ h i (wordAct (act α) v a)
  · have e := ZlunitA_Zpsi hQ₀ hα hc a ((-1, i) :: ur) v hd
      (ZlcounitA c a ur i ((1, i) :: (-1, i) :: v) f)
    rw [← sw_lcounit_psi_0, ZlunitA_ZlcounitA' hQ₀ hα hc a ur ((1, i) :: v),
      P_Zpsi a _ _ _ _ _ _ rfl] at e
    rw [e, neg_neg]
  · have hd' : h i (wordAct (act α) ((1, i) :: (-1, i) :: v) a) ≤ 0 := by
      rw [coroot_wordAct_cons_E_cons_F hα]
      exact (not_le.1 hd).le
    have e := Zpsi_ZlcounitA hQ₀ hα hc a ur ((-1, i) :: v) hd' f
    rw [← neg_eq_iff_eq_neg] at e
    rw [← e, map_neg, ← sw_psi_lunit_0, ZlunitA_ZlcounitA' hQ₀ hα hc a ((1, i) :: ur) v,
      Zpsi_P a _ _ _ _ _ _ (by simp)]

/-- The round trip from Rouquier's 2-category to that of Khovanov and Lauda and back fixes the
generator `ψ_ii` up to the relations of Rouquier's 2-category. -/
theorem subst_imgUA_imgAU_psi_sub_mem_rel_self (hQ₀ : ∀ i, Q i i = 0) {i : I}
    (hα : h i (α i) = 2) (c : X → I → kˣ) (hc : ∀ lam, c (lam + α i) i = c lam i) (lam : X) :
    subst (imgUA k α h c) (imgAU k α h c (Gen.extra (Sum.inl (i, i, lam)))) -
      FreeAlgebra.ι k (([] : List (Letter I)), Gen.extra (Sum.inl (i, i, lam)),
        ([] : List (Letter I))) ∈
      A.rel α h k Q lam [(-1, i), (1, i)] [(1, i), (-1, i)] := by
  have key : subst (imgUA k α h c) (-sigma' k α lam i i) - psi k h lam i i ∈
      A.rel α h k Q lam [(-1, i), (1, i)] [(1, i), (-1, i)] := by
    refine A.mem_rel_of_P_rep (sub_mem (subst_mem_cells (imgUA_mem_cells k α h c)
      (neg_mem (sigma'_mem_cells lam i i))) (psi_mem_cells h lam i i)) fun f => ?_
    have e1 := rep_whisk_psi (R := fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y)
      k α lam lam [] [] i i rfl
    rw [whisk_nil] at e1
    rw [map_sub, e1, map_neg, map_neg, sigma', map_mul, map_mul, map_mul, map_mul,
      rep_subst_imgUA_gen_lunit, rep_subst_imgUA_gen_cross, rep_subst_imgUA_gen_lcounit]
    simp only [LinearMap.sub_apply, LinearMap.neg_apply, Module.End.mul_apply,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    rw [ZlunitA_Zcross_ZlcounitA_self hQ₀ hα hc lam [] [], neg_neg, sub_self, map_zero]
  rw [imgAU_psi_self]
  exact key

end KacMoody
