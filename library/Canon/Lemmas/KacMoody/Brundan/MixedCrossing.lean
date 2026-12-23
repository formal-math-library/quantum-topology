/-
The leftward crossing of two colours in Rouquier's 2-category is the inverse of the rightward
crossing.
-/
import Canon.Lemmas.KacMoody.Brundan.MixedPitchfork
import Canon.Lemmas.KacMoody.Brundan.CalcLeftSwap

/-!
# The sideways crossings of two different colours

Let `i ≠ j`. The image in Rouquier's 2-category `A` of the cup `η'_j` of the second duality of
the 2-category of Khovanov and Lauda slides through a strand `E_i` on its left
(`KacMoody.ZlunitA_Zcross_Zsigma`): `(E_i η'_j) ; (τ_ij F_j) ; (E_j σ_ij) = η'_j E_i`. This is
the one statement made by the three cases of `Canon.Lemmas.KacMoody.Brundan.MixedPitchfork`,
thanks to the compatibility `c (μ + α_i) j = t_ji c μ j` of the bubble parameters.

Hence the image `σ'_ij = (F_j E_i η'_j) ; (F_j τ_ij F_j) ; (ε'_j E_i F_j)` of the leftward
crossing satisfies `σ'_ij ; σ_ij = (F_j η'_j E_i) ; (ε'_j F_j E_i)`, which is the identity as
soon as the zigzag identity `(F_j η'_j) ; (ε'_j F_j) = 1` holds in front of `E_i`
(`KacMoody.ZlunitA_Zcross_ZlcounitA_Zsigma`). As `σ_ij` is invertible with inverse `ψ_ij`, the
image of `σ'_ij` is the generator `ψ_ij` (`KacMoody.ZlunitA_Zcross_ZlcounitA_of_ne`), that is,
the round trip from `A` to `U` and back fixes `ψ_ij` up to the relations of `A`
(`KacMoody.subst_imgUA_imgAU_psi_sub_mem_rel_of_ne`).
-/

universe u v w

open PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X (InvGen h)))}
  {Q : I → I → MvPolynomial (Fin 2) k} (C : QuantumGroup.CartanDatum I)

/-- The mixed pitchfork for the cup of the second duality: for `i ≠ j`, the image of `η'_j`
slides through a strand `E_i` on its left,
`(E_i η'_{j,μ}) ; (τ_ij F_j) ; (E_j σ_ij) = η'_{j,μ+α_i} E_i`. -/
theorem ZlunitA_Zcross_Zsigma [HasCoreRel α Q R] [HasInvRel α h R]
    (hα : ∀ i j, h i (α j) = C.cartan i j)
    (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
    (hQ : ∀ i j, i ≠ j →
      MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j] (Q i j)
        (-(2 * C.pairing i j)))
    (t : I → I → kˣ)
    (ht : ∀ i j, i ≠ j →
      MvPolynomial.coeff (Finsupp.single (0 : Fin 2) (-C.cartan i j).toNat) (Q i j) = (t i j : k))
    (c : X → I → kˣ) (hc : ∀ lam i j, i ≠ j → c (lam + α j) i = t i j * c lam i)
    (a : X) (ur : List (Letter I)) {i j : I} (hij : i ≠ j) (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZlunitA c a ((1, i) :: ur) j v
        (Zcross a ur i j ((-1, j) :: v) (Zsigma a ((1, j) :: ur) i j v f)) =
      ZlunitA c a ur j ((1, i) :: v) f := by
  have hμ : wordAct (act α) ((1, i) :: v) a = wordAct (act α) v a + α i := by
    rw [wordAct_cons, act_one]
  have hD : h j (wordAct (act α) ((1, i) :: v) a) =
      h j (wordAct (act α) v a) + C.cartan j i := by
    rw [hμ, map_add, hα]
  have hneg := C.cartan_nonpos j i hij.symm
  have hcc : (c (wordAct (act α) ((1, i) :: v) a) j : k) =
      (t j i : k) * (c (wordAct (act α) v a) j : k) := by
    rw [hμ, hc _ _ _ hij.symm, Units.val_mul]
  by_cases hd : 0 < h j (wordAct (act α) v a)
  · by_cases hd' : 0 < h j (wordAct (act α) ((1, i) :: v) a)
    · rw [ZlunitA_of_pos _ _ _ _ hd, ZlunitA_of_pos _ _ _ _ hd',
        Zphi_Zcross_Zsigma_of_pos C hα hQsymm hQ t ht a ur hij v hd' f, hcc, smul_smul, mul_comm]
    · rw [ZlunitA_of_pos _ _ _ _ hd, ZlunitA_of_nonpos _ _ _ _ (not_lt.1 hd'),
        Zphi_Zcross_Zsigma_of_nonpos C hα hQ t ht a ur hij v hd (not_lt.1 hd') f, hcc, smul_neg,
        smul_smul, mul_comm]
  · have hd' : h j (wordAct (act α) ((1, i) :: v) a) ≤ 0 := by
      rw [hD]
      linarith [not_lt.1 hd]
    rw [ZlunitA_of_nonpos _ _ _ _ (not_lt.1 hd), ZlunitA_of_nonpos _ _ _ _ hd',
      Zunit_Zdots_Zpsi_Zcross_Zsigma C hα hQsymm hQ t ht a ur hij v (not_lt.1 hd) f, hcc, smul_smul,
      mul_comm]

/-- For `i ≠ j`, the image `(F_j E_i η'_j) ; (F_j τ_ij F_j) ; (ε'_j E_i F_j)` of the leftward
crossing `σ'_ij` followed by the rightward crossing `σ_ij` is the identity of `F_j E_i`, when
the zigzag identity `(F_j η'_j) ; (ε'_j F_j) = 1` holds in front of `E_i`. -/
theorem ZlunitA_Zcross_ZlcounitA_Zsigma [HasCoreRel α Q R] [HasInvRel α h R]
    (hα : ∀ i j, h i (α j) = C.cartan i j)
    (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
    (hQ : ∀ i j, i ≠ j →
      MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j] (Q i j)
        (-(2 * C.pairing i j)))
    (t : I → I → kˣ)
    (ht : ∀ i j, i ≠ j →
      MvPolynomial.coeff (Finsupp.single (0 : Fin 2) (-C.cartan i j).toNat) (Q i j) = (t i j : k))
    (c : X → I → kˣ) (hc : ∀ lam i j, i ≠ j → c (lam + α j) i = t i j * c lam i)
    (a : X) (ur : List (Letter I)) {i j : I} (hij : i ≠ j) (v : List (Letter I))
    (hZ : ∀ f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a,
      ZlunitA c a ((-1, j) :: ur) j ((1, i) :: v)
        (ZlcounitA c a ur j ((-1, j) :: (1, i) :: v) f) = P a ur ((-1, j) :: (1, i) :: v) f)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZlunitA c a ((1, i) :: (-1, j) :: ur) j v (Zcross a ((-1, j) :: ur) i j ((-1, j) :: v)
      (ZlcounitA c a ur j ((1, i) :: (-1, j) :: v) (Zsigma a ur i j v f))) =
        P a ur ((-1, j) :: (1, i) :: v) f := by
  rw [sw_lcounit_sigma_0,
    ZlunitA_Zcross_Zsigma C hα hQsymm hQ t ht c hc a ((-1, j) :: ur) hij v, hZ]

/-- For `i ≠ j`, the image `(F_j E_i η'_j) ; (F_j τ_ij F_j) ; (ε'_j E_i F_j)` of the leftward
crossing `σ'_ij` is the generator `ψ_ij`, when the zigzag identity
`(F_j η'_j) ; (ε'_j F_j) = 1` holds in front of `E_i`. -/
theorem ZlunitA_Zcross_ZlcounitA_of_ne [HasCoreRel α Q R] [HasInvRel α h R]
    (hα : ∀ i j, h i (α j) = C.cartan i j)
    (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
    (hQ : ∀ i j, i ≠ j →
      MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j] (Q i j)
        (-(2 * C.pairing i j)))
    (t : I → I → kˣ)
    (ht : ∀ i j, i ≠ j →
      MvPolynomial.coeff (Finsupp.single (0 : Fin 2) (-C.cartan i j).toNat) (Q i j) = (t i j : k))
    (c : X → I → kˣ) (hc : ∀ lam i j, i ≠ j → c (lam + α j) i = t i j * c lam i)
    (a : X) (ur : List (Letter I)) {i j : I} (hij : i ≠ j) (v : List (Letter I))
    (hZ : ∀ f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a,
      ZlunitA c a ((-1, j) :: ur) j ((1, i) :: v)
        (ZlcounitA c a ur j ((-1, j) :: (1, i) :: v) f) = P a ur ((-1, j) :: (1, i) :: v) f)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZlunitA c a ((1, i) :: (-1, j) :: ur) j v (Zcross a ((-1, j) :: ur) i j ((-1, j) :: v)
      (ZlcounitA c a ur j ((1, i) :: (-1, j) :: v) f)) = Zpsi a ur i j v f := by
  rw [← ZlcounitA_P a ur ur j ((1, i) :: (-1, j) :: v) ((1, i) :: (-1, j) :: v) rfl f,
    ← Zsigma_Zpsi_of_ne a ur hij v f,
    ZlunitA_Zcross_ZlcounitA_Zsigma C hα hQsymm hQ t ht c hc a ur hij v hZ,
    P_Zpsi a _ _ _ _ _ _ rfl]

/-- For `i ≠ j`, the round trip from Rouquier's 2-category to that of Khovanov and Lauda and
back fixes the generator `ψ_ij` up to the relations of Rouquier's 2-category, when the zigzag
identity `(F_j η'_j) ; (ε'_j F_j) = 1` holds in front of `E_i 1_λ`. -/
theorem subst_imgUA_imgAU_psi_sub_mem_rel_of_ne
    (hα : ∀ i j, h i (α j) = C.cartan i j)
    (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
    (hQ : ∀ i j, i ≠ j →
      MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j] (Q i j)
        (-(2 * C.pairing i j)))
    (t : I → I → kˣ)
    (ht : ∀ i j, i ≠ j →
      MvPolynomial.coeff (Finsupp.single (0 : Fin 2) (-C.cartan i j).toNat) (Q i j) = (t i j : k))
    (c : X → I → kˣ) (hc : ∀ lam i j, c (lam + α j) i = t i j * c lam i)
    {i j : I} (hij : i ≠ j) (lam : X)
    (hZ : ∀ f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
        (fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y) lam,
      ZlunitA c lam [(-1, j)] j [(1, i)] (ZlcounitA c lam [] j [(-1, j), (1, i)] f) =
        P lam [] [(-1, j), (1, i)] f) :
    subst (imgUA k α h c) (imgAU k α h c (Gen.extra (Sum.inl (i, j, lam)))) -
      FreeAlgebra.ι k (([] : List (Letter I)), Gen.extra (Sum.inl (i, j, lam)),
        ([] : List (Letter I))) ∈
      A.rel α h k Q (invReg h (Sum.inl (i, j, lam))) (invDom h (Sum.inl (i, j, lam)))
        (invCod h (Sum.inl (i, j, lam))) := by
  have key : subst (imgUA k α h c) (sigma' k α lam i j) - psi k h lam i j ∈
      A.rel α h k Q lam [(-1, j), (1, i)] [(1, i), (-1, j)] := by
    refine A.mem_rel_of_P_rep (sub_mem (subst_mem_cells (imgUA_mem_cells k α h c)
      (sigma'_mem_cells lam i j)) (psi_mem_cells h lam i j)) fun f => ?_
    have e1 := rep_whisk_psi (R := fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y)
      k α lam lam [] [] i j rfl
    rw [whisk_nil] at e1
    rw [map_sub, e1, sigma', map_mul, map_mul, map_mul, map_mul, rep_subst_imgUA_gen_lunit,
      rep_subst_imgUA_gen_cross, rep_subst_imgUA_gen_lcounit]
    simp only [LinearMap.sub_apply, Module.End.mul_apply, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append]
    rw [ZlunitA_Zcross_ZlcounitA_of_ne C hα hQsymm hQ t ht c (fun lam i j _ => hc lam i j) lam []
      hij [] hZ, sub_self, map_zero]
  rw [imgAU_psi_of_ne hij]
  exact key

end KacMoody
