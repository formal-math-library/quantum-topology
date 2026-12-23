/-
The cyclicity of the crossing of Khovanov and Lauda holds in Rouquier's 2-category.
-/
import Canon.Lemmas.KacMoody.Brundan.DownPitchfork
import Canon.Lemmas.KacMoody.Brundan.MixedCrossing
import Canon.Lemmas.KacMoody.Brundan.Bubbles

/-!
# Cyclicity of the crossing

In the 2-category of Khovanov and Lauda the two mates of a crossing `τ_ij`, under the duality
`η, ε` and under the second duality `η', ε'`, are the same 2-morphism from `F_i F_j 1_λ` to
`F_j F_i 1_λ`. This file proves the image of this relation in Rouquier's 2-category `A`
(`KacMoody.subst_imgUA_cyclic_cross_mem_rel`).

The first mate is `τ'_ij` (`KacMoody.ZcrossF`). The second is
`(F_i F_j η'_i) ; (F_i σ'_ij F_i) ; (ε'_i F_j F_i)` with the leftward crossing `σ'_ij`, whose
image in `A` is the generator `ψ_ij` for `i ≠ j` and `-ψ_ii` for `i = j`.

For `i ≠ j`, the image of the cup `η'_i` slides through a strand `E_j` on its left
(`KacMoody.ZlunitA_Zcross_Zsigma`), hence, by rotation, through a strand `F_j` on its right:
`(η'_i F_j) ; (E_i τ'_ij) = (F_j η'_i) ; (ψ_ij F_i)` (`KacMoody.ZlunitA_ZcrossF_of_ne`). With the
interchange law and the zigzag identity of the second duality this gives the cyclicity
(`KacMoody.ZlunitA_Zpsi_ZlcounitA_of_ne`, `KacMoody.subst_imgUA_cyclic_cross_mem_rel_of_ne`).
For `i = j` the operator identity is `KacMoody.ZlunitA_Zpsi_ZlcounitA`, and
`KacMoody.subst_imgUA_cyclic_cross_mem_rel_self` is its form as a relation of `A`, both in
`Canon.Lemmas.KacMoody.Brundan.DownPitchfork`.
-/

universe u v w

open PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X (InvGen h)))}
  {Q : I → I → MvPolynomial (Fin 2) k} (C : QuantumGroup.CartanDatum I)

/-- For `i ≠ j`, the image of the cup `η'_i` slides through a strand `F_j` on its right:
`(η'_i F_j) ; (E_i τ'_ij) = (F_j η'_i) ; (ψ_ij F_i)`. -/
theorem ZlunitA_ZcrossF_of_ne [HasCoreRel α Q R] [HasInvRel α h R]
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
    ZlunitA c a ur i ((-1, j) :: v) (ZcrossF a ((1, i) :: ur) i j v f) =
      ZlunitA c a ((-1, j) :: ur) i v (Zpsi a ur i j ((-1, i) :: v) f) := by
  have H : ∀ g : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
      R a, ZlunitA c a ((1, j) :: (-1, j) :: ur) i ((-1, j) :: v)
        (Zcross a ((-1, j) :: ur) j i ((-1, i) :: (-1, j) :: v)
          (Zsigma a ((1, i) :: (-1, j) :: ur) j i ((-1, j) :: v) g)) =
      (1 : k) • ZlunitA c a ((-1, j) :: ur) i ((1, j) :: (-1, j) :: v) g := fun g => by
    rw [one_smul]
    exact ZlunitA_Zcross_Zsigma C hα hQsymm hQ t ht c hc a ((-1, j) :: ur) hij.symm
      ((-1, j) :: v) g
  have e := ZlunitA_ZcrossF_Zsigma a ur i j v 1 H (Zpsi a ur i j ((-1, i) :: v) f)
  have hP : ZcrossF a ((1, i) :: ur) i j v (P a ur ((1, i) :: (-1, j) :: (-1, i) :: v) f) =
      ZcrossF a ((1, i) :: ur) i j v f := by
    rw [← P_cons]
    exact (isCellOp_crossF a i j).sees ((1, i) :: ur) v f
  rw [Zsigma_Zpsi_of_ne a ur hij, hP, one_smul] at e
  exact e

/-- For `i ≠ j`, the image of the mate of the crossing `τ_ij` under the second duality is its
mate `τ'_ij` under the first: `(F_i F_j η'_i) ; (F_i ψ_ij F_i) ; (ε'_i F_j F_i) = τ'_ij`, when
the zigzag identity `(F_i η'_i) ; (ε'_i F_i) = 1` holds in front of `F_j`. -/
theorem ZlunitA_Zpsi_ZlcounitA_of_ne [HasCoreRel α Q R] [HasInvRel α h R]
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
      ZlunitA c a ((-1, i) :: ur) i ((-1, j) :: v)
        (ZlcounitA c a ur i ((-1, i) :: (-1, j) :: v) f) = P a ur ((-1, i) :: (-1, j) :: v) f)
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZlunitA c a ((-1, j) :: (-1, i) :: ur) i v (Zpsi a ((-1, i) :: ur) i j ((-1, i) :: v)
      (ZlcounitA c a ur i ((-1, j) :: (-1, i) :: v) f)) = ZcrossF a ur i j v f := by
  have e : ZcrossF a ((1, i) :: (-1, i) :: ur) i j v
      (ZlcounitA c a ur i ((-1, j) :: (-1, i) :: v) f) =
      ZlcounitA c a ur i ((-1, i) :: (-1, j) :: v) (ZcrossF a ur i j v f) :=
    ((isCellOp_lcounitA c a i).exch (isCellOp_crossF a i j) ur [] v f).symm
  rw [← ZlunitA_ZcrossF_of_ne C hα hQsymm hQ t ht c hc a ((-1, i) :: ur) hij v, e, hZ]
  exact (isCellOp_crossF a i j).proj ur v f

/-- The cyclicity of the crossing of two different colours: the substitution along `imgUA`
sends the difference of the two mates of `τ_ij` from `F_i F_j 1_λ` to `F_j F_i 1_λ` to a
relation of Rouquier's 2-category. -/
theorem subst_imgUA_cyclic_cross_mem_rel_of_ne
    (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ₀ : ∀ i, Q i i = 0)
    (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
    (hQ : ∀ i j, i ≠ j →
      MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j] (Q i j)
        (-(2 * C.pairing i j)))
    (t : I → I → kˣ)
    (ht : ∀ i j, i ≠ j →
      MvPolynomial.coeff (Finsupp.single (0 : Fin 2) (-C.cartan i j).toNat) (Q i j) = (t i j : k))
    (ht₁ : ∀ i, t i i = 1)
    (c : X → I → kˣ) (hc : ∀ lam i j, c (lam + α j) i = t i j * c lam i)
    (lam : X) {i j : I} (hij : i ≠ j) :
    subst (imgUA k α h c)
        (gen k α lam [] (Gen.unit j) [(-1, i), (-1, j)] *
            gen k α lam [(-1, j)] (Gen.unit i) [(1, j), (-1, i), (-1, j)] *
            gen k α lam [(-1, j), (-1, i)] (Gen.cross i j) [(-1, i), (-1, j)] *
            gen k α lam [(-1, j), (-1, i), (1, j)] (Gen.counit i) [(-1, j)] *
            gen k α lam [(-1, j), (-1, i)] (Gen.counit j) [] -
          gen k α lam [(-1, i), (-1, j)] (Gen.lunit i) [] *
            gen k α lam [(-1, i), (-1, j), (1, i)] (Gen.lunit j) [(-1, i)] *
            gen k α lam [(-1, i), (-1, j)] (Gen.cross i j) [(-1, j), (-1, i)] *
            gen k α lam [(-1, i)] (Gen.lcounit j) [(1, i), (-1, j), (-1, i)] *
            gen k α lam [] (Gen.lcounit i) [(-1, j), (-1, i)]) ∈
      A.rel α h k Q lam [(-1, i), (-1, j)] [(-1, j), (-1, i)] := by
  have hα' : ∀ l, h l (α l) = 2 := fun l => by rw [hα, C.cartan_diag]
  have hc' : ∀ l lam, c (lam + α l) l = c lam l := fun l lam => by
    rw [hc, ht₁, one_mul]
  refine A.subst_imgUA_mem_rel_of_P_rep (extendedRel_subset_cells h c lam _ _
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, rfl, rfl, rfl⟩))))) fun f => ?_
  simp only [map_sub, map_mul, rep_subst_imgUA_gen_unit, rep_subst_imgUA_gen_cross,
    rep_subst_imgUA_gen_counit, rep_subst_imgUA_gen_lunit, rep_subst_imgUA_gen_lcounit,
    LinearMap.sub_apply, Module.End.mul_apply, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append]
  rw [ZlunitA_Zcross_ZlcounitA_of_ne C hα hQsymm hQ t ht c (fun lam i j _ => hc lam i j) lam
      [(-1, i)] hij [(-1, i)]
      (fun g => ZlunitA_ZlcounitA' hQ₀ (hα' j) (hc' j) lam [(-1, i)] [(1, i), (-1, i)] g),
    ZlunitA_Zpsi_ZlcounitA_of_ne C hα hQsymm hQ t ht c (fun lam i j _ => hc lam i j) lam [] hij []
      (fun g => ZlunitA_ZlcounitA' hQ₀ (hα' i) (hc' i) lam [] [(-1, j)] g),
    ZcrossF_apply, Zsigma_apply, sub_self]

/-- The cyclicity of the crossing: the substitution along `imgUA` sends the difference of the
two mates of `τ_ij` from `F_i F_j 1_λ` to `F_j F_i 1_λ` to a relation of Rouquier's
2-category. -/
theorem subst_imgUA_cyclic_cross_mem_rel
    (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ₀ : ∀ i, Q i i = 0)
    (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
    (hQ : ∀ i j, i ≠ j →
      MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j] (Q i j)
        (-(2 * C.pairing i j)))
    (t : I → I → kˣ)
    (ht : ∀ i j, i ≠ j →
      MvPolynomial.coeff (Finsupp.single (0 : Fin 2) (-C.cartan i j).toNat) (Q i j) = (t i j : k))
    (ht₁ : ∀ i, t i i = 1)
    (c : X → I → kˣ) (hc : ∀ lam i j, c (lam + α j) i = t i j * c lam i)
    (lam : X) (i j : I) :
    subst (imgUA k α h c)
        (gen k α lam [] (Gen.unit j) [(-1, i), (-1, j)] *
            gen k α lam [(-1, j)] (Gen.unit i) [(1, j), (-1, i), (-1, j)] *
            gen k α lam [(-1, j), (-1, i)] (Gen.cross i j) [(-1, i), (-1, j)] *
            gen k α lam [(-1, j), (-1, i), (1, j)] (Gen.counit i) [(-1, j)] *
            gen k α lam [(-1, j), (-1, i)] (Gen.counit j) [] -
          gen k α lam [(-1, i), (-1, j)] (Gen.lunit i) [] *
            gen k α lam [(-1, i), (-1, j), (1, i)] (Gen.lunit j) [(-1, i)] *
            gen k α lam [(-1, i), (-1, j)] (Gen.cross i j) [(-1, j), (-1, i)] *
            gen k α lam [(-1, i)] (Gen.lcounit j) [(1, i), (-1, j), (-1, i)] *
            gen k α lam [] (Gen.lcounit i) [(-1, j), (-1, i)]) ∈
      A.rel α h k Q lam [(-1, i), (-1, j)] [(-1, j), (-1, i)] := by
  by_cases hij : i = j
  · subst hij
    exact subst_imgUA_cyclic_cross_mem_rel_self hQ₀ (by rw [hα, C.cartan_diag]) c
      (fun lam => by rw [hc, ht₁, one_mul]) lam
  · exact subst_imgUA_cyclic_cross_mem_rel_of_ne C hα hQ₀ hQsymm hQ t ht ht₁ c hc lam hij

/-- The round trip from Rouquier's 2-category to that of Khovanov and Lauda and back fixes
the generators `ψ_ij` up to the relations of Rouquier's 2-category. -/
theorem subst_imgUA_imgAU_psi_sub_mem_rel
    (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ₀ : ∀ i, Q i i = 0)
    (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
    (hQ : ∀ i j, i ≠ j →
      MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j] (Q i j)
        (-(2 * C.pairing i j)))
    (t : I → I → kˣ)
    (ht : ∀ i j, i ≠ j →
      MvPolynomial.coeff (Finsupp.single (0 : Fin 2) (-C.cartan i j).toNat) (Q i j) = (t i j : k))
    (ht₁ : ∀ i, t i i = 1)
    (c : X → I → kˣ) (hc : ∀ lam i j, c (lam + α j) i = t i j * c lam i)
    (i j : I) (lam : X) :
    subst (imgUA k α h c) (imgAU k α h c (Gen.extra (Sum.inl (i, j, lam)))) -
      FreeAlgebra.ι k (([] : List (Letter I)), Gen.extra (Sum.inl (i, j, lam)),
        ([] : List (Letter I))) ∈
      A.rel α h k Q lam [(-1, j), (1, i)] [(1, i), (-1, j)] := by
  have hα' : ∀ l, h l (α l) = 2 := fun l => by rw [hα, C.cartan_diag]
  have hc' : ∀ l lam, c (lam + α l) l = c lam l := fun l lam => by
    rw [hc, ht₁, one_mul]
  by_cases hij : i = j
  · subst hij
    exact subst_imgUA_imgAU_psi_sub_mem_rel_self hQ₀ (hα' i) c (hc' i) lam
  · exact subst_imgUA_imgAU_psi_sub_mem_rel_of_ne C hα hQsymm hQ t ht c hc hij lam
      fun f => ZlunitA_ZlcounitA' hQ₀ (hα' j) (hc' j) lam [] [(1, i)] f

end KacMoody
