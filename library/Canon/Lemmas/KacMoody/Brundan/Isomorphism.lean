/-
Brundan's isomorphism between Rouquier's 2-category and that of Khovanov and Lauda, for bubble
parameters with given scalars.
-/
import Canon.Lemmas.KacMoody.Brundan.LeftRel
import Canon.Lemmas.KacMoody.Brundan.LeftDuality
import Canon.Lemmas.KacMoody.Brundan.CyclicCrossing
import Canon.Lemmas.KacMoody.Brundan.Curls
import Canon.Lemmas.KacMoody.Brundan.PhiChi
import Canon.Lemmas.KacMoody.Brundan.USideCurl
import Canon.Lemmas.KacMoody.Brundan.Assembly

/-!
# Brundan's isomorphism

* `KacMoody.exists_strictPseudofunctor_bijective_of_scalars`: the four checks of
  `KacMoody.exists_strictPseudofunctor_bijective_of` hold, so the strict 2-functor from `A` to
  `U` exists.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Idempotents
  CategoryTheory.Limits PresentedBicategory

namespace KacMoody

/-- Rouquier's 2-category `A` is isomorphic to the 2-category `U` of Khovanov and Lauda, linearly
and preserving degrees and generators, when the bubble parameters are those of the scalars
`t`. -/
theorem exists_strictPseudofunctor_bijective_of_scalars
    {I : Type u} {X : Type v} [AddCommGroup X] (C : QuantumGroup.CartanDatum I)
    (α : I → X) (h : I → X →+ ℤ) (hα : ∀ i j, h i (α j) = C.cartan i j)
    (k : Type w) [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
    (hQ₀ : ∀ i, Q i i = 0)
    (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
    (hQ : ∀ i j, i ≠ j →
      MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j] (Q i j)
        (-(2 * C.pairing i j)))
    (t : I → I → kˣ)
    (ht : ∀ i j, i ≠ j →
      MvPolynomial.coeff (Finsupp.single (0 : Fin 2) (-C.cartan i j).toNat) (Q i j) = (t i j : k))
    (ht₁ : ∀ i, t i i = 1)
    (c : X → I → kˣ)
    (hc : ∀ lam i j, c (lam + α j) i = t i j * c lam i) :
    haveI : Fact (IsBubbleCompatible α h Q c) := ⟨isBubbleCompatible_of_scalars hα ht ht₁ hc⟩
    ∃ Φ : StrictPseudofunctor (A k α h Q) (U k α h Q c),
      Φ.IsIsomorphism ∧
      (∀ (a b : A k α h Q) (f g : a ⟶ b) (r : k) (η θ : f ⟶ g),
        Φ.map₂ (r • η + θ) = r • Φ.map₂ η + Φ.map₂ θ) ∧
      (∀ (a b : A k α h Q) (f g : a ⟶ b) (n : ℤ) (η : f ⟶ g),
        η ∈ (A.grading k α h Q C hα hQ₀ hQ).deg f g n ↔
          Φ.map₂ η ∈ (U.grading k α h Q c C hα hQ₀ hQ).deg (Φ.map f) (Φ.map g) n) ∧
      (∀ lam : X, Φ.obj (A.obj k α h Q lam) = U.obj k α h Q c lam) ∧
      (∀ (i : I) (lam : X),
        HEq (Φ.map (A.E k α h Q i lam (lam + α i) rfl)) (U.E k α h Q c i lam (lam + α i) rfl) ∧
        HEq (Φ.map (A.F k α h Q i lam (lam - α i) rfl)) (U.F k α h Q c i lam (lam - α i) rfl) ∧
        HEq (Φ.map₂ (A.dot k α h Q i lam)) (U.dot k α h Q c i lam) ∧
        HEq (Φ.map₂ (A.unit k α h Q i lam)) (U.unit k α h Q c i lam) ∧
        HEq (Φ.map₂ (A.counit k α h Q i lam)) (U.counit k α h Q c i lam)) ∧
      (∀ (i j : I) (lam : X),
        HEq (Φ.map₂ (A.cross k α h Q i j lam)) (U.cross k α h Q c i j lam)) ∧
      ∀ (i : I) (lam : X),
        ∃ (adj : Bicategory.Adjunction
            (A.F k α h Q i (lam + α i) lam (add_sub_cancel_right lam (α i)))
            (A.E k α h Q i lam (lam + α i) rfl)) (n : ℤ),
          adj.unit ∈ (A.grading k α h Q C hα hQ₀ hQ).deg _ _ n ∧
          adj.counit ∈ (A.grading k α h Q C hα hQ₀ hQ).deg _ _ (-n) := by
  have : Fact (IsBubbleCompatible α h Q c) := ⟨isBubbleCompatible_of_scalars hα ht ht₁ hc⟩
  have hα' : ∀ i, h i (α i) = 2 := fun i => by rw [hα, C.cartan_diag]
  have hc' : ∀ i lam, c (lam + α i) i = c lam i := fun i lam => by rw [hc, ht₁, one_mul]
  have H3 : ∀ e : InvGen h, subst (imgUA k α h c) (imgAU k α h c (Gen.extra e)) -
      FreeAlgebra.ι k (([] : List (Letter I)), Gen.extra e, ([] : List (Letter I))) ∈
        A.rel α h k Q (invReg h e) (invDom h e) (invCod h e) :=
    subst_imgUA_imgAU_extra_sub_mem_rel_of
      (fun i j lam => subst_imgUA_imgAU_psi_sub_mem_rel C hα hQ₀ hQsymm hQ t ht ht₁ c hc i j lam)
      (fun i lam n => A.subst_imgUA_imgAU_phi_sub_mem_rel k α h c Q lam i n)
      (fun i lam n => A.subst_imgUA_imgAU_chi_sub_mem_rel k α h c Q lam i n)
  exact exists_strictPseudofunctor_bijective_of C hα hQ₀ hQ
    (fun lam x y ρ hρ => U.subst_imgAU_mem_rel_of_mem_invRel k α h c Q lam x y ρ hρ)
    (subst_imgUA_mem_rel_of_mem_extendedRel_of
      (fun lam i => subst_imgUA_lunit_lcounit_sub_mem_rel Q hQ₀ (hα' i) (hc' i) lam)
      (fun lam i => subst_imgUA_lunit_lcounit_sub_mem_rel' Q hQ₀ (hα' i) (hc' i) lam)
      (fun lam i => subst_imgUA_cyclic_dot_mem_rel_of Q hQ₀ (hα' i) (hc' i) lam)
      (fun lam i j => subst_imgUA_cyclic_cross_mem_rel C hα hQ₀ hQsymm hQ t ht ht₁ c hc lam i j)
      (fun lam i => A.subst_imgUA_rightCurl_mem_rel k α h c Q lam i)
      (fun lam i => A.subst_imgUA_leftCurl_mem_rel k α h c Q lam i)
      H3)
    H3
    (fun e => U.subst_imgAU_imgUA_sub_mem_rel k α h c Q e)

/-- **Brundan's isomorphism**: for all compatible bubble parameters `c`, Rouquier's 2-category `A`
is isomorphic to the 2-category `U` of Khovanov and Lauda, by a linear strict 2-functor that carries
the weights, the 1-morphisms `E_i` and `F_i`, the dots, the units, the counits and the crossings of
`A` to those of `U`. -/
theorem exists_isIsomorphism_of_isBubbleCompatible
    {I : Type u} {X : Type v} [AddCommGroup X] (C : QuantumGroup.CartanDatum I)
    (α : I → X) (h : I → X →+ ℤ) (hα : ∀ i j, h i (α j) = C.cartan i j)
    (k : Type w) [Field k] (Q : I → I → MvPolynomial (Fin 2) k) (hQ₀ : ∀ i, Q i i = 0)
    (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j] (Q i j)
      (-(2 * C.pairing i j)))
    (c : X → I → kˣ) [hc : Fact (IsBubbleCompatible α h Q c)] :
    ∃ Φ : StrictPseudofunctor (A k α h Q) (U k α h Q c), Φ.IsIsomorphism ∧
      (∀ (a b : A k α h Q) (f g : a ⟶ b) (r : k) (η θ : f ⟶ g),
        Φ.map₂ (r • η + θ) = r • Φ.map₂ η + Φ.map₂ θ) ∧
      ∀ lam : X, Φ.obj (A.obj k α h Q lam) = U.obj k α h Q c lam ∧
        ∀ i : I,
          HEq (Φ.map (A.E k α h Q i lam (lam + α i) rfl)) (U.E k α h Q c i lam (lam + α i) rfl) ∧
          HEq (Φ.map (A.F k α h Q i lam (lam - α i) rfl)) (U.F k α h Q c i lam (lam - α i) rfl) ∧
          HEq (Φ.map₂ (A.dot k α h Q i lam)) (U.dot k α h Q c i lam) ∧
          HEq (Φ.map₂ (A.unit k α h Q i lam)) (U.unit k α h Q c i lam) ∧
          HEq (Φ.map₂ (A.counit k α h Q i lam)) (U.counit k α h Q c i lam) ∧
          ∀ j : I, HEq (Φ.map₂ (A.cross k α h Q i j lam)) (U.cross k α h Q c i j lam) := by
  classical
  have hne : ∀ i j, i ≠ j →
      MvPolynomial.coeff (Finsupp.single (0 : Fin 2) (-C.cartan i j).toNat) (Q i j) ≠ 0 := by
    intro i j hij h0
    have := hc.out.2 0 i j hij
    rw [hα, h0, zero_mul] at this
    exact (c (0 + α j) i).ne_zero this
  let t : I → I → kˣ := fun i j => if hij : i = j then 1 else Units.mk0 _ (hne i j hij)
  have ht : ∀ i j, i ≠ j →
      MvPolynomial.coeff (Finsupp.single (0 : Fin 2) (-C.cartan i j).toNat) (Q i j) = (t i j : k) :=
    fun i j hij => by simp [t, hij]
  have hct : ∀ lam i j, c (lam + α j) i = t i j * c lam i := by
    intro lam i j
    by_cases hij : i = j
    · subst hij
      simpa [t] using hc.out.1 lam i
    · ext
      rw [hc.out.2 lam i j hij, hα, ht i j hij, Units.val_mul]
  exact (exists_strictPseudofunctor_bijective_of_scalars C α h hα k Q hQ₀ hQsymm hQ t ht
    (fun i => by simp [t]) c hct).elim fun Φ H => ⟨Φ, H.1, H.2.1, fun lam => ⟨H.2.2.2.1 lam,
      fun i => have H' := H.2.2.2.2.1 i lam
        ⟨H'.1, H'.2.1, H'.2.2.1, H'.2.2.2.1, H'.2.2.2.2, fun j => H.2.2.2.2.2.1 i j lam⟩⟩⟩

end KacMoody
