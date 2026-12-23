/-
The substitution from the 2-category of Khovanov and Lauda to that of Rouquier over any ring.
-/
import Canon.Lemmas.KacMoody.Brundan.Isomorphism

/-!
# From `U` to `A` over any commutative ring

Brundan's substitution `KacMoody.imgUA` sends the relations of `KacMoody.U` to relations of
`KacMoody.A` over every commutative ring `k`, in particular over `ℤ`. So a 2-representation of
`U` over `k` is given by one of `A`: by images of the dots, crossings, units and counits that
satisfy the quiver Hecke relations and one duality, and by inverses of the sideways crossings
`σ_ij`, `i ≠ j`, and of the maps `ρ_{i,λ}`.

* `FoamCat.subst_imgUA_mem_A_rel`: the statement for one relation of `U`.
* `FoamCat.subst_imgUA_mem_A_ideal`: the statement for all 2-morphisms that vanish in `U`.
-/

universe u v w

open PresentedBicategory KacMoody

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X] (C : QuantumGroup.CartanDatum I)
  {α : I → X} {h : I → X →+ ℤ} (hα : ∀ i j, h i (α j) = C.cartan i j)
  {k : Type w} [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k}
  (hQ₀ : ∀ i, Q i i = 0)
  (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
  (hQ : ∀ i j, i ≠ j →
    MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j] (Q i j)
      (-(2 * C.pairing i j)))
  (t : I → I → kˣ)
  (ht : ∀ i j, i ≠ j →
    MvPolynomial.coeff (Finsupp.single (0 : Fin 2) (-C.cartan i j).toNat) (Q i j) = (t i j : k))
  (ht₁ : ∀ i, t i i = 1)
  (c : X → I → kˣ) (hc : ∀ lam i j, c (lam + α j) i = t i j * c lam i)

include hα hQ₀ hQsymm hQ t ht ht₁ hc

/-- Brundan's substitution sends every relation of `U` to a relation of `A`, over every
commutative ring. -/
theorem subst_imgUA_mem_A_rel (lam : X) (x y : List (Letter I))
    (ρ : PreCell k (Letter I) (Gen I X (LeftGen I X)))
    (hρ : ρ ∈ coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
    (hρc : ρ ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam x y) :
    subst (imgUA k α h c) ρ ∈ A.rel α h k Q lam x y := by
  have hα' : ∀ i, h i (α i) = 2 := fun i => by rw [hα, C.cartan_diag]
  have hc' : ∀ i lam, c (lam + α i) i = c lam i := fun i lam => by rw [hc, ht₁, one_mul]
  have H3 : ∀ e : InvGen h, subst (imgUA k α h c) (imgAU k α h c (Gen.extra e)) -
      FreeAlgebra.ι k (([] : List (Letter I)), Gen.extra e, ([] : List (Letter I))) ∈
        A.rel α h k Q (invReg h e) (invDom h e) (invCod h e) :=
    subst_imgUA_imgAU_extra_sub_mem_rel_of
      (fun i j lam => subst_imgUA_imgAU_psi_sub_mem_rel C hα hQ₀ hQsymm hQ t ht ht₁ c hc i j lam)
      (fun i lam n => A.subst_imgUA_imgAU_phi_sub_mem_rel k α h c Q lam i n)
      (fun i lam n => A.subst_imgUA_imgAU_chi_sub_mem_rel k α h c Q lam i n)
  exact subst_imgUA_mem_rel (subst_imgUA_mem_rel_of_mem_extendedRel_of
    (fun lam i => subst_imgUA_lunit_lcounit_sub_mem_rel Q hQ₀ (hα' i) (hc' i) lam)
    (fun lam i => subst_imgUA_lunit_lcounit_sub_mem_rel' Q hQ₀ (hα' i) (hc' i) lam)
    (fun lam i => subst_imgUA_cyclic_dot_mem_rel_of Q hQ₀ (hα' i) (hc' i) lam)
    (fun lam i j => subst_imgUA_cyclic_cross_mem_rel C hα hQ₀ hQsymm hQ t ht ht₁ c hc lam i j)
    (fun lam i => A.subst_imgUA_rightCurl_mem_rel k α h c Q lam i)
    (fun lam i => A.subst_imgUA_leftCurl_mem_rel k α h c Q lam i)
    H3) lam x y ρ hρ hρc

/-- Brundan's substitution sends every span of diagrams that vanishes in `U` to one that vanishes
in `A`, over every commutative ring. -/
theorem subst_imgUA_mem_A_ideal {lam : X} {x y : List (Letter I)}
    {m : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hm : m ∈ U.rel α h k Q c lam x y) :
    subst (imgUA k α h c) m ∈ A.rel α h k Q lam x y :=
  subst_mem_ideal (imgUA_mem_cells k α h c)
    (subst_imgUA_mem_A_rel C hα hQ₀ hQsymm hQ t ht ht₁ c hc) hm

end FoamCat
