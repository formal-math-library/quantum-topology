/-
The endomorphisms of an identity 1-morphism of the 2-category of Khovanov and Lauda are made of
bubbles.
-/
import Canon.Lemmas.KacMoody.Canonical.Span.Spanning
import Canon.Lemmas.KacMoody.Gamma.Finiteness

/-!
# Closed diagrams are polynomials in bubbles

When the 2-morphisms to the empty word are spanned by normal forms (`KacMoody.Spanning.Star`,
which `KacMoody.U.star` proves over every commutative ring), every closed diagram at a weight is
a combination of products of clockwise and counterclockwise bubbles with dots. A 2-representation
is thus known on the endomorphisms of an identity 1-morphism once it is known on these bubbles.

## Main results

* `FoamCat.endId_induction`: a property of closed diagrams closed under sums, multiples and
  composites that holds for the identity and the bubbles holds for all closed diagrams.
* `FoamCat.endId_induction_U`: the same in `KacMoody.U`, with `Star` proved.
-/

universe u v w

open PresentedBicategory KacMoody KacMoody.Spanning

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}

/-- A property of the closed diagrams at `a` that is closed under sums, multiples and composites
and holds for the identity and for all bubbles holds for every closed diagram, when the
2-morphisms to the empty word are spanned by normal forms. -/
theorem endId_induction {a : X} (hstar : Star k α R a)
    (P : Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a [] [] → Prop)
    (hone : P (Hom₂.one R a [])) (hadd : ∀ f g, P f → P g → P (f + g))
    (hsmul : ∀ (r : k) f, P f → P (r • f)) (hcomp : ∀ f g, P f → P g → P (Hom₂.comp f g))
    (hcw : ∀ i m, P (Hom₂.mk R (bubbleCW k α a i m) (bubbleCW_mem_cells a i m)))
    (hccw : ∀ i m, P (Hom₂.mk R (bubbleCCW k α a i m) (bubbleCCW_mem_cells a i m)))
    (ξ : Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a [] []) :
    P ξ := by
  obtain ⟨p, hp, rfl⟩ := Hom₂.exists_mk ξ
  obtain ⟨n, T, B, hT, hB, hsum⟩ := hstar [] [] p hp
  have hB' : ∀ B : Module.End k (UFam k α R a), B ∈ Algebra.adjoin k (farBub k α R a) →
      ∃ β, ActsOn B [] [] β ∧ P β := by
    intro B hB
    induction hB using Algebra.adjoin_induction with
    | mem B hB =>
      obtain ⟨i, m, rfl | rfl⟩ := hB
      · refine ⟨_, actsOn_of_rep (bubbleCW_mem_cells a i m) ?_
          (fun g => P_Zlunit a [] [] i [] [] rfl _), hcw i m⟩
        have e := rep_whisk_bubbleCW (R := R) k α a a [] [] i m rfl
        rw [whisk_nil] at e
        exact e.symm
      · refine ⟨_, actsOn_of_rep (bubbleCCW_mem_cells a i m) ?_
          (fun g => P_Zunit a [] [] i [] [] rfl _), hccw i m⟩
        have e := rep_whisk_bubbleCCW (R := R) k α a a [] [] i m rfl
        rw [whisk_nil] at e
        exact e.symm
    | algebraMap r => exact ⟨_, actsOn_algebraMap r [], hsmul r _ hone⟩
    | add B B' _ _ ih ih' =>
      obtain ⟨β, hβ, hs⟩ := ih
      obtain ⟨β', hβ', hs'⟩ := ih'
      exact ⟨_, hβ.add hβ', hadd _ _ hs hs'⟩
    | mul B B' _ _ ih ih' =>
      obtain ⟨β, hβ, hs⟩ := ih
      obtain ⟨β', hβ', hs'⟩ := ih'
      exact ⟨_, hβ.mul hβ', hcomp _ _ hs hs'⟩
  choose β hβ hPβ using fun j => hB' (B j) (hB j)
  choose r hr using fun j => (hT j).exists_smul_one rfl rfl
  have h2 : (PresentedBicategory.wordProj k (act α) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) R a ((Fword ([] : List I)).reverse ++ Eword [])
      (rep k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a p
        (seed k α R a)) : UFam k α R a) [] [] = Hom₂.mk R p hp := by
    simp only [Fword_nil, Eword_nil, List.reverse_nil, List.append_nil]
    rw [wordProj_apply_self, rep_apply_of_mem_cells hp, seed_nil_nil, Hom₂.comp_one]
  have h1 : Hom₂.mk R p hp = (∑ j, T j (capsOp a [] (B j (seed k α R a))) : UFam k α R a) [] [] :=
    h2.symm.trans (congrFun (congrFun hsum []) [])
  rw [h1, Finset.sum_apply, Finset.sum_apply]
  have h0 : P 0 := by
    have := hsmul 0 _ hone
    rwa [zero_smul] at this
  refine Finset.sum_induction _ P hadd h0 fun j _ => ?_
  have e1 := hβ j _ (wordProj_seed a)
  have e3 := hr j _ e1.1
  rw [capsOp_nil, Module.End.one_apply, e3.2, e1.2, seed_nil_nil, Hom₂.comp_one]
  exact hcomp _ _ (hsmul _ _ hone) (hPβ j)

/-- In the 2-category `U` over any commutative ring, a property of the closed diagrams at a
weight that is closed under sums, multiples and composites and holds for the identity and the
bubbles holds for every closed diagram. -/
theorem endId_induction_U {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} (c : X → I → kˣ)
    (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
    (hQ0 : ∀ i, Q i i = 0)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j)))
    (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
    (ht : ∀ i j, i ≠ j → IsUnit ((Q i j).coeff (Finsupp.single 0 (-C.cartan i j).toNat)))
    {a : X}
    (P : Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      (fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) a [] [] → Prop)
    (hone : P (Hom₂.one _ a [])) (hadd : ∀ f g, P f → P g → P (f + g))
    (hsmul : ∀ (r : k) f, P f → P (r • f)) (hcomp : ∀ f g, P f → P g → P (Hom₂.comp f g))
    (hcw : ∀ i m, P (Hom₂.mk _ (bubbleCW k α a i m) (bubbleCW_mem_cells a i m)))
    (hccw : ∀ i m, P (Hom₂.mk _ (bubbleCCW k α a i m) (bubbleCCW_mem_cells a i m)))
    (ξ : Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      (fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) a [] []) : P ξ :=
  endId_induction (U.star c C hα hQ0 hQ hQsymm ht a) P hone hadd hsmul hcomp hcw hccw ξ

end FoamCat
