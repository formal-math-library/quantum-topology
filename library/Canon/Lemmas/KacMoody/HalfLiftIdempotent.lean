/-
The lift of the idempotent `b_n` of Rouquier's category `B` and the idempotent of a divided
power.
-/
import Canon.Lemmas.KacMoody.HalfLiftClasses

/-!
# The lift of the idempotent `b_n` of `B`

The arrows of Rouquier's category `B` are drawn on upward strands in every 2-category presented
with the generators `KacMoody.Gen` whose relations contain the common ones (`KacMoody.B.up`).
The lift of the idempotent `b_n` of `B` (`KacMoody.B.divIdem`) is the 2-endomorphism
`KacMoody.divPowIdem` of the one-letter sequence `(+, s, n)`, the idempotent of the divided
power `E_s^{(n)} 1_λ` (`KacMoody.B.up_divIdem`).
-/

universe u v w w'

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

namespace KacMoody.B

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {Ex : Type w'} {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}
  {Q : I → I → MvPolynomial (Fin 2) k}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}

variable (R) in
/-- The 1-morphism of upward strands of the object `E_s^n` of `B` is the 1-morphism of the
one-letter sequence `(+, s, n)`. -/
theorem upHom_power (s : I) (n : ℕ) (lam mu : X)
    (hf : wordAct (act α) (upWord (power k Q s n).1) lam = mu)
    (hw : lam + QuantumGroup.Udot.wtDiv α [((1 : ℤˣ), s, n)] = mu) :
    upHom (regEx := regEx) (domEx := domEx) (codEx := codEx) R (power k Q s n) lam mu hf =
      divHom [(1, s, n)] lam mu hw :=
  Subtype.ext (by
    change upWord (List.replicate n s) = plainWord [(1, s, n)]
    simp [plainWord])

variable (hQ0 : ∀ i, Q i i = 0)
  (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
  (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y)

/-- The lift of the idempotent `b_n` of `B` to upward strands is the idempotent of the divided
power `E_s^{(n)} 1_λ`, the staircase of dots followed by the crossing of all the strands,
carried along the equality of the two 1-morphisms. -/
theorem up_divIdem (s : I) (n : ℕ) (lam mu : X)
    (hf : wordAct (act α) (upWord (power k Q s n).1) lam = mu)
    (hw : lam + QuantumGroup.Udot.wtDiv α [((1 : ℤˣ), s, n)] = mu) :
    up (regEx := regEx) (domEx := domEx) (codEx := codEx) hQ0 hQs hR lam mu hf hf
        (divIdem k Q s n) =
      eqToHom (upHom_power R s n lam mu hf hw) ≫ divPowIdem [(1, s, n)] lam mu hw ≫
        eqToHom (upHom_power R s n lam mu hf hw).symm := by
  set F : (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg regEx)
      (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk mu :=
    upHom R (power k Q s n) lam mu hf with hF
  have hfW : F.1 = [] ++ List.replicate n (1, s) ++ [] := by
    change upWord (List.replicate n s) = _
    simp
  have hSff : stairDots k α lam 1 s n [] [] ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx)
      (Gen.cod codEx) lam F.1 F.1 := by
    rw [hfW]; exact stairDots_mem_cells lam 1 s n [] []
  have hLff : longCross k α lam 1 s n [] [] ∈ cells k (act α) (Gen.reg regEx) (Gen.dom domEx)
      (Gen.cod codEx) lam F.1 F.1 := by
    rw [hfW]; exact longCross_mem_cells lam 1 s n [] []
  have hst := halfUp_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) lam (halfStair_mem_cells (k := k) s n)
  have hlg := halfUp_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) lam (halfLong_mem_cells (k := k) s n)
  have h2 : up hQ0 hQs hR lam mu hf hf (divIdem k Q s n) =
      toEnd F (halfUp k α lam (halfStair k s n * halfLong k s n)) := by
    rw [toEnd_of_mem F (halfUp_mem_cells lam
      (mul_mem_cells (halfStair_mem_cells s n) (halfLong_mem_cells s n)))]
    rfl
  have h3 : toEnd F (halfUp k α lam (halfStair k s n * halfLong k s n)) =
      toEnd F (stairDots k α lam 1 s n [] [] * longCross k α lam 1 s n [] []) := by
    rw [map_mul, toEnd_mul F hSff hLff, toEnd_mul F hst hlg, halfUp_halfStair,
      toEnd_halfUp_halfLong hR F s (hQ0 s) n hfW]
  have key : ∀ {f g : (PresentedBicategory.mk lam : PresentedBicategory k (act α)
      (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R) ⟶ PresentedBicategory.mk mu}
      (e : f = g) (x : PreCell k (Letter I) (Gen I X Ex)),
      toEnd f x = eqToHom e ≫ toEnd g x ≫ eqToHom e.symm := by
    intro f g e x
    subst e
    simp
  rw [h2, h3, key (upHom_power R s n lam mu hf hw)]
  congr 2
  have hd : stairDots k α lam 1 s n [] [] * longCross k α lam 1 s n [] [] =
      divPowSeq (Ex := Ex) k α lam [(1, s, n)] [] := by
    simp [divPowSeq, divPowBlock, plainWord]
  rw [hd]
  exact toEnd_of_mem _ _

end KacMoody.B
