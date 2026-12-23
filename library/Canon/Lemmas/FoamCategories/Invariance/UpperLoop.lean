/-
The loop of a cup and a cap between a strand `E_i` and a strand `F_i`.
-/
import Canon.Lemmas.KacMoody.Spanning.ClosedLunit
import Canon.Lemmas.KacMoody.Spanning.ClosedLcounit
import Canon.Lemmas.KacMoody.Spanning.ClosedUnit
import Canon.Lemmas.KacMoody.Spanning.HalfPitchfork

/-!
# A cup and a cap between a block of strands `E_i` and a block of strands `F_i`

A cup `η'` between a strand `E_i` and a strand `F_i`, the crossings of its legs with these strands
and the cap `ε` compose to minus the cap followed by the cup plus dots and clockwise bubbles
between the strands (`FoamCat.upper_loop_identity`). The case of an empty block `F_i` is the right
curl on `E_i` of the library; that of an empty block `E_i` is its rotation by the first duality
(`FoamCat.upper_loop_curl`).

## Main results

* `FoamCat.upper_loop_identity`, `FoamCat.upper_loop_curl`.
-/

universe u v w

open PresentedBicategory KacMoody

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}

/-- On a word `E_i F_i`: a cup `η'` in the middle, the crossings of the two strands `E_i` and of
the two strands `F_i`, and the cap `ε` in the middle compose to minus the cap followed by the cup
plus `∑_{g₁ + g₂ + g₃ = d - 1}` of `g₁` dots on `E_i`, the bubble `[g₂]⁺` between the strands and
`g₃` dots on `F_i`, where `-d` is the value of the coroot on the region between them. -/
theorem upper_loop_identity [HasCoreRel α Q R] [HasLeftRel α h Q c R] (a : X)
    (ur : List (Letter I)) (i : I) (v : List (Letter I)) (f : UFam k α R a) :
    Zlunit a ((1, i) :: ur) i ((-1, i) :: v) (Zcross a ur i i ((-1, i) :: (-1, i) :: v)
        (ZcrossF a ((1, i) :: (1, i) :: ur) i i v
          (Zcounit a ((1, i) :: ur) i ((-1, i) :: v) f))) =
      -Zcounit a ur i v (Zlunit a ur i v f) +
        ∑ g₁ ∈ Finset.range (-h i (wordAct (act α) ((-1, i) :: v) a)).toNat,
          ∑ g₂ ∈ Finset.range ((-h i (wordAct (act α) ((-1, i) :: v) a)).toNat - g₁),
            (Zdot a ur i ((-1, i) :: v) ^ g₁)
              (ZcwBub h c a ((1, i) :: ur) i g₂ ((-1, i) :: v)
                ((ZdotF a ((1, i) :: ur) i v ^
                  ((-h i (wordAct (act α) ((-1, i) :: v) a)).toNat - 1 - g₁ - g₂))
                    (P a ur ((1, i) :: (-1, i) :: v) f))) := by
  have hu := (isCellOp_lunit (α := α) (R := R) a i).isSpanOp
  have hd := (isCellOp_dot (α := α) (R := R) (regEx := leftReg) (domEx := leftDom)
    (codEx := leftCod) a i).isSpanOp
  have hl := (isCellOp_counit (α := α) (R := R) (regEx := leftReg) (domEx := leftDom)
    (codEx := leftCod) a i).isSpanOp
  have e1 := fun g => hu.exch hl ur [] v g
  have e2' := fun g => (hu.exch hd ur [] ((-1, i) :: v) g).symm
  simp only [List.reverse_nil, List.nil_append, List.append_nil, List.reverse_cons,
    List.cons_append] at e1 e2'
  have e2 := fun (m : ℕ) g => pow_apply_comm_left e2' m g
  rw [← Zlunit_Zsigma', ← Zsigma_Zcounit',
    eq_sub_of_add_eq' (P_add_Zsigma'_Zsigma a ((1, i) :: ur) i ((-1, i) :: v) _), map_sub,
    P_Zcounit a _ _ _ _ _ (by simp), e1, sub_eq_neg_add]
  simp only [map_sum]
  congr 1
  refine Finset.sum_congr rfl fun g₁ _ => Finset.sum_congr rfl fun g₂ _ => ?_
  rw [← e2, Zlunit_Zlcounit, Zunit_Zdots_Zcounit_left]
  congr 1
  have hP : ∀ g : UFam k α R a,
      P a ur ((1, i) :: (-1, i) :: v) g = P a ((1, i) :: ur) ((-1, i) :: v) g := fun g => by
    simp [P]
  rw [hP, hP]
  exact (isSpanOp_cwBub h c a i g₂).proj ((1, i) :: ur) ((-1, i) :: v) _

/-- The curl on the left of a strand `F_i`: a cup `η'` on its left, the crossing of the two
strands `F_i` and the cap `ε` compose to minus the sum of the products of the bubbles with dots of
the right curl on `E_i`, transported to `F_i`. -/
theorem upper_loop_curl [HasCoreRel α Q R] [HasLeftRel α h Q c R] (a : X) (ur : List (Letter I))
    (i : I) (v : List (Letter I)) (f : UFam k α R a) :
    Zlunit a ur i ((-1, i) :: v) (ZcrossF a ((1, i) :: ur) i i v
        (Zcounit a ur i ((-1, i) :: v) f)) =
      -∑ g ∈ Finset.range (1 - h i (wordAct (act α) ((-1, i) :: v) a)).toNat,
        ZcwBub h c a ur i g ((-1, i) :: v)
          ((ZdotF a ur i v ^ ((1 - h i (wordAct (act α) ((-1, i) :: v) a)).toNat - 1 - g))
            (P a ur ((-1, i) :: v) f)) := by
  have hu := (isCellOp_unit (α := α) (R := R) (regEx := leftReg) (domEx := leftDom)
    (codEx := leftCod) a i).isSpanOp
  have hd := (isCellOp_dot (α := α) (R := R) (regEx := leftReg) (domEx := leftDom)
    (codEx := leftCod) a i).isSpanOp
  have e1 := fun n g => hu.exch (isSpanOp_cwBub (α := α) (R := R) h c a i n) ur []
    ((-1, i) :: v) g
  have e2' := fun n g => hd.exch (isSpanOp_cwBub (α := α) (R := R) h c a i n) ((-1, i) :: ur) []
    ((-1, i) :: v) g
  simp only [List.reverse_nil, List.nil_append, List.append_nil, List.reverse_cons,
    List.cons_append] at e1 e2'
  have e2 := fun n (m : ℕ) g => pow_apply_comm_left (e2' n) m g
  rw [← Zsigma_Zcounit', Spanning.Zlunit_Zsigma_self]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [e2, e1, Zunit_Zdots_Zcounit_left]

end FoamCat
