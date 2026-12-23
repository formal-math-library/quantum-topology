import Canon.KacMoody.Bubble
import Canon.Lemmas.KacMoody.FixedPoint.Torsion
import Canon.Lemmas.KacMoody.KhovanovLaudaGraded

/-!
# The operators of the bubbles in Rouquier's 2-category

By a theorem of Brundan there is a strict 2-functor from the 2-category of Khovanov and Lauda to
Rouquier's 2-category that is the identity on weights and on words.  The proof computes with
operators on families of 2-morphisms of Rouquier's 2-category.  The operator of a bubble, with a
given number of dots or of a given degree, composes the 2-morphisms that start at the word around
the bubble with the image of the official bubble.  The bubbles of the proof are closed by the
generating cups and caps, and the official ones by the same cups and caps scaled by a bubble
parameter.

## Main definitions

* `Published3.Links.BubbleOperators.toRouquier`: the 2-functor of Brundan.
* `Published3.Links.BubbleOperators.imageBetween`: the image of a 2-endomorphism of the identity
  of a weight, drawn between two words.

## Main results

* `Published3.Links.BubbleOperators.ZbubbleCW_eq`,
  `Published3.Links.BubbleOperators.ZbubbleCCW_eq`: the operator of a clockwise or counterclockwise
  bubble with dots.
* `Published3.Links.BubbleOperators.ZcwBubble_eq`: the operator of a clockwise bubble of given
  degree.
* `Published3.Links.BubbleOperators.ZccwBubble_eq`: the operator of a counterclockwise bubble of
  given degree.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody

noncomputable section

namespace Published3.Links.BubbleOperators

variable {I : Type u} {X : Type v} {k : Type w} [CommRing k]

/-- The inverse of a series of classes of closed diagrams, scaled by a unit `r`, has the classes
of the coefficients of the inverse of the series of diagrams, scaled by the inverse of `r`. -/
theorem inverseCoeff_cell {L G : Type*} {act : L → X → X} {reg : G → X} {dom cod : G → List L}
    {R : X → List L → List L → Set (PreCell k L G)} (a : PresentedBicategory k act reg dom cod R)
    (r : kˣ) (q : ℕ → PreCell k L G) (hq : ∀ b, q b ∈ cells k act reg dom cod a.as [] []) (n : ℕ) :
    inverseCoeff (B := End (𝟙 a))
        (fun b => cell (𝟙 a) (𝟙 a) ((r : k) • q b) (Submodule.smul_mem _ _ (hq b))) n =
      cell (𝟙 a) (𝟙 a) (((r⁻¹ : kˣ) : k) • invSeries k (r : k) q (n + 1) n)
        (Submodule.smul_mem _ _ (invSeries_mem_cells _ hq _ _)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [KLGraded.inverseCoeff_zero]
      exact cell_congr (f := 𝟙 a) (g := 𝟙 a) (hm := one_mem_cells _ _) (by
          rw [invSeries_one_zero, Algebra.algebraMap_eq_smul_one, smul_smul, Units.inv_mul,
            one_smul])
    · have hm : ∀ b, (((r⁻¹ : kˣ) : k) • invSeries k (r : k) q (b + 1) b) *
          ((r : k) • q (n + 1 - b)) ∈ cells k act reg dom cod a.as [] [] := fun b =>
        mul_mem_cells (Submodule.smul_mem _ _ (invSeries_mem_cells _ hq _ _))
          (Submodule.smul_mem _ _ (hq _))
      have h1 : cell (𝟙 a) (𝟙 a) (((r⁻¹ : kˣ) : k) • invSeries k (r : k) q (n + 1 + 1) (n + 1))
          (Submodule.smul_mem _ _ (invSeries_mem_cells _ hq _ _)) =
          cell (𝟙 a) (𝟙 a) (-∑ b ∈ Finset.range (n + 1),
            (((r⁻¹ : kˣ) : k) • invSeries k (r : k) q (b + 1) b) * ((r : k) • q (n + 1 - b)))
            (neg_mem (Submodule.sum_mem _ fun b _ => hm b)) :=
        cell_congr (by
          rw [invSeries_succ_self k _ _ n.succ_ne_zero, smul_neg, Finset.smul_sum, Finset.smul_sum]
          exact congrArg Neg.neg (Finset.sum_congr rfl fun b _ => by
            rw [smul_mul_assoc, mul_smul_comm]))
      rw [KLGraded.inverseCoeff_succ, h1]
      refine Eq.trans ?_ (congrArg (fun z : 𝟙 a ⟶ 𝟙 a => -z)
        (cell_sum (f := 𝟙 a) (g := 𝟙 a) (Finset.range (n + 1)) _ hm)).symm
      refine congrArg (fun z : 𝟙 a ⟶ 𝟙 a => -z) (Finset.sum_congr rfl fun b hb => ?_)
      rw [ih b (Finset.mem_range.1 hb)]
      exact End.mul_def _ _

variable [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k}
  {c : X → I → kˣ} [Fact (IsBubbleCompatible α h Q c)]

/-- The official bubbles of a given degree are the classes of the spans of diagrams in the
relations of `U`, scaled by the bubble parameter. -/
theorem fakeBubbles_eq_cell (i : I) (lam : X) (n : ℕ) :
    U.fakeBubbles k α h Q c i lam n =
      (cell (𝟙 (U.obj k α h Q c lam)) (𝟙 (U.obj k α h Q c lam))
          ((((c lam i)⁻¹ : kˣ) : k) • cwBubble k α h c lam i n)
          (Submodule.smul_mem _ _ (cwBubble_mem_cells h _ lam i n)),
        cell (𝟙 (U.obj k α h Q c lam)) (𝟙 (U.obj k α h Q c lam))
          ((c lam i : k) • ccwBubble k α h c lam i n)
          (Submodule.smul_mem _ _ (ccwBubble_mem_cells h _ lam i n))) := by
  refine Prod.ext ?_ ?_
  · by_cases hn : 0 ≤ h i lam - 1 + n
    · exact (if_pos hn).trans (cell_congr (by rw [cwBubble, if_pos hn, bubbleCW]))
    · exact (if_neg hn).trans ((inverseCoeff_cell (U.obj k α h Q c lam) (c lam i)
        (fun b => bubbleCCW k α lam i (-h i lam - 1 + b).toNat)
        (fun _ => bubbleCCW_mem_cells lam i _) n).trans
          (cell_congr (by rw [cwBubble, if_neg hn])))
  · by_cases hn : 0 ≤ -h i lam - 1 + n
    · exact (if_pos hn).trans (cell_congr (by rw [ccwBubble, if_pos hn, bubbleCCW]))
    · exact (if_neg hn).trans ((inverseCoeff_cell (U.obj k α h Q c lam) (c lam i)⁻¹
        (fun b => bubbleCW k α lam i (h i lam - 1 + b).toNat)
        (fun _ => bubbleCW_mem_cells lam i _) n).trans
          (cell_congr (by rw [ccwBubble, if_neg hn, inv_inv])))

variable {C : QuantumGroup.CartanDatum I} {t : I → I → kˣ} (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ₀ : ∀ i, Q i i = 0)
  (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j] (Q i j)
    (-(2 * C.pairing i j)))
  (ht : ∀ i j, i ≠ j →
    MvPolynomial.coeff (Finsupp.single (0 : Fin 2) (-C.cartan i j).toNat) (Q i j) = (t i j : k))
  (ht₁ : ∀ i, t i i = 1) (hc : ∀ lam i j, c (lam + α j) i = t i j * c lam i)

/-- The strict 2-functor of Brundan from the 2-category of Khovanov and Lauda to Rouquier's
2-category.  It is the identity on weights and on words. -/
def toRouquier : StrictPseudofunctor (U k α h Q c) (A k α h Q) :=
  substFunctor (imgUA k α h c) (imgUA_mem_cells k α h c)
    (subst_imgUA_mem_rel_of_cartanDatum C α h hα k Q hQ₀ hQsymm hQ t ht ht₁ c hc)

/-- The image in Rouquier's 2-category of a 2-endomorphism `η` of the identity of a weight, drawn
between the words `u` and `v`. -/
def imageBetween (a : X) (u v : List (Letter I))
    (η : 𝟙 (U.obj k α h Q c (wordAct (act α) v a)) ⟶ 𝟙 (U.obj k α h Q c (wordAct (act α) v a))) :=
  ((homMk v rfl : A.obj k α h Q a ⟶
        (toRouquier hα hQ₀ hQsymm hQ ht ht₁ hc).obj (U.obj k α h Q c (wordAct (act α) v a))) ◁
      (toRouquier hα hQ₀ hQsymm hQ ht ht₁ hc).map₂ η) ▷
    (homMk u rfl :
      (toRouquier hα hQ₀ hQsymm hQ ht ht₁ hc).obj (U.obj k α h Q c (wordAct (act α) v a)) ⟶
        A.obj k α h Q (wordAct (act α) u (wordAct (act α) v a)))

/-- The families of 2-morphisms of Rouquier's 2-category that start at the weight `a`. -/
abbrev AFam (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
    (Q : I → I → MvPolynomial (Fin 2) k) (a : X) :=
  Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
    (fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y) a

/-- If `η` is the class of a closed diagram `m` scaled by `r`, then the operator of the image of
`m`, with the words around it, composes with the image of `η` scaled by the inverse of `r`. -/
theorem rep_apply_eq_comp (a : X) (u v : List (Letter I))
    {m : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hm : m ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      (wordAct (act α) v a) [] []) {r r' : k} (hr : r' * r = 1)
    {η : 𝟙 (U.obj k α h Q c (wordAct (act α) v a)) ⟶ 𝟙 (U.obj k α h Q c (wordAct (act α) v a))}
    (hη : η = cell (𝟙 (U.obj k α h Q c (wordAct (act α) v a)))
      (𝟙 (U.obj k α h Q c (wordAct (act α) v a))) (r • m) (Submodule.smul_mem _ r hm))
    (f : AFam k α h Q a) (z : List (Letter I)) :
    rep k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) _ a
        (whisk k u v (subst (imgUA k α h c) m)) f (u ++ v) z =
      Hom₂.comp (imageBetween hα hQ₀ hQsymm hQ ht ht₁ hc a u v (r' • η)) (f (u ++ v) z) := by
  have e : whisk k u v (subst (imgUA k α h c) m) =
      whisk k u [] (whisk k [] v (subst (imgUA k α h c) (r' • r • m))) := by
    rw [whisk_whisk, List.append_nil, List.append_nil, smul_smul, hr, one_smul]
  subst hη
  rw [e]
  exact rep_apply_of_mem_cells _ f z

/-- The operator of the clockwise bubble with `m` dots composes the 2-morphisms that start at the
word `ur.reverse ++ v` with the image of the official bubble, drawn between the two words. -/
theorem ZbubbleCW_eq (a : X) (ur : List (Letter I)) (i : I) (m : ℕ) (v : List (Letter I))
    (f : AFam k α h Q a) (z : List (Letter I)) :
    ZbubbleCW c a ur i m v f (ur.reverse ++ v) z =
      Hom₂.comp (imageBetween hα hQ₀ hQsymm hQ ht ht₁ hc a ur.reverse v
        ((c (wordAct (act α) v a) i : k) •
          (U.dottedBubbles k α h Q c i (wordAct (act α) v a)).1.1 m)) (f (ur.reverse ++ v) z) := by
  have e := rep_apply_eq_comp hα hQ₀ hQsymm hQ ht ht₁ hc a ur.reverse v
    (bubbleCW_mem_cells _ i m) (Units.mul_inv (c (wordAct (act α) v a) i))
    (η := (U.dottedBubbles k α h Q c i (wordAct (act α) v a)).1.1 m) rfl f z
  rwa [rep_whisk_subst_imgUA_bubbleCW k α c a _ _ v i m rfl, List.reverse_reverse] at e

/-- The operator of the counterclockwise bubble with `m` dots composes the 2-morphisms that start at
the word `ur.reverse ++ v` with the image of the official bubble, drawn between the two words. -/
theorem ZbubbleCCW_eq (a : X) (ur : List (Letter I)) (i : I) (m : ℕ) (v : List (Letter I))
    (f : AFam k α h Q a) (z : List (Letter I)) :
    ZbubbleCCW c a ur i m v f (ur.reverse ++ v) z =
      Hom₂.comp (imageBetween hα hQ₀ hQsymm hQ ht ht₁ hc a ur.reverse v
        ((((c (wordAct (act α) v a) i)⁻¹ : kˣ) : k) •
          (U.dottedBubbles k α h Q c i (wordAct (act α) v a)).1.2 m)) (f (ur.reverse ++ v) z) := by
  have e := rep_apply_eq_comp hα hQ₀ hQsymm hQ ht ht₁ hc a ur.reverse v
    (bubbleCCW_mem_cells _ i m) (Units.inv_mul (c (wordAct (act α) v a) i))
    (η := (U.dottedBubbles k α h Q c i (wordAct (act α) v a)).1.2 m) rfl f z
  rwa [rep_whisk_subst_imgUA_bubbleCCW k α c a _ _ v i m rfl, List.reverse_reverse] at e

/-- The operator of the clockwise bubble of degree `n`, fake or not, composes the 2-morphisms that
start at the word `ur.reverse ++ v` with the image of the official bubble, drawn between the two
words. -/
theorem ZcwBubble_eq (a : X) (ur : List (Letter I)) (i : I) (n : ℕ) (v : List (Letter I))
    (f : AFam k α h Q a) (z : List (Letter I)) :
    ZcwBubble c a ur i n v f (ur.reverse ++ v) z =
      Hom₂.comp (imageBetween hα hQ₀ hQsymm hQ ht ht₁ hc a ur.reverse v
        ((c (wordAct (act α) v a) i : k) •
          (U.fakeBubbles k α h Q c i (wordAct (act α) v a) n).1)) (f (ur.reverse ++ v) z) := by
  have e := rep_apply_eq_comp hα hQ₀ hQsymm hQ ht ht₁ hc a ur.reverse v
    (cwBubble_mem_cells h c _ i n) (Units.mul_inv (c (wordAct (act α) v a) i))
    (congrArg Prod.fst (fakeBubbles_eq_cell (Q := Q) i (wordAct (act α) v a) n)) f z
  rwa [rep_whisk_subst_imgUA_cwBubble k α c a _ _ v i n rfl, List.reverse_reverse] at e

/-- The operator of the counterclockwise bubble of degree `n`, fake or not, composes the
2-morphisms that start at the word `ur.reverse ++ v` with the image of the official bubble, drawn
between the two words. -/
theorem ZccwBubble_eq (a : X) (ur : List (Letter I)) (i : I) (n : ℕ) (v : List (Letter I))
    (f : AFam k α h Q a) (z : List (Letter I)) :
    ZccwBubble c a ur i n v f (ur.reverse ++ v) z =
      Hom₂.comp (imageBetween hα hQ₀ hQsymm hQ ht ht₁ hc a ur.reverse v
        ((((c (wordAct (act α) v a) i)⁻¹ : kˣ) : k) •
          (U.fakeBubbles k α h Q c i (wordAct (act α) v a) n).2)) (f (ur.reverse ++ v) z) := by
  have e := rep_apply_eq_comp hα hQ₀ hQsymm hQ ht ht₁ hc a ur.reverse v
    (ccwBubble_mem_cells h c _ i n) (Units.inv_mul (c (wordAct (act α) v a) i))
    (congrArg Prod.snd (fakeBubbles_eq_cell (Q := Q) i (wordAct (act α) v a) n)) f z
  rwa [rep_whisk_subst_imgUA_ccwBubble k α c a _ _ v i n rfl, List.reverse_reverse] at e

end Published3.Links.BubbleOperators
