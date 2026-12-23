/-
Closure of the normal forms under the cups of the second duality.
-/
import Canon.Lemmas.KacMoody.Spanning.Order
import Canon.Lemmas.KacMoody.Spanning.PartialTrace

/-!
# The cups `η'` keep the normal forms

A cup `η'_i` that ends at a word with two adjacent letters `E_i F_i`, followed by a normal form
at this word, is a normal form, as soon as the closure properties
`KacMoody.Spanning.Closed` hold at all smaller words (`KacMoody.Spanning.closed_lunit`). A
normal form at such a word is a combination of normal forms that start at the two letters with
a cap with dots or with the sideways crossing `σ_ii` (`KacMoody.Spanning.NF.nfAt`). The cup
followed by a cap with dots is a bubble. The cup followed by `σ_ii` is the cup `η_i` followed
by a right curl on its strand `E_i` (`KacMoody.Spanning.Zlunit_Zsigma_self`), a combination of
bubbles and dots followed by `η_i`.
-/

universe u v w

open PresentedBicategory

namespace KacMoody

namespace Spanning

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}

/-- The cup `η'_i` followed by the sideways crossing `σ_ii` is the cup `η_i` followed by a
right curl on its strand `E_i`: a combination of clockwise bubbles on the right of the strand,
dots on the strand, and the cup `η_i`. -/
theorem Zlunit_Zsigma_self [HasLeftRel α h Q c R] (a : X) (ur : List (Letter I)) (i : I)
    (v : List (Letter I)) (g : UFam k α R a) :
    Zlunit a ur i v (Zsigma a ur i i v g) =
      -∑ n ∈ Finset.range (1 - h i (wordAct (act α) v a)).toNat,
        Zunit a ur i v
          ((Zdot a ((-1, i) :: ur) i v ^ ((1 - h i (wordAct (act α) v a)).toNat - 1 - n))
            (ZcwBub h c a ((1, i) :: (-1, i) :: ur) i n v g)) := by
  have e : ∀ Y : UFam k α R a, Zlunit a ur i v (Zunit a ur i ((1, i) :: (-1, i) :: v) Y) =
      Zunit a ur i v (Zlunit a ((1, i) :: (-1, i) :: ur) i v Y) := fun Y => by
    simpa using ((isCellOp_unitU (α := α) (R := R) a i).exch (isCellOp_lunit a i) ur [] v Y).symm
  rw [Zsigma_apply, e, Zlunit_Zcross_Zcounit a ((-1, i) :: ur) i v g, map_neg, map_sum]

/-- A cup `η'_i` that ends at a word `w'`, followed by a normal form at `w'`, is a normal form,
when the closure properties of the normal forms hold at all smaller words. -/
theorem closed_lunit [HasLeftRel α h Q c R] (a : X) (w' : List (Letter I))
    (ih : ∀ w'', Lt w'' w' → Closed k α R a w'') (ur : List (Letter I)) (i : I)
    (v : List (Letter I)) (hw : ur.reverse ++ (1, i) :: (-1, i) :: v = w') (f : UFam k α R a)
    (hf : NF a w' f) : NF a (ur.reverse ++ v) (Zlunit a ur i v f) := by
  subst hw
  have hat := NF.nfAt ur i i v hf
  clear hf
  induction hat with
  | sigma g hg =>
    have C := ih _ (lt_swap ur.reverse i i v)
    have hbub : ∀ (m : ℕ) (g' : UFam k α R a),
        NF a (ur.reverse ++ (-1, i) :: (1, i) :: v) g' →
        NF a (ur.reverse ++ (-1, i) :: (1, i) :: v) (ZbubCW a ((1, i) :: (-1, i) :: ur) i m v g') ∧
        NF a (ur.reverse ++ (-1, i) :: (1, i) :: v)
          (ZbubCCW a ((1, i) :: (-1, i) :: ur) i m v g') :=
      fun m g' hg' => C.bub ((1, i) :: (-1, i) :: ur) i m v (by simp) g' hg'
    have hdots : ∀ (e : ℕ) (Y : UFam k α R a), NF a (ur.reverse ++ (-1, i) :: (1, i) :: v) Y →
        NF a (ur.reverse ++ (-1, i) :: (1, i) :: v) ((Zdot a ((-1, i) :: ur) i v ^ e) Y) := by
      intro e Y hY
      induction e with
      | zero => simpa using hY
      | succ e ihe =>
        rw [pow_succ', Module.End.mul_apply]
        exact C.dot ((-1, i) :: ur) i v (by simp) _ ihe
    rw [Zlunit_Zsigma_self]
    refine NF.neg (NF.sum _ fun n _ => ?_)
    by_cases hn : 0 ≤ h i (wordAct (act α) v a) - 1 + n
    · rw [ZcwBub_of_nonneg a _ i n v hn]
      exact C.unit ur i v rfl _ (hdots _ _ (hbub _ g hg).1)
    · have hD : invSeries k (c (wordAct (act α) v a) i : k)
          (fun b => (ZbubCCW a ((1, i) :: (-1, i) :: ur) i
            (-h i (wordAct (act α) v a) - 1 + b).toNat v : Module.End k (UFam k α R a)))
            (n + 1) n ∈ Algebra.adjoin k (bubAt k α R a ((1, i) :: (-1, i) :: ur) i v) :=
        Algebra.adjoin_mono (by rintro _ ⟨b, rfl⟩; exact ⟨_, Or.inr rfl⟩)
          (invSeries_mem_adjoin _ _ _ _)
      rw [ZcwBub_of_neg a _ i n v (not_le.1 hn), Module.End.mul_apply,
        ← P_Zdot_pow a ((-1, i) :: ur) ((1, i) :: (-1, i) :: ur) i v v (by simp),
        Zunit_P a ur ((1, i) :: (-1, i) :: ur) i v v (by simp)]
      exact C.unit ur i v rfl _ (hdots _ _ (NF.adjoin_bubAt hbub hD hg))
  | cap hij t g hg => exact ((ih _ (lt_remove ur.reverse (1, i) (-1, i) v)).bub ur i t v rfl g hg).1
  | add f g _ _ ihf ihg =>
    rw [map_add]
    exact NF.add _ _ _ ihf ihg
  | smul r f _ ih' =>
    rw [map_smul]
    exact NF.smul _ r _ ih'
  | zero =>
    rw [map_zero]
    exact NF.zero _

end Spanning

end KacMoody
