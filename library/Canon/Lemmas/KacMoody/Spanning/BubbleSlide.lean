/-
Bubble slides through a strand in the 2-category of Khovanov and Lauda.
-/
import Canon.Lemmas.KacMoody.Brundan.MixedPitchfork
import Canon.Lemmas.KacMoody.Spanning.BubbleSlideWrap
import Canon.Lemmas.KacMoody.Spanning.PartialTrace

/-!
# Bubble slides through a strand

In a 2-category presented with the generators of the 2-category of Khovanov and Lauda and
satisfying its relations, a bubble of colour `i` on one side of a strand is a polynomial in
the dot on the strand and the bubbles of colour `i` on its other side. The statements are about
the operators of `KacMoody.UFam` on the families of 2-morphisms; this file treats the strands
`E_j` with `j ≠ i` and concludes.

* `KacMoody.ZbubCW_slide`, `KacMoody.ZbubCCW_slide`: a clockwise bubble slides from the left of
  `E_j` to its right, and a counterclockwise bubble from the right to the left, at the cost of
  the polynomial `Q` in the dot on the strand and the dots on the bubble.
* `KacMoody.sum_ZccwBub_ZbubCW_slide`, `KacMoody.sum_ZcwBub_ZbubCCW_slide`: the braid relation
  of the strands `E_i E_j E_i`, closed up to a figure eight around the strand `E_j`, the curl
  of the figure eight being a left curl or a right curl. They give the two slides in the other
  directions: the counterclockwise bubbles from the left to the right and the clockwise bubbles
  from the right to the left.
* `KacMoody.slideAlg a ur j v S`: the algebra of the polynomials in the projection onto the
  entries at the word of the strand, the dot on the strand and the operators of `S`.
* `KacMoody.ZbubCW_mem_slideAlg_of_ne`, `KacMoody.ZbubCCW_mem_slideAlg_of_ne`: the bubbles on
  the left of the strand lie in the `slideAlg` of the bubbles of the same colour on its right.
* `KacMoody.ZbubCW_right_mem_slideAlg_of_ne`, `KacMoody.ZbubCCW_right_mem_slideAlg_of_ne`: the
  bubbles on the right of the strand lie in the `slideAlg` of the bubbles of the same colour on
  its left.
* `KacMoody.Spanning.bubbleSlide`: the bubble slide `KacMoody.Spanning.BubbleSlide` through
  every letter, for all colours.
-/

universe u v w

open PresentedBicategory

namespace KacMoody

open Spanning (bubAt)

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {Q : I → I → MvPolynomial (Fin 2) k} {h : I → X →+ ℤ} {c : X → I → kˣ}

section Finger

/-- A power of a dot on a strand `E_j` passes through a cup `η'_i` on its right. -/
theorem Zlunit_Zdots (a : X) (ur : List (Letter I)) (i j : I) (v : List (Letter I)) (n : ℕ)
    (f : UFam k α R a) :
    Zlunit a ((1, j) :: ur) i v ((Zdot a ur j ((1, i) :: (-1, i) :: v) ^ n) f) =
      (Zdot a ur j v ^ n) (Zlunit a ((1, j) :: ur) i v f) :=
  (pow_apply_comm_left (fun g => IsCellOp.exch (isCellOp_dot a j) (isCellOp_lunit a i) ur [] v g)
    n f).symm

/-- A clockwise bubble of colour `i` on the left of a strand `E_j` of another colour slides to
its right: with `Q_ji = ∑ q_m u^(m 0) v^(m 1)`, the bubble with `n` dots on the left is the sum
of `q_m` times `m 0` dots on the strand and the bubble with `n + m 1` dots on the right. -/
theorem ZbubCW_slide [HasCoreRel α Q R] [HasLeftRel α h Q c R]
    (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
    (a : X) (ur : List (Letter I)) {i j : I} (hij : i ≠ j) (n : ℕ) (v : List (Letter I))
    (f : UFam k α R a) :
    ZbubCW a ur i n ((1, j) :: v) f =
      ∑ m ∈ (Q j i).support, (Q j i).coeff m •
        (Zdot a ur j v ^ m 0) (ZbubCW a ((1, j) :: ur) i (n + m 1) v f) := by
  rw [ZbubCW_apply, ← Zlunit_P a ur ((1, i) :: ur) i ((1, j) :: v) ((-1, i) :: (1, j) :: v)
      (by simp), ← Zsigma'_Zsigma_of_ne a ((1, i) :: ur) hij.symm v, Zlunit_Zsigma',
    Zcross_Zsigma_Zdots_Zcounit hQsymm a ur hij.symm v n f, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, Zlunit_Zdots, ZbubCW_apply]

/-- A counterclockwise bubble of colour `i` on the right of a strand `E_j` of another colour
slides to its left: with `Q_ij = ∑ q_m u^(m 0) v^(m 1)`, the bubble with `n` dots on the right
is the sum of `q_m` times `m 1` dots on the strand and the bubble with `n + m 0` dots on the
left. -/
theorem ZbubCCW_slide [HasCoreRel α Q R] [HasLeftRel α h Q c R]
    (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
    (a : X) (ur : List (Letter I)) {i j : I} (hij : i ≠ j) (n : ℕ) (v : List (Letter I))
    (f : UFam k α R a) :
    ZbubCCW a ((1, j) :: ur) i n v f =
      ∑ m ∈ (Q i j).support, (Q i j).coeff m •
        ZbubCCW a ur i (n + m 0) ((1, j) :: v) ((Zdot a ur j v ^ m 1) f) := by
  have e1 : ∀ g : UFam k α R a, Zlcounit a ur i ((1, j) :: v) (Zdot a ur j v g) =
      Zdot a ((1, i) :: (-1, i) :: ur) j v (Zlcounit a ur i ((1, j) :: v) g) :=
    fun g => IsCellOp.exch (isCellOp_lcounit a i) (isCellOp_dot a j) ur [] v g
  rw [ZbubCCW_apply, ← P_Zlcounit a ((1, j) :: ur) ur i v ((1, j) :: (-1, i) :: (1, i) :: v)
      (by simp), ← Zsigma_Zsigma'_of_ne a ur hij.symm ((1, i) :: v), Zsigma'_Zlcounit,
    Zunit_Zdots_Zsigma_Zcross hQsymm a ur hij.symm v n]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [ZbubCCW_apply, pow_apply_comm_right e1]

end Finger

section Braid

/-- The letters `E_i F_i` do not change the weight of a region. -/
theorem wordAct_E_F (a : X) (i : I) (v : List (Letter I)) :
    wordAct (act α) ((1, i) :: (-1, i) :: v) a = wordAct (act α) v a := by
  rw [wordAct_cons, wordAct_cons, act_one, act_neg_one, sub_add_cancel]

/-- The weight on the left of `E_i E_j F_i` is the weight on the left of `E_j`. -/
theorem wordAct_E_E_F (a : X) (i j : I) (v : List (Letter I)) :
    wordAct (act α) ((1, i) :: (1, j) :: (-1, i) :: v) a = wordAct (act α) ((1, j) :: v) a := by
  rw [wordAct_cons, wordAct_cons, wordAct_cons, wordAct_cons, act_one, act_one, act_neg_one,
    act_one]
  abel

/-- The braid relation of the strands `E_i E_j E_i`, closed up on both sides of a strand `E_j`:
the sum over the degrees `g ≤ ⟨h_i, μ⟩` of the counterclockwise bubbles on the right of `E_j`,
each with the clockwise bubble that has `⟨h_i, μ⟩ - g + n` dots, is expressed by the
counterclockwise bubbles on the left of `E_j`, dots on `E_j` and clockwise bubbles on its
right. Here `μ` is the weight on the right of the strand and `Q_ij = ∑ q_m u^(m 0) v^(m 1)`. -/
theorem sum_ZccwBub_ZbubCW_slide [HasCoreRel α Q R] [HasLeftRel α h Q c R] (a : X)
    (ur : List (Letter I)) {i j : I} (hij : i ≠ j) (n : ℕ) (v : List (Letter I))
    (f : UFam k α R a) :
    ∑ g ∈ Finset.range (h i (wordAct (act α) v a) + 1).toNat,
        ZccwBub h c a ((1, j) :: ur) i g v
          (ZbubCW a ((1, j) :: ur) i ((h i (wordAct (act α) v a) + 1).toNat - 1 - g + n) v f) =
      ∑ g ∈ Finset.range (h i (wordAct (act α) ((1, j) :: v) a) + 1).toNat,
          ZccwBub h c a ur i g ((1, j) :: v)
            (∑ m ∈ (Q i j).support, (Q i j).coeff m • (Zdot a ur j v ^ m 1)
              (ZbubCW a ((1, j) :: ur) i
                (m 0 + ((h i (wordAct (act α) ((1, j) :: v) a) + 1).toNat - 1 - g + n)) v f)) +
        ∑ m ∈ (Q i j).support, (Q i j).coeff m • ∑ r ∈ Finset.range (m 0),
          ZbubCCW a ur i r ((1, j) :: v)
            ((Zdot a ur j v ^ m 1) (ZbubCW a ((1, j) :: ur) i (m 0 - 1 - r + n) v f)) := by
  -- the closed diagram: a left curl on the strand `E_i` of a clockwise bubble on the right
  have eval1 : Zlunit a ((1, j) :: ur) i v (Zunit a ((1, j) :: ur) i ((1, i) :: (-1, i) :: v)
      (Zcross a ((-1, i) :: (1, j) :: ur) i i ((-1, i) :: v)
        (Zlcounit a ((1, j) :: ur) i ((1, i) :: (-1, i) :: v)
          ((Zdot a ((1, j) :: ur) i ((-1, i) :: v) ^ n) (Zcounit a ((1, j) :: ur) i v f))))) =
      ∑ g ∈ Finset.range (h i (wordAct (act α) v a) + 1).toNat,
        ZccwBub h c a ((1, j) :: ur) i g v
          (ZbubCW a ((1, j) :: ur) i ((h i (wordAct (act α) v a) + 1).toNat - 1 - g + n) v f) := by
    have ex1 : ∀ (g : ℕ) (Z : UFam k α R a), Zlunit a ((1, j) :: ur) i v
        (ZccwBub h c a ((1, j) :: ur) i g ((1, i) :: (-1, i) :: v) Z) =
        ZccwBub h c a ((1, j) :: ur) i g v (Zlunit a ((1, j) :: ur) i v Z) := fun g Z =>
      (IsSpanOp.exch (isSpanOp_ccwBub h c a i g) (isCellOp_lunit a i).isSpanOp ((1, j) :: ur) []
        v Z).symm
    rw [Zunit_Zcross_Zlcounit, wordAct_E_F, map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [ex1, pow_apply_pow, ZbubCW_apply]
  rw [← eval1]
  -- pull the strand `E_j` into the curl
  have ex2 : ∀ Z : UFam k α R a, Zsigma' a ur j i ((1, i) :: (1, i) :: (-1, i) :: v)
      (Zcross a ((-1, i) :: (1, j) :: ur) i i ((-1, i) :: v) Z) =
      Zcross a ((1, j) :: (-1, i) :: ur) i i ((-1, i) :: v)
        (Zsigma' a ur j i ((1, i) :: (1, i) :: (-1, i) :: v) Z) := fun Z =>
    IsCellOp.exch (isCellOp_sigma' a j i) (isCellOp_cross a i i) ur [] ((-1, i) :: v) Z
  rw [← P_Zcross a ((-1, i) :: (1, j) :: ur) ur i i ((-1, i) :: v)
      ((1, j) :: (-1, i) :: (1, i) :: (1, i) :: (-1, i) :: v) (by simp),
    ← Zsigma_Zsigma'_of_ne a ur hij.symm ((1, i) :: (1, i) :: (-1, i) :: v), Zunit_Zsigma, ex2,
    Zsigma'_Zlcounit, Zcross_braid (Q := Q) a ((-1, i) :: ur) i j ((-1, i) :: v), map_add,
    map_add]
  congr 1
  · -- the other side of the braid relation: a left curl on the left of `E_j`
    have ex3 : ∀ Z : UFam k α R a, Zcross a ((1, i) :: (-1, i) :: ur) i j ((-1, i) :: v)
        (Zlcounit a ur i ((1, j) :: (1, i) :: (-1, i) :: v) Z) =
        Zlcounit a ur i ((1, i) :: (1, j) :: (-1, i) :: v) (Zcross a ur i j ((-1, i) :: v) Z) :=
      fun Z => (IsCellOp.exch (isCellOp_lcounit a i) (isCellOp_cross a i j) ur []
        ((-1, i) :: v) Z).symm
    rw [sw_unit_cross_0, ex3, Zunit_Zcross_Zlcounit a ur i ((1, j) :: (-1, i) :: v),
      wordAct_E_E_F, map_sum, map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    have ex4 : ∀ Z : UFam k α R a, Zcross a ur j i ((-1, i) :: v)
        (ZccwBub h c a ur i g ((1, i) :: (1, j) :: (-1, i) :: v) Z) =
        ZccwBub h c a ur i g ((1, j) :: (1, i) :: (-1, i) :: v)
          (Zcross a ur j i ((-1, i) :: v) Z) := fun Z =>
      (IsSpanOp.exch (isSpanOp_ccwBub h c a i g) (isCellOp_cross a j i).isSpanOp ur []
        ((-1, i) :: v) Z).symm
    have ex5 : ∀ Z : UFam k α R a, Zlunit a ((1, j) :: ur) i v
        (ZccwBub h c a ur i g ((1, j) :: (1, i) :: (-1, i) :: v) Z) =
        ZccwBub h c a ur i g ((1, j) :: v) (Zlunit a ((1, j) :: ur) i v Z) := fun Z =>
      (IsSpanOp.exch (isSpanOp_ccwBub h c a i g) (isCellOp_lunit a i).isSpanOp ur [(1, j)]
        v Z).symm
    rw [ex4, ex5, Zdots_Zcross_of_ne a ur hij ((-1, i) :: v), Zcross_Zcross a ur j i ((-1, i) :: v)]
    congr 1
    simp only [KLRAlgebra.evalTwo, LinearMap.sum_apply, LinearMap.smul_apply,
      Module.End.mul_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    rw [Zlunit_P a _ _ _ _ _ (by simp), ← sw_dots_dots_0, Zlunit_Zdots, pow_apply_pow,
      pow_apply_pow, ZbubCW_apply, add_assoc]
  · -- the divided difference: a counterclockwise bubble on the left of `E_j`
    have ex6 : ∀ Z : UFam k α R a, Zlcounit a ur i ((1, j) :: (1, i) :: (-1, i) :: v)
        (Zdot a ur j ((1, i) :: (-1, i) :: v) Z) =
        Zdot a ((1, i) :: (-1, i) :: ur) j ((1, i) :: (-1, i) :: v)
          (Zlcounit a ur i ((1, j) :: (1, i) :: (-1, i) :: v) Z) := fun Z =>
      IsCellOp.exch (isCellOp_lcounit a i) (isCellOp_dot a j) ur [] ((1, i) :: (-1, i) :: v) Z
    have ex7 : ∀ Z : UFam k α R a, Zlcounit a ur i ((1, j) :: (1, i) :: (-1, i) :: v)
        (Zdot a ((1, j) :: ur) i ((-1, i) :: v) Z) =
        Zdot a ((1, j) :: (1, i) :: (-1, i) :: ur) i ((-1, i) :: v)
          (Zlcounit a ur i ((1, j) :: (1, i) :: (-1, i) :: v) Z) := fun Z =>
      IsCellOp.exch (isCellOp_lcounit a i) (isCellOp_dot a i) ur [(1, j)] ((-1, i) :: v) Z
    simp only [KLRAlgebra.divDiff, LinearMap.sum_apply, LinearMap.smul_apply,
      Module.End.mul_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    have ex8 : ∀ Z : UFam k α R a, Zlunit a ((1, j) :: ur) i v
        (ZbubCCW a ur i r ((1, j) :: (1, i) :: (-1, i) :: v) Z) =
        ZbubCCW a ur i r ((1, j) :: v) (Zlunit a ((1, j) :: ur) i v Z) := fun Z =>
      (IsSpanOp.exch (Spanning.isSpanOp_bubCCW a i r) (isCellOp_lunit a i).isSpanOp ur [(1, j)]
        v Z).symm
    rw [Zunit_P a _ _ _ _ _ (by simp), ← pow_apply_comm_right ex6, ← pow_apply_comm_right ex7,
      ← ZbubCCW_apply, ex8, ← sw_dots_dots_0, Zlunit_Zdots, pow_apply_pow, ZbubCW_apply]

/-- The braid relation of the strands `E_i E_j E_i`, closed up on both sides of a strand `E_j`,
in its mirror form: the sum over the degrees `g ≤ -⟨h_i, μ'⟩` of the clockwise bubbles on the
left of `E_j`, each with the counterclockwise bubble that has `-⟨h_i, μ'⟩ - g + n` dots, is
the same sum on the right of `E_j`, up to the counterclockwise bubbles on the left of `E_j`,
dots on `E_j` and clockwise bubbles on its right. Here `μ'` is the weight on the left of the
strand and `Q_ij = ∑ q_m u^(m 0) v^(m 1)`. -/
theorem sum_ZcwBub_ZbubCCW_slide [HasCoreRel α Q R] [HasLeftRel α h Q c R]
    (a : X) (ur : List (Letter I)) {i j : I} (hij : i ≠ j) (n : ℕ) (v : List (Letter I))
    (f : UFam k α R a) :
    ∑ g ∈ Finset.range (1 - h i (wordAct (act α) ((1, j) :: v) a)).toNat,
        ZcwBub h c a ur i g ((1, j) :: v)
          (ZbubCCW a ur i ((1 - h i (wordAct (act α) ((1, j) :: v) a)).toNat - 1 - g + n)
            ((1, j) :: v) f) =
      ∑ g ∈ Finset.range (1 - h i (wordAct (act α) v a)).toNat,
          ZcwBub h c a ((1, j) :: ur) i g v
            (ZbubCCW a ((1, j) :: ur) i ((1 - h i (wordAct (act α) v a)).toNat - 1 - g + n) v f) +
        ∑ m ∈ (Q i j).support, (Q i j).coeff m • ∑ r ∈ Finset.range (m 0),
          ZbubCW a ((1, j) :: ur) i (m 0 - 1 - r) v
            (ZbubCCW a ur i (r + n) ((1, j) :: v) ((Zdot a ur j v ^ m 1) f)) := by
  -- the closed diagram: a right curl on the strand `E_i` of a counterclockwise bubble on the left
  have evalM : Zunit a ur i ((1, j) :: v) (Zlunit a ((1, i) :: (-1, i) :: ur) i ((1, j) :: v)
      (Zcross a ((-1, i) :: ur) i i ((-1, i) :: (1, j) :: v)
        (Zcounit a ((1, i) :: (-1, i) :: ur) i ((1, j) :: v)
          ((Zdot a ((-1, i) :: ur) i ((1, j) :: v) ^ n) (Zlcounit a ur i ((1, j) :: v) f))))) =
      -∑ g ∈ Finset.range (1 - h i (wordAct (act α) ((1, j) :: v) a)).toNat,
        ZcwBub h c a ur i g ((1, j) :: v)
          (ZbubCCW a ur i ((1 - h i (wordAct (act α) ((1, j) :: v) a)).toNat - 1 - g + n)
            ((1, j) :: v) f) := by
    have ex1 : ∀ (g : ℕ) (Z : UFam k α R a), Zunit a ur i ((1, j) :: v)
        (ZcwBub h c a ((1, i) :: (-1, i) :: ur) i g ((1, j) :: v) Z) =
        ZcwBub h c a ur i g ((1, j) :: v) (Zunit a ur i ((1, j) :: v) Z) := fun g Z =>
      IsSpanOp.exch (isCellOp_unit a i).isSpanOp (isSpanOp_cwBub h c a i g) ur [] ((1, j) :: v) Z
    rw [Zlunit_Zcross_Zcounit, map_neg, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [swU_dots_cwBub_0, ex1, pow_apply_pow, ZbubCCW_apply]
  suffices hh : Zunit a ur i ((1, j) :: v) (Zlunit a ((1, i) :: (-1, i) :: ur) i ((1, j) :: v)
      (Zcross a ((-1, i) :: ur) i i ((-1, i) :: (1, j) :: v)
        (Zcounit a ((1, i) :: (-1, i) :: ur) i ((1, j) :: v)
          ((Zdot a ((-1, i) :: ur) i ((1, j) :: v) ^ n) (Zlcounit a ur i ((1, j) :: v) f))))) =
      -∑ g ∈ Finset.range (1 - h i (wordAct (act α) v a)).toNat,
          ZcwBub h c a ((1, j) :: ur) i g v
            (ZbubCCW a ((1, j) :: ur) i ((1 - h i (wordAct (act α) v a)).toNat - 1 - g + n) v f) -
        ∑ m ∈ (Q i j).support, (Q i j).coeff m • ∑ r ∈ Finset.range (m 0),
          ZbubCW a ((1, j) :: ur) i (m 0 - 1 - r) v
            (ZbubCCW a ur i (r + n) ((1, j) :: v) ((Zdot a ur j v ^ m 1) f)) by
    rw [← neg_inj, ← evalM, hh, neg_add']
  -- pull the strand `E_j` into the curl
  have exB : ∀ Z : UFam k α R a, Zsigma a ((1, i) :: (1, i) :: (-1, i) :: ur) j i v
      (Zcross a ((-1, i) :: ur) i i ((-1, i) :: (1, j) :: v) Z) =
      Zcross a ((-1, i) :: ur) i i ((1, j) :: (-1, i) :: v)
        (Zsigma a ((1, i) :: (1, i) :: (-1, i) :: ur) j i v Z) := fun Z =>
    (IsCellOp.exch (isCellOp_cross a i i) (isCellOp_sigma a j i) ((-1, i) :: ur) [] v Z).symm
  rw [← P_Zcross a ((-1, i) :: ur) ((1, i) :: (1, i) :: (-1, i) :: ur) i i
      ((-1, i) :: (1, j) :: v) ((-1, i) :: (1, j) :: v) (by simp),
    ← Zsigma'_Zsigma_of_ne a ((1, i) :: (1, i) :: (-1, i) :: ur) hij.symm v, Zlunit_Zsigma', exB,
    Zsigma_Zcounit,
    eq_sub_of_add_eq (Zcross_braid (Q := Q) a ((-1, i) :: ur) i j ((-1, i) :: v) _).symm,
    map_sub, map_sub]
  congr 1
  · -- the other side of the braid relation: a right curl on the right of `E_j`
    have exC1 : ∀ Z : UFam k α R a, Zlunit a ((1, j) :: (1, i) :: (-1, i) :: ur) i v
        (Zcross a ((-1, i) :: ur) i j ((1, i) :: (-1, i) :: v) Z) =
        Zcross a ((-1, i) :: ur) i j v (Zlunit a ((1, i) :: (1, j) :: (-1, i) :: ur) i v Z) :=
      fun Z => (IsCellOp.exch (isCellOp_cross a i j) (isCellOp_lunit a i) ((-1, i) :: ur) []
        v Z).symm
    have exC2 : ∀ Z : UFam k α R a, Zcross a ((-1, i) :: ur) j i ((1, i) :: (-1, i) :: v)
        (Zcounit a ((1, j) :: (1, i) :: (-1, i) :: ur) i v Z) =
        Zcounit a ((1, i) :: (1, j) :: (-1, i) :: ur) i v (Zcross a ((-1, i) :: ur) j i v Z) :=
      fun Z => IsCellOp.exch (isCellOp_cross a j i) (isCellOp_counit a i) ((-1, i) :: ur) [] v Z
    rw [exC1, exC2, Zlunit_Zcross_Zcounit a ((1, j) :: (-1, i) :: ur) i v, map_neg, map_neg,
      map_sum, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    have exD1 : ∀ Z : UFam k α R a, Zcross a ((-1, i) :: ur) i j v
        (ZcwBub h c a ((1, i) :: (1, j) :: (-1, i) :: ur) i g v Z) =
        ZcwBub h c a ((1, j) :: (1, i) :: (-1, i) :: ur) i g v
          (Zcross a ((-1, i) :: ur) i j v Z) := fun Z =>
      IsSpanOp.exch (isCellOp_cross a i j).isSpanOp (isSpanOp_cwBub h c a i g) ((-1, i) :: ur) []
        v Z
    have exD2 : ∀ Z : UFam k α R a, Zunit a ur i ((1, j) :: v)
        (ZcwBub h c a ((1, j) :: (1, i) :: (-1, i) :: ur) i g v Z) =
        ZcwBub h c a ((1, j) :: ur) i g v (Zunit a ur i ((1, j) :: v) Z) := fun Z =>
      IsSpanOp.exch (isCellOp_unit a i).isSpanOp (isSpanOp_cwBub h c a i g) ur [(1, j)] v Z
    rw [swU_dots_cwBub_0, exD1, exD2]
    congr 1
    rw [← Zdots_Zcross_of_ne' a ((-1, i) :: ur) hij.symm v n, pow_apply_pow, ZbubCCW_apply,
      ← P_Zlcounit a ((1, j) :: ur) ur i v ((1, j) :: (-1, i) :: (1, i) :: v) (by simp),
      ← Zsigma_Zsigma'_of_ne a ur hij.symm ((1, i) :: v), Zsigma'_Zlcounit, ← sw_sigma_dots_0,
      Zunit_Zsigma]
  · -- the divided difference: a clockwise bubble on the right of `E_j`
    simp only [KLRAlgebra.divDiff, LinearMap.sum_apply, LinearMap.smul_apply,
      Module.End.mul_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    have exA : ∀ Z : UFam k α R a, Zdot a ((-1, i) :: ur) i ((1, j) :: v)
        (Zlunit a ((1, j) :: (1, i) :: (-1, i) :: ur) i v Z) =
        Zlunit a ((1, j) :: (1, i) :: (-1, i) :: ur) i v
          (Zdot a ((-1, i) :: ur) i ((1, j) :: (1, i) :: (-1, i) :: v) Z) := fun Z =>
      IsCellOp.exch (isCellOp_dot a i) (isCellOp_lunit a i) ((-1, i) :: ur) [(1, j)] v Z
    have exE2 : ∀ Z : UFam k α R a, Zdot a ((-1, i) :: ur) i ((1, j) :: v)
        (ZbubCW a ((1, j) :: (1, i) :: (-1, i) :: ur) i (m 0 - 1 - r) v Z) =
        ZbubCW a ((1, j) :: (1, i) :: (-1, i) :: ur) i (m 0 - 1 - r) v
          (Zdot a ((-1, i) :: ur) i ((1, j) :: v) Z) := fun Z =>
      IsSpanOp.exch (isCellOp_dot a i).isSpanOp (Spanning.isSpanOp_bubCW a i (m 0 - 1 - r))
        ((-1, i) :: ur) [(1, j)] v Z
    have exE3 : ∀ Z : UFam k α R a, Zunit a ur i ((1, j) :: v)
        (ZbubCW a ((1, j) :: (1, i) :: (-1, i) :: ur) i (m 0 - 1 - r) v Z) =
        ZbubCW a ((1, j) :: ur) i (m 0 - 1 - r) v (Zunit a ur i ((1, j) :: v) Z) := fun Z =>
      IsSpanOp.exch (isCellOp_unit a i).isSpanOp (Spanning.isSpanOp_bubCW a i (m 0 - 1 - r)) ur
        [(1, j)] v Z
    rw [Zlunit_P a _ _ _ _ _ (by simp), ← pow_apply_comm_left exA r, ← sw_dots_dots_0,
      Zlunit_Zdots, ← ZbubCW_apply, swU_dots_bubCW_0, pow_apply_comm_left exE2 r, exE3]
    congr 1
    rw [ZbubCCW_apply, swU_lcounit_dots_0, ← sw_dots_dots_0, pow_apply_pow]

end Braid

section Algebra

/-- If all terms of a finite sum but one lie in a subalgebra, and that one differs from `W` by
an element of it, then the sum differs from `W` by an element of it. -/
theorem sum_sub_mem_of_mem {B : Type*} [Ring B] [Algebra k B] (S : Subalgebra k B)
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (F : ι → B) {i₀ : ι} (hi₀ : i₀ ∈ s) (W : B)
    (h0 : F i₀ - W ∈ S) (hrest : ∀ i ∈ s, i ≠ i₀ → F i ∈ S) : ∑ i ∈ s, F i - W ∈ S := by
  rw [← Finset.add_sum_erase s F hi₀, add_sub_right_comm]
  exact S.add_mem h0 (S.sum_mem fun i hi => hrest i (Finset.mem_of_mem_erase hi)
    (Finset.ne_of_mem_erase hi))

/-- A subalgebra that contains the projection onto the entries at the word of a region and the
clockwise bubbles of colour `i` of the region contains its fake counterclockwise bubbles. -/
theorem ZccwBub_mem_of_neg {a : X} (A : Subalgebra k (Module.End k (UFam k α R a)))
    (ur : List (Letter I)) (i : I) (v : List (Letter I)) (hP : P a ur v ∈ A)
    (hCW : ∀ n, ZbubCW a ur i n v ∈ A) {g : ℕ}
    (hg : -h i (wordAct (act α) v a) - 1 + g < 0) : ZccwBub h c a ur i g v ∈ A := by
  rw [ZccwBub_of_neg a ur i g v hg]
  exact A.mul_mem hP (Algebra.adjoin_le (Set.range_subset_iff.2 fun b => hCW _)
    (invSeries_mem_adjoin _ _ _ _))

/-- A subalgebra that contains the projection onto the entries at the word of a region and the
counterclockwise bubbles of colour `i` of the region contains its fake clockwise bubbles. -/
theorem ZcwBub_mem_of_neg {a : X} (A : Subalgebra k (Module.End k (UFam k α R a)))
    (ur : List (Letter I)) (i : I) (v : List (Letter I)) (hP : P a ur v ∈ A)
    (hCCW : ∀ n, ZbubCCW a ur i n v ∈ A) {g : ℕ}
    (hg : h i (wordAct (act α) v a) - 1 + g < 0) : ZcwBub h c a ur i g v ∈ A := by
  rw [ZcwBub_of_neg a ur i g v hg]
  exact A.mul_mem hP (Algebra.adjoin_le (Set.range_subset_iff.2 fun b => hCCW _)
    (invSeries_mem_adjoin _ _ _ _))

/-- The subalgebra of the operators on the families of 2-morphisms generated by the projection
onto the entries at the word `ur.reverse ++ E_j v`, the dot on the strand `E_j` between the
words `ur.reverse` and `v`, and a set `S` of operators. -/
def slideAlg (a : X) (ur : List (Letter I)) (j : I) (v : List (Letter I))
    (S : Set (Module.End k (UFam k α R a))) : Subalgebra k (Module.End k (UFam k α R a)) :=
  Algebra.adjoin k (insert (P a ur ((1, j) :: v)) (insert (Zdot a ur j v) S))

/-- The projection onto the entries at the word of the strand lies in `slideAlg`. -/
theorem P_mem_slideAlg (a : X) (ur : List (Letter I)) (j : I) (v : List (Letter I))
    (S : Set (Module.End k (UFam k α R a))) : P a ur ((1, j) :: v) ∈ slideAlg a ur j v S :=
  Algebra.subset_adjoin (Set.mem_insert _ _)

/-- The dot on the strand lies in `slideAlg`. -/
theorem Zdot_mem_slideAlg (a : X) (ur : List (Letter I)) (j : I) (v : List (Letter I))
    (S : Set (Module.End k (UFam k α R a))) : Zdot a ur j v ∈ slideAlg a ur j v S :=
  Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))

/-- The clockwise bubbles of a region lie in the `slideAlg` of the bubbles of the region. -/
theorem ZbubCW_mem_slideAlg (a : X) (ur : List (Letter I)) (j : I) (v ur' : List (Letter I))
    (i : I) (n : ℕ) (v' : List (Letter I)) :
    ZbubCW a ur' i n v' ∈ slideAlg a ur j v (bubAt k α R a ur' i v') :=
  Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨n, Or.inl rfl⟩))

/-- The counterclockwise bubbles of a region lie in the `slideAlg` of the bubbles of the
region. -/
theorem ZbubCCW_mem_slideAlg (a : X) (ur : List (Letter I)) (j : I) (v ur' : List (Letter I))
    (i : I) (n : ℕ) (v' : List (Letter I)) :
    ZbubCCW a ur' i n v' ∈ slideAlg a ur j v (bubAt k α R a ur' i v') :=
  Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨n, Or.inr rfl⟩))

/-- The clockwise bubbles of every degree, real or fake, of a region on a side of the strand
lie in the `slideAlg` of the bubbles of the region. -/
theorem ZcwBub_mem_slideAlg (a : X) (ur : List (Letter I)) (j : I) (v ur' : List (Letter I))
    (i : I) (v' : List (Letter I))
    (hw : (P a ur' v' : Module.End k (UFam k α R a)) = P a ur ((1, j) :: v)) (n : ℕ) :
    ZcwBub h c a ur' i n v' ∈ slideAlg a ur j v (bubAt k α R a ur' i v') := by
  by_cases hn : 0 ≤ h i (wordAct (act α) v' a) - 1 + n
  · rw [ZcwBub_of_nonneg a _ i n v' hn]
    exact ZbubCW_mem_slideAlg a ur j v ur' i _ v'
  · exact ZcwBub_mem_of_neg _ ur' i v' (hw ▸ P_mem_slideAlg a ur j v _)
      (fun b => ZbubCCW_mem_slideAlg a ur j v ur' i b v') (not_le.1 hn)

/-- The counterclockwise bubbles of every degree, real or fake, of a region on a side of the
strand lie in the `slideAlg` of the bubbles of the region. -/
theorem ZccwBub_mem_slideAlg (a : X) (ur : List (Letter I)) (j : I) (v ur' : List (Letter I))
    (i : I) (v' : List (Letter I))
    (hw : (P a ur' v' : Module.End k (UFam k α R a)) = P a ur ((1, j) :: v)) (n : ℕ) :
    ZccwBub h c a ur' i n v' ∈ slideAlg a ur j v (bubAt k α R a ur' i v') := by
  by_cases hn : 0 ≤ -h i (wordAct (act α) v' a) - 1 + n
  · rw [ZccwBub_of_nonneg a _ i n v' hn]
    exact ZbubCCW_mem_slideAlg a ur j v ur' i _ v'
  · exact ZccwBub_mem_of_neg _ ur' i v' (hw ▸ P_mem_slideAlg a ur j v _)
      (fun b => ZbubCW_mem_slideAlg a ur j v ur' i b v') (not_le.1 hn)

end Algebra

section Distinct

variable (C : QuantumGroup.CartanDatum I)

/-- A clockwise bubble of colour `i` on the left of a strand `E_j` of another colour is a
combination of dots on the strand and clockwise bubbles on its right. -/
theorem ZbubCW_mem_slideAlg_of_ne [HasCoreRel α Q R] [HasLeftRel α h Q c R]
    (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
    (a : X) (ur : List (Letter I)) {i j : I} (hij : i ≠ j) (n : ℕ) (v : List (Letter I)) :
    (ZbubCW a ur i n ((1, j) :: v) : Module.End k (UFam k α R a)) ∈
      slideAlg a ur j v (bubAt k α R a ((1, j) :: ur) i v) := by
  have e : (ZbubCW a ur i n ((1, j) :: v) : Module.End k (UFam k α R a)) =
      ∑ m ∈ (Q j i).support, (Q j i).coeff m •
        (Zdot a ur j v ^ m 0 * ZbubCW a ((1, j) :: ur) i (n + m 1) v) := by
    refine LinearMap.ext fun f => ?_
    rw [ZbubCW_slide hQsymm a ur hij n v f]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply]
  rw [e]
  exact Subalgebra.sum_mem _ fun m _ => Subalgebra.smul_mem _ (Subalgebra.mul_mem _
    (Subalgebra.pow_mem _ (Zdot_mem_slideAlg a ur j v _) _)
    (ZbubCW_mem_slideAlg a ur j v ((1, j) :: ur) i _ v)) _

/-- A counterclockwise bubble of colour `i` on the left of a strand `E_j` of another colour is
a polynomial in the dot on the strand and the bubbles on its right. -/
theorem ZbubCCW_mem_slideAlg_of_ne [HasCoreRel α Q R] [HasLeftRel α h Q c R]
    (hα : ∀ i j, h i (α j) = C.cartan i j)
    (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
    (hQ : ∀ i j, i ≠ j →
      MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j] (Q i j)
        (-(2 * C.pairing i j)))
    (ht : ∀ i j, i ≠ j → IsUnit ((Q i j).coeff (Finsupp.single 0 (-C.cartan i j).toNat)))
    (a : X) (ur : List (Letter I)) {i j : I} (hij : i ≠ j) (n : ℕ) (v : List (Letter I)) :
    (ZbubCCW a ur i n ((1, j) :: v) : Module.End k (UFam k α R a)) ∈
      slideAlg a ur j v (bubAt k α R a ((1, j) :: ur) i v) := by
  classical
  obtain ⟨t, ht'⟩ := ht i j hij
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  by_cases hsup : Finsupp.single 0 (-C.cartan i j).toNat ∈ (Q i j).support
  swap
  · have h0 : (t : k) = 0 := by rw [ht']; exact MvPolynomial.notMem_support_iff.1 hsup
    have hz : (ZbubCCW a ur i n ((1, j) :: v) : Module.End k (UFam k α R a)) = 0 := by
      rw [← one_smul k (ZbubCCW a ur i n ((1, j) :: v)), ← t.inv_mul, h0, mul_zero, zero_smul]
    rw [hz]
    exact Subalgebra.zero_mem _
  have hs0 : (Finsupp.single 0 (-C.cartan i j).toNat : Fin 2 →₀ ℕ) 0 = (-C.cartan i j).toNat := by
    simp
  have hs1 : (Finsupp.single 0 (-C.cartan i j).toNat : Fin 2 →₀ ℕ) 1 = 0 := by simp
  have hlt : ∀ m ∈ (Q i j).support, m ≠ Finsupp.single 0 (-C.cartan i j).toNat →
      m 0 < (-C.cartan i j).toNat := fun m hm hne =>
    lt_of_le_of_ne (fst_le_of_mem_support_Q C hQ hij hm)
      fun h0 => hne (eq_single_zero_of_mem_support_Q C hQ hij hm h0)
  by_cases hnd : (-C.cartan i j).toNat ≤ n
  · -- the finger move
    have e : (ZbubCCW a ((1, j) :: ur) i (n - (-C.cartan i j).toNat) v :
        Module.End k (UFam k α R a)) =
        ∑ m ∈ (Q i j).support, (Q i j).coeff m •
          (ZbubCCW a ur i (n - (-C.cartan i j).toNat + m 0) ((1, j) :: v) *
            Zdot a ur j v ^ m 1) := by
      refine LinearMap.ext fun f => ?_
      rw [ZbubCCW_slide hQsymm a ur hij _ v f]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply]
    have key := sum_sub_mem_of_mem (slideAlg a ur j v (bubAt k α R a ((1, j) :: ur) i v))
      (Q i j).support
      (fun m => (Q i j).coeff m •
        (ZbubCCW a ur i (n - (-C.cartan i j).toNat + m 0) ((1, j) :: v) * Zdot a ur j v ^ m 1))
      hsup ((t : k) • ZbubCCW a ur i n ((1, j) :: v))
      (by
        beta_reduce
        rw [hs0, hs1, pow_zero, mul_one, Nat.sub_add_cancel hnd, ← ht', sub_self]
        exact Subalgebra.zero_mem _)
      (fun m hm hne => Subalgebra.smul_mem _ (Subalgebra.mul_mem _
        (ih _ (by have := hlt m hm hne; omega))
        (Subalgebra.pow_mem _ (Zdot_mem_slideAlg a ur j v _) _)) _)
    rw [← e] at key
    have h1 : (t : k) • ZbubCCW a ur i n ((1, j) :: v) ∈
        slideAlg a ur j v (bubAt k α R a ((1, j) :: ur) i v) := by
      have := Subalgebra.sub_mem _
        (ZbubCCW_mem_slideAlg a ur j v ((1, j) :: ur) i (n - (-C.cartan i j).toNat) v) key
      rwa [sub_sub_cancel] at this
    have h2 := Subalgebra.smul_mem _ h1 ((t⁻¹ : kˣ) : k)
    rwa [smul_smul, Units.inv_mul, one_smul] at h2
  · -- fewer than `-a_ij` dots: the closed braid relation
    have hnd' : n < (-C.cartan i j).toNat := not_le.1 hnd
    have hLR : h i (wordAct (act α) ((1, j) :: v) a) =
        h i (wordAct (act α) v a) + C.cartan i j := by
      rw [wordAct_cons, act_one, map_add, hα]
    have hdz : (((-C.cartan i j).toNat : ℕ) : ℤ) = -C.cartan i j :=
      Int.toNat_of_nonneg (by have := C.cartan_nonpos i j hij; omega)
    rcases lt_trichotomy (n : ℤ) (-h i (wordAct (act α) ((1, j) :: v) a) - 1) with h1 | h1 | h1
    · have hz : (ZbubCCW a ur i n ((1, j) :: v) : Module.End k (UFam k α R a)) = 0 :=
        LinearMap.ext fun f => ZbubCCW_of_lt a ur i _ h1 f
      rw [hz]
      exact Subalgebra.zero_mem _
    · have hz : (ZbubCCW a ur i n ((1, j) :: v) : Module.End k (UFam k α R a)) =
          (((c (wordAct (act α) ((1, j) :: v) a) i)⁻¹ : kˣ) : k) • P a ur ((1, j) :: v) :=
        LinearMap.ext fun f => ZbubCCW_of_eq a ur i _ h1 f
      rw [hz]
      exact Subalgebra.smul_mem _ (P_mem_slideAlg a ur j v _) _
    · obtain ⟨N, hN⟩ : ∃ N : ℕ, (N : ℤ) = n + h i (wordAct (act α) ((1, j) :: v) a) :=
        ⟨(n + h i (wordAct (act α) ((1, j) :: v) a)).toNat, Int.toNat_of_nonneg (by omega)⟩
      have hCW : ∀ n', (ZbubCW a ur i n' ((1, j) :: v) : Module.End k (UFam k α R a)) ∈
          slideAlg a ur j v (bubAt k α R a ((1, j) :: ur) i v) := fun n' =>
        ZbubCW_mem_slideAlg_of_ne hQsymm a ur hij n' v
      -- the closed braid relation as an equality of operators
      have e : (∑ g ∈ Finset.range (h i (wordAct (act α) v a) + 1).toNat,
          ZccwBub h c a ((1, j) :: ur) i g v *
            ZbubCW a ((1, j) :: ur) i ((h i (wordAct (act α) v a) + 1).toNat - 1 - g + N) v :
          Module.End k (UFam k α R a)) =
          ∑ g ∈ Finset.range (h i (wordAct (act α) ((1, j) :: v) a) + 1).toNat,
            ZccwBub h c a ur i g ((1, j) :: v) *
              ∑ m ∈ (Q i j).support, (Q i j).coeff m • (Zdot a ur j v ^ m 1 *
                ZbubCW a ((1, j) :: ur) i
                  (m 0 + ((h i (wordAct (act α) ((1, j) :: v) a) + 1).toNat - 1 - g + N)) v) +
          ∑ m ∈ (Q i j).support, (Q i j).coeff m • ∑ r ∈ Finset.range (m 0),
            ZbubCCW a ur i r ((1, j) :: v) *
              (Zdot a ur j v ^ m 1 * ZbubCW a ((1, j) :: ur) i (m 0 - 1 - r + N) v) := by
        refine LinearMap.ext fun f => ?_
        have key := sum_ZccwBub_ZbubCW_slide (Q := Q) (h := h) (c := c) a ur hij N v f
        simpa only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
          Module.End.mul_apply, map_sum, map_smul] using key
      have hL : ∑ g ∈ Finset.range (h i (wordAct (act α) v a) + 1).toNat,
          ZccwBub h c a ((1, j) :: ur) i g v *
            ZbubCW a ((1, j) :: ur) i ((h i (wordAct (act α) v a) + 1).toNat - 1 - g + N) v ∈
          slideAlg a ur j v (bubAt k α R a ((1, j) :: ur) i v) :=
        Subalgebra.sum_mem _ fun g _ => Subalgebra.mul_mem _
          (ZccwBub_mem_slideAlg a ur j v ((1, j) :: ur) i v (P_cons a _ ur v) g)
          (ZbubCW_mem_slideAlg a ur j v ((1, j) :: ur) i _ v)
      have hE1 : ∑ g ∈ Finset.range (h i (wordAct (act α) ((1, j) :: v) a) + 1).toNat,
          ZccwBub h c a ur i g ((1, j) :: v) *
            ∑ m ∈ (Q i j).support, (Q i j).coeff m • (Zdot a ur j v ^ m 1 *
              ZbubCW a ((1, j) :: ur) i
                (m 0 + ((h i (wordAct (act α) ((1, j) :: v) a) + 1).toNat - 1 - g + N)) v) ∈
          slideAlg a ur j v (bubAt k α R a ((1, j) :: ur) i v) :=
        Subalgebra.sum_mem _ fun g hg => Subalgebra.mul_mem _
          (ZccwBub_mem_of_neg _ ur i ((1, j) :: v) (P_mem_slideAlg a ur j v _) hCW
            (by have := Finset.mem_range.1 hg; omega))
          (Subalgebra.sum_mem _ fun m _ => Subalgebra.smul_mem _ (Subalgebra.mul_mem _
            (Subalgebra.pow_mem _ (Zdot_mem_slideAlg a ur j v _) _)
            (ZbubCW_mem_slideAlg a ur j v ((1, j) :: ur) i _ v)) _)
      have hE2 : ∑ m ∈ (Q i j).support, (Q i j).coeff m • ∑ r ∈ Finset.range (m 0),
          ZbubCCW a ur i r ((1, j) :: v) *
            (Zdot a ur j v ^ m 1 * ZbubCW a ((1, j) :: ur) i (m 0 - 1 - r + N) v) ∈
          slideAlg a ur j v (bubAt k α R a ((1, j) :: ur) i v) := by
        have := Subalgebra.sub_mem _ hL hE1
        rwa [e, add_sub_cancel_left] at this
      -- the clockwise bubbles on the right with too few dots vanish
      have hzero : ∀ (m0 r : ℕ), r < m0 → m0 + n < (-C.cartan i j).toNat + r →
          (ZbubCW a ((1, j) :: ur) i (m0 - 1 - r + N) v : Module.End k (UFam k α R a)) = 0 :=
        fun m0 r hr hlt' => LinearMap.ext fun f =>
          ZbubCW_of_lt a ((1, j) :: ur) i v (by push_cast; omega) f
      have hsees : (ZbubCCW a ur i n ((1, j) :: v) : Module.End k (UFam k α R a)) *
          P a ((1, j) :: ur) v = ZbubCCW a ur i n ((1, j) :: v) := by
        refine LinearMap.ext fun f => ?_
        rw [Module.End.mul_apply, P_cons]
        exact (Spanning.isSpanOp_bubCCW a i n).sees ur ((1, j) :: v) f
      have hinner : ∑ r ∈ Finset.range (-C.cartan i j).toNat,
          ZbubCCW a ur i r ((1, j) :: v) * (Zdot a ur j v ^ 0 *
            ZbubCW a ((1, j) :: ur) i ((-C.cartan i j).toNat - 1 - r + N) v) -
          (c (wordAct (act α) v a) i : k) • ZbubCCW a ur i n ((1, j) :: v) ∈
          slideAlg a ur j v (bubAt k α R a ((1, j) :: ur) i v) := by
        refine sum_sub_mem_of_mem _ _ _ (Finset.mem_range.2 hnd') _ ?_ fun r hr hne => ?_
        · have hc : (ZbubCW a ((1, j) :: ur) i ((-C.cartan i j).toNat - 1 - n + N) v :
              Module.End k (UFam k α R a)) =
              (c (wordAct (act α) v a) i : k) • P a ((1, j) :: ur) v :=
            LinearMap.ext fun f => ZbubCW_of_eq a ((1, j) :: ur) i v (by push_cast; omega) f
          rw [hc, pow_zero, one_mul, mul_smul_comm, hsees, sub_self]
          exact Subalgebra.zero_mem _
        · rcases lt_or_gt_of_ne hne with hlt' | hgt
          · exact Subalgebra.mul_mem _ (ih r hlt') (Subalgebra.mul_mem _
              (Subalgebra.pow_mem _ (Zdot_mem_slideAlg a ur j v _) _)
              (ZbubCW_mem_slideAlg a ur j v ((1, j) :: ur) i _ v))
          · rw [hzero _ r (Finset.mem_range.1 hr) (by omega), mul_zero, mul_zero]
            exact Subalgebra.zero_mem _
      have key := sum_sub_mem_of_mem (slideAlg a ur j v (bubAt k α R a ((1, j) :: ur) i v))
        (Q i j).support
        (fun m => (Q i j).coeff m • ∑ r ∈ Finset.range (m 0),
          ZbubCCW a ur i r ((1, j) :: v) *
            (Zdot a ur j v ^ m 1 * ZbubCW a ((1, j) :: ur) i (m 0 - 1 - r + N) v))
        hsup (((t : k) * (c (wordAct (act α) v a) i : k)) • ZbubCCW a ur i n ((1, j) :: v))
        (by
          have h5 := Subalgebra.smul_mem _ hinner (t : k)
          rw [smul_sub, smul_smul] at h5
          beta_reduce
          rw [hs0, hs1, ← ht']
          exact h5)
        (fun m hm hne => Subalgebra.smul_mem _ (Subalgebra.sum_mem _ fun r hr => by
          have hm0 := hlt m hm hne
          have hr' := Finset.mem_range.1 hr
          by_cases hrn : r < n
          · exact Subalgebra.mul_mem _ (ih r hrn) (Subalgebra.mul_mem _
              (Subalgebra.pow_mem _ (Zdot_mem_slideAlg a ur j v _) _)
              (ZbubCW_mem_slideAlg a ur j v ((1, j) :: ur) i _ v))
          · rw [hzero _ r hr' (by omega), mul_zero, mul_zero]
            exact Subalgebra.zero_mem _) _)
      have h2 : ((t : k) * (c (wordAct (act α) v a) i : k)) • ZbubCCW a ur i n ((1, j) :: v) ∈
          slideAlg a ur j v (bubAt k α R a ((1, j) :: ur) i v) := by
        have := Subalgebra.sub_mem _ hE2 key
        rwa [sub_sub_cancel] at this
      have h3 := Subalgebra.smul_mem _ h2
        ((((c (wordAct (act α) v a) i)⁻¹ : kˣ) : k) * ((t⁻¹ : kˣ) : k))
      rwa [smul_smul, mul_assoc, ← mul_assoc ((t⁻¹ : kˣ) : k), Units.inv_mul, one_mul,
        Units.inv_mul, one_smul] at h3

end Distinct

section DistinctLeft

variable (C : QuantumGroup.CartanDatum I)

/-- A counterclockwise bubble of colour `i` on the right of a strand `E_j` of another colour is
a combination of counterclockwise bubbles on its left and dots on the strand. -/
theorem ZbubCCW_right_mem_slideAlg_of_ne [HasCoreRel α Q R] [HasLeftRel α h Q c R]
    (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
    (a : X) (ur : List (Letter I)) {i j : I} (hij : i ≠ j) (n : ℕ) (v : List (Letter I)) :
    (ZbubCCW a ((1, j) :: ur) i n v : Module.End k (UFam k α R a)) ∈
      slideAlg a ur j v (bubAt k α R a ur i ((1, j) :: v)) := by
  have e : (ZbubCCW a ((1, j) :: ur) i n v : Module.End k (UFam k α R a)) =
      ∑ m ∈ (Q i j).support, (Q i j).coeff m •
        (ZbubCCW a ur i (n + m 0) ((1, j) :: v) * Zdot a ur j v ^ m 1) := by
    refine LinearMap.ext fun f => ?_
    rw [ZbubCCW_slide hQsymm a ur hij n v f]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply]
  rw [e]
  exact Subalgebra.sum_mem _ fun m _ => Subalgebra.smul_mem _ (Subalgebra.mul_mem _
    (ZbubCCW_mem_slideAlg a ur j v ur i _ ((1, j) :: v))
    (Subalgebra.pow_mem _ (Zdot_mem_slideAlg a ur j v _) _)) _

/-- A clockwise bubble of colour `i` on the right of a strand `E_j` of another colour is a
polynomial in the dot on the strand and the bubbles on its left. -/
theorem ZbubCW_right_mem_slideAlg_of_ne [HasCoreRel α Q R] [HasLeftRel α h Q c R]
    (hα : ∀ i j, h i (α j) = C.cartan i j)
    (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
    (hQ : ∀ i j, i ≠ j →
      MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j] (Q i j)
        (-(2 * C.pairing i j)))
    (ht : ∀ i j, i ≠ j → IsUnit ((Q i j).coeff (Finsupp.single 0 (-C.cartan i j).toNat)))
    (a : X) (ur : List (Letter I)) {i j : I} (hij : i ≠ j) (n : ℕ) (v : List (Letter I)) :
    (ZbubCW a ((1, j) :: ur) i n v : Module.End k (UFam k α R a)) ∈
      slideAlg a ur j v (bubAt k α R a ur i ((1, j) :: v)) := by
  classical
  obtain ⟨t, ht'⟩ := ht i j hij
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  by_cases ht0 : (t : k) = 0
  · have hz : (ZbubCW a ((1, j) :: ur) i n v : Module.End k (UFam k α R a)) = 0 := by
      rw [← one_smul k (ZbubCW a ((1, j) :: ur) i n v), ← t.inv_mul, ht0, mul_zero, zero_smul]
    rw [hz]
    exact Subalgebra.zero_mem _
  have hsup0 : Finsupp.single 0 (-C.cartan i j).toNat ∈ (Q i j).support :=
    MvPolynomial.mem_support_iff.2 (ht' ▸ ht0)
  have hsup1 : Finsupp.single 1 (-C.cartan i j).toNat ∈ (Q j i).support :=
    MvPolynomial.mem_support_iff.2 (by rw [coeff_single_one_Q hQsymm j i, ← ht']; exact ht0)
  have hCCW : ∀ n', (ZbubCCW a ((1, j) :: ur) i n' v : Module.End k (UFam k α R a)) ∈
      slideAlg a ur j v (bubAt k α R a ur i ((1, j) :: v)) := fun n' =>
    ZbubCCW_right_mem_slideAlg_of_ne hQsymm a ur hij n' v
  have hPR : (P a ((1, j) :: ur) v : Module.End k (UFam k α R a)) ∈
      slideAlg a ur j v (bubAt k α R a ur i ((1, j) :: v)) := by
    rw [P_cons]
    exact P_mem_slideAlg a ur j v _
  by_cases hnd : (-C.cartan i j).toNat ≤ n
  · -- the finger move
    have hs0 : (Finsupp.single 1 (-C.cartan i j).toNat : Fin 2 →₀ ℕ) 0 = 0 := by simp
    have hs1 : (Finsupp.single 1 (-C.cartan i j).toNat : Fin 2 →₀ ℕ) 1 =
        (-C.cartan i j).toNat := by simp
    have hlt : ∀ m ∈ (Q j i).support, m ≠ Finsupp.single 1 (-C.cartan i j).toNat →
        m 1 < (-C.cartan i j).toNat := fun m hm hne =>
      lt_of_le_of_ne (snd_le_of_mem_support_Q C hQ hij.symm hm)
        fun h0 => hne (eq_single_one_of_mem_support_Q C hQ hij.symm hm h0)
    have e : (ZbubCW a ur i (n - (-C.cartan i j).toNat) ((1, j) :: v) :
        Module.End k (UFam k α R a)) =
        ∑ m ∈ (Q j i).support, (Q j i).coeff m •
          (Zdot a ur j v ^ m 0 *
            ZbubCW a ((1, j) :: ur) i (n - (-C.cartan i j).toNat + m 1) v) := by
      refine LinearMap.ext fun f => ?_
      rw [ZbubCW_slide hQsymm a ur hij _ v f]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply]
    have key := sum_sub_mem_of_mem (slideAlg a ur j v (bubAt k α R a ur i ((1, j) :: v)))
      (Q j i).support
      (fun m => (Q j i).coeff m •
        (Zdot a ur j v ^ m 0 * ZbubCW a ((1, j) :: ur) i (n - (-C.cartan i j).toNat + m 1) v))
      hsup1 ((t : k) • ZbubCW a ((1, j) :: ur) i n v)
      (by
        beta_reduce
        rw [hs0, hs1, pow_zero, one_mul, Nat.sub_add_cancel hnd, coeff_single_one_Q hQsymm j i,
          ← ht', sub_self]
        exact Subalgebra.zero_mem _)
      (fun m hm hne => Subalgebra.smul_mem _ (Subalgebra.mul_mem _
        (Subalgebra.pow_mem _ (Zdot_mem_slideAlg a ur j v _) _)
        (ih _ (by have := hlt m hm hne; omega))) _)
    rw [← e] at key
    have h1 : (t : k) • ZbubCW a ((1, j) :: ur) i n v ∈
        slideAlg a ur j v (bubAt k α R a ur i ((1, j) :: v)) := by
      have := Subalgebra.sub_mem _
        (ZbubCW_mem_slideAlg a ur j v ur i (n - (-C.cartan i j).toNat) ((1, j) :: v)) key
      rwa [sub_sub_cancel] at this
    have h2 := Subalgebra.smul_mem _ h1 ((t⁻¹ : kˣ) : k)
    rwa [smul_smul, Units.inv_mul, one_smul] at h2
  · -- fewer than `-a_ij` dots: the closed braid relation
    have hnd' : n < (-C.cartan i j).toNat := not_le.1 hnd
    have hs0 : (Finsupp.single 0 (-C.cartan i j).toNat : Fin 2 →₀ ℕ) 0 =
        (-C.cartan i j).toNat := by simp
    have hs1 : (Finsupp.single 0 (-C.cartan i j).toNat : Fin 2 →₀ ℕ) 1 = 0 := by simp
    have hlt : ∀ m ∈ (Q i j).support, m ≠ Finsupp.single 0 (-C.cartan i j).toNat →
        m 0 < (-C.cartan i j).toNat := fun m hm hne =>
      lt_of_le_of_ne (fst_le_of_mem_support_Q C hQ hij hm)
        fun h0 => hne (eq_single_zero_of_mem_support_Q C hQ hij hm h0)
    have hLR : h i (wordAct (act α) ((1, j) :: v) a) =
        h i (wordAct (act α) v a) + C.cartan i j := by
      rw [wordAct_cons, act_one, map_add, hα]
    have hdz : (((-C.cartan i j).toNat : ℕ) : ℤ) = -C.cartan i j :=
      Int.toNat_of_nonneg (by have := C.cartan_nonpos i j hij; omega)
    rcases lt_trichotomy (n : ℤ) (h i (wordAct (act α) v a) - 1) with h1 | h1 | h1
    · have hz : (ZbubCW a ((1, j) :: ur) i n v : Module.End k (UFam k α R a)) = 0 :=
        LinearMap.ext fun f => ZbubCW_of_lt a ((1, j) :: ur) i v h1 f
      rw [hz]
      exact Subalgebra.zero_mem _
    · have hz : (ZbubCW a ((1, j) :: ur) i n v : Module.End k (UFam k α R a)) =
          (c (wordAct (act α) v a) i : k) • P a ((1, j) :: ur) v :=
        LinearMap.ext fun f => ZbubCW_of_eq a ((1, j) :: ur) i v h1 f
      rw [hz, P_cons]
      exact Subalgebra.smul_mem _ (P_mem_slideAlg a ur j v _) _
    · obtain ⟨N, hN⟩ : ∃ N : ℕ, (N : ℤ) = n - h i (wordAct (act α) v a) :=
        ⟨(n - h i (wordAct (act α) v a)).toNat, Int.toNat_of_nonneg (by omega)⟩
      -- the closed braid relation as an equality of operators
      have e : (∑ g ∈ Finset.range (1 - h i (wordAct (act α) ((1, j) :: v) a)).toNat,
          ZcwBub h c a ur i g ((1, j) :: v) *
            ZbubCCW a ur i ((1 - h i (wordAct (act α) ((1, j) :: v) a)).toNat - 1 - g + N)
              ((1, j) :: v) : Module.End k (UFam k α R a)) =
          ∑ g ∈ Finset.range (1 - h i (wordAct (act α) v a)).toNat,
            ZcwBub h c a ((1, j) :: ur) i g v *
              ZbubCCW a ((1, j) :: ur) i ((1 - h i (wordAct (act α) v a)).toNat - 1 - g + N) v +
          ∑ m ∈ (Q i j).support, (Q i j).coeff m • ∑ r ∈ Finset.range (m 0),
            ZbubCW a ((1, j) :: ur) i (m 0 - 1 - r) v *
              (ZbubCCW a ur i (r + N) ((1, j) :: v) * Zdot a ur j v ^ m 1) := by
        refine LinearMap.ext fun f => ?_
        have key := sum_ZcwBub_ZbubCCW_slide (Q := Q) (h := h) (c := c) a ur hij N v f
        simpa only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
          Module.End.mul_apply, map_sum, map_smul] using key
      have hL : ∑ g ∈ Finset.range (1 - h i (wordAct (act α) ((1, j) :: v) a)).toNat,
          ZcwBub h c a ur i g ((1, j) :: v) *
            ZbubCCW a ur i ((1 - h i (wordAct (act α) ((1, j) :: v) a)).toNat - 1 - g + N)
              ((1, j) :: v) ∈ slideAlg a ur j v (bubAt k α R a ur i ((1, j) :: v)) :=
        Subalgebra.sum_mem _ fun g _ => Subalgebra.mul_mem _
          (ZcwBub_mem_slideAlg a ur j v ur i ((1, j) :: v) rfl g)
          (ZbubCCW_mem_slideAlg a ur j v ur i _ ((1, j) :: v))
      have hE1 : ∑ g ∈ Finset.range (1 - h i (wordAct (act α) v a)).toNat,
          ZcwBub h c a ((1, j) :: ur) i g v *
            ZbubCCW a ((1, j) :: ur) i ((1 - h i (wordAct (act α) v a)).toNat - 1 - g + N) v ∈
          slideAlg a ur j v (bubAt k α R a ur i ((1, j) :: v)) :=
        Subalgebra.sum_mem _ fun g hg => Subalgebra.mul_mem _
          (ZcwBub_mem_of_neg _ ((1, j) :: ur) i v hPR hCCW
            (by have := Finset.mem_range.1 hg; omega))
          (hCCW _)
      have hE2 : ∑ m ∈ (Q i j).support, (Q i j).coeff m • ∑ r ∈ Finset.range (m 0),
          ZbubCW a ((1, j) :: ur) i (m 0 - 1 - r) v *
            (ZbubCCW a ur i (r + N) ((1, j) :: v) * Zdot a ur j v ^ m 1) ∈
          slideAlg a ur j v (bubAt k α R a ur i ((1, j) :: v)) := by
        have := Subalgebra.sub_mem _ hL hE1
        rwa [e, add_sub_cancel_left] at this
      -- the counterclockwise bubbles on the left with too few dots vanish
      have hzero : ∀ r : ℕ, r + n + 1 < (-C.cartan i j).toNat →
          (ZbubCCW a ur i (r + N) ((1, j) :: v) : Module.End k (UFam k α R a)) = 0 :=
        fun r hr => LinearMap.ext fun f =>
          ZbubCCW_of_lt a ur i ((1, j) :: v) (by push_cast; omega) f
      have hsees : (ZbubCW a ((1, j) :: ur) i n v : Module.End k (UFam k α R a)) *
          P a ur ((1, j) :: v) = ZbubCW a ((1, j) :: ur) i n v := by
        refine LinearMap.ext fun f => ?_
        rw [Module.End.mul_apply, ← P_cons]
        exact (Spanning.isSpanOp_bubCW a i n).sees ((1, j) :: ur) v f
      have hinner : ∑ r ∈ Finset.range (-C.cartan i j).toNat,
          ZbubCW a ((1, j) :: ur) i ((-C.cartan i j).toNat - 1 - r) v *
            (ZbubCCW a ur i (r + N) ((1, j) :: v) * Zdot a ur j v ^ 0) -
          (((c (wordAct (act α) ((1, j) :: v) a) i)⁻¹ : kˣ) : k) • ZbubCW a ((1, j) :: ur) i n v ∈
          slideAlg a ur j v (bubAt k α R a ur i ((1, j) :: v)) := by
        refine sum_sub_mem_of_mem _ _ _
          (Finset.mem_range.2 (show (-C.cartan i j).toNat - 1 - n < (-C.cartan i j).toNat by omega))
          _ ?_ fun r hr hne => ?_
        · have hc : (ZbubCCW a ur i ((-C.cartan i j).toNat - 1 - n + N) ((1, j) :: v) :
              Module.End k (UFam k α R a)) =
              (((c (wordAct (act α) ((1, j) :: v) a) i)⁻¹ : kˣ) : k) • P a ur ((1, j) :: v) :=
            LinearMap.ext fun f => ZbubCCW_of_eq a ur i ((1, j) :: v) (by push_cast; omega) f
          rw [hc, pow_zero, mul_one, mul_smul_comm,
            show (-C.cartan i j).toNat - 1 - ((-C.cartan i j).toNat - 1 - n) = n by omega, hsees,
            sub_self]
          exact Subalgebra.zero_mem _
        · rcases lt_or_gt_of_ne hne with hlt' | hgt
          · rw [hzero r (by omega), zero_mul, mul_zero]
            exact Subalgebra.zero_mem _
          · exact Subalgebra.mul_mem _ (ih _ (by have := Finset.mem_range.1 hr; omega))
              (Subalgebra.mul_mem _ (ZbubCCW_mem_slideAlg a ur j v ur i _ ((1, j) :: v))
                (Subalgebra.pow_mem _ (Zdot_mem_slideAlg a ur j v _) _))
      have key := sum_sub_mem_of_mem (slideAlg a ur j v (bubAt k α R a ur i ((1, j) :: v)))
        (Q i j).support
        (fun m => (Q i j).coeff m • ∑ r ∈ Finset.range (m 0),
          ZbubCW a ((1, j) :: ur) i (m 0 - 1 - r) v *
            (ZbubCCW a ur i (r + N) ((1, j) :: v) * Zdot a ur j v ^ m 1))
        hsup0 (((t : k) * (((c (wordAct (act α) ((1, j) :: v) a) i)⁻¹ : kˣ) : k)) •
          ZbubCW a ((1, j) :: ur) i n v)
        (by
          have h5 := Subalgebra.smul_mem _ hinner (t : k)
          rw [smul_sub, smul_smul] at h5
          beta_reduce
          rw [hs0, hs1, ← ht']
          exact h5)
        (fun m hm hne => Subalgebra.smul_mem _ (Subalgebra.sum_mem _ fun r hr => by
          have hm0 := hlt m hm hne
          have hr' := Finset.mem_range.1 hr
          by_cases hrn : r + n + 1 < (-C.cartan i j).toNat
          · rw [hzero r hrn, zero_mul, mul_zero]
            exact Subalgebra.zero_mem _
          · exact Subalgebra.mul_mem _ (ih _ (by omega))
              (Subalgebra.mul_mem _ (ZbubCCW_mem_slideAlg a ur j v ur i _ ((1, j) :: v))
                (Subalgebra.pow_mem _ (Zdot_mem_slideAlg a ur j v _) _))) _)
      have h2 : ((t : k) * (((c (wordAct (act α) ((1, j) :: v) a) i)⁻¹ : kˣ) : k)) •
          ZbubCW a ((1, j) :: ur) i n v ∈
          slideAlg a ur j v (bubAt k α R a ur i ((1, j) :: v)) := by
        have := Subalgebra.sub_mem _ hE2 key
        rwa [sub_sub_cancel] at this
      have h3 := Subalgebra.smul_mem _ h2
        ((c (wordAct (act α) ((1, j) :: v) a) i : k) * ((t⁻¹ : kˣ) : k))
      rwa [smul_smul, mul_assoc, ← mul_assoc ((t⁻¹ : kˣ) : k), Units.inv_mul, one_mul,
        Units.mul_inv, one_smul] at h3

end DistinctLeft

section Main

/-- In an algebra with an idempotent `p` commuting with the elements of a set `G`, every
polynomial in `p` and the elements of `G` agrees, after `p`, with a polynomial in the elements
of `G`. -/
theorem exists_mem_adjoin_mul_eq {B : Type*} [Ring B] [Algebra k B] {p : B} (hp : p * p = p)
    {G : Set B} (hG : ∀ g ∈ G, p * g = g * p) {T : B}
    (hT : T ∈ Algebra.adjoin k (insert p G)) : ∃ D ∈ Algebra.adjoin k G, T * p = D * p := by
  have hcomm : ∀ D ∈ Algebra.adjoin k G, p * D = D * p := fun D hD => by
    have hle : Algebra.adjoin k G ≤ Subalgebra.centralizer k {p} :=
      Algebra.adjoin_le fun g hg => by
        rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
        rintro _ rfl
        exact hG g hg
    exact ((Subalgebra.mem_centralizer_iff k).1 (hle hD)) p rfl
  induction hT using Algebra.adjoin_induction with
  | mem T hT =>
    rcases hT with rfl | hT
    · exact ⟨1, one_mem _, by rw [hp, one_mul]⟩
    · exact ⟨T, Algebra.subset_adjoin hT, rfl⟩
  | algebraMap r => exact ⟨algebraMap k B r, Subalgebra.algebraMap_mem _ r, rfl⟩
  | add T T' _ _ ih ih' =>
    obtain ⟨D, hD, e⟩ := ih
    obtain ⟨D', hD', e'⟩ := ih'
    exact ⟨D + D', add_mem hD hD', by rw [add_mul, add_mul, e, e']⟩
  | mul T T' _ _ ih ih' =>
    obtain ⟨D, hD, e⟩ := ih
    obtain ⟨D', hD', e'⟩ := ih'
    refine ⟨D * D', mul_mem hD hD', ?_⟩
    have h1 : D' * p = p * (D' * p) := by rw [← mul_assoc, hcomm D' hD', mul_assoc, hp]
    calc T * T' * p = T * (D' * p) := by rw [mul_assoc, e']
      _ = T * p * (D' * p) := by rw [mul_assoc T p, ← h1]
      _ = D * D' * p := by rw [e, mul_assoc D p, ← h1, mul_assoc]

/-- An operator in the `slideAlg` of a set `S` of operators that commute with the projection
onto the entries at the word of the strand is, on these entries, a polynomial in the dot on
the strand and the operators of `S`. -/
theorem exists_adjoin_of_mem_slideAlg {a : X} {ur : List (Letter I)} {j : I}
    {v : List (Letter I)} {S : Set (Module.End k (UFam k α R a))}
    (hS : ∀ T ∈ S, P a ur ((1, j) :: v) * T = T * P a ur ((1, j) :: v))
    {B : Module.End k (UFam k α R a)} (hB : B ∈ slideAlg a ur j v S)
    (hsees : ∀ f, B (P a ur ((1, j) :: v) f) = B f) :
    ∃ D ∈ Algebra.adjoin k (insert (Zdot a ur j v) S),
      ∀ f : UFam k α R a, B f = D (P a ur ((1, j) :: v) f) := by
  have hP : (P a ur ((1, j) :: v) : Module.End k (UFam k α R a)) * P a ur ((1, j) :: v) =
      P a ur ((1, j) :: v) := LinearMap.ext fun f => P_P a ur _ f
  have hG : ∀ g ∈ insert (Zdot a ur j v) S,
      P a ur ((1, j) :: v) * g = g * P a ur ((1, j) :: v) := fun g hg => by
    rcases hg with rfl | hg
    · refine LinearMap.ext fun f => ?_
      rw [Module.End.mul_apply, Module.End.mul_apply, P_Zdot a ur ur j v _ rfl,
        Zdot_P a ur ur j v _ rfl]
    · exact hS g hg
  obtain ⟨D, hD, e⟩ := exists_mem_adjoin_mul_eq hP hG hB
  exact ⟨D, hD, fun f => by rw [← hsees]; exact LinearMap.congr_fun e f⟩

namespace Spanning

variable (C : QuantumGroup.CartanDatum I)

/-- **Bubble slide** through a strand: in a 2-category presented with the generators of
Khovanov and Lauda and satisfying their relations, every bubble of colour `i` on the left of a
letter `E_j` or `F_j` is, on the entries at its word, a polynomial in the dot on the letter and
the bubbles of colour `i` on its right. -/
theorem bubbleSlide [HasCoreRel α Q R] [HasLeftRel α h Q c R]
    (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ₀ : ∀ i, Q i i = 0)
    (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
    (hQ : ∀ i j, i ≠ j →
      MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j] (Q i j)
        (-(2 * C.pairing i j)))
    (ht : ∀ i j, i ≠ j → IsUnit ((Q i j).coeff (Finsupp.single 0 (-C.cartan i j).toNat)))
    (a : X) : BubbleSlide k α R a := by
  refine bubbleSlide_of_ne (h := h) (c := c) hQ₀ a (fun i j hij ur v B hB => ?_)
    fun i j hij ur v B hB => ?_
  · refine exists_adjoin_of_mem_slideAlg (fun T hT => ?_) ?_ fun f => ?_
    · rw [← P_cons]
      exact P_mul_comm_of_mem_adjoin_bubAt a ((1, j) :: ur) i v (Algebra.subset_adjoin hT)
    · obtain ⟨n, rfl | rfl⟩ := hB
      · exact ZbubCW_mem_slideAlg_of_ne hQsymm a ur hij n v
      · exact ZbubCCW_mem_slideAlg_of_ne C hα hQsymm hQ ht a ur hij n v
    · obtain ⟨n, rfl | rfl⟩ := hB
      · exact (isSpanOp_bubCW a i n).sees ur ((1, j) :: v) f
      · exact (Spanning.isSpanOp_bubCCW a i n).sees ur ((1, j) :: v) f
  · refine exists_adjoin_of_mem_slideAlg (fun T hT => ?_) ?_ fun f => ?_
    · exact P_mul_comm_of_mem_adjoin_bubAt a ur i ((1, j) :: v) (Algebra.subset_adjoin hT)
    · obtain ⟨n, rfl | rfl⟩ := hB
      · exact ZbubCW_right_mem_slideAlg_of_ne C hα hQsymm hQ ht a ur hij n v
      · exact ZbubCCW_right_mem_slideAlg_of_ne hQsymm a ur hij n v
    · rw [← P_cons]
      obtain ⟨n, rfl | rfl⟩ := hB
      · exact (isSpanOp_bubCW a i n).sees ((1, j) :: ur) v f
      · exact (Spanning.isSpanOp_bubCCW a i n).sees ((1, j) :: ur) v f

end Spanning

end Main

end KacMoody
