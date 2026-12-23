/-
The brackets of two glued trinions of SL₃ are symmetric in the four legs left.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.PairBracketFormula
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.PairInvariants

/-!
# The brackets of the two contractions of the glued index

Where the glued moments of two trinions are transposes of each other, the product bracket of two
contractions of the glued index is given by the expressions in the moments and contractions of the
four legs left that do not see the order of the legs.  So exchanging legs respects these brackets.

## Main definitions

* `SlThree.pairVarLeft`, `SlThree.pairVarRight`: the coordinates in the contractions.
* `SlThree.gluedBracket`: the product bracket of two contractions, at values of the coordinates.

## Main results

* `SlThree.gluedBracket_tensor`, `SlThree.gluedBracket_cotensor`, `SlThree.gluedBracket_mixed`:
  the brackets.
* `SlThree.gluedBracket_perm`: they are symmetric in the four legs.
* `SlThree.pairEval_bracket_fourGenerator`: they are the values of the product bracket of the
  generators.
-/

noncomputable section

open Finset Function Matrix MvPolynomial

namespace GarsideBaxter.MooreTachikawa.SlThree

/-- The coordinate of the first trinion in a contraction; `c` asks for the cotensor. -/
def pairVarLeft (c : Bool) (u : Fin 4 → Fin 3) (k : Fin 3) : Var :=
  cond c (.cotensor ![u 0, u 1, k]) (.tensor ![u 0, u 1, k])

/-- The coordinate of the second trinion in a contraction. -/
def pairVarRight (c : Bool) (u : Fin 4 → Fin 3) (k : Fin 3) : Var :=
  cond c (.cotensor ![k, u 2, u 3]) (.tensor ![k, u 2, u 3])

variable {A : Type*} [CommRing A] [Algebra ℂ A]

/-- The product bracket of two contractions of the glued index at values of the coordinates. -/
def gluedBracket (w z : Var → A) (c c' : Bool) (u v : Fin 4 → Fin 3) : A :=
  ∑ k, ∑ l, (aeval w (bracketTable (pairVarLeft c u k) (pairVarLeft c' v l)) *
      z (pairVarRight c u k) * z (pairVarRight c' v l) +
    w (pairVarLeft c u k) * w (pairVarLeft c' v l) *
      aeval z (bracketTable (pairVarRight c u k) (pairVarRight c' v l)))

/-- The bracket is alternating. -/
theorem gluedBracket_swap (w z : Var → A) (c c' : Bool) (u v : Fin 4 → Fin 3) :
    gluedBracket w z c c' u v = -gluedBracket w z c' c v u := by
  simp only [gluedBracket, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [bracketTable_swap (pairVarLeft c u k), bracketTable_swap (pairVarRight c u k), map_neg,
    map_neg]
  ring

/-- The moments of the four legs left. -/
def Triple.legsMoment (x y : Triple A) : Fin 4 → Matrix (Fin 3) (Fin 3) A :=
  ![x.moment 0, x.moment 1, y.moment 0, y.moment 1]

/-- The order of four sums. -/
theorem sum_comm_four {R : Type*} [AddCommMonoid R] (f : Fin 3 → Fin 3 → Fin 3 → Fin 3 → R) :
    ∑ k, ∑ l, ∑ a, ∑ b, f k l a b = ∑ a, ∑ b, ∑ k, ∑ l, f k l a b := by
  refine ((Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm).trans Finset.sum_comm).trans ?_
  exact Finset.sum_congr rfl fun a _ ↦ (Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm).trans
    Finset.sum_comm

/-- The assembly of the parts of the bracket of two contractions of one kind. -/
theorem two_smul_pairBracketSum (M : Fin 4 → Matrix (Fin 3) (Fin 3) A)
    (P : Fin 3 → Fin 3 → Fin 3 → Fin 3 → A) (u v : Fin 4 → Fin 3) :
    (2 : ℂ) • pairBracketSum M (fun t ↦ P (t 0) (t 1) (t 2) (t 3)) u v =
      (∑ a, ∑ b, (sign (u 0) (v 0) a * sign (u 1) (v 1) b) • ∑ r, ∑ i,
        (sign (u 3) (v 3) r • (momentSign (M 2) (u 2) (v 2) i * P a b i r) +
          sign (u 2) (v 2) r • (momentSign (M 3) (u 3) (v 3) i * P a b r i))) +
      ∑ c, ∑ d, (sign (u 2) (v 2) c * sign (u 3) (v 3) d) • ∑ r, ∑ i,
        (sign (u 1) (v 1) r • (momentSign (M 0) (u 0) (v 0) i * P i r c d) +
          sign (u 0) (v 0) r • (momentSign (M 1) (u 1) (v 1) i * P r i c d)) := by
  rw [pairBracketSum, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul, sum_fourLegs]
  simp only [Fin.sum_univ_four, Fin.prod_univ_four, Fin.reduceEq, if_true, if_false, one_mul,
    mul_one, Matrix.cons_val, smul_sum, smul_add, smul_smul, sum_add_distrib]
  have h0 := sum_comm_four fun c d r i ↦
    (sign (u 2) (v 2) c * sign (u 3) (v 3) d * sign (u 1) (v 1) r) •
      (momentSign (M 0) (u 0) (v 0) i * P i r c d)
  have h1 := sum_comm_four fun c d r i ↦
    (sign (u 2) (v 2) c * sign (u 3) (v 3) d * sign (u 0) (v 0) r) •
      (momentSign (M 1) (u 1) (v 1) i * P r i c d)
  rw [h0, h1]
  rw [Finset.sum_comm (f := fun r i ↦ ∑ c, ∑ d,
    (sign (u 2) (v 2) c * sign (u 3) (v 3) d * sign (u 1) (v 1) r) •
      (momentSign (M 0) (u 0) (v 0) i * P i r c d))]
  simp only [← sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [sum_add_distrib]
  rw [Finset.sum_comm (f := fun r i ↦
    (sign (u 0) (v 0) a * sign (u 1) (v 1) b * sign (u 3) (v 3) r) •
      (momentSign (M 2) (u 2) (v 2) i * P a b i r))]
  simp only [← sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [Algebra.smul_def, map_mul]
  ring

/-- The product bracket of two contractions of one kind, from the cross products. -/
theorem two_smul_sum_sign_cross {Q P Q' P' : Fin 3 → Fin 3 → Fin 3 → A}
    {M : Fin 4 → Matrix (Fin 3) (Fin 3) A}
    (h : ∀ a b a' b' n, (2 : ℂ) • (Q a b ⨯₃ Q a' b') n =
      ∑ r, ∑ i, (sign b b' r • (momentSign (M 0) a a' i * P i r n) +
        sign a a' r • (momentSign (M 1) b b' i * P r i n)))
    (h' : ∀ a b a' b' n, (2 : ℂ) • (Q' a b ⨯₃ Q' a' b') n =
      ∑ r, ∑ i, (sign b b' r • (momentSign (M 2) a a' i * P' i r n) +
        sign a a' r • (momentSign (M 3) b b' i * P' r i n)))
    (u v : Fin 4 → Fin 3) :
    (∑ k, ∑ l, ((∑ a, ∑ b, ∑ c, (sign (u 0) (v 0) a * sign (u 1) (v 1) b * sign k l c) •
        P a b c) * Q' (u 2) (u 3) k * Q' (v 2) (v 3) l +
      Q (u 0) (u 1) k * Q (v 0) (v 1) l * ∑ c, ∑ a, ∑ b,
        (sign k l c * sign (u 2) (v 2) a * sign (u 3) (v 3) b) • P' a b c)) =
      pairBracketSum M (fun t ↦ P (t 0) (t 1) ⬝ᵥ P' (t 2) (t 3)) u v := by
  refine smul_right_injective A (two_ne_zero (α := ℂ)) ?_
  simp only
  rw [two_smul_pairBracketSum M (fun a b c d ↦ P a b ⬝ᵥ P' c d) u v]
  have e : ∀ (s : Fin 3 → Fin 3 → ℂ) (X : Fin 3 → Fin 3 → Fin 3 → A) (F G : Fin 3 → A),
      ∑ k, ∑ l, (∑ a, ∑ b, ∑ c, (s a b * sign k l c) • X a b c) * F k * G l =
        ∑ a, ∑ b, s a b • ∑ k, ∑ l, (∑ c, sign k l c • X a b c) * F k * G l := fun s X F G ↦ by
    simp only [Finset.sum_mul, smul_sum, smul_mul_assoc, smul_smul]
    exact sum_comm_four fun k l a b ↦
      ∑ c, (s a b * sign k l c) • (X a b c * F k * G l)
  have e' : ∀ k l, Q (u 0) (u 1) k * Q (v 0) (v 1) l * (∑ c, ∑ a, ∑ b,
      (sign k l c * sign (u 2) (v 2) a * sign (u 3) (v 3) b) • P' a b c) =
      (∑ a, ∑ b, ∑ c, (sign (u 2) (v 2) a * sign (u 3) (v 3) b * sign k l c) • P' a b c) *
        Q (u 0) (u 1) k * Q (v 0) (v 1) l := fun k l ↦ by
    rw [show (∑ c, ∑ a, ∑ b, (sign k l c * sign (u 2) (v 2) a * sign (u 3) (v 3) b) • P' a b c) =
      ∑ a, ∑ b, ∑ c, (sign k l c * sign (u 2) (v 2) a * sign (u 3) (v 3) b) • P' a b c from
        Finset.sum_comm.trans (Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm)]
    rw [mul_comm, ← mul_assoc]
    refine congrArg (· * _ * _) ?_
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ congrArg (· • P' a b c) ?_
    ring
  conv_lhs => simp only [e', sum_add_distrib, e, smul_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [smul_comm, two_smul_sum_cross h']
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [smul_comm, two_smul_sum_cross h]
    simp only [dotProduct_comm (P' a b)]

variable {w z : Var → A}

/-- The image of the bracket of two tensors, leg by leg. -/
theorem aeval_bracketTable_tensor (u v : Fin 3 → Fin 3) :
    aeval w (bracketTable (.tensor u) (.tensor v)) = -∑ a, ∑ b, ∑ c,
      (sign (u 0) (v 0) a * sign (u 1) (v 1) b * sign (u 2) (v 2) c) • w (.cotensor ![a, b, c]) ∧
    aeval w (bracketTable (.cotensor u) (.cotensor v)) = ∑ a, ∑ b, ∑ c,
      (sign (u 0) (v 0) a * sign (u 1) (v 1) b * sign (u 2) (v 2) c) • w (.tensor ![a, b, c]) := by
  simp [bracketTable, sum_legs, legSign_eq, map_sum]

/-- The bracket of two contractions of tensors. -/
theorem gluedBracket_tensor (hx : (Triple.ofCoord w).SymmRelations)
    (hy : (Triple.ofCoord z).rotLast.SymmRelations) (u v : Fin 4 → Fin 3) :
    gluedBracket w z false false u v =
      -pairBracketSum ((Triple.ofCoord w).legsMoment (Triple.ofCoord z).rotLast)
        (fun t ↦ (Triple.ofCoord w).productCotensor (Triple.ofCoord z).rotLast
          (t 0) (t 1) (t 2) (t 3)) u v := by
  refine Eq.trans ?_ (congrArg Neg.neg (two_smul_sum_sign_cross
    (M := (Triple.ofCoord w).legsMoment (Triple.ofCoord z).rotLast) hx.two_smul_cross.1
    hy.two_smul_cross.1 u v))
  simp only [gluedBracket, pairVarLeft, pairVarRight, cond_false,
    (aeval_bracketTable_tensor _ _).1, cons_val_zero, cons_val_one, Matrix.cons_val, neg_mul,
    mul_neg, ← neg_add, Finset.sum_neg_distrib]
  rfl

/-- The bracket of two contractions of cotensors. -/
theorem gluedBracket_cotensor (hx : (Triple.ofCoord w).SymmRelations)
    (hy : (Triple.ofCoord z).rotLast.SymmRelations) (u v : Fin 4 → Fin 3) :
    gluedBracket w z true true u v =
      pairBracketSum (fun c ↦ ((Triple.ofCoord w).legsMoment (Triple.ofCoord z).rotLast c)ᵀ)
        (fun t ↦ (Triple.ofCoord w).productTensor (Triple.ofCoord z).rotLast
          (t 0) (t 1) (t 2) (t 3)) u v := by
  refine Eq.trans ?_ (two_smul_sum_sign_cross
    (M := fun c ↦ ((Triple.ofCoord w).legsMoment (Triple.ofCoord z).rotLast c)ᵀ)
    hx.two_smul_cross.2 hy.two_smul_cross.2 u v)
  simp only [gluedBracket, pairVarLeft, pairVarRight, cond_true,
    (aeval_bracketTable_tensor _ _).2, cons_val_zero, cons_val_one, Matrix.cons_val]
  rfl

/-- The image of the bracket of a tensor and a cotensor when the moments have trace zero. -/
theorem aeval_bracketTable_pairing (hx : ∀ l, ((Triple.ofCoord w).moment l).trace = 0)
    (a b c a' b' c' : Fin 3) :
    aeval w (bracketTable (.tensor ![a, b, c]) (.cotensor ![a', b', c'])) =
      -((1 : Matrix (Fin 3) (Fin 3) A) b b' * (1 : Matrix (Fin 3) (Fin 3) A) c c' *
          w (.moment 0 a a') +
        (1 : Matrix (Fin 3) (Fin 3) A) a a' * (1 : Matrix (Fin 3) (Fin 3) A) c c' *
          w (.moment 1 b b') +
        (1 : Matrix (Fin 3) (Fin 3) A) a a' * (1 : Matrix (Fin 3) (Fin 3) A) b b' *
          w (.moment 2 c c')) := by
  have hm : ∀ l i j, aeval w (momentEntry l i j) = w (.moment l i j) := fun l i j ↦ by
    have h : ∑ k, w (.moment l k k) = 0 := hx l
    simp only [momentEntry, map_sub, map_smul, map_sum, aeval_X, h, smul_zero, sub_zero]
  have hk : ∀ a b, algebraMap ℂ A (kronecker a b) = (1 : Matrix (Fin 3) (Fin 3) A) a b :=
    fun a b ↦ by simp [kronecker, one_apply, apply_ite (algebraMap ℂ A)]
  simp only [(bracketTable_tensor_cotensor _ _).1, pairingMoments, cons_val_zero, cons_val_one,
    Matrix.cons_val, map_neg, map_add, map_smul, hm]
  simp only [Algebra.smul_def, map_mul, hk]

/-- The bracket of a contraction of tensors and one of cotensors. -/
theorem gluedBracket_mixed (hx : (Triple.ofCoord w).SymmRelations)
    (hy : (Triple.ofCoord z).rotLast.SymmRelations)
    (hglue : ∀ i j, w (.moment 2 i j) = z (.moment 0 j i)) (u v : Fin 4 → Fin 3) :
    gluedBracket w z false true u v =
      pairMixedBracket ((Triple.ofCoord w).legsMoment (Triple.ofCoord z).rotLast) u v := by
  set x := Triple.ofCoord w
  set y := (Triple.ofCoord z).rotLast
  have hyx : y.moment 2 = (x.moment 2)ᵀ := Matrix.ext fun i j ↦ (hglue j i).symm
  have hz : ∀ l, ((Triple.ofCoord z).moment l).trace = 0 := fun l ↦ by
    fin_cases l
    exacts [hy.last.trace_moment 2, hy.last.trace_moment 0, hy.last.trace_moment 1]
  have hdet : ∀ r, (y.moment r).det = (x.moment 0).det := fun r ↦ by
    rw [hy.last.det_moment r, ← hy.last.det_moment 2, hyx, det_transpose, hx.last.det_moment 2]
  have htr : ∀ r, (y.moment r * y.moment r).trace = (x.moment 0 * x.moment 0).trace := fun r ↦ by
    rw [hy.last.trace_sq_moment r, ← hy.last.trace_sq_moment 2, hyx, ← transpose_mul,
      trace_transpose, hx.last.trace_sq_moment 2]
  have hg : ∀ (t : Triple A), t.SymmRelations → ∀ a b a' b',
      ∑ k, ∑ l, t.moment 2 l k * t.tensor a b k * t.cotensor a' b' l =
        -((t.moment 0).det * (1 : Matrix (Fin 3) (Fin 3) A) a a' *
            (1 : Matrix (Fin 3) (Fin 3) A) b b' +
          (t.moment 0 * t.moment 0) a a' * t.moment 1 b b' +
          t.moment 0 a a' * (t.moment 1 * t.moment 1) b b') :=
    fun t ht a b a' b' ↦ by
      rw [← ht.sum_moment_mul_contraction, Finset.sum_comm]
      simp only [← Finset.sum_mul, ← ht.last.sum_moment_mul_tensor, Finset.mul_sum]
      simp only [Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
  have hL : ∀ k l, aeval w (bracketTable (pairVarLeft false u k) (pairVarLeft true v l)) *
      z (pairVarRight false u k) * z (pairVarRight true v l) =
      -((1 : Matrix (Fin 3) (Fin 3) A) k l * (y.tensor (u 2) (u 3) k * y.cotensor (v 2) (v 3) l) *
        ((1 : Matrix (Fin 3) (Fin 3) A) (u 1) (v 1) * x.moment 0 (u 0) (v 0) +
          (1 : Matrix (Fin 3) (Fin 3) A) (u 0) (v 0) * x.moment 1 (u 1) (v 1)) +
        (1 : Matrix (Fin 3) (Fin 3) A) (u 0) (v 0) * (1 : Matrix (Fin 3) (Fin 3) A) (u 1) (v 1) *
          (y.moment 2 l k * y.tensor (u 2) (u 3) k * y.cotensor (v 2) (v 3) l)) := fun k l ↦ by
    simp only [pairVarLeft, pairVarRight, cond_false, cond_true,
      aeval_bracketTable_pairing hx.last.trace_moment, hglue]
    show _ = -(_ * (z _ * z _) * (_ * w _ + _ * w _) + _ * (z _ * z _ * z _))
    ring
  have hR : ∀ k l, w (pairVarLeft false u k) * w (pairVarLeft true v l) *
      aeval z (bracketTable (pairVarRight false u k) (pairVarRight true v l)) =
      -((1 : Matrix (Fin 3) (Fin 3) A) k l * (x.tensor (u 0) (u 1) k * x.cotensor (v 0) (v 1) l) *
        ((1 : Matrix (Fin 3) (Fin 3) A) (u 3) (v 3) * y.moment 0 (u 2) (v 2) +
          (1 : Matrix (Fin 3) (Fin 3) A) (u 2) (v 2) * y.moment 1 (u 3) (v 3)) +
        (1 : Matrix (Fin 3) (Fin 3) A) (u 2) (v 2) * (1 : Matrix (Fin 3) (Fin 3) A) (u 3) (v 3) *
          (x.moment 2 l k * x.tensor (u 0) (u 1) k * x.cotensor (v 0) (v 1) l)) := fun k l ↦ by
    simp only [pairVarLeft, pairVarRight, cond_false, cond_true,
      aeval_bracketTable_pairing hz, ← hglue]
    show _ = -(_ * (w _ * w _) * (_ * z _ + _ * z _) + _ * (w _ * w _ * w _))
    ring
  have hδ : ∀ F G : Fin 3 → A, ∑ k, ∑ l, (1 : Matrix (Fin 3) (Fin 3) A) k l * (F k * G l) =
      ∑ k, F k * G k := fun F G ↦ by
    simp [one_apply, Finset.sum_ite_eq]
  simp only [gluedBracket, hL, hR, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, hδ, hg x hx, hg y hy,
    hx.sum_tensor_mul_cotensor, hy.sum_tensor_mul_cotensor]
  simp only [pairMixedBracket, legsEntry, Fin.sum_univ_four, Fin.prod_univ_four,
    Function.update_apply, Fin.reduceEq, if_true, if_false, Pi.one_apply, Triple.legsMoment,
    cons_val_zero, cons_val_one, Matrix.cons_val, hdet, htr, hx.last.det_moment 1,
    hx.last.trace_sq_moment 1, Algebra.smul_def]
  have e : algebraMap ℂ A 2⁻¹ * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℂ A) 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
  linear_combination (-2 * (x.moment 0).det * (1 : Matrix (Fin 3) (Fin 3) A) (u 0) (v 0) *
    (1 : Matrix (Fin 3) (Fin 3) A) (u 1) (v 1) * (1 : Matrix (Fin 3) (Fin 3) A) (u 2) (v 2) *
    (1 : Matrix (Fin 3) (Fin 3) A) (u 3) (v 3)) * e

/-- The quadrics hold at a translate of the plane, also with its first leg last. -/
theorem symmRelations_orbitPoint (g : Fin 3 → SpecialLinearGroup (Fin 3) ℂ) (s : Fin 3 → ℂ)
    (hs : ∑ m, s m = 0) :
    (Triple.ofCoord (orbitPoint g s)).SymmRelations ∧
      (Triple.ofCoord (orbitPoint g s)).rotLast.SymmRelations := by
  have h : ∀ g, (Triple.ofCoord (orbitPoint g s)).SymmRelations := fun g ↦ by
    have := symmRelations_ofCoord (orbitEval g s hs)
    rwa [show orbitEval g s hs ∘ coord = orbitPoint g s from
      funext (orbitEval_coord g s hs)] at this
  exact ⟨h g, by rw [rotLast_orbitPoint]; exact h _⟩

/-- A change of glued points that permutes the moments and contractions of the four legs left
permutes the brackets of the contractions in the same way. -/
theorem gluedBracket_perm {g g' g₁ g₁' : Fin 3 → SpecialLinearGroup (Fin 3) ℂ}
    {s s' s₁ s₁' : Fin 3 → ℂ} (hs : ∑ m, s m = 0) (hs' : ∑ m, s' m = 0) (hs₁ : ∑ m, s₁ m = 0)
    (hs₁' : ∑ m, s₁' m = 0) (h : IsGluedPoint (orbitPoint g s) (orbitPoint g' s'))
    (h₁ : IsGluedPoint (orbitPoint g₁ s₁) (orbitPoint g₁' s₁')) (σ : Equiv.Perm (Fin 4))
    (hM : ∀ c, gluedMoment (orbitPoint g₁ s₁) (orbitPoint g₁' s₁') c =
      gluedMoment (orbitPoint g s) (orbitPoint g' s') (σ c))
    (hT : ∀ t, gluedTensor (orbitPoint g₁ s₁) (orbitPoint g₁' s₁') t =
      gluedTensor (orbitPoint g s) (orbitPoint g' s') (t ∘ σ.symm))
    (hP : ∀ t, gluedCotensor (orbitPoint g₁ s₁) (orbitPoint g₁' s₁') t =
      gluedCotensor (orbitPoint g s) (orbitPoint g' s') (t ∘ σ.symm))
    (c c' : Bool) (u v : Fin 4 → Fin 3) :
    gluedBracket (orbitPoint g₁ s₁) (orbitPoint g₁' s₁') c c' u v =
      gluedBracket (orbitPoint g s) (orbitPoint g' s') c c' (u ∘ σ.symm) (v ∘ σ.symm) := by
  obtain ⟨hx, -⟩ := symmRelations_orbitPoint g s hs
  obtain ⟨-, hy⟩ := symmRelations_orbitPoint g' s' hs'
  obtain ⟨hx₁, -⟩ := symmRelations_orbitPoint g₁ s₁ hs₁
  obtain ⟨-, hy₁⟩ := symmRelations_orbitPoint g₁' s₁' hs₁'
  have hm : ∀ w z : Var → ℂ, ∀ c i j, gluedMoment w z c i j =
      (Triple.ofCoord w).legsMoment (Triple.ofCoord z).rotLast c i j := fun w z c i j ↦ by
    fin_cases c <;> rfl
  have hM' : (Triple.ofCoord (orbitPoint g₁ s₁)).legsMoment
      (Triple.ofCoord (orbitPoint g₁' s₁')).rotLast =
      (Triple.ofCoord (orbitPoint g s)).legsMoment
        (Triple.ofCoord (orbitPoint g' s')).rotLast ∘ σ := funext fun c ↦ Matrix.ext fun i j ↦ by
    rw [Function.comp_apply, ← hm, ← hm, hM]
  have hT' : (fun t ↦ (Triple.ofCoord (orbitPoint g₁ s₁)).productTensor
      (Triple.ofCoord (orbitPoint g₁' s₁')).rotLast (t 0) (t 1) (t 2) (t 3)) =
      fun t ↦ gluedTensor (orbitPoint g s) (orbitPoint g' s') (t ∘ σ.symm) := funext hT
  have hP' : (fun t ↦ (Triple.ofCoord (orbitPoint g₁ s₁)).productCotensor
      (Triple.ofCoord (orbitPoint g₁' s₁')).rotLast (t 0) (t 1) (t 2) (t 3)) =
      fun t ↦ gluedCotensor (orbitPoint g s) (orbitPoint g' s') (t ∘ σ.symm) := funext hP
  have hmixed : ∀ u v, gluedBracket (orbitPoint g₁ s₁) (orbitPoint g₁' s₁') false true u v =
      gluedBracket (orbitPoint g s) (orbitPoint g' s') false true (u ∘ σ.symm) (v ∘ σ.symm) :=
    fun u v ↦ by
      rw [gluedBracket_mixed hx₁ hy₁ h₁, gluedBracket_mixed hx hy h, hM', pairMixedBracket_perm]
  cases c <;> cases c'
  · rw [gluedBracket_tensor hx₁ hy₁, gluedBracket_tensor hx hy, hM', hP', pairBracketSum_perm]
    rfl
  · exact hmixed u v
  · rw [gluedBracket_swap, hmixed, ← gluedBracket_swap]
  · rw [gluedBracket_cotensor hx₁ hy₁, gluedBracket_cotensor hx hy, hM', hT']
    exact pairBracketSum_perm (fun c ↦ ((Triple.ofCoord (orbitPoint g s)).legsMoment
      (Triple.ofCoord (orbitPoint g' s')).rotLast c)ᵀ)
      (gluedTensor (orbitPoint g s) (orbitPoint g' s')) σ u v

/-- The product bracket of two contractions at a pair of translates of the plane. -/
theorem pairEval_bracket_fourGenerator {P : PoissonAlgebra ℂ PantsFunctions}
    (hP : ∀ x y, P.bracket (coord x) (coord y) = Ideal.Quotient.mk pantsIdeal (bracketTable x y))
    (g g' : Fin 3 → SpecialLinearGroup (Fin 3) ℂ) (s s' : Fin 3 → ℂ) (hs : ∑ m, s m = 0)
    (hs' : ∑ m, s' m = 0) (c c' : Bool) (u v : Fin 4 → Fin 3) :
    pairEval g g' s s' hs hs'
        ((P.tensorProduct P).bracket (fourGenerator (.inr (c, u))) (fourGenerator (.inr (c', v)))) =
      gluedBracket (orbitPoint g s) (orbitPoint g' s') c c' u v := by
  have h : ∀ c u, fourGenerator (.inr (c, u)) =
      ∑ k, (coord (pairVarLeft c u k) ⊗ₜ[ℂ] coord (pairVarRight c u k) : GluedFunctions) :=
    fun c u ↦ by
      cases c <;> simp [fourGenerator, leftCoord, rightCoord, pairVarLeft, pairVarRight]
  have he : ∀ a b, pairEval g g' s s' hs hs' (a ⊗ₜ[ℂ] b) =
      orbitEval g s hs a * orbitEval g' s' hs' b := fun a b ↦
    Algebra.TensorProduct.productMap_apply_tmul ..
  have hb : ∀ g s hs x y, orbitEval g s hs (P.bracket (coord x) (coord y)) =
      aeval (orbitPoint g s) (bracketTable x y) := fun g s hs x y ↦ by
    rw [hP]
    rfl
  simp only [h, map_sum, LinearMap.sum_apply, PoissonAlgebra.tensorProduct,
    PoissonAlgebra.tensorProductBracket_tmul, map_add, he, map_mul, hb, orbitEval_coord,
    gluedBracket, mul_assoc]
  exact Finset.sum_comm

end GarsideBaxter.MooreTachikawa.SlThree
