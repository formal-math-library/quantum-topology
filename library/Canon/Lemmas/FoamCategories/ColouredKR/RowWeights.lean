import Canon.Lemmas.FoamCategories.ColouredKR.UnionPolynomial
import Canon.Lemmas.FoamCategories.ColouredKR.WeightedPolynomial

/-!
# The degree of the differential of a web

The elementary symmetric polynomial `e_j` of a union has weight `2 j` and the first entry of its
row `2 (N + 1 - j)`, so with the degrees of the odd generators the differential has parity `1`
and degree `N + 1`.

## Main results

* `FoamCat.MarkedWeb.isHomogeneous_differential`: the degree of the differential.
-/

open MvPolynomial

namespace FoamCat

/-- The power sum in the elementary symmetric polynomials is homogeneous. -/
theorem isWeightedHomogeneous_powerSumInElementary (k : Type*) [CommRing k] (r N : ℕ) :
    IsWeightedHomogeneous (fun i : Fin r => 2 * (((i : ℕ) : ℤ) + 1))
      (powerSumInElementary k r N) (2 * ((N : ℤ) + 1)) := by
  classical
  set u : Fin r → ℤ := fun i => 2 * (((i : ℕ) : ℤ) + 1) with hu
  set w : Fin r → ℤ := fun _ => 2 with hw
  set D : ℤ := 2 * ((N : ℤ) + 1) with hD
  set g : Fin r → MvPolynomial (Fin r) k := fun i => esymm (Fin r) k ((i : ℕ) + 1) with hgdef
  set P := powerSumInElementary k r N with hP
  have hg : ∀ i, IsWeightedHomogeneous w (g i) (u i) := fun i => by
    rw [hgdef]
    refine IsWeightedHomogeneous.sum _ _ _ fun s hs => ?_
    convert IsWeightedHomogeneous.prod s (fun j => (X j : MvPolynomial (Fin r) k)) (fun _ => 2)
      (fun j _ => isWeightedHomogeneous_X k w j) using 1
    rw [Finset.sum_const, (Finset.mem_powersetCard.1 hs).2, nsmul_eq_mul, hu]
    push_cast
    ring
  have hpsum : IsWeightedHomogeneous w (psum (Fin r) k (N + 1)) D := by
    refine IsWeightedHomogeneous.sum _ _ _ fun j _ => ?_
    convert (isWeightedHomogeneous_X k w j).pow (N + 1) using 1
    rw [nsmul_eq_mul, hD]
    push_cast
    ring
  have key : ∀ (μ : Fin r →₀ ℕ) (c : k), aeval g (weightedHomogeneousComponent u D (monomial μ c)) =
      weightedHomogeneousComponent w D (aeval g (monomial μ c)) := fun μ c => by
    have hm := isWeightedHomogeneous_monomial u μ c (m := Finsupp.weight u μ) rfl
    rw [weightedHomogeneousComponent_of_mem hm,
      weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_aeval hg hm)]
    split_ifs <;> simp
  have hcomm : ∀ Q, aeval g (weightedHomogeneousComponent u D Q) =
      weightedHomogeneousComponent w D (aeval g Q) := fun Q => by
    induction Q using MvPolynomial.induction_on' with
    | monomial μ c => exact key μ c
    | add p q hp hq => simp only [map_add, hp, hq]
  have h := powerSumInElementary_unique k (n := N) (r := r)
    (P := weightedHomogeneousComponent u D P) (by
    rw [← hgdef, hcomm, hgdef, hP, aeval_esymm_powerSum,
      hpsum.weightedHomogeneousComponent_same])
  rw [← hP] at h
  rw [h]
  exact weightedHomogeneousComponent_isWeightedHomogeneous D P

/-- A generating polynomial is homogeneous if the variable has the weight `-2`. -/
theorem isGradedPoly_segmentPoly {S : Type} (c : S → ℕ) (k : Type*) [CommRing k] (s : S) :
    IsGradedPoly MarkedWeb.varDegree (-2) (segmentPoly c k s) 0 := fun j => by
  rcases j with _ | j
  · rw [coeff_zero_segmentPoly]
    simpa using isWeightedHomogeneous_one k _
  · rw [coeff_succ_segmentPoly]
    split_ifs with h
    · convert isWeightedHomogeneous_X k MarkedWeb.varDegree (⟨s, ⟨j, h⟩⟩ : Σ s, Fin (c s)) using 1
      simp [MarkedWeb.varDegree]
    · exact isWeightedHomogeneous_zero k _ _

namespace MarkedWeb

variable {B : Type} {col : B → ℕ} (W : MarkedWeb B col) (k : Type) [CommRing k]

/-- The elementary symmetric polynomials of a union are homogeneous. -/
theorem isWeightedHomogeneous_esymmUnion (l : List (B ⊕ W.Inner)) (j : ℕ) :
    IsWeightedHomogeneous varDegree (W.esymmUnion k l j) (2 * (j : ℤ)) := by
  rw [esymmUnion_eq]
  have h : IsGradedPoly varDegree (-2) (W.unionPoly k l) 0 := by
    induction l with
    | nil => simpa [unionPoly] using isGradedPoly_one
    | cons s l ih =>
      rw [unionPoly, List.map_cons, List.prod_cons, ← add_zero (0 : ℤ)]
      exact (isGradedPoly_segmentPoly W.colour k s).mul ih
  simpa using h j

/-- The second entry of a row is homogeneous. -/
theorem isWeightedHomogeneous_rowRight (r : Fin W.numRows) :
    IsWeightedHomogeneous varDegree (W.rowRight k r) (2 * ((((W.row r).2 : ℕ) : ℤ) + 1)) := by
  have h := fun l => W.isWeightedHomogeneous_esymmUnion k l ((W.row r).2 + 1)
  push_cast at h
  exact (h _).sub (h _)

/-- The first entry of a row is homogeneous. -/
theorem isWeightedHomogeneous_rowLeft (N : ℕ) (r : Fin W.numRows) :
    IsWeightedHomogeneous varDegree (W.rowLeft k N r)
      (2 * ((N : ℤ) + 1) - 2 * ((((W.row r).2 : ℕ) : ℤ) + 1)) := by
  set v := (W.row r).1
  set i := (W.row r).2
  have h : ∀ l (j : Fin (W.size v)), IsWeightedHomogeneous varDegree
      (W.esymmUnion k l ((j : ℕ) + 1)) (2 * (((j : ℕ) : ℤ) + 1)) := fun l j => by
    have h := W.isWeightedHomogeneous_esymmUnion k l ((j : ℕ) + 1)
    push_cast at h
    exact h
  refine isWeightedHomogeneous_differenceQuotient
    (isGradedPoly_aeval (fun j => ?_) (isWeightedHomogeneous_powerSumInElementary k _ N))
    (h _ i) (h _ i)
  split_ifs with h₁ h₂
  · exact isGradedPoly_C (h _ j)
  · subst h₂
    exact isGradedPoly_X
  · exact isGradedPoly_C (h _ j)

/-- The parity of the size of a set changes when an element is toggled. -/
theorem card_symmDiff_singleton {n : ℕ} (S : Finset (Fin n)) (r : Fin n) :
    ((symmDiff S {r}).card : ZMod 2) = S.card + 1 := by
  by_cases hr : r ∈ S
  · rw [show symmDiff S {r} = S.erase r by
      ext x; simp [Finset.mem_symmDiff]; grind, ← Finset.card_erase_add_one hr, Nat.cast_add,
      Nat.cast_one, add_assoc, show (1 : ZMod 2) + 1 = 0 from rfl, add_zero]
  · rw [show symmDiff S {r} = insert r S by
      ext x; simp [Finset.mem_symmDiff]; grind, Finset.card_insert_of_notMem hr, Nat.cast_add,
      Nat.cast_one]

variable {W k}

/-- A generator times a homogeneous polynomial lies in its piece. -/
theorem single_mem_piece {N : ℕ} {S : Finset (Fin W.numRows)} {p : MvPolynomial W.Var k}
    {ε : ZMod 2} {j : ℤ} (hε : (S.card : ZMod 2) = ε)
    (hp : IsWeightedHomogeneous varDegree p (j - W.genDegree N S)) :
    Finsupp.single S p ∈ W.piece k N ε j := fun T => by
  classical
  rw [Finsupp.single_apply]
  split_ifs with h
  · subst h
    exact ⟨fun hne => absurd hε hne, hp⟩
  · exact ⟨fun _ => rfl, isWeightedHomogeneous_zero k varDegree _⟩

/-- An element of a piece is a sum of generators times homogeneous polynomials. -/
theorem piece_induction {N : ℕ} {ε : ZMod 2} {j : ℤ} {P : W.Space k → Prop} (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y))
    (single : ∀ S p, (S.card : ZMod 2) = ε →
      IsWeightedHomogeneous varDegree p (j - W.genDegree N S) → P (Finsupp.single S p))
    {x : W.Space k} (hx : x ∈ W.piece k N ε j) : P x := by
  classical
  rw [← x.sum_single, Finsupp.sum]
  refine Finset.sum_induction _ P add zero fun S hS => single S _ ?_ (hx S).2
  by_contra hne
  exact Finsupp.mem_support_iff.1 hS ((hx S).1 hne)

variable (W k)

/-- **The differential has parity `1` and degree `N + 1`.** -/
theorem isHomogeneous_differential (N : ℕ) :
    IsHomogeneous N ((W.differential k N).restrictScalars k) 1 ((N : ℤ) + 1) := by
  intro ε j x hx
  refine piece_induction (P := fun y =>
      (W.differential k N).restrictScalars k y ∈ W.piece k N (ε + 1) (j + ((N : ℤ) + 1)))
    (by simp) (fun y z hy hz => by rw [map_add]; exact add_mem hy hz) (fun S p hS hp => ?_) hx
  rw [LinearMap.restrictScalars_apply, differential, Finsupp.linearCombination_single,
    Finset.smul_sum]
  refine sum_mem fun r _ => ?_
  rw [Finsupp.smul_single, smul_eq_mul]
  refine single_mem_piece (by rw [card_symmDiff_singleton, hS]) ?_
  have hsign : IsWeightedHomogeneous varDegree
      ((-1 : MvPolynomial W.Var k) ^ (S.filter (· < r)).card) 0 := by
    simpa using (isWeightedHomogeneous_one k varDegree).neg.pow (S.filter (· < r)).card
  have hgen : ∀ T : Finset (Fin W.numRows), r ∉ T →
      W.genDegree N (insert r T) = W.genDegree N T + W.rowDegree N r := fun T hT => by
    rw [genDegree, genDegree, Finset.sum_insert hT]
    ring
  by_cases hr : r ∈ S
  · rw [if_pos hr]
    convert hp.mul (hsign.mul (W.isWeightedHomogeneous_rowRight k r)) using 1
    have h := hgen (S.erase r) (Finset.notMem_erase r S)
    rw [Finset.insert_erase hr] at h
    rw [show symmDiff S {r} = S.erase r by ext x; simp [Finset.mem_symmDiff]; grind, h, rowDegree]
    ring
  · rw [if_neg hr]
    convert hp.mul (hsign.mul (W.isWeightedHomogeneous_rowLeft k N r)) using 1
    rw [show symmDiff S {r} = insert r S by ext x; simp [Finset.mem_symmDiff]; grind,
      hgen S hr, rowDegree]
    ring

end MarkedWeb

end FoamCat
