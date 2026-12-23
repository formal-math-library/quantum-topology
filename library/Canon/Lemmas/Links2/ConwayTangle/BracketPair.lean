/-
The Kauffman bracket of tangle diagrams with four ends, computed.
-/
import Canon.Lemmas.Links2.ConwayTangle.Resolutions
import Canon.Published2.ConwayTangle.Bracket

/-!
# The Kauffman bracket of tangle diagrams with four ends

The two coefficients of the bracket are written as state sums.  This gives the bracket of a diagram
with one crossing more, on the right or on top, and of a sum of two diagrams.

## Main results

* `Published2.Links.ConwayTangle.bracketPair_hTwist`,
  `Published2.Links.ConwayTangle.bracketPair_vTwist`: a crossing more.
* `Published2.Links.ConwayTangle.bracketPair_tangleSum`: the sum of two diagrams.
* `Published2.Links.ConwayTangle.coeff_eq_bracket`: the coefficients in the Temperley–Lieb category.
-/

namespace Published2.Links.ConwayTangle

open Diagram TangleB TangleB.PD Published2.ConwayTangle
open Diagram.RationalJones (closePair circles nextClosing extraCircles)

variable {R : Type*} [CommRing R]

/-- A factor `A` for every crossing with the value `false`, a factor `A⁻¹` for every other one. -/
def weight (A : Rˣ) (n : ℕ) (s : Fin n → Bool) : R :=
  ∏ c, if s c then ((A⁻¹ : Rˣ) : R) else A

/-- The factors, counted. -/
theorem weight_eq (A : Rˣ) (n : ℕ) (s : Fin n → Bool) :
    (A : R) ^ (Finset.univ.filter fun c => s c = false).card *
      ((A⁻¹ : Rˣ) : R) ^ (Finset.univ.filter fun c => s c = true).card = weight A n s := by
  simp [weight, Finset.prod_ite, mul_comm]

/-- One crossing more. -/
theorem weight_snoc (A : Rˣ) (n : ℕ) (s : Fin n → Bool) (β : Bool) :
    weight A (n + 1) (Fin.snoc (α := fun _ => Bool) s β) =
      weight A n s * if β then ((A⁻¹ : Rˣ) : R) else A := by
  simp [weight, Fin.prod_univ_castSucc]

/-- The sum over the resolutions that join the ends as `closePair t` does. -/
def coeff (A : Rˣ) (T : PD 2 2) (t : Bool) : R :=
  ∑ s : T.State, if T.partner s = closePair t then
    weight A T.numCrossings s * (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ T.numCircles s else 0

/-- The two coefficients as sums over all resolutions. -/
theorem bracketPair_eq (A : Rˣ) (T : PD 2 2) :
    bracketPair A T = (coeff A T false, coeff A T true) := by
  have hS : ∀ s : T.State, T.partner s endNW = endSW ↔ T.partner s = closePair false := fun s => by
    rcases partner_eq_closePair T s with h | h <;> rw [h] <;> decide
  have hN : ∀ s : T.State, T.partner s endNW = endNE ↔ T.partner s = closePair true := fun s => by
    rcases partner_eq_closePair T s with h | h <;> rw [h] <;> decide
  have key : ∀ (p q : T.State → Prop) [DecidablePred p] [DecidablePred q], (∀ s, p s ↔ q s) →
      ∑ s : T.State with p s, ((A : R) ^ (Finset.univ.filter fun c => s c = false).card *
      ((A⁻¹ : Rˣ) : R) ^ (Finset.univ.filter fun c => s c = true).card *
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ T.numCircles s) =
      ∑ s : T.State, if q s then weight A T.numCrossings s *
        (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ T.numCircles s else 0 := fun p q _ _ h => by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => if_congr (h s) ?_ rfl
    exact congrArg (· * _) (weight_eq A T.numCrossings s)
  exact Prod.ext (key _ _ hS) (key _ _ hN)

/-- The state sums of a diagram with a twist added. -/
theorem coeff_addCrossing (A : Rˣ) (T : PD 2 2) {κ : ZMod 4 → ZMod 4}
    {hκ : ∀ i, κ (κ i) = i} {hκ' : ∀ i, κ i ≠ i} {b₁ b₂ : Fin 2 ⊕ Fin 2} {i₁ i₂ : ZMod 4}
    (hb : b₁ ≠ b₂) (hi : i₁ ≠ i₂) (hκi : κ i₁ ≠ i₂) {pos : Bool} {hP} (h : Bool)
    (hloc : ∀ γ b, RationalJones.IsLocalContraction κ b₁ b₂ i₁ i₂ γ b (nextClosing h γ b)
      (extraCircles h γ b)) (t : Bool) :
    coeff A (addCrossing T κ hκ hκ' b₁ b₂ i₁ i₂ pos hP) t =
      (if pos = h then ((A⁻¹ : Rˣ) : R) else A) * coeff A T t +
        if t = h then 0 else (if pos = h then (A : R) else (A⁻¹ : Rˣ)) *
          (coeff A T h + (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) * coeff A T t) := by
  set D := addCrossing T κ hκ hκ' b₁ b₂ i₁ i₂ pos hP
  have hloc' := fun s β t₀ ht => partner_addCrossing T (hκ := hκ) (hκ' := hκ') hb hi hκi
    (pos := pos) (hP := hP) h hloc s β t₀ ht
  unfold coeff
  refine ((Fin.snocEquiv fun _ : Fin (T.numCrossings + 1) => Bool).sum_comp _).symm.trans ?_
  rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
  simp only [Finset.mul_sum, mul_add, ← Finset.sum_add_distrib]
  have hif : ∀ (p : Prop) [Decidable p] (f : T.State → R),
      (if p then 0 else ∑ s, f s) = ∑ s, if p then 0 else f s := fun p _ f => by
    split_ifs <;> simp
  rw [hif, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  obtain ⟨t₀, ht⟩ : ∃ t₀, T.partner s = closePair t₀ :=
    (partner_eq_closePair T s).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
  have h1 := hloc' s true t₀ ht
  have h2 := hloc' s false t₀ ht
  have e : ∀ β, Fin.snocEquiv (fun _ : Fin (T.numCrossings + 1) => Bool) (β, s) =
    Fin.snoc (α := fun _ => Bool) s β := fun β => rfl
  simp only [e]
  have w1 := weight_snoc A T.numCrossings s true
  have w2 := weight_snoc A T.numCrossings s false
  change (if D.partner _ = _ then weight A (T.numCrossings + 1) _ * _ else 0) +
    (if D.partner _ = _ then weight A (T.numCrossings + 1) _ * _ else 0) = _
  rw [h1.1, h1.2, h2.1, h2.2, ht, w1, w2]
  simp only [closePair_injective.eq_iff]
  cases t <;> cases t₀ <;> cases h <;> cases pos <;> simp <;> ring

/-- A crossing added on the right, with overcrossing strand of positive or negative slope. -/
theorem bracketPair_hTwist (A : Rˣ) (T : PD 2 2) :
    bracketPair A (hTwist true T) =
      (A * (bracketPair A T).2 - A ^ 3 * (bracketPair A T).1,
        ((A⁻¹ : Rˣ) : R) * (bracketPair A T).2) ∧
    bracketPair A (hTwist false T) =
      (((A⁻¹ : Rˣ) : R) * (bracketPair A T).2 - ((A⁻¹ : Rˣ) : R) ^ 3 * (bracketPair A T).1,
        A * (bracketPair A T).2) := by
  have hA : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
  constructor <;> rw [bracketPair_eq, bracketPair_eq] <;> refine Prod.ext ?_ ?_ <;>
    refine (coeff_addCrossing A T (by decide) (by decide) (by decide) true
      (fun γ b => (RationalJones.isLocalContraction_twist γ b).1) _).trans ?_ <;> simp
  · linear_combination (-((A⁻¹ : Rˣ) : R) * coeff A T false) * hA
  · linear_combination (-(A : R) * coeff A T false) * hA

/-- A crossing added on top, with overcrossing strand of positive or negative slope. -/
theorem bracketPair_vTwist (A : Rˣ) (T : PD 2 2) :
    bracketPair A (vTwist true T) = (A * (bracketPair A T).1,
        ((A⁻¹ : Rˣ) : R) * (bracketPair A T).1 - ((A⁻¹ : Rˣ) : R) ^ 3 * (bracketPair A T).2) ∧
    bracketPair A (vTwist false T) = (((A⁻¹ : Rˣ) : R) * (bracketPair A T).1,
        A * (bracketPair A T).1 - A ^ 3 * (bracketPair A T).2) := by
  have hA : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
  constructor <;> rw [bracketPair_eq, bracketPair_eq] <;> refine Prod.ext ?_ ?_ <;>
    refine (coeff_addCrossing A T (by decide) (by decide) (by decide) false
      (fun γ b => (RationalJones.isLocalContraction_twist γ b).2) _).trans ?_ <;> simp
  · linear_combination (-(A : R) * coeff A T true) * hA
  · linear_combination (-((A⁻¹ : Rˣ) : R) * coeff A T true) * hA

/-- The two tangles without crossings. -/
theorem bracketPair_zero_infty (A : Rˣ) :
    bracketPair A inftyTangle = (1, 0) ∧ bracketPair A zeroTangle = (0, 1) := by
  have h1 : ∀ s, inftyTangle.partner s = closePair false ∧ inftyTangle.numCircles s = 0 := by
    decide
  have h2 : ∀ s, zeroTangle.partner s = closePair true ∧ zeroTangle.numCircles s = 0 := by decide
  have e : ∀ (n : ℕ) (hn : n = 0) (s : Fin n → Bool), weight A n s = 1 := by
    rintro _ rfl s
    simp [weight]
  have u : ∀ (T : PD 2 2) (hT : T.numCrossings = 0) (c : R), ∑ _s : T.State, c = c :=
    fun T hT c => by
      have : IsEmpty (Fin T.numCrossings) := by rw [hT]; infer_instance
      simp
  constructor
  · rw [bracketPair_eq]
    simp [coeff, h1, closePair_injective.eq_iff, e inftyTangle.numCrossings rfl, u inftyTangle rfl]
  · rw [bracketPair_eq]
    simp [coeff, h2, closePair_injective.eq_iff, e zeroTangle.numCrossings rfl, u zeroTangle rfl]

/-- The state sums of a sum of two tangle diagrams. -/
theorem coeff_tangleSum (A : Rˣ) (S T : PD 2 2) (v : Bool) :
    coeff A (tangleSum S T) v = ∑ t : Bool, ∑ u : Bool,
      if (t && u) = v then coeff A S t * coeff A T u *
        (if t = false ∧ u = false then -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 else 1) else 0 := by
  set δ := -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 with hδ
  have hsum : ∀ F : (Fin (S.numCrossings + T.numCrossings) → Bool) → R,
      ∑ s, F s = ∑ s : S.State, ∑ s' : T.State, F (Fin.append s s') := fun F => by
    rw [← Fintype.sum_prod_type']
    exact ((Fin.appendEquiv S.numCrossings T.numCrossings).sum_comp F).symm
  refine (hsum _).trans ?_
  have hterm : ∀ (s : S.State) (s' : T.State),
      (if (tangleSum S T).partner (Fin.append s s') = closePair v then
        weight A (S.numCrossings + T.numCrossings) (Fin.append s s') *
          δ ^ (tangleSum S T).numCircles (Fin.append s s') else 0) =
      ∑ t : Bool, ∑ u : Bool, if (t && u) = v then
        (if S.partner s = closePair t then weight A S.numCrossings s * δ ^ S.numCircles s else 0) *
        (if T.partner s' = closePair u then weight A T.numCrossings s' * δ ^ T.numCircles s' else 0) *
        (if t = false ∧ u = false then δ else 1) else 0 := fun s s' => by
    obtain ⟨t, ht⟩ : ∃ t, S.partner s = closePair t :=
      (partner_eq_closePair S s).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
    obtain ⟨u, hu⟩ : ∃ u, T.partner s' = closePair u :=
      (partner_eq_closePair T s').elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
    obtain ⟨h1, h2⟩ := partner_tangleSum S T s s' ht hu
    have hw : weight A (S.numCrossings + T.numCrossings) (Fin.append s s') =
        weight A S.numCrossings s * weight A T.numCrossings s' := by
      simp [weight, Fin.prod_univ_add]
    rw [h1, h2, ht, hu, hw]
    simp only [closePair_injective.eq_iff]
    cases t <;> cases u <;> cases v <;> simp [pow_add] <;> ring
  refine (Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => hterm s s').trans ?_
  have hswap : ∀ F : S.State → T.State → Bool → Bool → R,
      ∑ s, ∑ s', ∑ t, ∑ u, F s s' t u = ∑ t, ∑ u, ∑ s, ∑ s', F s s' t u := fun F => by
    simp only [Fintype.sum_bool, Finset.sum_add_distrib]
  rw [hswap]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => ?_
  split_ifs
  · rw [coeff, coeff, Finset.sum_mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => (Finset.sum_mul _ _ _).symm
  · rw [coeff, coeff, Finset.sum_mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => (Finset.sum_mul _ _ _).symm
  · simp


/-- The bracket of a sum of two tangle diagrams. -/
theorem bracketPair_tangleSum (A : Rˣ) (S T : PD 2 2) :
    bracketPair A (tangleSum S T) =
      ((bracketPair A S).1 * (bracketPair A T).2 + (bracketPair A S).2 * (bracketPair A T).1 -
        (A ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) * ((bracketPair A S).1 * (bracketPair A T).1),
        (bracketPair A S).2 * (bracketPair A T).2) := by
  rw [bracketPair_eq, bracketPair_eq, bracketPair_eq, coeff_tangleSum, coeff_tangleSum]
  simp only [Fintype.sum_bool]
  refine Prod.ext ?_ ?_
  · simp
    ring
  · simp

/-- The coefficient of a crossingless pairing in the bracket of tangle diagrams, as a state sum. -/
theorem bracket_eq_sum (T : PD 2 2) (τ : TemperleyLiebB.Diagram 2 2) :
    T.bracket τ = ∑ s : T.State, if T.partner s = τ.1 then
      (-LaurentPolynomial.T (-1)) ^ (Finset.univ.filter fun c => s c = true).card *
        (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) ^ T.numCircles s else 0 := by
  classical
  refine (Finsupp.finsetSum_apply _ _ _).trans (Finset.sum_congr rfl fun s _ => ?_)
  split_ifs with h1 h2 h2
  · exact Finsupp.single_apply.trans (if_pos (Subtype.ext h2))
  · exact Finsupp.single_apply.trans (if_neg fun h => h2 (congrArg Subtype.val h))
  · exact absurd (h2 ▸ τ.2) h1
  · rfl

/-- The two coefficients are those of the bracket with values in the Temperley–Lieb category at
`q = -A ^ 2`, times `A` to the number of crossings. -/
theorem coeff_eq_bracket (A : Rˣ) (T : PD 2 2) (t : Bool) (τ : TemperleyLiebB.Diagram 2 2)
    (hτ : τ.1 = closePair t) : coeff A T t =
      A ^ T.numCrossings * LaurentPolynomial.eval₂ (Int.castRingHom R) (-A ^ 2) (T.bracket τ) := by
  rw [bracket_eq_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hτ]
  split_ifs with h
  swap
  · rw [map_zero, mul_zero]
  have hq : LaurentPolynomial.eval₂ (Int.castRingHom R) (-A ^ 2)
      (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) =
        -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 := by
    simp [inv_neg, sub_eq_add_neg]
  have hq' : LaurentPolynomial.eval₂ (Int.castRingHom R) (-A ^ 2) (-LaurentPolynomial.T (-1)) =
      ((A⁻¹ : Rˣ) : R) ^ 2 := by
    simp [inv_neg]
  rw [map_mul, map_pow, map_pow, hq, hq', ← mul_assoc]
  refine congrArg (· * _) ?_
  have hn : ∀ (n : ℕ) (s : Fin n → Bool), weight A n s = A ^ n * (((A⁻¹ : Rˣ) : R) ^ 2) ^
      (Finset.univ.filter fun c => s c = true).card := fun n s => by
    have h1 : ∀ c, (if s c then ((A⁻¹ : Rˣ) : R) else A) =
        A * if s c then ((A⁻¹ : Rˣ) : R) ^ 2 else 1 := fun c => by
      split_ifs
      · rw [sq, ← mul_assoc, A.mul_inv, one_mul]
      · rw [mul_one]
    simp only [weight, h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_ite,
      Finset.card_univ, Fintype.card_fin, one_pow, mul_one]
  exact hn _ s

end Published2.Links.ConwayTangle
