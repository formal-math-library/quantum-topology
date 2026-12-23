/-
The evaluation of sl2 foams that change the height of one brick.
-/
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.Sphere

/-!
# One brick whose height changes

Take a level of a web three times, one above the other, and change the height of one brick of the
level in the middle. If all heights around the brick are equal the edges around it are a circle, and
if an edge passes it they are a digon on that edge. Membranes at the brick make, change and remove
them, and there are dots on their two sides.

A colouring of such a web is one of the level and a change of the heights of the two pigments at the
brick. Membranes and dots act on these changes by numbers that depend only on what the pigments do
on the left of the brick, and on the parity of a height.

* `FoamCat.Sl2.AllWebs.bump`: the web, `FoamCat.Sl2.AllWebs.bumpStep` and
  `FoamCat.Sl2.AllWebs.bumpDot`: membranes and dots.
* `FoamCat.Sl2.AllWebs.isPath_bump_iff`: its colourings.
* `FoamCat.Sl2.AllWebs.evaluation_bumpStep`, `FoamCat.Sl2.AllWebs.evaluation_bumpDot`: **the
  evaluation of membranes and dots.**
-/

open CategoryTheory PresentedBicategory GlFoam.Brick
open Finsupp (single)
open FurtherTheory.PresentedBaseChange

noncomputable section

namespace FoamCat.Sl2.AllWebs

/-- The web in which a level comes three times, the second time with the height of the brick `i`
changed by `c`. -/
def bump (i c : ℤ) : List Row := [-single i c, single i c]

/-- A membrane at this brick: the change of its height is `c` below and `c'` above. -/
def bumpStep (z : Option Level) (i c c' : ℤ) (k : Type := ℤ) [CommRing k] : Cell k :=
  foamCell z [] (.membrane (-single i c) (single i c) i (c' - c)) [] k

/-- A dot on the edge between the bricks `j - 1` and `j` of the level in the middle. -/
def bumpDot (z : Option Level) (i c j : ℤ) (k : Type := ℤ) [CommRing k] : Cell k :=
  foamCell z [-single i c] (.dot j) [single i c] k

section Cells

variable {z : Option Level} {h : Level} {i c c' j : ℤ} {k : Type} [CommRing k]

/-- A membrane changes the web. -/
theorem bumpStep_mem_cells :
    bumpStep z i c c' k ∈ cells k Row.act Gen.reg Gen.dom Gen.cod z (bump i c) (bump i c') := by
  have h : ∀ t, [-single i c - single i (c' - c), single i c + single i (c' - c)] = t →
      bumpStep z i c c' k ∈ cells k Row.act Gen.reg Gen.dom Gen.cod z (bump i c) t :=
    fun t ht => ht ▸ foamCell_mem_cells [] (.membrane (-single i c) (single i c) i (c' - c)) []
  refine h _ ?_
  rw [bump, ← Finsupp.single_add, ← neg_add', ← Finsupp.single_add, add_sub_cancel]

/-- A dot does not change the web. -/
theorem bumpDot_mem_cells :
    bumpDot z i c j k ∈ cells k Row.act Gen.reg Gen.dom Gen.cod z (bump i c) (bump i c) :=
  foamCell_mem_cells [-single i c] (.dot j) [single i c]

/-- A membrane over the integers, read over `k`. -/
theorem toRing_bumpStep : toRing k (bumpStep z i c c') = bumpStep z i c c' k := toRing_foamCell ..

/-- A dot over the integers, read over `k`. -/
theorem toRing_bumpDot : toRing k (bumpDot z i c j) = bumpDot z i c j k := toRing_foamCell ..

/-- **The degree of a membrane**, if the height of the brick on the right is that of the brick: it
is `-1` for a membrane labelled `1` that no edge labelled `1` reaches, and zero otherwise. -/
theorem bumpStep_mem_homogeneousPart (h₂ : h (i + 1) = h i) :
    bumpStep (some h) i c c' k ∈ PreCell.homogeneousPart k Gen.degree
      (if (c' - c).natAbs = 1 ∧ Even (h i - h (i - 1)) then -1 else 0) := by
  refine foamCell_mem_homogeneousPart fun l hl => ?_
  obtain rfl := Option.some.inj hl
  have hR : ring (fun j => h j + (single i c : Row) j + (-single i c : Row) j)
      (fun j => h j + (single i c : Row) j) h i =
        ![h i, h i, h i, h i, h (i - 1), h (i - 1)] := by
    funext k
    fin_cases k <;> simp [ring, h₂]
  have hcard : (Finset.univ.filter fun k : Fin 6 =>
      Odd (![h i, h i, h i, h i, h (i - 1), h (i - 1)] k -
        ![h i, h i, h i, h i, h (i - 1), h (i - 1)] (k - 1))).card =
      if Even (h i - h (i - 1)) then 0 else 2 := by
    have ho : Odd (h (i - 1) - h i) ↔ Odd (h i - h (i - 1)) := by rw [← odd_neg, neg_sub]
    rw [Finset.card_filter, Fin.sum_univ_six]
    simp only [show (0 : Fin 6) - 1 = 5 from rfl, show (1 : Fin 6) - 1 = 0 from rfl,
      show (2 : Fin 6) - 1 = 1 from rfl, show (3 : Fin 6) - 1 = 2 from rfl,
      show (4 : Fin 6) - 1 = 3 from rfl, show (5 : Fin 6) - 1 = 4 from rfl, Matrix.cons_val,
      sub_self, ho, ← Int.not_odd_iff_even]
    by_cases h : Odd (h i - h (i - 1)) <;> simp [h]
  rw [Piece.degree, hR, hcard, ite_and]
  split_ifs <;> rfl

/-- The degree of a dot. -/
theorem bumpDot_mem_homogeneousPart :
    bumpDot z i c j k ∈ PreCell.homogeneousPart k Gen.degree 2 :=
  foamCell_mem_homogeneousPart fun _ _ => rfl

end Cells

/-! ### Colourings -/

section Colourings

/-- The pair `d` with the heights at the brick `i` changed by `e`. -/
def bumpPair (d : Pair) (i : ℤ) (e : Fin 2 → ℤ) : Pair :=
  fun p j => d p j + if j = i then e p else 0

/-- The heights of the two pigments can change by `e` at a brick, if they rise by `u` from the brick
on its left. -/
def IsState (u e : Fin 2 → ℤ) : Prop :=
  (∀ p, Follows (e p) (∑ q, e q)) ∧ ∀ p, Follows (u p + e p) (∑ q, (u q + e q))

instance (x c : ℤ) : Decidable (Follows x c) := inferInstanceAs (Decidable (_ ∨ _))

instance (u e : Fin 2 → ℤ) : Decidable (IsState u e) := inferInstanceAs (Decidable (_ ∧ _))

variable {h : Level} {d : Pair} {i c : ℤ} {e : Fin 2 → ℤ}

/-- The changed heights. -/
theorem bumpPair_self (p : Fin 2) : bumpPair d i e p i = d p i + e p := by simp [bumpPair]

/-- The other heights. -/
theorem bumpPair_of_ne {j : ℤ} (h : j ≠ i) (p : Fin 2) : bumpPair d i e p j = d p j := by
  simp [bumpPair, h]

/-- The sum of the changed heights. -/
theorem sum_bumpPair_self : ∑ p, bumpPair d i e p i = ∑ p, d p i + ∑ p, e p := by
  simp only [bumpPair_self, Finset.sum_add_distrib]

/-- The sum of the other heights. -/
theorem sum_bumpPair_of_ne {j : ℤ} (h : j ≠ i) : ∑ p, bumpPair d i e p j = ∑ p, d p j := by
  simp only [bumpPair_of_ne h]

/-- The heights of a colouring add up to those of the level. -/
theorem sum_of_fits (hd : fits (some h) d) (j : ℤ) : ∑ p, d p j = h j :=
  (congrFun (Option.some.inj hd.1) j).symm

/-- The heights of a colouring do not change where those of the level do not. -/
theorem apply_succ_of_fits (hd : fits (some h) d) (h₂ : h (i + 1) = h i) (p : Fin 2) :
    d p (i + 1) = d p i := by
  have := hd.2.1.eq_of_eq (j := i + 1)
    (by rw [sum_of_fits hd, sum_of_fits hd, add_sub_cancel_right, h₂]) p
  rwa [add_sub_cancel_right] at this

/-- **The colourings of the web**, if the height of the brick on the right is that of the brick. -/
theorem isNext_bumpPair_iff (hd : fits (some h) d) (h₂ : h (i + 1) = h i) :
    IsNext d (bumpPair d i e) ∧ IsNext (bumpPair d i e) d ↔
      IsState (fun p => d p i - d p (i - 1)) e := by
  replace h₂ := apply_succ_of_fits hd h₂
  replace hd := hd.2.1
  have hi : i - 1 ≠ i := by omega
  have hs : ∑ p, (d p i - d p (i - 1) + e p) = ∑ p, d p i + ∑ p, e p - ∑ p, d p (i - 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  have hs' : ∑ p, d p (i + 1) = ∑ p, d p i := Finset.sum_congr rfl fun p _ => h₂ p
  have left : ∀ p, Follows (bumpPair d i e p i - d p (i - 1))
      (∑ q, bumpPair d i e q i - ∑ q, d q (i - 1)) ↔
        Follows (d p i - d p (i - 1) + e p) (∑ q, (d q i - d q (i - 1) + e q)) := fun p => by
    rw [hs, sum_bumpPair_self, bumpPair_self, add_sub_right_comm]
  have right : ∀ p, Follows (bumpPair d i e p i - d p i) (∑ q, bumpPair d i e q i - ∑ q, d q i) ↔
      Follows (e p) (∑ q, e q) := fun p => by
    rw [sum_bumpPair_self, bumpPair_self, add_sub_cancel_left, add_sub_cancel_left]
  have right' : ∀ p, Follows (e p) (∑ q, e q) →
      Follows (d p i - bumpPair d i e p i) (∑ q, d q i - ∑ q, bumpPair d i e q i) := fun p h => by
    rw [← neg_sub (bumpPair d i e p i), ← neg_sub (∑ q, bumpPair d i e q i), Follows, Int.sign_neg]
    exact ((right p).2 h).imp (fun h => by rw [h, neg_zero]) fun h => by rw [h]
  constructor
  · rintro ⟨-, hc, h⟩
    refine ⟨fun p => (right p).1 (h p i).1, fun p => (left p).1 ?_⟩
    have := hc p i
    rwa [bumpPair_of_ne hi, sum_bumpPair_of_ne hi] at this
  · rintro ⟨h, h'⟩
    have hc : IsColouring (bumpPair d i e) := fun p j => by
      rcases eq_or_ne j i with rfl | hj
      · rw [bumpPair_of_ne hi, sum_bumpPair_of_ne hi]
        exact (left p).2 (h' p)
      · rw [bumpPair_of_ne hj, sum_bumpPair_of_ne hj]
        rcases eq_or_ne (j - 1) i with rfl | hj'
        · rw [sub_add_cancel] at h₂ hs'
          rw [h₂, hs']
          exact right' p (h p)
        · rw [bumpPair_of_ne hj', sum_bumpPair_of_ne hj']
          exact hd p j
    refine ⟨⟨hd, fun p j => ⟨?_, ?_⟩⟩, hc, fun p j => ⟨?_, ?_⟩⟩
    · rcases eq_or_ne j i with rfl | hj
      · exact right' p (h p)
      · simp [bumpPair_of_ne hj, Follows]
    · rcases eq_or_ne j i with rfl | hj
      · rw [h₂, hs']
        exact right' p (h p)
      · rw [bumpPair_of_ne hj, sum_bumpPair_of_ne hj]
        simpa using hd p (j + 1)
    · rcases eq_or_ne j i with rfl | hj
      · exact (right p).2 (h p)
      · simp [bumpPair_of_ne hj, Follows]
    · rcases eq_or_ne (j + 1) i with rfl | hj
      · rw [add_sub_cancel_right] at left h'
        exact (left p).2 (h' p)
      · rw [bumpPair_of_ne hj, sum_bumpPair_of_ne hj]
        simpa using hd p (j + 1)

/-- **The colourings of the web** as sequences of pairs. -/
theorem isPath_bump_iff (h₂ : h (i + 1) = h i) {s : List Pair} :
    IsPath fits rowStep (some h) (bump i c) s ↔ ∃ (d : Pair) (e : Fin 2 → ℤ), fits (some h) d ∧
      ∑ p, e p = c ∧ IsState (fun p => d p i - d p (i - 1)) e ∧ s = [d, bumpPair d i e, d] := by
  constructor
  · rintro ⟨⟨a, b, _, rfl, hab, b', d, _, e₁, hbd, d', e₂⟩, f, hf, hfit⟩
    obtain ⟨rfl, rfl⟩ := List.cons.inj e₁
    obtain ⟨rfl, rfl⟩ := List.cons.inj e₂
    obtain rfl : d = f := Option.some.inj hf
    have hbj : ∀ j ≠ i, ∀ p, b p j = d p j := fun j hj p => by
      have := (hbd.2.2 p j).1
      rw [hbd.1, Finsupp.single_eq_of_ne hj, add_zero, sub_self, Follows, Int.sign_zero,
        or_self] at this
      omega
    have haj : ∀ j ≠ i, ∀ p, a p j = b p j := fun j hj p => by
      have := (hab.2.2 p j).1
      rw [hab.1, Finsupp.neg_apply, Finsupp.single_eq_of_ne hj, neg_zero, add_zero, sub_self,
        Follows, Int.sign_zero, or_self] at this
      omega
    have hah : ∀ j, ∑ p, a p j = h j := fun j => by
      rw [hab.1, hbd.1, sum_of_fits hfit, Finsupp.neg_apply, add_neg_cancel_right]
    obtain rfl : a = d := funext fun p => funext fun j => by
      rcases eq_or_ne j i with rfl | hj
      · have := hab.2.1.eq_of_eq (j := j + 1) (by rw [hah, hah, add_sub_cancel_right, h₂]) p
        rw [add_sub_cancel_right] at this
        rw [← this, ← apply_succ_of_fits hfit h₂, haj _ (by omega), hbj _ (by omega)]
      · rw [haj j hj, hbj j hj]
    obtain ⟨e, rfl⟩ : ∃ e, b = bumpPair a i e := ⟨fun p => b p i - a p i, funext fun p =>
      funext fun j => by
        rcases eq_or_ne j i with rfl | hj
        · rw [bumpPair_self, add_sub_cancel]
        · rw [bumpPair_of_ne hj, hbj j hj]⟩
    refine ⟨a, e, hfit, ?_, (isNext_bumpPair_iff hfit h₂).1 ⟨hab.2, hbd.2⟩, rfl⟩
    have := hbd.1 i
    rwa [sum_bumpPair_self, Finsupp.single_eq_same, add_right_inj] at this
  · rintro ⟨d, e, hfit, rfl, hst, rfl⟩
    obtain ⟨h₃, h₄⟩ := (isNext_bumpPair_iff hfit h₂).2 hst
    have hs : ∀ j, ∑ p, bumpPair d i e p j = ∑ p, d p j + (single i (∑ p, e p) : Row) j :=
      fun j => by
        rcases eq_or_ne j i with rfl | hj
        · rw [sum_bumpPair_self, Finsupp.single_eq_same]
        · rw [sum_bumpPair_of_ne hj, Finsupp.single_eq_of_ne hj, add_zero]
    exact ⟨⟨d, _, [d], rfl, ⟨fun j => by rw [hs, Finsupp.neg_apply, add_neg_cancel_right], h₃⟩, _,
      d, [], rfl, ⟨hs, h₄⟩, d, rfl⟩, d, rfl, hfit⟩

end Colourings

/-! ### Weights -/

section Weights

/-- The heights of a pigment at the neighbours of the brick less that at the brick, if it rises by
`v` from the left. -/
def ringOf (v : ℤ) : Fin 6 → ℤ := ![0, 0, 0, 0, -v, -v]

/-- The exponent of the sign in the weight of a membrane at which the heights change from `e` to
`e'`; `f` is the height of the second pigment at the brick without the change. -/
def signExponent (u : Fin 2 → ℤ) (f : ℤ) (e e' : Fin 2 → ℤ) : ℤ :=
  ringTurn (ringOf (u 0)) (e 0) (e' 0) +
    ringEuler (ringOf (u 0)) (fun k => ringOf (u 1) k + f) (e 0) (e 1 + f) (e' 0) (e' 1 + f)

/-- The exponent of the difference of the two variables in this weight. -/
def diffExponent (u e e' : Fin 2 → ℤ) : ℤ :=
  -ringTurn (ringOf (u 0 - u 1)) (e 0 - e 1) (e' 0 - e' 1)

variable {K : Type*} [Field K] (x : Fin 2 → K) {h : Level} {d : Pair} {i c c' : ℤ}
  {u e e' : Fin 2 → ℤ} {ε : ℤˣ}

/-- The weight of a membrane at which the heights change from `e` to `e'`. -/
def stateWeight (u : Fin 2 → ℤ) (f : ℤ) (e e' : Fin 2 → ℤ) : K :=
  (-1) ^ signExponent u f e e' * (x 0 - x 1) ^ diffExponent u e e'

/-- The product of two weights. -/
theorem stateWeight_mul (hx : x 0 - x 1 ≠ 0) (u : Fin 2 → ℤ) (f : ℤ) (e₁ e₂ e₃ e₄ : Fin 2 → ℤ) :
    stateWeight x u f e₁ e₂ * stateWeight x u f e₃ e₄ =
      (-1) ^ (signExponent u f e₁ e₂ + signExponent u f e₃ e₄) *
        (x 0 - x 1) ^ (diffExponent u e₁ e₂ + diffExponent u e₃ e₄) := by
  rw [stateWeight, stateWeight, zpow_add₀ (neg_ne_zero.2 one_ne_zero), zpow_add₀ hx]
  ring

/-- **The weight of a membrane** from the changes of the heights. -/
theorem weight_bumpPair (hd : fits (some h) d) (h₂ : h (i + 1) = h i) :
    weight x d (bumpPair d i e) (bumpPair d i e') d i =
      stateWeight x (fun p => d p i - d p (i - 1)) (d 1 i % 2) e e' := by
  have hR : ∀ p, ring (d p) (bumpPair d i e p) (d p) i =
      fun k => ringOf (d p i - d p (i - 1)) k + d p i := fun p => by
    have hi : i - 1 ≠ i := by omega
    have hi' : i + 1 ≠ i := by omega
    funext k
    fin_cases k <;>
      simp [ring, ringOf, apply_succ_of_fits hd h₂, bumpPair_of_ne hi, bumpPair_of_ne hi']
  have hn : d 1 i = d 1 i % 2 + 2 * (d 1 i / 2) := (Int.emod_add_mul_ediv _ _).symm
  have turn : ∀ p q (G : Fin 6 → ℤ), ringTurn (fun k => G k + d p i) (d p i + e q) (d p i + e' q) =
      ringTurn G (e q) (e' q) := fun p q G => by
    rw [add_comm (d p i), add_comm (d p i), ringTurn_add]
  have euler : ringEuler (fun k => ringOf (d 0 i - d 0 (i - 1)) k + d 0 i)
      (fun k => ringOf (d 1 i - d 1 (i - 1)) k + d 1 i) (d 0 i + e 0) (d 1 i + e 1) (d 0 i + e' 0)
      (d 1 i + e' 1) = ringEuler (ringOf (d 0 i - d 0 (i - 1)))
        (fun k => ringOf (d 1 i - d 1 (i - 1)) k + d 1 i % 2) (e 0) (e 1 + d 1 i % 2) (e' 0)
        (e' 1 + d 1 i % 2) := by
    refine Eq.trans ?_ (ringEuler_add _ _ _ _ _ _ (d 0 i) (d 1 i / 2))
    congr 1
    · funext k
      linarith
    · ring
    · linarith
    · ring
    · linarith
  have diff : ringTurn (fun k => ringOf (d 0 i - d 0 (i - 1)) k + d 0 i -
      (ringOf (d 1 i - d 1 (i - 1)) k + d 1 i)) (d 0 i + e 0 - (d 1 i + e 1))
      (d 0 i + e' 0 - (d 1 i + e' 1)) =
        ringTurn (ringOf (d 0 i - d 0 (i - 1) - (d 1 i - d 1 (i - 1)))) (e 0 - e 1)
          (e' 0 - e' 1) := by
    refine Eq.trans ?_ (ringTurn_add _ _ _ (d 0 i - d 1 i))
    congr 1
    · funext k
      fin_cases k <;> simp [ringOf] <;> ring
    · ring
    · ring
  simp only [weight, hR, bumpPair_self, turn, euler, diff, stateWeight, signExponent, diffExponent]

/-! ### Evaluation -/

/-- The change `e` after the heights of the pigments in `S` have changed by `ε`. -/
def raisedBy (e : Fin 2 → ℤ) (ε : ℤ) (S : Finset (Fin 2)) : Fin 2 → ℤ :=
  fun p => e p + if p ∈ S then ε else 0

/-- **The evaluation of a membrane** at the brick. -/
theorem evaluation_bumpStep (hc : (c' - c).natAbs = 1 ∨ (c' - c).natAbs = 2)
    (h₂ : h (i + 1) = h i) (hd : fits (some h) d) (hu : (fun p => d p i - d p (i - 1)) = u)
    (he : ∑ p, e p = c) (hs : IsState u e) :
    evaluation x (bumpStep (some h) i c c') (single [d, bumpPair d i e, d] 1) =
      ∑ S : Finset (Fin 2),
        if S.card = (c' - c).natAbs ∧ IsState u (raisedBy e (c' - c).sign S) then
          stateWeight x u (d 1 i % 2) e (raisedBy e (c' - c).sign S) •
            single [d, bumpPair d i (raisedBy e (c' - c).sign S), d] 1 else 0 := by
  subst hu
  refine (evaluation_foamCell_of_isPath x (u := []) (v := []) (b := [])
    (c := [d, bumpPair d i e, d]) (d := [])
    (p := .membrane (-single i c) (single i c) i (c' - c)) ((isPath_bump_iff h₂).2
      ⟨d, e, hd, he, hs, rfl⟩) rfl rfl fun _ h₁ h₂ => ⟨h₁, h₂, hc⟩).trans ?_
  refine (map_sum (embed K [] []) _ Finset.univ).trans (Finset.sum_congr rfl fun S _ => ?_)
  have hraise : raise (bumpPair d i e) i (c' - c).sign S =
      bumpPair d i (raisedBy e (c' - c).sign S) := by
    funext p j
    rcases eq_or_ne j i with rfl | hj
    · simp [raise, bumpPair, raisedBy, add_assoc]
    · simp [raise, bumpPair, hj]
  have hiff := isNext_bumpPair_iff (e := raisedBy e (c' - c).sign S) hd h₂
  rw [← hraise] at hiff
  by_cases hS : S.card = (c' - c).natAbs ∧
      IsState (fun p => d p i - d p (i - 1)) (raisedBy e (c' - c).sign S)
  · rw [if_pos hS, if_pos ⟨hS.1, hiff.2 hS.2⟩, embed_single, hraise, weight_bumpPair x hd h₂,
      Finsupp.smul_single_one]
    rfl
  · rw [if_neg hS, if_neg fun h => hS ⟨h.1, hiff.1 h.2⟩, map_zero]

/-- The sign of a number of absolute value one. -/
theorem sign_units (ε : ℤˣ) : (ε : ℤ).sign = ε := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rfl

/-- The sign of a number of absolute value two. -/
theorem sign_two_mul_units (ε : ℤˣ) : (2 * (ε : ℤ)).sign = ε := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rfl

/-- A sum over the sets of pigments. -/
theorem sum_finset_fin_two {M : Type*} [AddCommMonoid M] (f : Finset (Fin 2) → M) :
    ∑ S, f S = f ∅ + (f {0} + (f {1} + f Finset.univ)) := by
  rw [show (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, Finset.univ} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]

/-- A membrane labelled `1` changes the height of one pigment. -/
theorem evaluation_bumpStep_one (hc : c' - c = ε) (h₂ : h (i + 1) = h i) (hd : fits (some h) d)
    (hu : (fun p => d p i - d p (i - 1)) = u) (he : ∑ p, e p = c) (hs : IsState u e) :
    evaluation x (bumpStep (some h) i c c') (single [d, bumpPair d i e, d] 1) =
      ∑ p : Fin 2, if IsState u (raisedBy e ε {p}) then
        stateWeight x u (d 1 i % 2) e (raisedBy e ε {p}) •
          single [d, bumpPair d i (raisedBy e ε {p}), d] 1 else 0 := by
  have hn : (c' - c).natAbs = 1 := by rw [hc, Int.units_natAbs]
  rw [evaluation_bumpStep x (.inl hn) h₂ hd hu he hs, hn, hc, sign_units, sum_finset_fin_two,
    Fin.sum_univ_two]
  simp

/-- A membrane labelled `1` at which only the height of the pigment `p` can change. -/
theorem evaluation_bumpStep_of_forall (hc : c' - c = ε) (h₂ : h (i + 1) = h i)
    (hd : fits (some h) d) (hu : (fun p => d p i - d p (i - 1)) = u) (he : ∑ p, e p = c)
    (hs : IsState u e) (p : Fin 2) (hp : ∀ q, IsState u (raisedBy e ε {q}) ↔ q = p) :
    evaluation x (bumpStep (some h) i c c') (single [d, bumpPair d i e, d] 1) =
      stateWeight x u (d 1 i % 2) e (raisedBy e ε {p}) •
        single [d, bumpPair d i (raisedBy e ε {p}), d] 1 := by
  rw [evaluation_bumpStep_one x hc h₂ hd hu he hs, Finset.sum_eq_single p, if_pos ((hp p).2 rfl)]
  · exact fun q _ hq => if_neg fun h => hq ((hp q).1 h)
  · exact fun h => absurd (Finset.mem_univ p) h

/-- A membrane labelled `2` changes both heights. -/
theorem evaluation_bumpStep_two (hc : c' - c = 2 * ε) (h₂ : h (i + 1) = h i)
    (hd : fits (some h) d) (hu : (fun p => d p i - d p (i - 1)) = u) (he : ∑ p, e p = c)
    (hs : IsState u e) (he' : ∀ p, e p + ε = e' p) (hs' : IsState u e') :
    evaluation x (bumpStep (some h) i c c') (single [d, bumpPair d i e, d] 1) =
      stateWeight x u (d 1 i % 2) e e' • single [d, bumpPair d i e', d] 1 := by
  have hn : (c' - c).natAbs = 2 := by rw [hc, Int.natAbs_mul, Int.units_natAbs]; rfl
  have hm : raisedBy e ε Finset.univ = e' := funext fun p => by simpa [raisedBy] using he' p
  rw [evaluation_bumpStep x (.inr hn) h₂ hd hu he hs, hn, hc, sign_two_mul_units,
    sum_finset_fin_two]
  simp [hm, hs']

/-- **The evaluation of a dot** at an edge labelled `1` of which the pigment `r` is the colour. -/
theorem evaluation_bumpDot {j : ℤ} {r : Fin 2} (h₂ : h (i + 1) = h i) (hd : fits (some h) d)
    (he : ∑ p, e p = c) (hs : IsState (fun p => d p i - d p (i - 1)) e)
    (hj : ∀ p, bumpPair d i e p j - bumpPair d i e p (j - 1) =
      (Pi.single r (ε : ℤ) : Fin 2 → ℤ) p) :
    evaluation x (bumpDot (some h) i c j) (single [d, bumpPair d i e, d] 1) =
      -x r • single [d, bumpPair d i e, d] 1 := by
  have hp := (isPath_bump_iff (c := c) h₂).2 ⟨d, e, hd, he, hs, rfl⟩
  have hv : wordAct Row.act [single i c] (some h) = some fun j => ∑ p, bumpPair d i e p j := by
    obtain ⟨⟨_, _, _, e₁, -, hc⟩, f, hf⟩ := hp
    obtain ⟨rfl, e₂⟩ := List.cons.inj e₁
    obtain ⟨rfl, rfl⟩ := List.cons.inj e₂
    exact wordAct_of_isPath ⟨hc, f, hf⟩
  refine (evaluation_foamCell x (u := [-single i c]) (p := .dot j) (b := [d])
    (c := [bumpPair d i e]) (d := [d]) hv ⟨rfl, rfl, ?_⟩ rfl rfl).trans ((embed_single ..).trans ?_)
  · dsimp only
    rw [← Finset.sum_sub_distrib]
    simp only [hj]
    simp
  · rw [Finsupp.smul_single_one]
    refine congrArg (fun a => single [d, bumpPair d i e, d] (-a)) ?_
    simp only [← sub_eq_zero (a := bumpPair d i e _ j), hj]
    rw [Finset.sum_eq_single r]
    · simp
    · exact fun q _ hq => by simp [hq]
    · exact fun h => absurd (Finset.mem_univ r) h

end Weights

end FoamCat.Sl2.AllWebs
