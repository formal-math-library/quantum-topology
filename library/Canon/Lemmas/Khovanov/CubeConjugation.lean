/-
The conjugation of the labels on a part of an abstract cube of resolutions.
-/
import Canon.Lemmas.Khovanov.LeeCanonical

/-!
# Conjugation on a part of the cube of resolutions

Setting of `Canon/Lemmas/Khovanov/LeeCube.lean`: points `X` of a diagram, for every state `s` a
map `circleOf s` from the points onto the circles of the smoothing, two points `p c`, `q c` on
the two strands at every crossing `c`, every edge of the cube being a merge or a split.

Let `u` be a set of points that is a union of circles of every state (a union of split pieces of
the diagram).  The automorphism `x ↦ -x` of `ℚ[x]/(x² - 1)` on the circles of `u` commutes with
the multiplication and anticommutes with the comultiplication of Lee's algebra, and a sign that
depends on the state only makes it a chain map:

* `KhovanovB.LeeCube.partDegree`: the degree of an enhanced state counted on the circles and the
  crossings of `u`; along a nonzero entry of Lee's matrix it is preserved or raised by four
  (`KhovanovB.LeeCube.partDegree_of_cubeIncidence_ne_zero`);
* `KhovanovB.LeeCube.conjMap`: the diagonal map that multiplies an enhanced state by `1` or `-1`
  according to its degree on `u` modulo four; it commutes with Lee's differential
  (`KhovanovB.LeeCube.conjMap_vecMul_leeMatrix`);
* `KhovanovB.LeeCube.coord_conjMap`: the value of the image of a chain at a colouring is, up to a
  sign that depends on the state only, the value of the chain at the colouring with the two
  colours exchanged on the circles of `u` (`KhovanovB.LeeCube.conj`).
-/

namespace KhovanovB

namespace LeeCube

open Finset CubeCommutes

variable {n : ℕ} {X : Type*} [Fintype X] {Circ : (Fin n → Bool) → Type*}
  [∀ s, DecidableEq (Circ s)] [∀ s, Fintype (Circ s)]

omit [∀ s, Fintype (Circ s)] in
/-- The circles of the state `s` that pass through a point of the set `u`. -/
def mask (circleOf : ∀ s, X → Circ s) (u : X → Bool) (s : Fin n → Bool) (C : Circ s) : Bool :=
  decide (∃ z, circleOf s z = C ∧ u z = true)

omit [∀ s, Fintype (Circ s)] in
/-- If `u` is a union of circles of the state `s`, the circle through a point passes through `u`
exactly when the point lies in `u`. -/
theorem mask_circleOf {circleOf : ∀ s, X → Circ s} {u : X → Bool} {s : Fin n → Bool}
    (hu : ∀ z z', circleOf s z = circleOf s z' → u z = u z') (z : X) :
    mask circleOf u s (circleOf s z) = u z := by
  unfold mask
  cases h : u z
  · refine decide_eq_false ?_
    rintro ⟨z', hz', hu'⟩
    rw [hu z' z hz', h] at hu'
    exact Bool.false_ne_true hu'
  · exact decide_eq_true ⟨z, rfl, h⟩

/-- The degree of an enhanced state counted on the part `u` of the diagram: the number of
circles through `u` labelled `1 = false`, minus the number of those labelled `x = true`, plus
the number of crossings of `u` smoothed by `1`. -/
def partDegree (circleOf : ∀ s, X → Circ s) (p : Fin n → X) (u : X → Bool)
    (x : Σ s : Fin n → Bool, Circ s → Bool) : ℤ :=
  ∑ C : Circ x.1, (if mask circleOf u x.1 C = true then (if x.2 C = true then -1 else 1) else 0) +
    ((univ.filter fun k => x.1 k = true ∧ u (p k) = true).card : ℤ)

omit [Fintype X] [∀ s, DecidableEq (Circ s)] [∀ s, Fintype (Circ s)] in
/-- The number of crossings of `u` smoothed by `1` along an edge of the cube. -/
private theorem card_filter_update (p : Fin n → X) (u : X → Bool) {s s' : Fin n → Bool}
    {c : Fin n} (hc : s c = false) (hs' : s' = Function.update s c true) :
    ((univ.filter fun k => s' k = true ∧ u (p k) = true).card : ℤ) =
      (univ.filter fun k => s k = true ∧ u (p k) = true).card +
        if u (p c) = true then 1 else 0 := by
  classical
  by_cases hu : u (p c) = true
  · have : (univ.filter fun k => s' k = true ∧ u (p k) = true) =
        insert c (univ.filter fun k => s k = true ∧ u (p k) = true) := by
      ext k
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      rw [hs']
      by_cases hk : k = c
      · subst hk
        simp [hu]
      · simp [hk]
    rw [this, card_insert_of_notMem (by simp [hc]), if_pos hu]
    push_cast
    ring
  · have : (univ.filter fun k => s' k = true ∧ u (p k) = true) =
        univ.filter fun k => s k = true ∧ u (p k) = true := by
      ext k
      simp only [mem_filter, mem_univ, true_and]
      rw [hs']
      by_cases hk : k = c
      · subst hk
        simp [hu, hc]
      · simp [hk]
    rw [this, if_neg hu, add_zero]

/-- **The degree on a part along a nonzero entry, for structure constants of Lee type.** Let `u`
be a union of circles of every state.  If the structure constants of the multiplication vanish
unless the label of the product is the sum modulo two of the labels of the factors, and those of
the comultiplication vanish unless the three labels add up to one modulo two, then a nonzero
entry of the incidence matrix preserves the degree counted on `u` or raises it by four. -/
theorem partDegree_of_cubeIncidence_ne_zero (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))
    (m Δ : Bool → Bool → Bool → ℤ) (hm : ∀ a b c, m a b c ≠ 0 → c = xor a b)
    (hΔ : ∀ a b c, Δ a b c ≠ 0 → xor a (xor b c) = true)
    {u : X → Bool} (hu : ∀ s z z', circleOf s z = circleOf s z' → u z = u z')
    {x y : Σ s : Fin n → Bool, Circ s → Bool} (h : cubeIncidence circleOf p q m Δ x y ≠ 0) :
    partDegree circleOf p u y = partDegree circleOf p u x ∨
      partDegree circleOf p u y = partDegree circleOf p u x + 4 := by
  obtain ⟨c, hc, hy, hoff, hcoef⟩ :=
    CubeDegree.exists_of_cubeIncidence_ne_zero circleOf p q m Δ h
  have hms := hMS x.1 y.1 c hc hy
  have hh := card_filter_update p u hc hy
  unfold partDegree
  rw [hh]
  have hmx : ∀ z, mask circleOf u x.1 (circleOf x.1 z) = u z := mask_circleOf (hu x.1)
  have hmy : ∀ z, mask circleOf u y.1 (circleOf y.1 z) = u z := mask_circleOf (hu y.1)
  by_cases hPQ : circleOf x.1 (p c) = circleOf x.1 (q c)
  · rw [if_pos hPQ] at hcoef
    have hr := hms.split hPQ
    have hsum := CubeDegree.Refines.sum_label hr (hsurj y.1) (hsurj x.1)
      (fun C => if mask circleOf u y.1 C = true then (if y.2 C = true then (-1 : ℤ) else 1) else 0)
      (fun C => if mask circleOf u x.1 C = true then (if x.2 C = true then (-1 : ℤ) else 1) else 0)
      (by
        intro z hz1 hz2
        have hz : circleOf x.1 z ≠ circleOf x.1 (p c) := by
          intro hz
          rcases (hr.coarse_eq_iff z).1 hz with h1 | h1
          · exact hz1 h1
          · exact hz2 h1
        simp only [hmx, hmy]
        rw [hoff z hz (hPQ ▸ hz)])
    simp only [hmx, hmy] at hsum
    have huq : u (q c) = u (p c) := (hu x.1 _ _ hPQ).symm
    rw [huq] at hsum
    have := hΔ _ _ _ hcoef
    revert hsum this
    cases u (p c) <;> cases x.2 (circleOf x.1 (p c)) <;> cases y.2 (circleOf y.1 (p c)) <;>
      cases y.2 (circleOf y.1 (q c)) <;> simp <;> intro hsum <;> omega
  · rw [if_neg hPQ] at hcoef
    have hr := hms.merge hPQ
    have hsum := CubeDegree.Refines.sum_label hr (hsurj x.1) (hsurj y.1)
      (fun C => if mask circleOf u x.1 C = true then (if x.2 C = true then (-1 : ℤ) else 1) else 0)
      (fun C => if mask circleOf u y.1 C = true then (if y.2 C = true then (-1 : ℤ) else 1) else 0)
      (by
        intro z hz1 hz2
        simp only [hmx, hmy]
        rw [hoff z hz1 hz2])
    simp only [hmx, hmy] at hsum
    have huq : u (q c) = u (p c) := (hu y.1 _ _ hr.2.1).symm
    rw [huq] at hsum
    have := hm _ _ _ hcoef
    revert hsum this
    cases u (p c) <;> cases x.2 (circleOf x.1 (p c)) <;> cases x.2 (circleOf x.1 (q c)) <;>
      cases y.2 (circleOf y.1 (p c)) <;> simp <;> intro hsum <;> omega

/-- The sign of an integer modulo four: `1` on `0` and `1`, `-1` on `2` and `3`; that is, `-1`
to the integral part of its half. -/
def halfSign (k : ℤ) : ℚ :=
  if k % 4 < 2 then 1 else -1

theorem halfSign_add_four (k : ℤ) : halfSign (k + 4) = halfSign k := by
  unfold halfSign
  rw [Int.add_emod_right]

theorem halfSign_mul_self (k : ℤ) : halfSign k * halfSign k = 1 := by
  unfold halfSign
  split_ifs <;> norm_num

theorem halfSign_ne_zero (k : ℤ) : halfSign k ≠ 0 := fun h => by
  have h1 := halfSign_mul_self k
  rw [h, mul_zero] at h1
  exact zero_ne_one h1

theorem halfSign_sub_two_mul (k : ℤ) (t : ℕ) : halfSign (k - 2 * t) = halfSign k * (-1) ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h2 : ∀ j : ℤ, halfSign (j - 2) = halfSign j * (-1) := by
      intro j
      unfold halfSign
      split_ifs <;> first | omega | norm_num
    have e : k - 2 * ((t + 1 : ℕ) : ℤ) = k - 2 * (t : ℤ) - 2 := by
      push_cast
      ring
    rw [e, h2, ih, pow_succ, mul_assoc]

/-- The sign of an enhanced state for the conjugation on the part `u`: `-1` to the integral part
of half its degree counted on `u`. -/
def conjSign (circleOf : ∀ s, X → Circ s) (p : Fin n → X) (u : X → Bool)
    (x : Σ s : Fin n → Bool, Circ s → Bool) : ℚ :=
  halfSign (partDegree circleOf p u x)

/-- The conjugation on the part `u` of the diagram, on the chains: the diagonal map that
multiplies the basis vector of an enhanced state by its sign.  On the circles through `u` it is
the automorphism `x ↦ -x` of `ℚ[x]/(x² - 1)`, up to a sign that depends on the state only. -/
def conjMap (circleOf : ∀ s, X → Circ s) (p : Fin n → X) (u : X → Bool) :
    ((Σ s : Fin n → Bool, Circ s → Bool) → ℚ) →ₗ[ℚ] ((Σ s : Fin n → Bool, Circ s → Bool) → ℚ) where
  toFun f := fun x => conjSign circleOf p u x * f x
  map_add' f g := by
    funext x
    simp only [Pi.add_apply]
    ring
  map_smul' a f := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem conjMap_apply (circleOf : ∀ s, X → Circ s) (p : Fin n → X) (u : X → Bool)
    (f : (Σ s : Fin n → Bool, Circ s → Bool) → ℚ) (x : Σ s : Fin n → Bool, Circ s → Bool) :
    conjMap circleOf p u f x = conjSign circleOf p u x * f x :=
  rfl

/-- **The conjugation on a union of circles commutes with Lee's differential.** -/
theorem conjMap_vecMul_leeMatrix (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))
    {u : X → Bool} (hu : ∀ s z z', circleOf s z = circleOf s z' → u z = u z')
    (f : (Σ s : Fin n → Bool, Circ s → Bool) → ℚ) :
    conjMap circleOf p u (Matrix.vecMul f (leeMatrix circleOf p q)) =
      Matrix.vecMul (conjMap circleOf p u f) (leeMatrix circleOf p q) := by
  funext y
  rw [conjMap_apply]
  simp only [Matrix.vecMul, dotProduct, conjMap_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h0 : cubeIncidence circleOf p q leeMul leeComul x y = 0
  · unfold leeMatrix
    rw [h0]
    simp
  · have hd := partDegree_of_cubeIncidence_ne_zero circleOf p q hsurj hMS leeMul leeComul
      (by decide) (by decide) hu h0
    have hs : conjSign circleOf p u y = conjSign circleOf p u x := by
      unfold conjSign
      rcases hd with hd | hd
      · rw [hd]
      · rw [hd, halfSign_add_four]
    rw [hs]
    ring

omit [∀ s, Fintype (Circ s)] in
/-- The enhanced state `x` with the labels of the circles through `u` changed: as a colouring,
the two colours are exchanged on these circles. -/
def conj (circleOf : ∀ s, X → Circ s) (u : X → Bool) (x : Σ s : Fin n → Bool, Circ s → Bool) :
    Σ s : Fin n → Bool, Circ s → Bool :=
  ⟨x.1, fun C => xor (x.2 C) (mask circleOf u x.1 C)⟩

omit [∀ s, Fintype (Circ s)] in
/-- The colouring of the points in the conjugate enhanced state. -/
theorem col_conj {circleOf : ∀ s, X → Circ s} {u : X → Bool}
    (hu : ∀ s z z', circleOf s z = circleOf s z' → u z = u z')
    (x : Σ s : Fin n → Bool, Circ s → Bool) (z : X) :
    col circleOf (conj circleOf u x) z = xor (col circleOf x z) (u z) := by
  show xor (x.2 (circleOf x.1 z)) (mask circleOf u x.1 (circleOf x.1 z)) = _
  rw [mask_circleOf (hu x.1)]
  rfl

/-- The sign of an enhanced state is the sign of its state with all labels `1`, times `-1` to
the number of the circles through `u` labelled `x`. -/
theorem conjSign_eq (circleOf : ∀ s, X → Circ s) (p : Fin n → X) (u : X → Bool)
    (s : Fin n → Bool) (ε : Circ s → Bool) :
    conjSign circleOf p u ⟨s, ε⟩ =
      conjSign circleOf p u ⟨s, fun _ => false⟩ * chi ε (mask circleOf u s) := by
  have h1 : partDegree circleOf p u ⟨s, ε⟩ = partDegree circleOf p u ⟨s, fun _ => false⟩ -
      2 * ((univ.filter fun C => (ε C && mask circleOf u s C) = true).card : ℕ) := by
    unfold partDegree
    simp only [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun C _ => ?_
    by_cases hm : mask circleOf u s C = true <;> by_cases he : ε C = true <;> simp [hm, he]
  have h2 : chi ε (mask circleOf u s) =
      (-1) ^ (univ.filter fun C => (ε C && mask circleOf u s C) = true).card := by
    unfold chi sg
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  unfold conjSign
  rw [h1, halfSign_sub_two_mul, h2]

omit [Fintype X] in
/-- The product of the values of a monomial at two colourings is its value at their sum. -/
theorem chi_mul_chi_right {A : Type*} [Fintype A] (ε κ μ : A → Bool) :
    chi ε μ * chi ε κ = chi ε fun a => xor (κ a) (μ a) := by
  unfold chi
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  show sg (ε a && μ a) * sg (ε a && κ a) = sg (ε a && xor (κ a) (μ a))
  cases ε a <;> cases κ a <;> cases μ a <;> norm_num [sg]

/-- **The canonical coordinates of a conjugate chain.** The value at a colouring `x` of the
image of a chain under the conjugation on `u` is the value of the chain at the colouring with
the two colours exchanged on the circles through `u`, times a sign that depends on the state
of `x` only. -/
theorem coord_conjMap (circleOf : ∀ s, X → Circ s) (p : Fin n → X) (u : X → Bool)
    (x : Σ s : Fin n → Bool, Circ s → Bool) (f : (Σ s : Fin n → Bool, Circ s → Bool) → ℚ) :
    coord x (conjMap circleOf p u f) =
      conjSign circleOf p u ⟨x.1, fun _ => false⟩ * coord (conj circleOf u x) f := by
  obtain ⟨s, κ⟩ := x
  rw [coord_apply, coord_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [conjMap_apply, conjSign_eq]
  show conjSign circleOf p u ⟨s, fun _ => false⟩ * chi ε (mask circleOf u s) * f ⟨s, ε⟩ *
    chi ε κ = conjSign circleOf p u ⟨s, fun _ => false⟩ *
      (f ⟨s, ε⟩ * chi ε fun C => xor (κ C) (mask circleOf u s C))
  rw [← chi_mul_chi_right]
  ring

end LeeCube

end KhovanovB
