/-
Incidence functions of a cube of circles whose edges are also read backwards.
-/
import Canon.Lemmas.Khovanov.CurlCube
import Mathlib.Data.Int.Cast.Lemmas

/-!
# Deformed incidence functions of a cube of circles

A deformation of the differential of a cube of circles adds to the map of every edge the same
edge read backwards, multiplied by a coefficient that depends only on the crossing.  The matrix
so obtained has a uniform description: its entry between two generators over states that differ at
the crossing `c` alone is the sign of the edge between them, times the coefficient of that edge in
the direction from the first generator to the second, times `a c` if this direction lowers the
resolution of `c`.  `KhovanovB.CubeFace.IsDeformedIncidence` records this description, so that
statements about such a matrix can be proved without distinguishing the two directions.

## Main definitions and results

* `KhovanovB.CubeFace.flipAt`, `KhovanovB.CubeFace.lowSign`: the state changed at one crossing,
  and the sign of the edge between a state and the state changed at one crossing.
* `KhovanovB.CubeFace.lowSign_square`: the signs around a square, in any orientation.
* `KhovanovB.CubeFace.IsDeformedIncidence`: the description of the matrix.
* `KhovanovB.CubeFace.edgeCoeff_small_fine`, `KhovanovB.CubeFace.edgeCoeff_small_coarse`: an edge
  between a state with a small circle and the state in which it is absorbed, in either direction.
-/

namespace KhovanovB

namespace CubeFace

open Function ReidemeisterII CubeCommutes

section States

variable {ι : Type*} [DecidableEq ι]

/-- The state `s` with the resolution of the crossing `c` changed. -/
def flipAt (s : ι → Bool) (c : ι) : ι → Bool := update s c (!s c)

/-- The changed crossing gets the other resolution. -/
theorem flipAt_self (s : ι → Bool) (c : ι) : flipAt s c c = !s c := by
  rw [flipAt, update_self]

/-- The other crossings keep their resolutions. -/
theorem flipAt_of_ne {s : ι → Bool} {c k : ι} (h : k ≠ c) : flipAt s c k = s k := by
  rw [flipAt, update_of_ne h]

/-- Changing one crossing twice gives the state back. -/
theorem flipAt_flipAt (s : ι → Bool) (c : ι) : flipAt (flipAt s c) c = s := by
  rw [flipAt, flipAt_self, Bool.not_not, flipAt, update_idem, update_eq_self]

/-- The changes of two crossings commute. -/
theorem flipAt_comm (s : ι → Bool) (c c' : ι) :
    flipAt (flipAt s c) c' = flipAt (flipAt s c') c := by
  by_cases h : c = c'
  · rw [h]
  funext k
  by_cases h1 : k = c
  · subst h1
    rw [flipAt_of_ne h, flipAt_self, flipAt_self, flipAt_of_ne h]
  · by_cases h2 : k = c'
    · subst h2
      rw [flipAt_self, flipAt_of_ne (Ne.symm h), flipAt_of_ne h1, flipAt_self]
    · rw [flipAt_of_ne h2, flipAt_of_ne h1, flipAt_of_ne h1, flipAt_of_ne h2]

/-- If a state changed at `c` differs from the state at `k`, then `c` is `k`. -/
theorem eq_of_flipAt_ne {s t : ι → Bool} {c k : ι} (h : t = flipAt s c) (hk : t k ≠ s k) :
    c = k := by
  by_contra hne
  exact hk (by rw [h, flipAt_of_ne (Ne.symm hne)])

/-- The changed crossing is determined by the two states. -/
theorem flipAt_injective (s : ι → Bool) {c c' : ι} (h : flipAt s c = flipAt s c') : c = c' :=
  (eq_of_flipAt_ne h (k := c) (by rw [flipAt_self]; cases s c <;> decide)).symm

/-- Changing a crossing resolved by `0` resolves it by `1`. -/
theorem flipAt_of_false {s : ι → Bool} {c : ι} (h : s c = false) :
    flipAt s c = update s c true := by
  rw [flipAt, h, Bool.not_false]

/-- Changing a crossing resolved by `1` resolves it by `0`. -/
theorem flipAt_of_true {s : ι → Bool} {c : ι} (h : s c = true) :
    flipAt s c = update s c false := by
  rw [flipAt, h, Bool.not_true]

/-- The sign of the edge between the state `s` and the state `s` changed at `c`: the sign of the
edge out of the one of the two states that resolves `c` by `0`. -/
def lowSign (sgn : (ι → Bool) → ι → ℤ) (s : ι → Bool) (c : ι) : ℤ := sgn (update s c false) c

variable {sgn : (ι → Bool) → ι → ℤ}

/-- At a crossing resolved by `0` it is the sign of the edge out of the state. -/
theorem lowSign_of_false {s : ι → Bool} {c : ι} (h : s c = false) :
    lowSign sgn s c = sgn s c := by
  rw [lowSign, ← h, update_eq_self]

/-- An edge has the same sign seen from both of its ends. -/
theorem lowSign_flipAt (s : ι → Bool) (c : ι) : lowSign sgn (flipAt s c) c = lowSign sgn s c := by
  rw [lowSign, lowSign, flipAt, update_idem]

/-- The sign of an edge has square one. -/
theorem lowSign_mul_self (hsq : ∀ s c, sgn s c * sgn s c = 1) (s : ι → Bool) (c : ι) :
    lowSign sgn s c * lowSign sgn s c = 1 :=
  hsq _ _

/-- **The signs around a square.**  For two different crossings the products of the signs along
the two paths of length two from a state to the state changed at both are opposite, whatever the
resolutions of the two crossings in the state. -/
theorem lowSign_antisymm (hsq : ∀ s c, sgn s c * sgn s c = 1)
    (hanti : ∀ s c c', c ≠ c' → s c = false → s c' = false →
      sgn s c * sgn (update s c true) c' = -(sgn s c' * sgn (update s c' true) c))
    (s : ι → Bool) {c c' : ι} (hne : c ≠ c') :
    lowSign sgn s c * lowSign sgn (flipAt s c) c' =
      -(lowSign sgn s c' * lowSign sgn (flipAt s c') c) := by
  -- the corner of the square that resolves both crossings by `0`
  obtain ⟨N, hN⟩ : ∃ N, N = update (update s c false) c' false := ⟨_, rfl⟩
  have hNc : N c = false := by rw [hN, update_of_ne hne, update_self]
  have hNc' : N c' = false := by rw [hN, update_self]
  have key := hanti N c c' hne hNc hNc'
  have e1 : update s c false = if s c' then update N c' true else N := by
    funext k
    rw [hN]
    cases hs : s c' <;> by_cases h1 : k = c <;> by_cases h2 : k = c' <;>
      simp [h1, h2, hs, hne, hne.symm] at *
  have e2 : update (flipAt s c) c' false = if s c then N else update N c true := by
    funext k
    rw [hN]
    cases hs : s c <;> by_cases h1 : k = c <;> by_cases h2 : k = c' <;>
      simp [flipAt, update_apply, h1, h2, hs, hne, hne.symm] at *
  have e3 : update s c' false = if s c then update N c true else N := by
    funext k
    rw [hN]
    cases hs : s c <;> by_cases h1 : k = c <;> by_cases h2 : k = c' <;>
      simp [h1, h2, hs, hne, hne.symm] at *
  have e4 : update (flipAt s c') c false = if s c' then N else update N c' true := by
    funext k
    rw [hN]
    cases hs : s c' <;> by_cases h1 : k = c <;> by_cases h2 : k = c' <;>
      simp [flipAt, update_apply, h1, h2, hs, hne, hne.symm] at *
  rw [lowSign, lowSign, lowSign, lowSign, e1, e2, e3, e4]
  have s2 := hsq N c'
  have s3 := hsq (update N c true) c'
  cases s c <;> cases s c' <;> simp only [Bool.false_eq_true, if_false, if_true]
  · exact key
  · linear_combination (sgn N c' * sgn (update N c true) c') * key +
      (-(sgn N c * sgn N c')) * s3 +
      (-(sgn (update N c true) c' * sgn (update N c' true) c)) * s2
  · linear_combination (sgn N c' * sgn (update N c true) c') * key +
      (-(sgn N c * sgn N c')) * s3 +
      (-(sgn (update N c true) c' * sgn (update N c' true) c)) * s2
  · linear_combination key

/-- **Three sides of a square.**  The product of the signs of three sides of a square is minus
the sign of the fourth. -/
theorem lowSign_square (hsq : ∀ s c, sgn s c * sgn s c = 1)
    (hanti : ∀ s c c', c ≠ c' → s c = false → s c' = false →
      sgn s c * sgn (update s c true) c' = -(sgn s c' * sgn (update s c' true) c))
    (s : ι → Bool) {c c' : ι} (hne : c ≠ c') :
    lowSign sgn s c' * lowSign sgn (flipAt s c') c * lowSign sgn (flipAt s c) c' =
      -lowSign sgn s c := by
  linear_combination lowSign sgn (flipAt s c) c' * lowSign_antisymm hsq hanti s hne -
    lowSign sgn s c * lowSign_mul_self hsq (flipAt s c) c'

end States

section Incidence

variable {ι X : Type*} [DecidableEq ι] [Fintype X] {Circ : (ι → Bool) → Type*}
  [∀ s, DecidableEq (Circ s)] {R : Type*} [CommRing R]

/-- The factor of an edge read from the state `s`: one if it raises the resolution of `c`, the
coefficient `a c` if it lowers it. -/
def dirWeight (a : ι → R) (s : ι → Bool) (c : ι) : R := if s c then a c else 1

/-- `A` is the matrix of the cube with every edge also read backwards, with the coefficient `a c`
for the edges at the crossing `c`: it vanishes unless the states of the two generators differ at
exactly one crossing, and there it is the factor of the direction, times the sign of the edge,
times the coefficient of the edge from the first generator to the second. -/
structure IsDeformedIncidence (circ : ∀ s, X → Circ s) (p q : ι → X)
    (m Δ : Bool → Bool → Bool → ℤ) (sgn : (ι → Bool) → ι → ℤ) (a : ι → R)
    (A : Gen Circ → Gen Circ → R) : Prop where
  /-- the matrix is supported on the edges of the cube, in both directions -/
  support : ∀ x y, A x y ≠ 0 → ∃ c, y.1 = flipAt x.1 c
  /-- its value along an edge -/
  apply_eq : ∀ x y c, y.1 = flipAt x.1 c → A x y = dirWeight a x.1 c *
    ((lowSign sgn x.1 c * edgeCoeff (circ x.1) (circ y.1) (p c) (q c) m Δ x.2 y.2 : ℤ) : R)

variable {circ : ∀ s, X → Circ s} {p q : ι → X} {m Δ : Bool → Bool → Bool → ℤ}
  {sgn : (ι → Bool) → ι → ℤ} {a : ι → R} {A : Gen Circ → Gen Circ → R}

/-- The matrix vanishes between two generators whose states differ at two given crossings. -/
theorem IsDeformedIncidence.eq_zero_of_two (hA : IsDeformedIncidence circ p q m Δ sgn a A)
    {x y : Gen Circ} {k k' : ι} (hne : k ≠ k') (hk : y.1 k ≠ x.1 k) (hk' : y.1 k' ≠ x.1 k') :
    A x y = 0 := by
  by_contra h
  obtain ⟨c, hc⟩ := hA.support x y h
  exact hne ((eq_of_flipAt_ne hc hk).symm.trans (eq_of_flipAt_ne hc hk'))

/-- Rescaling the entries by a sign at each state rescales the signs of the edges at both
ends. -/
theorem IsDeformedIncidence.gauge (hA : IsDeformedIncidence circ p q m Δ sgn a A)
    (η : (ι → Bool) → ℤ) :
    IsDeformedIncidence circ p q m Δ (fun s c => η s * sgn s c * η (update s c true)) a
      (fun x y => (η x.1 : R) * A x y * (η y.1 : R)) where
  support x y h := hA.support x y fun h0 => h (by
    show (η x.1 : R) * A x y * (η y.1 : R) = 0
    rw [h0, mul_zero, zero_mul])
  apply_eq x y c hy := by
    show (η x.1 : R) * A x y * (η y.1 : R) = _
    rw [hA.apply_eq x y c hy]
    have hs : η (update x.1 c false) * η (update (update x.1 c false) c true) =
        η x.1 * η y.1 := by
      rw [update_idem, hy]
      cases h : x.1 c
      · rw [flipAt_of_false h, ← h, update_eq_self]
      · rw [flipAt_of_true h, ← h, update_eq_self, mul_comm]
    simp only [lowSign]
    push_cast
    have hs' := congrArg (Int.cast : ℤ → R) hs
    push_cast at hs'
    linear_combination (-(dirWeight a x.1 c * (sgn (update x.1 c false) c : R) *
      (edgeCoeff (circ x.1) (circ y.1) (p c) (q c) m Δ x.2 y.2 : R))) * hs'

/-- Signs that agree on the edges out of states resolving the crossing by `0` give the same
matrices. -/
theorem IsDeformedIncidence.congr_sgn (hA : IsDeformedIncidence circ p q m Δ sgn a A)
    {sgn' : (ι → Bool) → ι → ℤ} (h : ∀ s c, s c = false → sgn' s c = sgn s c) :
    IsDeformedIncidence circ p q m Δ sgn' a A where
  support := hA.support
  apply_eq x y c hy := by
    rw [hA.apply_eq x y c hy, lowSign, lowSign, h _ c (update_self c false x.1)]

end Incidence

section Small

variable {X α β : Type*} [Fintype X] [DecidableEq α] [DecidableEq β] {f : X → α} {g : X → β}
  {p q : X} {W : Set X} {m Δ : Bool → Bool → Bool → ℤ}

omit [DecidableEq β] in
open scoped Classical in
/-- **An edge out of a state with a small circle labelled `false`.**  Let the points of `W` form
a circle of `f` through exactly one of the points `p`, `q`, labelled `false`.  The coefficient of
the edge from `f` to `g` is one if the labels agree away from `W`, and zero otherwise. -/
theorem edgeCoeff_small_fine (h : MergeOrSplit f g p q) (hU : IsUnital m Δ)
    (hsmall : ∀ w ∈ W, ∀ y, f w = f y ↔ y ∈ W)
    (hpq : (p ∈ W ∧ q ∉ W) ∨ (q ∈ W ∧ p ∉ W)) {ℓ : α → Bool} {ℓ₁ : β → Bool}
    (hW : ∀ w ∈ W, ℓ (f w) = false) :
    edgeCoeff f g p q m Δ ℓ ℓ₁ = if ∀ z, z ∉ W → ℓ (f z) = ℓ₁ (g z) then 1 else 0 := by
  obtain ⟨P, Q, hPQ, hP, hQ⟩ :
      ∃ P Q, ((P = p ∧ Q = q) ∨ (P = q ∧ Q = p)) ∧ P ∈ W ∧ Q ∉ W := by
    rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨p, q, Or.inl ⟨rfl, rfl⟩, h1, h2⟩
    · exact ⟨q, p, Or.inr ⟨rfl, rfl⟩, h1, h2⟩
  have hne : f p ≠ f q := by
    rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fun e => hQ ((hsmall _ hP _).1 e)
    · exact fun e => hQ ((hsmall _ hP _).1 e.symm)
  have hr := h.merge hne
  have hgp : g p = g Q := by
    rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hr.2.1
    · rfl
  have hcases : ∀ z, z ∉ W → (f z = f Q ∨ (f z ≠ f p ∧ f z ≠ f q)) := by
    intro z hz
    by_cases hzQ : f z = f Q
    · exact Or.inl hzQ
    · have hzP : f z ≠ f P := fun e => hz ((hsmall _ hP z).1 e.symm)
      rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨hzP, hzQ⟩
      · exact Or.inr ⟨hzQ, hzP⟩
  have houter : ∀ z, f z ≠ f p → f z ≠ f q → z ∉ W := by
    intro z h1 h2 hz
    have := (hsmall _ hz P).2 hP
    rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1 this
    · exact h2 this
  have hval : m (ℓ (f p)) (ℓ (f q)) (ℓ₁ (g p)) = if ℓ₁ (g Q) = ℓ (f Q) then 1 else 0 := by
    rw [hgp]
    rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hW _ hP, hU.m_left]
    · rw [hW _ hP, hU.m_right]
  unfold edgeCoeff
  rw [if_neg hne, hval]
  by_cases hM : ∀ z, z ∉ W → ℓ (f z) = ℓ₁ (g z)
  · rw [if_pos hM, if_pos (fun z h1 h2 => (hM z (houter z h1 h2)).symm), if_pos (hM Q hQ).symm]
  · rw [if_neg hM]
    by_cases hag : ∀ z, f z ≠ f p → f z ≠ f q → ℓ₁ (g z) = ℓ (f z)
    · rw [if_pos hag, if_neg]
      intro hQl
      apply hM
      intro z hz
      rcases hcases z hz with e | ⟨h1, h2⟩
      · rw [e, hr.of_fine_eq e, hQl]
      · exact (hag z h1 h2).symm
    · rw [if_neg hag]

open scoped Classical in
/-- **An edge into a state with a small circle labelled `true`.**  Let the points of `W` form a
circle of `f` through exactly one of the points `p`, `q`, labelled `true`.  The coefficient of
the edge from `g` to `f` is one if the labels agree away from `W`, and zero otherwise. -/
theorem edgeCoeff_small_coarse (h : MergeOrSplit g f p q) (hU : IsUnital m Δ)
    (hsmall : ∀ w ∈ W, ∀ y, f w = f y ↔ y ∈ W)
    (hpq : (p ∈ W ∧ q ∉ W) ∨ (q ∈ W ∧ p ∉ W)) {ℓ : α → Bool} {ℓ₁ : β → Bool}
    (hW : ∀ w ∈ W, ℓ (f w) = true) :
    edgeCoeff g f p q m Δ ℓ₁ ℓ = if ∀ z, z ∉ W → ℓ (f z) = ℓ₁ (g z) then 1 else 0 := by
  obtain ⟨P, Q, hPQ, hP, hQ⟩ :
      ∃ P Q, ((P = p ∧ Q = q) ∨ (P = q ∧ Q = p)) ∧ P ∈ W ∧ Q ∉ W := by
    rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨p, q, Or.inl ⟨rfl, rfl⟩, h1, h2⟩
    · exact ⟨q, p, Or.inr ⟨rfl, rfl⟩, h1, h2⟩
  have hne : f p ≠ f q := by
    rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fun e => hQ ((hsmall _ hP _).1 e)
    · exact fun e => hQ ((hsmall _ hP _).1 e.symm)
  have hr : Refines f g p q := MergeOrSplit.split h (by
    by_contra h'
    exact hne (h.merge h').2.1)
  have hgp : g p = g Q := by
    rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hr.2.1
    · rfl
  have houter : ∀ z, g z ≠ g p → g z ≠ g q → z ∉ W := by
    intro z h1 h2 hz
    have hzP := hr.of_fine_eq ((hsmall _ hz P).2 hP)
    rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1 hzP
    · exact h2 hzP
  have hcases : ∀ z, z ∉ W → (f z = f Q ∨ (g z ≠ g p ∧ g z ≠ g q)) := by
    intro z hz
    by_cases hzQ : f z = f Q
    · exact Or.inl hzQ
    · refine Or.inr ?_
      have key : g z ≠ g p := fun e => by
        rcases (hr.coarse_eq_iff z).1 e with e' | e' <;>
          rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hz ((hsmall _ hP z).1 e'.symm)
        · exact hzQ e'
        · exact hzQ e'
        · exact hz ((hsmall _ hP z).1 e'.symm)
      exact ⟨key, by rw [← hr.2.1]; exact key⟩
  have hval : Δ (ℓ₁ (g p)) (ℓ (f p)) (ℓ (f q)) = if ℓ (f Q) = ℓ₁ (g Q) then 1 else 0 := by
    rw [hgp]
    rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hW _ hP, hU.Δ_left]
    · rw [hW _ hP, hU.Δ_right]
  unfold edgeCoeff
  rw [if_pos hr.2.1, hval]
  by_cases hM : ∀ z, z ∉ W → ℓ (f z) = ℓ₁ (g z)
  · rw [if_pos hM, if_pos (fun z h1 h2 => hM z (houter z h1 h2)), if_pos (hM Q hQ)]
  · rw [if_neg hM]
    by_cases hag : ∀ z, g z ≠ g p → g z ≠ g q → ℓ (f z) = ℓ₁ (g z)
    · rw [if_pos hag, if_neg]
      intro hQl
      apply hM
      intro z hz
      rcases hcases z hz with e | ⟨h1, h2⟩
      · rw [e, hr.of_fine_eq e, hQl]
      · exact hag z h1 h2
    · rw [if_neg hag]

omit [DecidableEq β] in
/-- The coefficient of an edge vanishes if a circle away from the crossing changes its label. -/
theorem edgeCoeff_eq_zero_of_label {ℓ : α → Bool} {ℓ₁ : β → Bool} (z : X) (h1 : f z ≠ f p)
    (h2 : f z ≠ f q) (hne : ℓ₁ (g z) ≠ ℓ (f z)) : edgeCoeff f g p q m Δ ℓ ℓ₁ = 0 :=
  if_neg fun h => hne (h z h1 h2)

end Small

end CubeFace

end KhovanovB
