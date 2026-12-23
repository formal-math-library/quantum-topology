import Canon.Lemmas.Khovanov.CubeDegree
import Mathlib.Logic.Equiv.Basic

/-!
# Relabelling the cube of resolutions

The incidence numbers of the abstract cube of resolutions of
`Canon.Lemmas.Khovanov.CubeCommutes` depend on the order of the crossings, through the signs of
the edges of the cube, and on the choice of the two marked points at each crossing.  This file
shows that a relabelling of the crossings and of the points changes them only by a sign attached
to each state, so that the two cubes have isomorphic complexes.

## Main definitions and results

* `KhovanovB.CubeRelabel.reorderSign`: the sign of a state under a bijection `π` of the crossings,
  `-1` to the number of inversions of `π` among the crossings resolved by `1`.
* `KhovanovB.CubeRelabel.reorderSign_update`: along an edge of the cube this sign changes by the
  product of the edge signs of the two orders.
* `KhovanovB.CubeRelabel.equivOfSurjective`: the bijection between the targets of two surjections
  with the same fibres; `KhovanovB.CubeRelabel.circleEquiv`, `KhovanovB.CubeRelabel.enhancedEquiv`:
  the resulting bijections of circles and of enhanced states of two cubes.
* `KhovanovB.CubeRelabel.cubeIncidence_relabel`, `KhovanovB.CubeRelabel.cubeIncidence_enhancedEquiv`:
  corresponding enhanced states have the same incidence number up to the signs of their states.
* `KhovanovB.CubeRelabel.height_enhancedEquiv`, `KhovanovB.CubeRelabel.labelSum_enhancedEquiv`,
  `KhovanovB.CubeRelabel.qDegree_enhancedEquiv`: corresponding enhanced states have the same
  degrees.
-/

open Finset

namespace KhovanovB

namespace CubeRelabel

open CubeCommutes

section Sign

variable {n m : ℕ}

/-- The number of inversions of a bijection `π` among the crossings that a state `s` resolves by
`1`: the pairs `k < l` of such crossings with `π l < π k`. -/
def inversions (π : Fin n ≃ Fin m) (s : Fin n → Bool) : ℕ :=
  (univ.filter fun p : Fin n × Fin n =>
    p.1 < p.2 ∧ s p.1 = true ∧ s p.2 = true ∧ π p.2 < π p.1).card

/-- The sign of a state under a reordering `π` of the crossings: `-1` to the number of
inversions of `π` among the crossings resolved by `1`. -/
def reorderSign (π : Fin n ≃ Fin m) (s : Fin n → Bool) : ℤ := (-1) ^ inversions π s

/-- The state of the relabelled cube that corresponds to a state `s`: the crossing `π c` is
resolved as `s` resolves `c`. -/
def relabelState (π : Fin n ≃ Fin m) : (Fin n → Bool) ≃ (Fin m → Bool) :=
  Equiv.arrowCongr π (Equiv.refl Bool)

@[simp] theorem relabelState_apply (π : Fin n ≃ Fin m) (s : Fin n → Bool) (k : Fin m) :
    relabelState π s k = s (π.symm k) := rfl

/-- Relabelling commutes with changing the resolution of one crossing. -/
theorem relabelState_update (π : Fin n ≃ Fin m) (s : Fin n → Bool) (c : Fin n) (b : Bool) :
    relabelState π (Function.update s c b) = Function.update (relabelState π s) (π c) b := by
  funext k
  by_cases hk : k = π c
  · subst hk
    simp
  · rw [Function.update_of_ne hk, relabelState_apply, relabelState_apply,
      Function.update_of_ne]
    intro h
    exact hk (by rw [← h, Equiv.apply_symm_apply])

/-- Changing the resolution of a crossing `c` from `0` to `1` adds to the inversions of a state
the crossings resolved by `1` that lie on the other side of `c` in the two orders. -/
theorem inversions_update (π : Fin n ≃ Fin m) (s : Fin n → Bool) (c : Fin n)
    (hc : s c = false) :
    inversions π (Function.update s c true) = inversions π s +
      (univ.filter fun k : Fin n => k < c ∧ s k = true ∧ π c < π k).card +
      (univ.filter fun k : Fin n => c < k ∧ s k = true ∧ π k < π c).card := by
  unfold inversions
  have hset : (univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧
      Function.update s c true p.1 = true ∧ Function.update s c true p.2 = true ∧
        π p.2 < π p.1) =
      ((univ.filter fun p : Fin n × Fin n =>
        p.1 < p.2 ∧ s p.1 = true ∧ s p.2 = true ∧ π p.2 < π p.1) ∪
      (univ.filter fun k : Fin n => k < c ∧ s k = true ∧ π c < π k).image (fun k => (k, c))) ∪
      (univ.filter fun k : Fin n => c < k ∧ s k = true ∧ π k < π c).image (fun k => (c, k)) := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨hab, ha, hb, hπ⟩
      by_cases hac : a = c
      · subst hac
        right
        refine ⟨b, ⟨hab, ?_, hπ⟩, rfl, rfl⟩
        rwa [Function.update_of_ne (ne_of_gt hab)] at hb
      · by_cases hbc : b = c
        · subst hbc
          left; right
          refine ⟨a, ⟨hab, ?_, hπ⟩, rfl, rfl⟩
          rwa [Function.update_of_ne hac] at ha
        · left; left
          rw [Function.update_of_ne hac] at ha
          rw [Function.update_of_ne hbc] at hb
          exact ⟨hab, ha, hb, hπ⟩
    · rintro ((⟨hab, ha, hb, hπ⟩ | ⟨k, ⟨hk, hsk, hπ⟩, rfl, rfl⟩) | ⟨k, ⟨hk, hsk, hπ⟩, rfl, rfl⟩)
      · have hac : a ≠ c := fun h => by rw [h, hc] at ha; exact Bool.false_ne_true ha
        have hbc : b ≠ c := fun h => by rw [h, hc] at hb; exact Bool.false_ne_true hb
        rw [Function.update_of_ne hac, Function.update_of_ne hbc]
        exact ⟨hab, ha, hb, hπ⟩
      · rw [Function.update_of_ne (ne_of_lt hk), Function.update_self]
        exact ⟨hk, hsk, rfl, hπ⟩
      · rw [Function.update_of_ne (ne_of_gt hk), Function.update_self]
        exact ⟨hk, rfl, hsk, hπ⟩
  rw [hset, card_union_of_disjoint, card_union_of_disjoint,
    card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
    card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
  · rw [disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq] at h1 h2
    obtain ⟨k, -, rfl, rfl⟩ := h2
    rw [hc] at h1
    exact Bool.false_ne_true h1.2.2.1
  · rw [disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq, mem_union] at h1 h2
    obtain ⟨k, ⟨hk, -, -⟩, rfl, rfl⟩ := h2
    rcases h1 with h1 | ⟨k', ⟨hk', -, -⟩, rfl, rfl⟩
    · rw [hc] at h1
      exact Bool.false_ne_true h1.2.1
    · exact lt_irrefl _ hk

/-- Changing the resolution of a crossing `c` from `0` to `1` multiplies the sign of the state
under a reordering `π` by the two signs of this edge of the cube, the one for the original order
of the crossings and the one for the order carried over by `π`. -/
theorem reorderSign_update (π : Fin n ≃ Fin m) (s : Fin n → Bool) (c : Fin n)
    (hc : s c = false) :
    reorderSign π (Function.update s c true) =
      reorderSign π s * edgeSign s c * edgeSign (relabelState π s) (π c) := by
  unfold reorderSign edgeSign
  rw [inversions_update π s c hc]
  have ha : (univ.filter fun k : Fin n => k < c ∧ s k = true).card =
      (univ.filter fun k : Fin n => k < c ∧ s k = true ∧ π k < π c).card +
      (univ.filter fun k : Fin n => k < c ∧ s k = true ∧ π c < π k).card := by
    rw [← card_union_of_disjoint]
    · congr 1
      ext k
      simp only [mem_filter, mem_univ, true_and, mem_union]
      constructor
      · rintro ⟨hk, hsk⟩
        rcases lt_trichotomy (π k) (π c) with h | h | h
        · exact Or.inl ⟨hk, hsk, h⟩
        · exact absurd (π.injective h) (ne_of_lt hk)
        · exact Or.inr ⟨hk, hsk, h⟩
      · rintro (⟨hk, hsk, -⟩ | ⟨hk, hsk, -⟩) <;> exact ⟨hk, hsk⟩
    · rw [disjoint_left]
      intro k h1 h2
      simp only [mem_filter, mem_univ, true_and] at h1 h2
      exact lt_asymm h1.2.2 h2.2.2
  have hb : (univ.filter fun k' : Fin m => k' < π c ∧ relabelState π s k' = true).card =
      (univ.filter fun k : Fin n => k < c ∧ s k = true ∧ π k < π c).card +
      (univ.filter fun k : Fin n => c < k ∧ s k = true ∧ π k < π c).card := by
    rw [← card_union_of_disjoint]
    · refine (card_bij (fun k _ => π k) ?_ ?_ ?_).symm
      · intro k hk
        simp only [mem_filter, mem_univ, true_and, mem_union] at hk ⊢
        rcases hk with ⟨-, hsk, h⟩ | ⟨-, hsk, h⟩ <;> exact ⟨h, by simpa using hsk⟩
      · intro a _ b _ h
        exact π.injective h
      · intro k' hk'
        rw [mem_filter] at hk'
        replace hk' : k' < π c ∧ s (π.symm k') = true := hk'.2
        refine ⟨π.symm k', ?_, by simp⟩
        simp only [mem_filter, mem_univ, true_and, mem_union, Equiv.apply_symm_apply]
        rcases lt_trichotomy (π.symm k') c with h | h | h
        · exact Or.inl ⟨h, hk'.2, hk'.1⟩
        · rw [h, hc] at hk'
          exact absurd hk'.2 Bool.false_ne_true
        · exact Or.inr ⟨h, hk'.2, hk'.1⟩
    · rw [disjoint_left]
      intro k h1 h2
      simp only [mem_filter, mem_univ, true_and] at h1 h2
      exact lt_asymm h1.1 h2.1
  rw [ha, hb]
  simp only [pow_add]
  have h1 : ∀ N : ℕ, ((-1 : ℤ) ^ N) * ((-1) ^ N) = 1 := fun N => by
    rw [← mul_pow]
    simp
  generalize (univ.filter fun k : Fin n => k < c ∧ s k = true ∧ π k < π c).card = N1
  generalize (univ.filter fun k : Fin n => k < c ∧ s k = true ∧ π c < π k).card = N2
  generalize (univ.filter fun k : Fin n => c < k ∧ s k = true ∧ π k < π c).card = N3
  generalize inversions π s = N0
  have := h1 N1
  calc (-1 : ℤ) ^ N0 * (-1) ^ N2 * (-1) ^ N3
      = (-1) ^ N0 * (-1) ^ N2 * (-1) ^ N3 * ((-1) ^ N1 * (-1) ^ N1) := by rw [this, mul_one]
    _ = (-1) ^ N0 * ((-1) ^ N1 * (-1) ^ N2) * ((-1) ^ N1 * (-1) ^ N3) := by ring

/-- The sign of a state under a reordering is `1` or `-1`. -/
theorem reorderSign_mul_self (π : Fin n ≃ Fin m) (s : Fin n → Bool) :
    reorderSign π s * reorderSign π s = 1 := by
  unfold reorderSign
  rw [← mul_pow]
  simp

/-- The sign of a cube edge is `1` or `-1`. -/
theorem edgeSign_mul_self (s : Fin n → Bool) (c : Fin n) : edgeSign s c * edgeSign s c = 1 := by
  unfold edgeSign
  rw [← mul_pow]
  simp

end Sign

section Surjections

variable {X A B : Type*}

/-- Two surjections from the same type that identify the same pairs of points have the same
target, up to a bijection. -/
noncomputable def equivOfSurjective (f : X → A) (g : X → B) (hf : Function.Surjective f)
    (hg : Function.Surjective g) (h : ∀ x y, f x = f y ↔ g x = g y) : A ≃ B where
  toFun a := g (Function.surjInv hf a)
  invFun b := f (Function.surjInv hg b)
  left_inv a := by
    have h1 : g (Function.surjInv hg (g (Function.surjInv hf a))) = g (Function.surjInv hf a) :=
      Function.surjInv_eq hg _
    exact ((h _ _).2 h1).trans (Function.surjInv_eq hf a)
  right_inv b := by
    have h1 : f (Function.surjInv hf (f (Function.surjInv hg b))) = f (Function.surjInv hg b) :=
      Function.surjInv_eq hf _
    exact ((h _ _).1 h1).trans (Function.surjInv_eq hg b)

/-- The bijection between the targets of two surjections carries the image of a point to the
image of the same point. -/
theorem equivOfSurjective_apply (f : X → A) (g : X → B) (hf : Function.Surjective f)
    (hg : Function.Surjective g) (h : ∀ x y, f x = f y ↔ g x = g y) (x : X) :
    equivOfSurjective f g hf hg h (f x) = g x :=
  (h _ _).1 (Function.surjInv_eq hf (f x))

end Surjections

section Cube

variable {n n' : ℕ} {X X' : Type*} [Fintype X] [Fintype X']
  {Circ : (Fin n → Bool) → Type*} [∀ s, DecidableEq (Circ s)]
  {Circ' : (Fin n' → Bool) → Type*} [∀ s, DecidableEq (Circ' s)]

/-- The structure constants of the multiplication are symmetric. -/
theorem mulCoeff_comm : ∀ a b c : Bool, mulCoeff a b c = mulCoeff b a c := by decide

/-- The structure constants of the comultiplication are symmetric. -/
theorem comulCoeff_comm : ∀ a b c : Bool, comulCoeff a b c = comulCoeff a c b := by decide

variable (circleOf : ∀ s, X → Circ s) (circleOf' : ∀ s, X' → Circ' s) (π : Fin n ≃ Fin n')
  (ξ : X → X')

/-- The bijection between the circles of a state of a cube and the circles of the corresponding
state of a relabelled cube: the circle through a point `z` goes to the circle through `ξ z`. -/
noncomputable def circleEquiv (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hsurj' : ∀ s, Function.Surjective (circleOf' s)) (hξ : Function.Surjective ξ)
    (hker : ∀ s z₁ z₂, circleOf s z₁ = circleOf s z₂ ↔
      circleOf' (relabelState π s) (ξ z₁) = circleOf' (relabelState π s) (ξ z₂))
    (s : Fin n → Bool) : Circ s ≃ Circ' (relabelState π s) :=
  equivOfSurjective (circleOf s) (fun z => circleOf' (relabelState π s) (ξ z)) (hsurj s)
    ((hsurj' _).comp hξ) (hker s)

/-- The bijection between the enhanced states of a cube and those of a relabelled cube: the
state is relabelled, and each circle keeps its label. -/
noncomputable def enhancedEquiv (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hsurj' : ∀ s, Function.Surjective (circleOf' s)) (hξ : Function.Surjective ξ)
    (hker : ∀ s z₁ z₂, circleOf s z₁ = circleOf s z₂ ↔
      circleOf' (relabelState π s) (ξ z₁) = circleOf' (relabelState π s) (ξ z₂)) :
    (Σ s : Fin n → Bool, Circ s → Bool) ≃ (Σ s : Fin n' → Bool, Circ' s → Bool) :=
  Equiv.sigmaCongr (relabelState π) fun s =>
    Equiv.arrowCongr (circleEquiv circleOf circleOf' π ξ hsurj hsurj' hξ hker s) (Equiv.refl Bool)

variable {circleOf circleOf' π ξ}
variable (hsurj : ∀ s, Function.Surjective (circleOf s))
  (hsurj' : ∀ s, Function.Surjective (circleOf' s)) (hξ : Function.Surjective ξ)
  (hker : ∀ s z₁ z₂, circleOf s z₁ = circleOf s z₂ ↔
    circleOf' (relabelState π s) (ξ z₁) = circleOf' (relabelState π s) (ξ z₂))

omit [Fintype X] [Fintype X'] [∀ s, DecidableEq (Circ s)] [∀ s, DecidableEq (Circ' s)] in
/-- The state of the image of an enhanced state is the relabelled state. -/
theorem enhancedEquiv_fst (x : Σ s : Fin n → Bool, Circ s → Bool) :
    (enhancedEquiv circleOf circleOf' π ξ hsurj hsurj' hξ hker x).1 = relabelState π x.1 := rfl

omit [Fintype X] [Fintype X'] [∀ s, DecidableEq (Circ s)] [∀ s, DecidableEq (Circ' s)] in
/-- The image of an enhanced state labels the circle through `ξ z` as the enhanced state labels
the circle through `z`. -/
theorem enhancedEquiv_snd (x : Σ s : Fin n → Bool, Circ s → Bool) (z : X) :
    (enhancedEquiv circleOf circleOf' π ξ hsurj hsurj' hξ hker x).2
      (circleOf' (relabelState π x.1) (ξ z)) = x.2 (circleOf x.1 z) := by
  obtain ⟨s, ℓ⟩ := x
  show ℓ ((circleEquiv circleOf circleOf' π ξ hsurj hsurj' hξ hker s).symm
    (circleOf' (relabelState π s) (ξ z))) = ℓ (circleOf s z)
  congr 1
  rw [Equiv.symm_apply_eq]
  exact (equivOfSurjective_apply (circleOf s) (fun z => circleOf' (relabelState π s) (ξ z))
    (hsurj s) ((hsurj' _).comp hξ) (hker s) z).symm

variable (p q : Fin n → X) (p' q' : Fin n' → X') (m Δ : Bool → Bool → Bool → ℤ)

include hξ hker in
/-- **Relabelling the cube.**  Let two cubes of resolutions be related by a bijection `π` of the
crossings and a surjection `ξ` of the points, so that two points lie on one circle of a state
exactly when their images lie on one circle of the relabelled state, and the marked points at
corresponding crossings lie on corresponding pairs of circles.  Suppose that, in the first cube,
two different circles through a crossing are joined when its resolution is changed, and that the
structure constants `m` and `Δ` are symmetric.  If `x'`, `y'` are enhanced states of the second
cube that correspond to enhanced states `x`, `y` of the first one, their incidence number is
that of `x`, `y` multiplied by the signs of the states of `x` and `y` under the reordering
`π`. -/
theorem cubeIncidence_relabel (hm : ∀ a b c, m a b c = m b a c) (hΔ : ∀ a b c, Δ a b c = Δ a c b)
    (hpq : ∀ s c,
      (circleOf' (relabelState π s) (p' (π c)) = circleOf' (relabelState π s) (ξ (p c)) ∧
        circleOf' (relabelState π s) (q' (π c)) = circleOf' (relabelState π s) (ξ (q c))) ∨
      (circleOf' (relabelState π s) (p' (π c)) = circleOf' (relabelState π s) (ξ (q c)) ∧
        circleOf' (relabelState π s) (q' (π c)) = circleOf' (relabelState π s) (ξ (p c))))
    (hmerge : ∀ s c, s c = false → circleOf s (p c) ≠ circleOf s (q c) →
      circleOf (Function.update s c true) (p c) = circleOf (Function.update s c true) (q c))
    (x y : Σ s : Fin n → Bool, Circ s → Bool) (x' y' : Σ s : Fin n' → Bool, Circ' s → Bool)
    (hx1 : x'.1 = relabelState π x.1)
    (hx2 : ∀ z, x'.2 (circleOf' x'.1 (ξ z)) = x.2 (circleOf x.1 z))
    (hy1 : y'.1 = relabelState π y.1)
    (hy2 : ∀ z, y'.2 (circleOf' y'.1 (ξ z)) = y.2 (circleOf y.1 z)) :
    cubeIncidence circleOf' p' q' m Δ x' y' =
      reorderSign π x.1 * reorderSign π y.1 * cubeIncidence circleOf p q m Δ x y := by
  obtain ⟨s, ℓ⟩ := x
  obtain ⟨t, ℓ'⟩ := y
  obtain ⟨s', L⟩ := x'
  obtain ⟨t', L'⟩ := y'
  dsimp only at hx1 hy1 hx2 hy2
  subst hx1 hy1
  unfold cubeIncidence
  dsimp only
  rw [Finset.mul_sum, ← Equiv.sum_comp π]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hsc : relabelState π s (π c) = s c := by simp
  by_cases h1 : s c = false
  swap
  · rw [if_neg (fun h => h1 (hsc ▸ h.1)), if_neg (fun h => h1 h.1), mul_zero]
  by_cases h2 : t = Function.update s c true
  swap
  · rw [if_neg, if_neg (fun h => h2 h.2.1), mul_zero]
    rintro ⟨-, h, -⟩
    rw [← relabelState_update] at h
    exact h2 ((relabelState π).injective h)
  subst h2
  -- the pairs of circles through the marked points correspond
  have hA := hpq s c
  have hB := hpq (Function.update s c true) c
  have hkerP : ∀ z₁ z₂, circleOf' (relabelState π s) (ξ z₁) = circleOf' (relabelState π s) (ξ z₂) ↔
      circleOf s z₁ = circleOf s z₂ := fun z₁ z₂ => (hker s z₁ z₂).symm
  -- the condition on the other circles
  have hC3 : (∀ z' : X', circleOf' (relabelState π s) z' ≠
        circleOf' (relabelState π s) (p' (π c)) →
      circleOf' (relabelState π s) z' ≠ circleOf' (relabelState π s) (q' (π c)) →
      L' (circleOf' (relabelState π (Function.update s c true)) z') =
        L (circleOf' (relabelState π s) z')) ↔
      ∀ z : X, circleOf s z ≠ circleOf s (p c) → circleOf s z ≠ circleOf s (q c) →
        ℓ' (circleOf (Function.update s c true) z) = ℓ (circleOf s z) := by
    constructor
    · intro h z hz1 hz2
      have := h (ξ z)
      rw [hy2, hx2] at this
      apply this
      · rcases hA with ⟨ha1, -⟩ | ⟨ha1, -⟩ <;> rw [ha1, Ne, hkerP] <;> assumption
      · rcases hA with ⟨-, ha2⟩ | ⟨-, ha2⟩ <;> rw [ha2, Ne, hkerP] <;> assumption
    · intro h z' hz1 hz2
      obtain ⟨z, rfl⟩ := hξ z'
      rw [hy2, hx2]
      rcases hA with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
      · rw [ha1, Ne, hkerP] at hz1
        rw [ha2, Ne, hkerP] at hz2
        exact h z hz1 hz2
      · rw [ha1, Ne, hkerP] at hz1
        rw [ha2, Ne, hkerP] at hz2
        exact h z hz2 hz1
  by_cases h3 : ∀ z : X, circleOf s z ≠ circleOf s (p c) → circleOf s z ≠ circleOf s (q c) →
      ℓ' (circleOf (Function.update s c true) z) = ℓ (circleOf s z)
  swap
  · rw [if_neg (fun h => h3 (hC3.1 h.2.2)), if_neg (fun h => h3 h.2.2), mul_zero]
  have hL : relabelState π s (π c) = false ∧
      relabelState π (Function.update s c true) =
        Function.update (relabelState π s) (π c) true ∧
      ∀ z' : X', circleOf' (relabelState π s) z' ≠ circleOf' (relabelState π s) (p' (π c)) →
        circleOf' (relabelState π s) z' ≠ circleOf' (relabelState π s) (q' (π c)) →
        L' (circleOf' (relabelState π (Function.update s c true)) z') =
          L (circleOf' (relabelState π s) z') :=
    ⟨hsc.trans h1, relabelState_update π s c true, hC3.2 h3⟩
  have hR : s c = false ∧ Function.update s c true = Function.update s c true ∧
      ∀ z : X, circleOf s z ≠ circleOf s (p c) → circleOf s z ≠ circleOf s (q c) →
        ℓ' (circleOf (Function.update s c true) z) = ℓ (circleOf s z) := ⟨h1, rfl, h3⟩
  rw [if_pos hL, if_pos hR, reorderSign_update π s c h1]
  have hcoeff : (if circleOf' (relabelState π s) (p' (π c)) =
        circleOf' (relabelState π s) (q' (π c)) then
      Δ (L (circleOf' (relabelState π s) (p' (π c))))
        (L' (circleOf' (relabelState π (Function.update s c true)) (p' (π c))))
        (L' (circleOf' (relabelState π (Function.update s c true)) (q' (π c))))
    else
      m (L (circleOf' (relabelState π s) (p' (π c))))
        (L (circleOf' (relabelState π s) (q' (π c))))
        (L' (circleOf' (relabelState π (Function.update s c true)) (p' (π c))))) =
    (if circleOf s (p c) = circleOf s (q c) then
      Δ (ℓ (circleOf s (p c))) (ℓ' (circleOf (Function.update s c true) (p c)))
        (ℓ' (circleOf (Function.update s c true) (q c)))
    else
      m (ℓ (circleOf s (p c))) (ℓ (circleOf s (q c)))
        (ℓ' (circleOf (Function.update s c true) (p c)))) := by
    by_cases hPQ : circleOf s (p c) = circleOf s (q c)
    · rw [if_pos hPQ]
      rcases hA with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;> rcases hB with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
      · rw [ha1, ha2, hb1, hb2, if_pos ((hkerP _ _).2 hPQ), hx2, hy2, hy2]
      · rw [ha1, ha2, hb1, hb2, if_pos ((hkerP _ _).2 hPQ), hx2, hy2, hy2, hΔ]
      · rw [ha1, ha2, hb1, hb2, if_pos ((hkerP _ _).2 hPQ.symm), hx2, hy2, hy2, hPQ]
      · rw [ha1, ha2, hb1, hb2, if_pos ((hkerP _ _).2 hPQ.symm), hx2, hy2, hy2, hPQ,
          hΔ]
    · rw [if_neg hPQ]
      have hM := hmerge s c h1 hPQ
      rcases hA with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;> rcases hB with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
      · rw [ha1, ha2, hb1, if_neg (fun h => hPQ ((hkerP _ _).1 h)), hx2, hx2, hy2]
      · rw [ha1, ha2, hb1, if_neg (fun h => hPQ ((hkerP _ _).1 h)), hx2, hx2, hy2, hM]
      · rw [ha1, ha2, hb1, if_neg (fun h => hPQ ((hkerP _ _).1 h).symm), hx2, hx2, hy2,
          hm]
      · rw [ha1, ha2, hb1, if_neg (fun h => hPQ ((hkerP _ _).1 h).symm), hx2, hx2, hy2,
          hm, hM]
  rw [hcoeff]
  have e1 := reorderSign_mul_self π s
  have e2 := edgeSign_mul_self s c
  generalize reorderSign π s = a at e1 ⊢
  generalize edgeSign s c = b at e2 ⊢
  generalize edgeSign (relabelState π s) (π c) = d
  calc d * _ = (a * a) * (b * b) * (d * _) := by rw [e1, e2, one_mul, one_mul]
    _ = _ := by ring

include hsurj hsurj' hξ hker in
/-- **Relabelling the cube, for the bijection of enhanced states.**  In the situation of
`cubeIncidence_relabel`, the bijection `enhancedEquiv` of enhanced states multiplies the
incidence numbers by the signs of the two states under the reordering `π`. -/
theorem cubeIncidence_enhancedEquiv (hm : ∀ a b c, m a b c = m b a c)
    (hΔ : ∀ a b c, Δ a b c = Δ a c b)
    (hpq : ∀ s c,
      (circleOf' (relabelState π s) (p' (π c)) = circleOf' (relabelState π s) (ξ (p c)) ∧
        circleOf' (relabelState π s) (q' (π c)) = circleOf' (relabelState π s) (ξ (q c))) ∨
      (circleOf' (relabelState π s) (p' (π c)) = circleOf' (relabelState π s) (ξ (q c)) ∧
        circleOf' (relabelState π s) (q' (π c)) = circleOf' (relabelState π s) (ξ (p c))))
    (hmerge : ∀ s c, s c = false → circleOf s (p c) ≠ circleOf s (q c) →
      circleOf (Function.update s c true) (p c) = circleOf (Function.update s c true) (q c))
    (x y : Σ s : Fin n → Bool, Circ s → Bool) :
    cubeIncidence circleOf' p' q' m Δ
        (enhancedEquiv circleOf circleOf' π ξ hsurj hsurj' hξ hker x)
        (enhancedEquiv circleOf circleOf' π ξ hsurj hsurj' hξ hker y) =
      reorderSign π x.1 * reorderSign π y.1 * cubeIncidence circleOf p q m Δ x y :=
  cubeIncidence_relabel hξ hker p q p' q' m Δ hm hΔ hpq hmerge x y _ _ rfl
    (enhancedEquiv_snd hsurj hsurj' hξ hker x) rfl (enhancedEquiv_snd hsurj hsurj' hξ hker y)

omit [Fintype X] [Fintype X'] [∀ s, DecidableEq (Circ s)] [∀ s, DecidableEq (Circ' s)] in
/-- Corresponding enhanced states of two cubes smooth the same number of crossings by `1`. -/
theorem height_enhancedEquiv (x : Σ s : Fin n → Bool, Circ s → Bool) :
    CubeDegree.height (enhancedEquiv circleOf circleOf' π ξ hsurj hsurj' hξ hker x) =
      CubeDegree.height x := by
  unfold CubeDegree.height
  rw [enhancedEquiv_fst]
  congr 1
  refine (Finset.card_bij (fun k _ => π k) ?_ (fun a _ b _ h => π.injective h) ?_).symm
  · intro k hk
    rw [mem_filter] at hk ⊢
    exact ⟨mem_univ _, by simpa using hk.2⟩
  · intro k' hk'
    rw [mem_filter] at hk'
    exact ⟨π.symm k', mem_filter.2 ⟨mem_univ _, by simpa using hk'.2⟩, by simp⟩

omit [Fintype X] [Fintype X'] [∀ s, DecidableEq (Circ s)] [∀ s, DecidableEq (Circ' s)] in
/-- Corresponding enhanced states of two cubes have the same sum of weights of labels. -/
theorem labelSum_enhancedEquiv [∀ s, Fintype (Circ s)] [∀ s, Fintype (Circ' s)] (w : Bool → ℤ)
    (x : Σ s : Fin n → Bool, Circ s → Bool) :
    CubeDegree.labelSum w (enhancedEquiv circleOf circleOf' π ξ hsurj hsurj' hξ hker x) =
      CubeDegree.labelSum w x := by
  obtain ⟨s, ℓ⟩ := x
  exact Equiv.sum_comp (circleEquiv circleOf circleOf' π ξ hsurj hsurj' hξ hker s).symm
    (fun C => w (ℓ C))

omit [Fintype X] [Fintype X'] [∀ s, DecidableEq (Circ s)] [∀ s, DecidableEq (Circ' s)] in
/-- Corresponding enhanced states of two cubes have the same degree. -/
theorem qDegree_enhancedEquiv [∀ s, Fintype (Circ s)] [∀ s, Fintype (Circ' s)]
    (x : Σ s : Fin n → Bool, Circ s → Bool) :
    CubeDegree.qDegree (enhancedEquiv circleOf circleOf' π ξ hsurj hsurj' hξ hker x) =
      CubeDegree.qDegree x := by
  unfold CubeDegree.qDegree
  rw [labelSum_enhancedEquiv, height_enhancedEquiv]

end Cube

end CubeRelabel

end KhovanovB
