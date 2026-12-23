/-
Generators of cubes of circles with weighted circles that have the same weighted circles and labels.
-/
import Canon.Lemmas.Khovanov.BigonCube

/-!
# Matching generators of cubes with weighted circles

In a cube of circles let every circle of every state carry an integer weight; for a diagram in
the annulus this is the winding of the circle, so that the weight of a circle that bounds a disc
is zero.  The generators of such a cube carry two structures that are computed circle by circle:
sums over the circles of a function of weight and label that vanishes for weight zero (the
annular grading is one), and the operator that relabels one circle from `false` to `true`, with
the weight of the circle as coefficient (`KhovanovB.WeightedCube.lowerEntry`).

This file gives the criterion by which both agree for two generators, possibly in different
cubes: their circles correspond with the same weights and labels, apart from circles of weight
zero of the second generator.

## Main definitions and results

* `KhovanovB.WeightedCube.lowerEntry`: the matrix of the weighted relabelling operator.
* `KhovanovB.WeightedCube.Corr`: two states correspond through points, up to circles of weight
  zero.
* `KhovanovB.WeightedCube.Over`: a generator lies over another along such a correspondence.
* `KhovanovB.WeightedCube.Corr.sum_eq`, `KhovanovB.WeightedCube.Corr.lowerEntry_eq`: the two
  comparisons.
* `KhovanovB.WeightedCube.lowerEntry_eq_zero_of_state`,
  `KhovanovB.WeightedCube.lowerEntry_eq_zero_of_label`: when the operator joins no generators.
-/

namespace KhovanovB

namespace WeightedCube

open Function ReidemeisterII
open scoped Classical

variable {ι ι' X X' Y : Type*} {Circ : (ι → Bool) → Type*} {Circ' : (ι' → Bool) → Type*}
  [∀ s, Fintype (Circ s)] [∀ s, Fintype (Circ' s)]

/-- The coefficient of `y` in the image of `x` under the operator that changes the label of one
circle from `false` to `true`, summed over the circles with their weights `ε`. -/
noncomputable def lowerEntry (ε : ∀ s, Circ s → ℤ) (x y : Gen Circ) : ℤ :=
  ∑ C, if x.2 C = false ∧ y = ⟨x.1, update x.2 C true⟩ then ε x.1 C else 0

/-- The weighted relabelling operator keeps the state. -/
theorem lowerEntry_eq_zero_of_state {ε : ∀ s, Circ s → ℤ} {x y : Gen Circ} (h : y.1 ≠ x.1) :
    lowerEntry ε x y = 0 :=
  Finset.sum_eq_zero fun C _ => if_neg fun hC => by
    rw [hC.2] at h
    exact h rfl

/-- The weighted relabelling operator does not change the label of a circle of weight zero. -/
theorem lowerEntry_eq_zero_of_label {ε : ∀ s, Circ s → ℤ} {s : ι → Bool} {l l' : Circ s → Bool}
    {C₀ : Circ s} (h0 : ε s C₀ = 0) (hne : l' C₀ ≠ l C₀) :
    lowerEntry ε ⟨s, l⟩ ⟨s, l'⟩ = 0 := by
  refine Finset.sum_eq_zero fun C _ => ?_
  dsimp only
  split_ifs with hC
  · have hl : l' = update l C true := eq_of_heq (Sigma.mk.inj hC.2).2
    by_cases hCC : C₀ = C
    · rw [← hCC]
      exact h0
    · exact absurd (by rw [hl, update_of_ne hCC]) hne
  · rfl

/-- The circles of two smoothings, given by surjections from points, correspond through the maps
`φ` and `φ'` from a common set of points with the same weights; every circle of the first passes
through an image point, and a circle of the second that does not is a circle of weight zero
through a point of `O`. -/
structure Corr {A A' : Type*} (φ : Y → X) (φ' : Y → X') (O : Set X') (f : X → A) (f' : X' → A')
    (w : A → ℤ) (w' : A' → ℤ) : Prop where
  surj : ∀ a, ∃ y, f (φ y) = a
  surj' : ∀ a', (∃ o ∈ O, f' o = a') ∨ ∃ y, f' (φ' y) = a'
  iff : ∀ y₁ y₂, f' (φ' y₁) = f' (φ' y₂) ↔ f (φ y₁) = f (φ y₂)
  sep : ∀ o ∈ O, ∀ y, f' o ≠ f' (φ' y)
  weight : ∀ y, w' (f' (φ' y)) = w (f (φ y))
  zero : ∀ o ∈ O, w' (f' o) = 0

/-- The generator `x'` lies over the generator `x`: corresponding circles have the same labels
and the circles through the points of `O` are labelled `v`. -/
def Over (φ : Y → X) (φ' : Y → X') (O : Set X') (circ : ∀ s, X → Circ s)
    (circ' : ∀ s, X' → Circ' s) (v : Bool) (x : Gen Circ) (x' : Gen Circ') : Prop :=
  (∀ y, x'.2 (circ' x'.1 (φ' y)) = x.2 (circ x.1 (φ y))) ∧ ∀ o ∈ O, x'.2 (circ' x'.1 o) = v

variable {φ : Y → X} {φ' : Y → X'} {O : Set X'} {circ : ∀ s, X → Circ s}
  {circ' : ∀ s, X' → Circ' s} {ε : ∀ s, Circ s → ℤ} {ε' : ∀ s, Circ' s → ℤ}

/-- A sum over the circles of the second smoothing of a function that vanishes on the circles
through `O` is the sum over the circles of the first. -/
theorem Corr.sum_circles {A A' M : Type*} [Fintype A] [Fintype A'] [AddCommMonoid M]
    {f : X → A} {f' : X' → A'} {w : A → ℤ} {w' : A' → ℤ} (h : Corr φ φ' O f f' w w')
    (F : A → M) (G : A' → M) (hFG : ∀ y, G (f' (φ' y)) = F (f (φ y)))
    (hG : ∀ o ∈ O, G (f' o) = 0) : ∑ a', G a' = ∑ a, F a := by
  choose g hg using h.surj
  have hinj : Injective fun a => f' (φ' (g a)) := by
    intro a b hab
    have := (h.iff _ _).1 hab
    rwa [hg, hg] at this
  symm
  refine Finset.sum_bij_ne_zero (fun a _ _ => f' (φ' (g a))) (fun _ _ _ => Finset.mem_univ _)
    (fun a _ _ b _ _ hab => hinj hab) (fun a' _ ha' => ?_) fun a _ _ => ?_
  · rcases h.surj' a' with ⟨o, ho, rfl⟩ | ⟨y, rfl⟩
    · exact absurd (hG o ho) ha'
    · have hy : f (φ (g (f (φ y)))) = f (φ y) := hg _
      exact ⟨f (φ y), Finset.mem_univ _, by rw [← hFG]; exact ha', (h.iff _ _).2 hy⟩
  · rw [hFG, hg]

/-- **Sums over weighted circles.**  Two generators that lie over each other along a
correspondence have the same sum over circles of any function of weight and label that vanishes
for weight zero. -/
theorem Corr.sum_eq {x : Gen Circ} {x' : Gen Circ'}
    (h : Corr φ φ' O (circ x.1) (circ' x'.1) (ε x.1) (ε' x'.1)) {v : Bool}
    (hx : Over φ φ' O circ circ' v x x') {M : Type*} [AddCommMonoid M] (g : ℤ → Bool → M)
    (hg : ∀ b, g 0 b = 0) :
    ∑ C, g (ε' x'.1 C) (x'.2 C) = ∑ C, g (ε x.1 C) (x.2 C) :=
  h.sum_circles _ _ (fun y => by rw [h.weight, hx.1]) fun o ho => by rw [h.zero o ho, hg]

/-- **The relabelling operator commutes with a correspondence.**  If `x'` and `y'` lie over `x`
and `y` along one correspondence of their states, with the same label on the extra circles, the
coefficient of `y'` in the image of `x'` is that of `y` in the image of `x`. -/
theorem Corr.lowerEntry_eq {s : ι → Bool} {s' : ι' → Bool}
    (h : Corr φ φ' O (circ s) (circ' s') (ε s) (ε' s')) {v : Bool} {lx ly : Circ s → Bool}
    {lx' ly' : Circ' s' → Bool} (hx : Over φ φ' O circ circ' v ⟨s, lx⟩ ⟨s', lx'⟩)
    (hy : Over φ φ' O circ circ' v ⟨s, ly⟩ ⟨s', ly'⟩) :
    lowerEntry ε' ⟨s', lx'⟩ ⟨s', ly'⟩ = lowerEntry ε ⟨s, lx⟩ ⟨s, ly⟩ := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  dsimp only at hx1 hx2 hy1 hy2
  refine h.sum_circles _ _ (fun y => ?_) fun o ho => ?_
  · dsimp only
    rw [h.weight]
    refine if_congr ?_ rfl rfl
    rw [hx1]
    refine and_congr_right fun _ => ?_
    constructor
    · intro hup
      have hl : ly' = update lx' (circ' s' (φ' y)) true := eq_of_heq (Sigma.mk.inj hup).2
      congr 1
      funext a
      obtain ⟨z, rfl⟩ := h.surj a
      rw [← hy1, hl]
      by_cases hz : circ s (φ z) = circ s (φ y)
      · rw [(h.iff z y).2 hz, update_self, hz, update_self]
      · rw [update_of_ne fun e => hz ((h.iff z y).1 e), update_of_ne hz, hx1]
    · intro hup
      have hl : ly = update lx (circ s (φ y)) true := eq_of_heq (Sigma.mk.inj hup).2
      congr 1
      funext a'
      rcases h.surj' a' with ⟨o, ho, rfl⟩ | ⟨z, rfl⟩
      · rw [update_of_ne (h.sep o ho y), hy2 o ho, hx2 o ho]
      · rw [hy1, hl]
        by_cases hz : circ s (φ z) = circ s (φ y)
        · rw [(h.iff z y).2 hz, update_self, hz, update_self]
        · rw [update_of_ne fun e => hz ((h.iff z y).1 e), update_of_ne hz, hx1]
  · dsimp only
    rw [h.zero o ho, ite_self]

end WeightedCube

end KhovanovB
