/-
The diagonals carrying Khovanov homology and those carrying reduced Khovanov homology.
-/
import Canon.Khovanov.Reduced
import Canon.Lemmas.Khovanov.DegreeVanishing
import Canon.Lemmas.Khovanov.MarkedPointModTwo

/-!
# Diagonals of reduced and unreduced Khovanov homology

For a planar diagram with a marked arc the Khovanov complex is an extension of two copies of the
reduced complex, placed one degree lower and one degree higher.  The connecting map of the long
exact sequence raises the height by one and the degree by two, so it keeps the diagonal
`degree - 2 * height` of the reduced homology.  Hence, over any commutative ring, the reduced
homology lives on the diagonal `a` alone exactly when the unreduced homology lives on the two
diagonals `a - 1` and `a + 1`: on a wrong diagonal the first, or the last, nonzero group of the
reduced homology would survive in the unreduced one.

In particular the property of having reduced homology on one diagonal passes between marked
arcs, and between diagrams with the same Khovanov homology, although no isomorphism of the
reduced groups is used.

## Main results

* `KhovanovB.bracketHomology_twoDiagonals_iff`: the equivalence, before the shifts;
* `KhovanovB.homology_twoDiagonals_iff`: the equivalence for an oriented diagram.
-/

namespace KhovanovB

open Diagram

universe u

variable (R : Type u) [CommRing R] {D : PD} (p : D.Edge)

/-- A homology group of the Khovanov bracket is trivial exactly when every cycle of its bidegree
is the boundary of a chain one height below. -/
theorem subsingleton_bracketHomology_iff (i j : ℤ) :
    Subsingleton (bracketHomology R D i j) ↔
      ∀ x ∈ bracketPiece R D i j, differential R D x = 0 →
        ∃ y ∈ bracketPiece R D (i - 1) j, differential R D y = x := by
  unfold bracketHomology
  rw [Submodule.Quotient.subsingleton_iff, Submodule.comap_subtype_eq_top]
  exact ⟨fun h x hx hdx => h ⟨hdx, hx⟩, fun h x hx => h x hx.2 hx.1⟩

/-- A homology group of the reduced complex is trivial exactly when every cycle of its bidegree
is the boundary of a chain one height below. -/
theorem subsingleton_reducedBracketHomology_iff (i j : ℤ) :
    Subsingleton (reducedBracketHomology R D p i j) ↔
      ∀ x ∈ reducedPiece R D p i j, reducedDifferential R D p x = 0 →
        ∃ y ∈ reducedPiece R D p (i - 1) j, reducedDifferential R D p y = x := by
  unfold reducedBracketHomology
  rw [Submodule.Quotient.subsingleton_iff, Submodule.comap_subtype_eq_top]
  exact ⟨fun h x hx hdx => h ⟨hdx, hx⟩, fun h x hx => h x hx.2 hx.1⟩

/-- The value of the reduced differential at a basis state. -/
theorem reducedDifferential_apply (f : ReducedState D p → R) (y : ReducedState D p) :
    reducedDifferential R D p f y = ∑ x, f x * (incidence D x.1 y.1 : R) :=
  rfl

/-- The value of multiplication by `x` at the marked point on a reduced chain. -/
theorem markedLift_reduced_apply (g : ReducedState D p → R) (y : EnhancedState D) :
    markedLift R D p g y = if y.label (D.circleOf y.state p) then
      g ⟨⟨y.state, Function.update y.label (D.circleOf y.state p) false⟩, Function.update_self ..⟩
    else 0 :=
  rfl

/-- Multiplication by `x` at the marked point sends the zero reduced chain to zero. -/
theorem markedLift_reduced_zero : markedLift R D p (0 : ReducedState D p → R) = 0 :=
  map_zero _

/-- Multiplication by `x` at the marked point has no component on the states whose marked circle
is labelled `1`. -/
theorem markedLift_reduced_apply_val (g : ReducedState D p → R) (z : ReducedState D p) :
    markedLift R D p g z.1 = 0 := by
  rw [markedLift_reduced_apply, if_neg]
  exact Bool.eq_false_iff.1 z.2

/-- The reduced chains of a height below zero vanish. -/
theorem reducedPiece_eq_bot_of_neg {i : ℤ} (j : ℤ) (h : i < 0) : reducedPiece R D p i j = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  funext x
  by_contra hx
  have := (hf x hx).1
  have := x.1.height_nonneg
  omega

/-- The reduced chains of a height above the number of crossings vanish. -/
theorem reducedPiece_eq_bot_of_gt {i : ℤ} (j : ℤ) (h : (D.numCrossings : ℤ) < i) :
    reducedPiece R D p i j = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  funext x
  by_contra hx
  have := (hf x hx).1
  have := x.1.height_le
  omega

/-- Restriction of chains to the states whose marked circle is labelled `1` maps the height `i`
and degree `j` to the reduced height `i` and degree `j - 1`. -/
theorem restrict_mem_reducedPiece {f : EnhancedState D → R} {i j : ℤ}
    (hf : f ∈ bracketPiece R D i j) :
    (fun z : ReducedState D p => f z.1) ∈ reducedPiece R D p i (j - 1) := fun x hx => by
  have := hf x.1 hx
  exact ⟨this.1, by omega⟩

/-- Every reduced chain is the restriction of a chain of the same height and of degree one
higher. -/
theorem exists_restrict_eq {g : ReducedState D p → R} {i j : ℤ}
    (hg : g ∈ reducedPiece R D p i j) :
    ∃ f ∈ bracketPiece R D i (j + 1), (fun z : ReducedState D p => f z.1) = g := by
  refine ⟨fun x => if h : x.label (D.circleOf x.state p) = false then g ⟨x, h⟩ else 0, ?_, ?_⟩
  · intro x hx
    dsimp only at hx
    by_cases h : x.label (D.circleOf x.state p) = false
    · rw [dif_pos h] at hx
      have h' := hg ⟨x, h⟩ hx
      exact ⟨h'.1, by have := h'.2; dsimp only at this; omega⟩
    · exact absurd (dif_neg h) hx
  · funext z
    exact dif_pos z.2

/-- Multiplication by `x` at the marked point maps the reduced height `i` and degree `j` to the
height `i` and degree `j - 1`. -/
theorem markedLift_mem_bracketPiece {g : ReducedState D p → R} {i j : ℤ}
    (hg : g ∈ reducedPiece R D p i j) : markedLift R D p g ∈ bracketPiece R D i (j - 1) := by
  intro y hy
  rw [markedLift_reduced_apply] at hy
  by_cases hl : y.label (D.circleOf y.state p) = true
  · rw [if_pos hl] at hy
    obtain ⟨h1, h2⟩ := hg _ hy
    obtain ⟨s, ℓ⟩ := y
    have h3 := EnhancedState.qDegree_update D s ℓ (D.circleOf s p)
    have h4 : Function.update ℓ (D.circleOf s p) true = ℓ := by
      rw [← hl, Function.update_eq_self]
    rw [h4] at h3
    exact ⟨h1, by dsimp only at h2; omega⟩
  · exact absurd (if_neg hl) hy

/-- A chain of height `i` and degree `j` that vanishes on the states whose marked circle is
labelled `1` is `x` times a reduced chain of height `i` and degree `j + 1`. -/
theorem exists_markedLift_eq {f : EnhancedState D → R} {i j : ℤ}
    (hf : f ∈ bracketPiece R D i j) (h0 : ∀ z : ReducedState D p, f z.1 = 0) :
    ∃ g ∈ reducedPiece R D p i (j + 1), markedLift R D p g = f := by
  refine ⟨fun z => f ⟨z.1.state, Function.update z.1.label (D.circleOf z.1.state p) true⟩, ?_, ?_⟩
  · rintro ⟨⟨s, ℓ⟩, hz⟩ hx
    obtain ⟨h1, h2⟩ := hf _ hx
    have h3 := EnhancedState.qDegree_update D s ℓ (D.circleOf s p)
    have h4 : Function.update ℓ (D.circleOf s p) false = ℓ := by
      rw [← hz, Function.update_eq_self]
    rw [h4] at h3
    exact ⟨h1, by dsimp only at h2 ⊢; omega⟩
  · funext y
    rw [markedLift_reduced_apply]
    by_cases hl : y.label (D.circleOf y.state p) = true
    · rw [if_pos hl]
      obtain ⟨s, ℓ⟩ := y
      dsimp only
      rw [Function.update_idem, ← hl, Function.update_eq_self]
    · rw [if_neg hl]
      exact (h0 ⟨y, by simpa using hl⟩).symm

/-- Multiplication by `x` at the marked point is injective on reduced chains. -/
theorem markedLift_injective {f g : ReducedState D p → R}
    (h : markedLift R D p f = markedLift R D p g) : f = g := by
  funext z
  obtain ⟨⟨s, ℓ⟩, hz⟩ := z
  have := congrFun h ⟨s, Function.update ℓ (D.circleOf s p) true⟩
  rw [markedLift_reduced_apply, markedLift_reduced_apply, if_pos (Function.update_self ..),
    if_pos (Function.update_self ..)] at this
  have h4 : Function.update ℓ (D.circleOf s p) false = ℓ := by
    rw [← hz, Function.update_eq_self]
  simpa only [Function.update_idem, h4] using this

/-- For a planar diagram the restriction of the differential of a chain is the reduced
differential of its restriction. -/
theorem reducedDifferential_restrict (hD : D.IsPlanar) (f : EnhancedState D → R)
    (z : ReducedState D p) :
    reducedDifferential R D p (fun z => f z.1) z = differential R D f z.1 :=
  congrFun (differential_comp_val hD p _ (fun g y => reducedDifferential_apply R p g y) f) z

/-- For a planar diagram multiplication by `x` at the marked point commutes with the
differentials. -/
theorem differential_markedLift_reduced (hD : D.IsPlanar) (g : ReducedState D p → R) :
    differential R D (markedLift R D p g) = markedLift R D p (reducedDifferential R D p g) :=
  differential_markedLift hD p _ (fun g y => reducedDifferential_apply R p g y) g

/-- For a planar diagram the reduced differential raises the height by one and keeps the
degree. -/
theorem reducedDifferential_mem_reducedPiece (hD : D.IsPlanar) {g : ReducedState D p → R}
    {i j : ℤ} (hg : g ∈ reducedPiece R D p i j) :
    reducedDifferential R D p g ∈ reducedPiece R D p (i + 1) j := by
  obtain ⟨f, hf, rfl⟩ := exists_restrict_eq R p hg
  rw [funext (reducedDifferential_restrict R p hD f)]
  simpa using restrict_mem_reducedPiece R p (differential_mem_bracketPiece R hD hf)

/-- For a planar diagram the reduced differential squares to zero. -/
theorem reducedDifferential_reducedDifferential (hD : D.IsPlanar) (g : ReducedState D p → R) :
    reducedDifferential R D p (reducedDifferential R D p g) = 0 := by
  refine markedLift_injective R p ?_
  rw [markedLift_reduced_zero, ← differential_markedLift_reduced R p hD,
    ← differential_markedLift_reduced R p hD, ← LinearMap.comp_apply,
    differential_comp_differential R hD, LinearMap.zero_apply]

/-- If the reduced homology vanishes in degrees `j - 1` and `j + 1` of height `i`, so does the
Khovanov homology in degree `j`. -/
theorem subsingleton_bracketHomology_of_reduced (hD : D.IsPlanar) {i j : ℤ}
    (h₁ : Subsingleton (reducedBracketHomology R D p i (j - 1)))
    (h₂ : Subsingleton (reducedBracketHomology R D p i (j + 1))) :
    Subsingleton (bracketHomology R D i j) := by
  rw [subsingleton_reducedBracketHomology_iff] at h₁ h₂
  rw [subsingleton_bracketHomology_iff]
  intro x hx hdx
  obtain ⟨y, hy, hy'⟩ := h₁ _ (restrict_mem_reducedPiece R p hx) (funext fun z => by
    rw [reducedDifferential_restrict R p hD, hdx]; rfl)
  obtain ⟨f, hf, rfl⟩ := exists_restrict_eq R p hy
  rw [show j - 1 + 1 = j by ring] at hf
  have hd : differential R D f ∈ bracketPiece R D i j := by
    simpa using differential_mem_bracketPiece R hD hf
  obtain ⟨g, hg, hg'⟩ := exists_markedLift_eq R p (sub_mem hx hd) (fun z => by
    rw [Pi.sub_apply, ← reducedDifferential_restrict R p hD f z, congrFun hy' z, sub_self])
  have hdg : reducedDifferential R D p g = 0 := markedLift_injective R p (by
    rw [markedLift_reduced_zero, ← differential_markedLift_reduced R p hD, hg', map_sub, hdx, zero_sub,
      ← LinearMap.comp_apply, differential_comp_differential R hD, LinearMap.zero_apply, neg_zero])
  obtain ⟨z, hz, hz'⟩ := h₂ g hg hdg
  refine ⟨f + markedLift R D p z, add_mem hf ?_, ?_⟩
  · simpa using markedLift_mem_bracketPiece R p hz
  · rw [map_add, differential_markedLift_reduced R p hD, hz', hg', add_sub_cancel]

/-- Upward step: a reduced group vanishes if the Khovanov group one degree below it and the
reduced group one height and two degrees below it vanish. -/
theorem subsingleton_reducedBracketHomology_of_below (hD : D.IsPlanar) {i j : ℤ}
    (hH : Subsingleton (bracketHomology R D i (j - 1)))
    (hR : Subsingleton (reducedBracketHomology R D p (i - 1) (j - 2))) :
    Subsingleton (reducedBracketHomology R D p i j) := by
  rw [subsingleton_reducedBracketHomology_iff]
  intro x hx hdx
  obtain ⟨y, hy, hy'⟩ := (subsingleton_bracketHomology_iff R i (j - 1)).1 hH _
    (markedLift_mem_bracketPiece R p hx)
    (by rw [differential_markedLift_reduced R p hD, hdx, markedLift_reduced_zero])
  have hres := restrict_mem_reducedPiece R p hy
  rw [show j - 1 - 1 = j - 2 by ring] at hres
  obtain ⟨z, hz, hz'⟩ := (subsingleton_reducedBracketHomology_iff R p (i - 1) (j - 2)).1 hR _ hres
    (funext fun w => by
      rw [reducedDifferential_restrict R p hD, hy', markedLift_reduced_apply_val]
      rfl)
  obtain ⟨f, hf, rfl⟩ := exists_restrict_eq R p hz
  rw [show j - 2 + 1 = j - 1 by ring] at hf
  have hd : differential R D f ∈ bracketPiece R D (i - 1) (j - 1) := by
    simpa using differential_mem_bracketPiece R hD hf
  obtain ⟨g, hg, hg'⟩ := exists_markedLift_eq R p (sub_mem hy hd) (fun w => by
    rw [Pi.sub_apply, ← reducedDifferential_restrict R p hD f w, congrFun hz' w, sub_self])
  refine ⟨g, by simpa using hg, markedLift_injective R p ?_⟩
  rw [← differential_markedLift_reduced R p hD, hg', map_sub, hy', ← LinearMap.comp_apply,
    differential_comp_differential R hD, LinearMap.zero_apply, sub_zero]

/-- Downward step: a reduced group vanishes if the Khovanov group one degree above it and the
reduced group one height and two degrees above it vanish. -/
theorem subsingleton_reducedBracketHomology_of_above (hD : D.IsPlanar) {i j : ℤ}
    (hH : Subsingleton (bracketHomology R D i (j + 1)))
    (hR : Subsingleton (reducedBracketHomology R D p (i + 1) (j + 2))) :
    Subsingleton (reducedBracketHomology R D p i j) := by
  rw [subsingleton_reducedBracketHomology_iff]
  intro x hx hdx
  obtain ⟨e, he, rfl⟩ := exists_restrict_eq R p hx
  obtain ⟨g, hg, hg'⟩ := exists_markedLift_eq R p (differential_mem_bracketPiece R hD he)
    (fun w => by rw [← reducedDifferential_restrict R p hD e w, hdx]; rfl)
  rw [show j + 1 + 1 = j + 2 by ring] at hg
  have hdg : reducedDifferential R D p g = 0 := markedLift_injective R p (by
    rw [markedLift_reduced_zero, ← differential_markedLift_reduced R p hD, hg',
      ← LinearMap.comp_apply, differential_comp_differential R hD, LinearMap.zero_apply])
  obtain ⟨k, hk, hk'⟩ := (subsingleton_reducedBracketHomology_iff R p (i + 1) (j + 2)).1 hR g hg hdg
  have hk0 : markedLift R D p k ∈ bracketPiece R D i (j + 1) := by
    simpa [show j + 2 - 1 = j + 1 by ring] using markedLift_mem_bracketPiece R p hk
  obtain ⟨y, hy, hy'⟩ := (subsingleton_bracketHomology_iff R i (j + 1)).1 hH _ (sub_mem he hk0) (by
    rw [map_sub, differential_markedLift_reduced R p hD, hk', hg', sub_self])
  refine ⟨fun w : ReducedState D p => y w.1, by simpa using restrict_mem_reducedPiece R p hy,
    funext fun w => ?_⟩
  rw [reducedDifferential_restrict R p hD, hy', Pi.sub_apply, markedLift_reduced_apply_val,
    sub_zero]

/-- Below the lower diagonal: reduced homology on a diagonal under `a` would survive, at its
lowest height, in the Khovanov homology. -/
theorem subsingleton_reducedBracketHomology_of_lt (hD : D.IsPlanar) {a : ℤ}
    (h : ∀ i j : ℤ, j - 2 * i ≠ a - 1 → j - 2 * i ≠ a + 1 →
      Subsingleton (bracketHomology R D i j)) :
    ∀ (n : ℕ) (i j : ℤ), i < n → j - 2 * i < a →
      Subsingleton (reducedBracketHomology R D p i j) := by
  intro n
  induction n with
  | zero =>
    intro i j hi _
    rw [subsingleton_reducedBracketHomology_iff, reducedPiece_eq_bot_of_neg R p j (by omega)]
    exact fun x hx _ => ⟨0, zero_mem _, by rw [map_zero, (Submodule.mem_bot R).1 hx]⟩
  | succ n ih =>
    intro i j hi hj
    exact subsingleton_reducedBracketHomology_of_below R p hD (h i (j - 1) (by omega) (by omega))
      (ih (i - 1) (j - 2) (by push_cast at hi; omega) (by omega))

/-- Above the upper diagonal: reduced homology on a diagonal over `a` would survive, at its
highest height, in the Khovanov homology. -/
theorem subsingleton_reducedBracketHomology_of_gt_diagonal (hD : D.IsPlanar) {a : ℤ}
    (h : ∀ i j : ℤ, j - 2 * i ≠ a - 1 → j - 2 * i ≠ a + 1 →
      Subsingleton (bracketHomology R D i j)) :
    ∀ (n : ℕ) (i j : ℤ), (D.numCrossings : ℤ) < i + n → a < j - 2 * i →
      Subsingleton (reducedBracketHomology R D p i j) := by
  intro n
  induction n with
  | zero =>
    intro i j hi _
    rw [subsingleton_reducedBracketHomology_iff, reducedPiece_eq_bot_of_gt R p j (by omega)]
    exact fun x hx _ => ⟨0, zero_mem _, by rw [map_zero, (Submodule.mem_bot R).1 hx]⟩
  | succ n ih =>
    intro i j hi hj
    exact subsingleton_reducedBracketHomology_of_above R p hD (h i (j + 1) (by omega) (by omega))
      (ih (i + 1) (j + 2) (by push_cast at hi; omega) (by omega))

/-- **Two diagonals and one.**  For a planar diagram with a marked arc, over any commutative
ring, the Khovanov bracket has homology only on the diagonals `a - 1` and `a + 1` of
`degree - 2 * height` exactly when its reduced complex has homology only on the diagonal `a`. -/
theorem bracketHomology_twoDiagonals_iff (hD : D.IsPlanar) (a : ℤ) :
    (∀ i j : ℤ, j - 2 * i ≠ a - 1 → j - 2 * i ≠ a + 1 →
        Subsingleton (bracketHomology R D i j)) ↔
      ∀ i j : ℤ, j - 2 * i ≠ a → Subsingleton (reducedBracketHomology R D p i j) := by
  constructor
  · intro h i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact subsingleton_reducedBracketHomology_of_lt R p hD h (i.toNat + 1) i j (by omega) hlt
    · exact subsingleton_reducedBracketHomology_of_gt_diagonal R p hD h
        ((D.numCrossings : ℤ) - i + 1).toNat i j (by omega) hgt
  · intro h i j h₁ h₂
    exact subsingleton_bracketHomology_of_reduced R p hD (h i (j - 1) (by omega))
      (h i (j + 1) (by omega))

/-- For an oriented planar diagram the Khovanov homology lives only on the diagonals
`j - 2 * i = a - 1` and `a + 1` exactly when the reduced homology at a marked arc lives only on
`j - 2 * i = a`. -/
theorem homology_twoDiagonals_iff (hD : D.IsPlanar) (o : D.Orientation) (a : ℤ) :
    (∀ i j : ℤ, j - 2 * i ≠ a - 1 → j - 2 * i ≠ a + 1 →
        Subsingleton (homology R D o i j)) ↔
      ∀ i j : ℤ, j - 2 * i ≠ a → Subsingleton (reducedHomology R D o p i j) := by
  unfold homology reducedHomology
  generalize ((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card : ℤ) = n
  generalize ((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card : ℤ) = m
  constructor
  · intro h i j hij
    refine (bracketHomology_twoDiagonals_iff R p hD (a - m)).1 ?_ _ _ (by omega)
    intro i' j' h₁ h₂
    have := h (i' - n) (j' + m - 2 * n) (by omega) (by omega)
    rwa [sub_add_cancel, show j' + m - 2 * n - m + 2 * n = j' by ring] at this
  · intro h i j h₁ h₂
    refine (bracketHomology_twoDiagonals_iff R p hD (a - m)).2 ?_ _ _ (by omega) (by omega)
    intro i' j' h'
    have := h (i' - n) (j' + m - 2 * n) (by omega)
    rwa [sub_add_cancel, show j' + m - 2 * n - m + 2 * n = j' by ring] at this

end KhovanovB
