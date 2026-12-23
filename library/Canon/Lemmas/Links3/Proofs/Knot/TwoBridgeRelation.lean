import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.KnotGroup
import Canon.Published3.Knot.TwoBridgeGroup

/-!
# The relation of the group of a two-bridge knot

In the proofs a two-bridge knot is the closure of a rational tangle with the continued fraction `l`,
and its group has two generators `x` and `y` with the relation that the meridians at the two left
ends of the tangle, which are words in `x` and `y`, are inverse to each other. One of the two
meridians is `x`, and the other is conjugate to `x`, `y` or their inverses. If the closure is a
knot, it is conjugate to `y` or its inverse, so that the relation is the official one, for a word
that depends only on the tangle. If the closure has two components, it may be conjugate to `x`.

## Main results

* `Published3.Links.TwoBridge.relation_iff`: the relation for all rational tangles.
* `Published3.Links.TwoBridge.twoBridgeRelation_iff`: the relation for knots.
-/

universe u

open Canon Canon.UnorientedVirtualTangleDiagram

namespace Published3.Links.TwoBridge

section Ends

variable {G : Type*} [Group G] {P : G → Prop} (hP : ∀ d y, P y → P (d * y * d⁻¹))

include hP

/-- A property stable under conjugation passes to the meridians at the ends of a tangle with a
further band. -/
theorem forall_addBand (a : ℤ) {e : Fin 4 → G} (h : ∀ i, P (e i)) : ∀ i, P (addBand a e i) :=
  UnorientedVirtualTangleDiagram.forall_addBand hP (-a) fun i => by
    rw [addBand_addBand, neg_add_cancel, addBand_zero]
    exact h i

/-- A property stable under conjugation that holds of two elements and their inverses holds of the
meridians at the ends of a rational tangle that starts with them. -/
theorem forall_pairEnds {x : G × G} (h1 : P x.1) (h1' : P x.1⁻¹) (h2 : P x.2) (h2' : P x.2⁻¹) :
    ∀ (b : Bool) (l : List ℤ) (i : Fin 4), P (pairEnds b l x i)
  | true, [], i => by fin_cases i <;> assumption
  | false, [], i => by fin_cases i <;> assumption
  | true, a :: l, i => forall_addBand hP a (forall_pairEnds h1 h1' h2 h2' false l) i
  | false, a :: l, i => forall_addBand hP (-a) (e := pairEnds true l x ∘ (· + 1))
      (fun j => forall_pairEnds h1 h1' h2 h2' true l (j + 1)) (i - 1)

end Ends

/-- The meridian at the first end of a rational tangle is the first generator. -/
theorem pairEnds_zero {G : Type*} [Group G] (x : G × G) :
    ∀ (b : Bool) (l : List ℤ), pairEnds b l x 0 = x.1
  | true, [] => rfl
  | false, [] => rfl
  | true, _ :: l => pairEnds_zero x false l
  | false, _ :: l => pairEnds_zero x true l

/-- The meridian at the last end of a rational tangle is conjugate, by a word `g`, to one of the two
generators or its inverse. -/
theorem exists_pairEnds_eq (l : List ℤ) :
    ∃ (g : FreeGroup (Fin 2)) (j : Fin 2) (ε : ℤˣ),
      pairEnds true l (FreeGroup.of 0, FreeGroup.of 1) 3 =
        g * (FreeGroup.of j ^ (ε : ℤ))⁻¹ * g⁻¹ := by
  refine forall_pairEnds
    (P := fun y : FreeGroup (Fin 2) => ∃ (g : FreeGroup (Fin 2)) (j : Fin 2) (ε : ℤˣ),
      y = g * (FreeGroup.of j ^ (ε : ℤ))⁻¹ * g⁻¹)
    (fun d y ⟨g, j, ε, h⟩ => ⟨d * g, j, ε, ?_⟩)
    (x := (FreeGroup.of 0, FreeGroup.of 1)) ⟨1, 0, -1, by simp⟩ ⟨1, 0, 1, by simp⟩
    ⟨1, 1, -1, by simp⟩ ⟨1, 1, 1, by simp⟩ true l 3
  rw [h, mul_inv_rev]
  simp only [mul_assoc]

/-- If the meridian at the last end is conjugate by `g` to a power of a generator, the relation for
two elements says that `g` conjugates the inverse power to the first element. -/
theorem relation_iff {l : List ℤ} {g : FreeGroup (Fin 2)} {j : Fin 2} {ε : ℤ}
    (h : pairEnds true l (FreeGroup.of 0, FreeGroup.of 1) 3 =
      g * (FreeGroup.of j ^ ε)⁻¹ * g⁻¹) {G : Type*} [Group G] (x y : G) :
    UnorientedVirtualTangleDiagram.TwoBridgeRelation l (x, y) ↔
      FreeGroup.lift ![x, y] g * ![x, y] j ^ ε = x * FreeGroup.lift ![x, y] g := by
  have h3 : pairEnds true l (x, y) 3 = FreeGroup.lift ![x, y]
      (pairEnds true l (FreeGroup.of 0, FreeGroup.of 1) 3) := by
    have h' := congrFun (map_pairEnds (FreeGroup.lift ![x, y]) true l
      (FreeGroup.of 0, FreeGroup.of 1)) 3
    simpa using h'.symm
  rw [UnorientedVirtualTangleDiagram.TwoBridgeRelation, pairEnds_zero, h3, h, map_mul, map_mul,
    map_inv, map_inv, map_zpow, FreeGroup.lift_apply_of, ← inv_inj, inv_inv, mul_inv_rev, inv_inv,
    mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_eq_iff_eq_mul]

/-- **Two-bridge knots.** Let a knot diagram with a crossing close up the rational tangle with the
continued fraction `l`. Then the relation of the proofs for two elements `x` and `y` is the official
relation for `y` or its inverse and `x`, with a word that does not depend on the elements. -/
theorem twoBridgeRelation_iff {D : LinkDiagram} (hD : D.IsKnotDiagram)
    (x₀ : Fin D.numCrossings × Fin 4) {l : List ℤ}
    (hl : D.toUnorientedDiagram.IsIso (denominatorClosure (rationalTangle l))) :
    ∃ (w : FreeGroup (Fin 2)) (ε : ℤˣ), ∀ (G : Type u) [Group G] (x y : G),
      UnorientedVirtualTangleDiagram.TwoBridgeRelation l (x, y) ↔
        Published3.TwoBridgeRelation w (y ^ (ε : ℤ)) x := by
  obtain ⟨g, j, ε, h⟩ := exists_pairEnds_eq l
  have hj : j = 1 := by
    by_contra hj
    obtain rfl : j = 0 := by omega
    obtain ⟨a, b, -, hab, -, hex⟩ := LinkDiagram.exists_pair_of_denominatorClosure hD x₀ hl
    obtain ⟨φ, ha, hb⟩ := hex (Multiplicative ℤ) 1 (Multiplicative.ofAdd 1)
      ((relation_iff h _ _).2 (by simp))
    have hφ (z) (hz : z ∈ ({a, b} : Set D.WirtingerGroup)) :
        φ z = 1 ↔ φ (D.arcGen x₀) = 1 := by
      rcases hab z hz with h | h
      · rw [isConj_iff_eq.1 (φ.map_isConj h)]
      · rw [isConj_iff_eq.1 (φ.map_isConj h), map_inv, inv_eq_one]
    have h1 := (hφ b (by simp)).2 ((hφ a (by simp)).1 ha)
    rw [hb] at h1
    exact one_ne_zero (α := ℤ) (Multiplicative.ofAdd.injective h1)
  subst hj
  refine ⟨FreeGroup.lift ![FreeGroup.of 1, FreeGroup.of 0 ^ (ε : ℤ)] g, ε, fun G _ x y => ?_⟩
  have hw : FreeGroup.lift ![y ^ (ε : ℤ), x]
      (FreeGroup.lift ![FreeGroup.of 1, FreeGroup.of 0 ^ (ε : ℤ)] g) =
        FreeGroup.lift ![x, y] g := by
    refine DFunLike.congr_fun (f := (FreeGroup.lift ![y ^ (ε : ℤ), x]).comp
      (FreeGroup.lift ![FreeGroup.of 1, FreeGroup.of 0 ^ (ε : ℤ)])) (FreeGroup.ext_hom _ _ ?_) g
    intro i
    fin_cases i
    · simp
    · simp [← zpow_mul, ← Units.val_mul]
  rw [relation_iff h, Published3.TwoBridgeRelation, hw]
  rfl

end Published3.Links.TwoBridge
