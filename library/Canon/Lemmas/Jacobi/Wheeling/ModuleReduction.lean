import Canon.Jacobi.Wheeling
import Canon.Lemmas.Jacobi.Wheeling.Closing

/-!
# The product formula of the Wheeling theorem, from a strand to a circle

Imposing link relations at plain colours commutes with the disjoint union with an open diagram
and with the wheeling map. Hence the formula `Φ_x (b ⊔ u) = Φ b # Φ_x u` for the symmetrization
onto a circle of a colour that may carry link relations follows from the same formula for the
symmetrization of a plain colour onto a strand, which is closed to the circle.

## Main results

* `Jacobi.TangleSpace.toLinked_surjective`, `Jacobi.TangleSpace.toLinked_union`,
  `Jacobi.TangleSpace.toLinked_wheelingMap`: imposing link relations at plain colours is onto
  and commutes with the disjoint union with open diagrams and with the wheeling map.
* `Jacobi.symmetrizationAt_wheelingMap_union_of_interval`: the formula on a circle, from the
  formula on a strand.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

open TangleDiagram

variable {S : Type} (κ κ' : S → SiteKind)
  (h : ∀ t, κ' t = κ t ∨ (κ t = SiteKind.asterisk ∧ κ' t = SiteKind.circledAsterisk))

/-- Imposing link relations at some plain colours is onto: every class of a diagram is
reached. -/
theorem toLinked_surjective {k : Type*} [CommRing k] :
    Function.Surjective (toLinked (k := k) κ κ' h) := by
  intro x
  induction x using induction_on with
  | h0 => exact ⟨0, map_zero _⟩
  | hof D => exact ⟨of k κ D, toLinked_of κ κ' h D⟩
  | hadd x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ a b⟩
  | hsmul r x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨r • a, map_smul _ r a⟩

/-- Imposing link relations at some plain colours commutes with the disjoint union with an open
diagram at a free colour. -/
theorem toLinked_union {k : Type*} [CommRing k] [Invertible (2 : k)] [DecidableEq S] (s : S)
    (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk)
    (hs' : κ' s = SiteKind.asterisk ∨ κ' s = SiteKind.circledAsterisk) (b : OpenSpace k)
    (x : TangleSpace k κ) :
    toLinked κ κ' h (union k κ s hs b x) = union k κ' s hs' b (toLinked κ κ' h x) := by
  induction b using induction_on with
  | h0 => simp
  | hof C =>
    induction x using induction_on with
    | h0 => simp
    | hof D => rw [union_of_of, toLinked_of, toLinked_of, union_of_of]
    | hadd x y hx hy => simp only [map_add, hx, hy]
    | hsmul r x hx => simp only [map_smul, hx]
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]

/-- Imposing link relations at some plain colours commutes with the wheeling map at a free
colour. -/
theorem toLinked_wheelingMap {k : Type*} [Field k] [CharZero k] (s : S)
    (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk)
    (hs' : κ' s = SiteKind.asterisk ∨ κ' s = SiteKind.circledAsterisk) (x : TangleSpace k κ) :
    toLinked κ κ' h (wheelingMap k s hs x) = wheelingMap k s hs' (toLinked κ κ' h x) := by
  induction x using induction_on with
  | h0 => simp
  | hof D =>
    have h1 : wheelingMap k s hs (of k κ D) = wheelsOperator k s hs (D.numLegs s) (of k κ D) :=
      lift_of _ _ _ _ _ _ D
    have h2 : wheelingMap k s hs' (of k κ' D) =
        wheelsOperator k s hs' (D.numLegs s) (of k κ' D) := lift_of _ _ _ _ _ _ D
    rw [toLinked_of, h1, h2]
    unfold wheelsOperator
    rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [toLinked_diffOp κ κ' h s hs hs', toLinked_of]
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul r x hx => simp only [map_smul, hx]

end TangleSpace

open TangleSpace

variable {k : Type*} [Field k] [CharZero k] {S : Type} [DecidableEq S] {s : S}

/-- The product formula of the Wheeling theorem on a circle, from the formula on a strand. Let
`s` be a colour, plain in `κ₀` and plain or with link relations in `κ`, which is a strand in
`κ₁` and a circle in `κ'`, the other sites being the same, except that some plain colours of
`κ₀` carry link relations in `κ`. If the wheeling map at `s` followed by the symmetrization onto
the strand carries the disjoint union of an open diagram `b` with `u` to the connected sum along
the strand of the image of `b` in the diagrams on a circle with the image of `u`, then the same
holds for the wheeling map at `s` followed by the symmetrization onto the circle. -/
theorem symmetrizationAt_wheelingMap_union_of_interval {κ₀ κ₁ κ κ' : S → SiteKind}
    (hs₀ : κ₀ s = SiteKind.asterisk) (hs₁ : κ₁ s = SiteKind.interval)
    (hs : (κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk) ∧ κ' s = SiteKind.circle)
    (hκ₁₀ : ∀ t, t ≠ s → κ₁ t = κ₀ t) (hκ'₁ : ∀ t, t ≠ s → κ' t = κ₁ t)
    (hκ : ∀ t, t ≠ s → κ' t = κ t)
    (h : ∀ t, κ t = κ₀ t ∨ (κ₀ t = SiteKind.asterisk ∧ κ t = SiteKind.circledAsterisk))
    (c : OpenSpace k → ClosedSpace k)
    (hstrand : ∀ (b : OpenSpace k) (u : TangleSpace k κ₀),
      symmetrizationAt k s κ₀ κ₁ (Or.inl ⟨hs₀, hs₁⟩) hκ₁₀
          (wheelingMap k s (Or.inl hs₀) (union k κ₀ s (Or.inl hs₀) b u)) =
        connSum k κ₁ s (Or.inl hs₁) (c b)
          (symmetrizationAt k s κ₀ κ₁ (Or.inl ⟨hs₀, hs₁⟩) hκ₁₀
            (wheelingMap k s (Or.inl hs₀) u)))
    (b : OpenSpace k) (u : TangleSpace k κ) :
    symmetrizationAt k s κ κ' (Or.inr hs) hκ (wheelingMap k s hs.1 (union k κ s hs.1 b u)) =
      connSum k κ' s (Or.inr hs.2) (c b)
        (symmetrizationAt k s κ κ' (Or.inr hs) hκ (wheelingMap k s hs.1 u)) := by
  obtain ⟨u, rfl⟩ := toLinked_surjective κ₀ κ h u
  rw [← toLinked_union κ₀ κ h s (Or.inl hs₀) hs.1, ← toLinked_wheelingMap κ₀ κ h s (Or.inl hs₀),
    ← toLinked_wheelingMap κ₀ κ h s (Or.inl hs₀),
    ← closeIntervalAt_symmetrizationAt_eq_toLinked hs₀ hs₁ hs hκ₁₀ hκ'₁ hκ h,
    ← closeIntervalAt_symmetrizationAt_eq_toLinked hs₀ hs₁ hs hκ₁₀ hκ'₁ hκ h, hstrand,
    closeIntervalAt_connSum]

end Jacobi

end
