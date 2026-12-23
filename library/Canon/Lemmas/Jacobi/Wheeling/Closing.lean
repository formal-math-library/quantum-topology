import Canon.Jacobi.Product
import Canon.Jacobi.Stack
import Canon.Jacobi.SymmetrizationAt
import Canon.Lemmas.Jacobi.ProductLaws
import Canon.Lemmas.Jacobi.StackLaws
import Canon.Lemmas.Jacobi.Wheeling.LinkKernel

/-!
# Closing a strand of the skeleton to a circle

Joining the two ends of a strand of the skeleton turns it into a circle. On the spaces of Jacobi
diagrams this is the map that sends the class of every diagram to the class of the same diagram.
Placing the free legs of a colour on a strand and closing the strand is placing them on a circle;
closing commutes with the connected sum along the component; and the stacking product of two
diagrams on one strand is the connected sum of the closure of the first with the second. Hence
an identity between products in the algebra of diagrams on a strand gives the same identity
between connected sums in the algebra of diagrams on a circle.

## Main definitions

* `Jacobi.TangleSpace.closeIntervalAt`: the map of the spaces of diagrams that closes a strand
  of the skeleton to a circle.

## Main results

* `Jacobi.closeIntervalAt_symmetrizationAt`, `Jacobi.closeIntervalAt_symmetrizationAt_of`:
  symmetrization onto a strand followed by closing is symmetrization onto the circle.
* `Jacobi.TangleSpace.closeIntervalAt_connSum`: closing commutes with the connected sum.
* `Jacobi.TangleSpace.closeIntervalAt_stack`: closing carries the stacking product of diagrams
  on one strand to the connected sum of diagrams on a circle.
* `Jacobi.symmetrizationAt_eq_connSum_of_eq_stack`: a product formula for symmetrizations onto
  a strand gives the connected sum formula for the symmetrizations onto a circle.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

open TangleDiagram

section closing

variable (k : Type*) [CommRing k] {S : Type} (s : S) (κ κ' : S → SiteKind)
  (hs : κ s = SiteKind.interval) (hs' : κ' s = SiteKind.circle) (hκ : ∀ t, t ≠ s → κ' t = κ t)

/-- Closing the strand `s` of the skeleton to a circle by joining its two ends: the linear map
between the spaces of diagrams that sends the class of each diagram to the class of the same
diagram. -/
def closeIntervalAt : TangleSpace k κ →ₗ[k] TangleSpace k κ' :=
  lift (fun D => of k κ' D)
    (fun D E h => by
      obtain ⟨f, g, hgraph, hlegs⟩ := h
      refine of_iso ⟨f, g, hgraph, fun t => ?_⟩
      by_cases ht : t = s
      · subst ht
        have h1 := hlegs t
        rw [hs] at h1
        rw [hs']
        exact h1 ▸ List.IsRotated.refl _
      · rw [hκ t ht]
        exact hlegs t)
    (fun D v _ _ hij => of_swapSlots D v hij)
    (fun D _ _ hD hvw => of_ihx D hD hvw)
    (fun D t _ _ _ _ hpq ht hl => by
      refine of_stu D hpq ?_ hl
      by_cases hts : t = s
      · subst hts
        exact Or.inr hs'
      · rw [hκ t hts]
        exact ht)
    (fun D t _ ht hℓ => by
      refine of_link D ?_ hℓ
      have hts : t ≠ s := by
        rintro rfl
        rw [hs] at ht
        cases ht
      rw [hκ t hts]
      exact ht)

/-- Closing a strand sends the class of a diagram to the class of the same diagram. -/
@[simp]
theorem closeIntervalAt_of (D : TangleDiagram S) :
    closeIntervalAt k s κ κ' hs hs' hκ (of k κ D) = of k κ' D :=
  lift_of _ _ _ _ _ _ D

variable [Invertible (2 : k)] [DecidableEq S]

/-- Closing a strand commutes with the connected sum along it: the connected sum of a closed
diagram with a diagram on the strand, closed, is the connected sum with the closed diagram. -/
theorem closeIntervalAt_connSum (c : ClosedSpace k) (x : TangleSpace k κ) :
    closeIntervalAt k s κ κ' hs hs' hκ (connSum k κ s (Or.inl hs) c x) =
      connSum k κ' s (Or.inr hs') c (closeIntervalAt k s κ κ' hs hs' hκ x) := by
  induction c using induction_on with
  | h0 => simp
  | hof C =>
    induction x using induction_on with
    | h0 => simp
    | hof D => rw [connSum_of_of, closeIntervalAt_of, closeIntervalAt_of, connSum_of_of]
    | hadd x y hx hy => simp only [map_add, hx, hy]
    | hsmul r x hx => simp only [map_smul, hx]
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]

end closing

section strand

variable (k : Type*) [CommRing k] [Invertible (2 : k)]

/-- One diagram on a strand followed by another is their connected sum along the strand. -/
theorem _root_.Jacobi.TangleDiagram.stack_eq_unionAt (D E : TangleDiagram Unit) :
    D.stack E = unionAt () D E := by
  unfold TangleDiagram.stack unionAt
  congr 1

/-- The stacking product of two diagrams on one strand is the connected sum, along the strand,
of the closure of the first with the second. -/
theorem stack_eq_connSum_closeIntervalAt
    (h : ∀ t : Unit, (fun _ : Unit => SiteKind.interval) t = SiteKind.interval ∨
      (fun _ : Unit => SiteKind.interval) t = SiteKind.asterisk)
    (x y : TangleSpace k (fun _ : Unit => SiteKind.interval)) :
    stack k _ h x y =
      connSum k _ () (Or.inl rfl)
        (closeIntervalAt k () (fun _ => SiteKind.interval) (fun _ => SiteKind.circle) rfl rfl
          (fun t ht => absurd (Subsingleton.elim t ()) ht) x) y := by
  induction x using induction_on with
  | h0 => simp
  | hof D =>
    induction y using induction_on with
    | h0 => simp
    | hof E => rw [stack_of_of, closeIntervalAt_of, connSum_of_of, stack_eq_unionAt]
    | hadd x y hx hy => simp only [map_add, hx, hy]
    | hsmul r x hx => simp only [map_smul, hx]
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]

/-- Closing a strand carries the stacking product of the algebra of diagrams on the strand to
the connected sum of the algebra of diagrams on the circle. -/
theorem closeIntervalAt_stack
    (h : ∀ t : Unit, (fun _ : Unit => SiteKind.interval) t = SiteKind.interval ∨
      (fun _ : Unit => SiteKind.interval) t = SiteKind.asterisk)
    (x y : TangleSpace k (fun _ : Unit => SiteKind.interval)) :
    closeIntervalAt k () (fun _ => SiteKind.interval) (fun _ => SiteKind.circle) rfl rfl
        (fun t ht => absurd (Subsingleton.elim t ()) ht) (stack k _ h x y) =
      connSum k _ () (Or.inr rfl)
        (closeIntervalAt k () (fun _ => SiteKind.interval) (fun _ => SiteKind.circle) rfl rfl
          (fun t ht => absurd (Subsingleton.elim t ()) ht) x)
        (closeIntervalAt k () (fun _ => SiteKind.interval) (fun _ => SiteKind.circle) rfl rfl
          (fun t ht => absurd (Subsingleton.elim t ()) ht) y) := by
  rw [stack_eq_connSum_closeIntervalAt, closeIntervalAt_connSum]

end strand

end TangleSpace

open TangleSpace TangleDiagram

variable {k : Type*} [Field k] [CharZero k] {S : Type} [DecidableEq S] {s : S}

/-- Placing the legs of a colour on a strand and then closing the strand is placing them on the
circle, on the class of a diagram; the colour may carry link relations in the source of the
second map. -/
theorem closeIntervalAt_symmetrizationAt_of {κ₀ κ₁ κ κ' : S → SiteKind}
    (hs₀ : κ₀ s = SiteKind.asterisk) (hs₁ : κ₁ s = SiteKind.interval)
    (hs : (κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk) ∧ κ' s = SiteKind.circle)
    (hκ₁₀ : ∀ t, t ≠ s → κ₁ t = κ₀ t) (hκ'₁ : ∀ t, t ≠ s → κ' t = κ₁ t)
    (hκ : ∀ t, t ≠ s → κ' t = κ t) (D : TangleDiagram S) :
    closeIntervalAt k s κ₁ κ' hs₁ hs.2 hκ'₁
        (symmetrizationAt k s κ₀ κ₁ (Or.inl ⟨hs₀, hs₁⟩) hκ₁₀ (of k κ₀ D)) =
      symmetrizationAt k s κ κ' (Or.inr hs) hκ (of k κ D) := by
  have h1 : symmetrizationAt k s κ₀ κ₁ (Or.inl ⟨hs₀, hs₁⟩) hκ₁₀ (of k κ₀ D) =
      ((D.numLegs s).factorial : k)⁻¹ •
        ((D.legs s).permutations.map fun l => of k κ₁ (D.setLegs s l)).sum :=
    lift_of _ _ _ _ _ _ D
  have h2 : symmetrizationAt k s κ κ' (Or.inr hs) hκ (of k κ D) =
      ((D.numLegs s).factorial : k)⁻¹ •
        ((D.legs s).permutations.map fun l => of k κ' (D.setLegs s l)).sum :=
    lift_of _ _ _ _ _ _ D
  rw [h1, h2, map_smul, map_list_sum, List.map_map]
  congr 2
  exact List.map_congr_left fun l _ => closeIntervalAt_of k s κ₁ κ' hs₁ hs.2 hκ'₁ _

/-- Placing the legs of a plain colour on a strand and then closing the strand is placing them
on the circle. -/
theorem closeIntervalAt_symmetrizationAt {κ κ₁ κ' : S → SiteKind}
    (hs : κ s = SiteKind.asterisk) (hs₁ : κ₁ s = SiteKind.interval)
    (hs' : κ' s = SiteKind.circle) (hκ₁ : ∀ t, t ≠ s → κ₁ t = κ t)
    (hκ'₁ : ∀ t, t ≠ s → κ' t = κ₁ t) (hκ : ∀ t, t ≠ s → κ' t = κ t) (x : TangleSpace k κ) :
    closeIntervalAt k s κ₁ κ' hs₁ hs' hκ'₁
        (symmetrizationAt k s κ κ₁ (Or.inl ⟨hs, hs₁⟩) hκ₁ x) =
      symmetrizationAt k s κ κ' (Or.inr ⟨Or.inl hs, hs'⟩) hκ x := by
  induction x using induction_on with
  | h0 => simp
  | hof D => exact closeIntervalAt_symmetrizationAt_of hs hs₁ ⟨Or.inl hs, hs'⟩ hκ₁ hκ'₁ hκ D
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul r x hx => simp only [map_smul, hx]

/-- Placing the legs of a plain colour on a strand and then closing the strand is imposing the
link relations at some plain colours and then placing the legs on the circle. -/
theorem closeIntervalAt_symmetrizationAt_eq_toLinked {κ₀ κ₁ κ κ' : S → SiteKind}
    (hs₀ : κ₀ s = SiteKind.asterisk) (hs₁ : κ₁ s = SiteKind.interval)
    (hs : (κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk) ∧ κ' s = SiteKind.circle)
    (hκ₁₀ : ∀ t, t ≠ s → κ₁ t = κ₀ t) (hκ'₁ : ∀ t, t ≠ s → κ' t = κ₁ t)
    (hκ : ∀ t, t ≠ s → κ' t = κ t)
    (h : ∀ t, κ t = κ₀ t ∨ (κ₀ t = SiteKind.asterisk ∧ κ t = SiteKind.circledAsterisk))
    (x : TangleSpace k κ₀) :
    closeIntervalAt k s κ₁ κ' hs₁ hs.2 hκ'₁
        (symmetrizationAt k s κ₀ κ₁ (Or.inl ⟨hs₀, hs₁⟩) hκ₁₀ x) =
      symmetrizationAt k s κ κ' (Or.inr hs) hκ (toLinked κ₀ κ h x) := by
  induction x using induction_on with
  | h0 => simp
  | hof D =>
    rw [toLinked_of]
    exact closeIntervalAt_symmetrizationAt_of hs₀ hs₁ hs hκ₁₀ hκ'₁ hκ D
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul r x hx => simp only [map_smul, hx]

/-- If the symmetrization onto a strand of an open diagram `c` is the product, in the algebra of
diagrams on the strand, of the symmetrizations of `a` and `b`, then the symmetrization of `c`
onto a circle is the connected sum of the symmetrizations of `a` and `b` onto the circle. -/
theorem symmetrizationAt_eq_connSum_of_eq_stack
    (h : ∀ t : Unit, (fun _ : Unit => SiteKind.interval) t = SiteKind.interval ∨
      (fun _ : Unit => SiteKind.interval) t = SiteKind.asterisk)
    {a b c : OpenSpace k}
    (habc : symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.interval)
        (Or.inl ⟨rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht) c =
      stack k _ h
        (symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.interval)
          (Or.inl ⟨rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht) a)
        (symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.interval)
          (Or.inl ⟨rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht) b)) :
    symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
        (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht) c =
      connSum k _ () (Or.inr rfl)
        (symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
          (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht) a)
        (symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
          (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht) b) := by
  have key := fun x : OpenSpace k =>
    closeIntervalAt_symmetrizationAt (k := k) (s := ()) (κ := fun _ => SiteKind.asterisk)
      (κ₁ := fun _ => SiteKind.interval) (κ' := fun _ => SiteKind.circle) rfl rfl rfl
      (fun t ht => absurd (Subsingleton.elim t ()) ht)
      (fun t ht => absurd (Subsingleton.elim t ()) ht)
      (fun t ht => absurd (Subsingleton.elim t ()) ht) x
  rw [← key c, habc, closeIntervalAt_stack, key a, key b]

end Jacobi

end
