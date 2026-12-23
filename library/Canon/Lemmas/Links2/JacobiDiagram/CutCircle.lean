import Canon.Lemmas.FiniteTypeFoundations.Diagrams.CloseInterval
import Canon.Lemmas.Jacobi.Wheeling.CircleBesideStrand

/-!
# Cutting a circle of the skeleton open

Let `x` be the only interval of a skeleton, all other sites being circles or colours with link
relations.  By STU the legs on `x` can be rotated at the cost of link relators at the other sites,
and these vanish.  So reading a diagram with a circle at `x` as a diagram with an interval there
respects the identification of diagrams.

## Main results

* `Published2.JacobiDiagram.of_eq_of_iso_cut`: diagrams that are identified when `x` is a circle
  have one class when `x` is an interval.
* `Published2.JacobiDiagram.cutCircle`: the map that cuts the circle `x` open.
-/

noncomputable section

namespace Published2.JacobiDiagram

open Jacobi Jacobi.TangleDiagram Jacobi.TangleSpace

variable {k : Type*} [CommRing k] [Invertible (2 : k)] {S : Type} [DecidableEq S]
  {κ κ' : S → SiteKind} {x : S}

/-- Diagrams that are identified when `x` is a circle have one class when `x` is an interval, if
all other sites are circles or colours with link relations. -/
theorem of_eq_of_iso_cut (hx : κ x = SiteKind.circle) (hx' : κ' x = SiteKind.interval)
    (ho : ∀ t, t ≠ x → κ t = SiteKind.circle ∨ κ t = SiteKind.circledAsterisk)
    (hκ : ∀ t, t ≠ x → κ' t = κ t) {D E : TangleDiagram S} (h : Iso κ D E) :
    of k κ' E = of k κ' D := by
  obtain ⟨f, g, hgraph, hlegs⟩ := h
  obtain ⟨n, hn⟩ : (E.legs x).IsRotated ((D.legs x).map g) := by
    have := hlegs x
    rw [hx] at this
    exact this
  have hperm : ((E.legs x).rotate n).Perm (E.legs x) := List.rotate_perm _ n
  have hrot := of_setLegs_rotate_sub_mem (k := k) (Or.inl hx') ⊥
    (fun D t ℓ ht => (Submodule.mem_bot k).mpr (by
      rcases ho t ht with h | h
      · exact FiniteTypeFoundations.linkRelator_eq_zero_of_circle ((hκ t ht).trans h) D ℓ
      · exact linkRelator_eq_zero ((hκ t ht).trans h) D ℓ))
    E (List.Perm.refl _) n
  rw [Submodule.mem_bot, sub_eq_zero, setLegs_self] at hrot
  rw [hrot]
  refine of_iso (k := k) (show Iso κ' D (E.setLegs x ((E.legs x).rotate n)) from
    ⟨f, g, hgraph, fun t => ?_⟩)
  by_cases ht : t = x
  · subst ht
    change (κ' t).SameLegs ((E.setLegs t ((E.legs t).rotate n)).legs t) ((D.legs t).map g)
    rw [setLegs_legs_self E hperm, hn, hx']
    rfl
  · change (κ' t).SameLegs ((E.setLegs x ((E.legs x).rotate n)).legs t) ((D.legs t).map g)
    rw [setLegs_legs_of_ne E _ ht, hκ t ht]
    exact hlegs t

/-- Cutting the circle `x` open: the linear map that sends the class of each diagram with a circle
at `x` to the class of the same diagram with an interval at `x`. -/
def cutCircle (hx : κ x = SiteKind.circle) (hx' : κ' x = SiteKind.interval)
    (ho : ∀ t, t ≠ x → κ t = SiteKind.circle ∨ κ t = SiteKind.circledAsterisk)
    (hκ : ∀ t, t ≠ x → κ' t = κ t) : TangleSpace k κ →ₗ[k] TangleSpace k κ' :=
  lift (fun D => of k κ' D)
    (fun _ _ h => of_eq_of_iso_cut hx hx' ho hκ h)
    (fun D v _ _ hij => of_swapSlots D v hij)
    (fun D _ _ hD hvw => of_ihx D hD hvw)
    (fun D t _ _ _ _ hpq ht hl => by
      refine of_stu D hpq ?_ hl
      by_cases h : t = x
      · exact Or.inl (h ▸ hx')
      · rwa [hκ t h])
    (fun D t ℓ ht hℓ => by
      have h : t ≠ x := by
        rintro rfl
        exact absurd (hx.symm.trans ht) (by decide)
      exact of_link D ((hκ t h).trans ht) hℓ)

/-- Cutting the circle `x` open keeps every diagram. -/
theorem cutCircle_of (hx : κ x = SiteKind.circle) (hx' : κ' x = SiteKind.interval)
    (ho : ∀ t, t ≠ x → κ t = SiteKind.circle ∨ κ t = SiteKind.circledAsterisk)
    (hκ : ∀ t, t ≠ x → κ' t = κ t) (D : TangleDiagram S) :
    cutCircle hx hx' ho hκ (of k κ D) = of k κ' D := by
  rw [cutCircle, lift_of]

end Published2.JacobiDiagram

end
