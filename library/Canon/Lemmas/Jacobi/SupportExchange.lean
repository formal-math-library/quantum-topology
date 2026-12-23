import Canon.Lemmas.Jacobi.SupportSplit
import Canon.Lemmas.Jacobi.SupportReindex

/-!
# Exchanging the two copies of a doubled component

On the support in which a component `c` is doubled, exchanging the two copies of `c` is a linear
map of the space of chord diagrams. A doubled diagram in which a set `A` of the univalent
vertices on `c` stays on the first copy goes to the doubled diagram of the complement of `A`, so
that the sum of the doubled diagrams over all sets is fixed by the exchange.
-/

noncomputable section

namespace Jacobi

namespace SupportSpace

open ListedDiagram

variable {k : Type*} [CommRing k] {X : Type} [DecidableEq X] {closed : X → Bool}

theorem doubledClosed_swap (c : X) (y : Option X) :
    doubledClosed closed c (Equiv.swap (some c) none y) = doubledClosed closed c y := by
  rcases y with _ | x
  · rw [Equiv.swap_apply_right]
    rfl
  · by_cases hx : x = c
    · rw [hx, Equiv.swap_apply_left]
      rfl
    · rw [Equiv.swap_apply_of_ne_of_ne (fun h => hx (Option.some.inj h)) (by simp)]

variable (k closed) in
/-- The exchange of the two copies of the doubled component `c`: the linear map of the space of
chord diagrams on the support with `c` doubled that moves the univalent vertices on the first
copy of `c` to the second copy and those on the second copy to the first, in their order. -/
def exchangeCopies (c : X) :
    SupportSpace k (doubledClosed closed c) →ₗ[k] SupportSpace k (doubledClosed closed c) :=
  lift (fun E => of k (doubledClosed closed c) (E.comap (Equiv.swap (some c) none)))
    (fun D E h => by
      obtain ⟨f, g, hG, hl⟩ := h
      refine of_iso ⟨f, g, hG, fun y => ?_⟩
      have := hl (Equiv.swap (some c) none y)
      rwa [doubledClosed_swap] at this)
    (fun D v i j hij => by
      rw [comap_swapSlots]
      exact of_swapSlots (D.comap _) v hij)
    (fun D v w hvw hD => by
      rw [comap_ihxH, comap_ihxX]
      exact of_ihx (D.comap _) hvw hD)
    (fun D x l₁ l₂ p q hpq hl => by
      have hl' : (D.comap (Equiv.swap (some c) none)).legs
          ((Equiv.swap (some c) none).symm x) = l₁ ++ p :: q :: l₂ := by
        change D.legs (Equiv.swap (some c) none ((Equiv.swap (some c) none).symm x)) = _
        rw [Equiv.apply_symm_apply]
        exact hl
      rw [comap_fuse, comap_permLegs]
      exact of_stu (D.comap _) hpq hl')

theorem exchangeCopies_of (c : X) (E : ListedDiagram (Option X)) :
    exchangeCopies k closed c (of k (doubledClosed closed c) E)
      = of k (doubledClosed closed c) (E.comap (Equiv.swap (some c) none)) :=
  lift_of _ _ _ _ _ E

/-- Exchanging the two copies in a doubled diagram: the univalent vertices on `c` that stayed on
the first copy are those that now lie on the second. -/
theorem comap_swap_split (D : ListedDiagram X) (c : X) (A : Finset D.L) :
    (D.split c A).comap (Equiv.swap (some c) none) = D.split c ((D.legs c).toFinset \ A) := by
  refine mk_congr_legs D.V D.L D.graph ?_ _ _ _ _ _ _
  rintro (_ | x)
  · change (D.split c A).legs (Equiv.swap (some c) none none) = _
    rw [Equiv.swap_apply_right, D.legs_split_some_self c A]
    exact List.filter_congr fun l hl => by simp [hl]
  · by_cases hx : x = c
    · change (D.split c A).legs (Equiv.swap (some c) none (some x))
        = (D.split c ((D.legs c).toFinset \ A)).legs (some x)
      rw [hx, Equiv.swap_apply_left, D.legs_split_some_self c, D.legs_split_none c A]
      exact List.filter_congr fun l hl => by simp [hl]
    · change (D.split c A).legs (Equiv.swap (some c) none (some x))
        = (D.split c ((D.legs c).toFinset \ A)).legs (some x)
      rw [Equiv.swap_apply_of_ne_of_ne (fun h => hx (Option.some.inj h)) (by simp),
        D.legs_split_some_of_ne A hx, D.legs_split_some_of_ne _ hx]

/-- The sum of the doubled diagrams of a chord diagram is fixed by the exchange of the two
copies. -/
theorem exchangeCopies_sum_split (c : X) (D : ListedDiagram X) :
    exchangeCopies k closed c
        (∑ A ∈ (D.legs c).toFinset.powerset, of k (doubledClosed closed c) (D.split c A))
      = ∑ A ∈ (D.legs c).toFinset.powerset, of k (doubledClosed closed c) (D.split c A) := by
  rw [map_sum]
  refine Finset.sum_nbij' (fun A => (D.legs c).toFinset \ A) (fun A => (D.legs c).toFinset \ A)
    (fun A _ => Finset.mem_powerset.mpr Finset.sdiff_subset)
    (fun A _ => Finset.mem_powerset.mpr Finset.sdiff_subset)
    (fun A hA => Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hA))
    (fun A hA => Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hA)) fun A _ => ?_
  rw [exchangeCopies_of, comap_swap_split D c A]

end SupportSpace

end Jacobi
