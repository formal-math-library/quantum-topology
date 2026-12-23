import Canon.Lemmas.Jacobi.Wheeling.CircleInjective
import Canon.Lemmas.Jacobi.SymmetrizationValue
import Canon.Lemmas.Jacobi.WheelingExp

/-!
# The wheeling map followed by the symmetrization map onto a circle is bijective

The wheeling map is bijective: the operator of the inverse of the wheels element undoes it. The
symmetrization map at a site is surjective: up to diagrams with fewer legs on the component, the
symmetrization of a diagram is the diagram itself. Onto a circle, when all the other sites are
colours with link relations, it is also injective. Hence the composite of the two maps, the map
of the Wheeling theorem, is a linear bijection, both for one colour and for one of two colours
with link relations.

## Main results

* `Jacobi.wheelingMap_bijective`: the wheeling map at a colour is bijective.
* `Jacobi.symmetrizationAt_surjective`: the symmetrization map at a site is surjective.
* `Jacobi.symmetrizationAt_bijective_of_circle`: the symmetrization map onto a circle is
  bijective when all the other sites are colours with link relations.
* `Jacobi.symmetrizationAt_comp_wheelingMap_bijective`: so is the wheeling map followed by it.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram

variable {k : Type*} [Field k] [CharZero k] {S : Type}

/-- The wheeling map at a colour is a linear bijection. Every element is a combination of
diagrams with a bounded number of legs of that colour, and on such combinations the operator of
the inverse of the wheels element is a two-sided inverse of the wheeling map. -/
theorem wheelingMap_bijective {κ : S → SiteKind} (s : S)
    (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk) :
    Function.Bijective (wheelingMap k s hs) := by
  obtain ⟨Ω', -, h⟩ := exists_wheelsElement_inverse k s hs
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx => ?_, fun x => ?_⟩
  · obtain ⟨N, hN⟩ := exists_mem_legsLE k κ s x
    rw [← (h N x hN).1, hx, map_zero]
  · obtain ⟨N, hN⟩ := exists_mem_legsLE k κ s x
    exact ⟨_, (h N x hN).2⟩

variable [DecidableEq S] {s : S} {κ κ' : S → SiteKind}

/-- The symmetrization map at a site is surjective. By induction on the number of legs on the
component: the symmetrization of a diagram is the diagram itself, with its legs on the component
in their own order, up to a combination of diagrams with fewer legs there. -/
theorem symmetrizationAt_surjective
    (hs : (κ s = SiteKind.asterisk ∧ κ' s = SiteKind.interval) ∨
      ((κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk) ∧ κ' s = SiteKind.circle))
    (hκ : ∀ t, t ≠ s → κ' t = κ t) :
    Function.Surjective (symmetrizationAt k s κ κ' hs hκ) := by
  have hs' : κ' s = SiteKind.interval ∨ κ' s = SiteKind.circle :=
    hs.elim (fun h => Or.inl h.2) fun h => Or.inr h.2
  have hof : ∀ D : TangleDiagram S, symmetrizationAt k s κ κ' hs hκ (of k κ D) =
      orderingSum κ' s (fun n => ((n.factorial : k))⁻¹) D := fun D => lift_of _ _ _ _ _ _ D
  have key : ∀ n : ℕ, ∀ D : TangleDiagram S, D.numLegs s = n →
      of k κ' D ∈ LinearMap.range (symmetrizationAt k s κ κ' hs hκ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro D hD
      have h1 := orderingSum_sub_of_mem (fun n => ((n.factorial : k))⁻¹) hs' D
        (inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
      have h2 : Submodule.span k
          {x | ∃ E : TangleDiagram S, E.numLegs s < D.numLegs s ∧ x = of k κ' E} ≤
            LinearMap.range (symmetrizationAt k s κ κ' hs hκ) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨E, hE, rfl⟩
        exact ih _ (hD ▸ hE) E rfl
      have h3 := Submodule.sub_mem _ (LinearMap.mem_range_self _ (of k κ D)) (h2 (hof D ▸ h1))
      rwa [sub_sub_cancel] at h3
  intro x
  induction x using induction_on with
  | h0 => exact ⟨0, map_zero _⟩
  | hof D => exact key _ D rfl
  | hadd x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ a b⟩
  | hsmul r x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨r • a, map_smul _ r a⟩

/-- The symmetrization map that places the free legs of one colour on a circle is a linear
bijection when every other site is a colour with link relations. -/
theorem symmetrizationAt_bijective_of_circle
    (hs : (κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk) ∧ κ' s = SiteKind.circle)
    (hκ : ∀ t, t ≠ s → κ' t = κ t) (hall : ∀ t, t ≠ s → κ t = SiteKind.circledAsterisk) :
    Function.Bijective (symmetrizationAt k s κ κ' (Or.inr hs) hκ) :=
  ⟨symmetrizationAt_injective_of_circle hs hκ hall, symmetrizationAt_surjective (Or.inr hs) hκ⟩

/-- The wheeling map at a colour followed by the symmetrization map that places the legs of
this colour on a circle is a linear bijection when every other site is a colour with link
relations: this is the map of the Wheeling theorem, for one colour and for one of two colours
with link relations. -/
theorem symmetrizationAt_comp_wheelingMap_bijective
    (hs : (κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk) ∧ κ' s = SiteKind.circle)
    (hκ : ∀ t, t ≠ s → κ' t = κ t) (hall : ∀ t, t ≠ s → κ t = SiteKind.circledAsterisk) :
    Function.Bijective
      (symmetrizationAt k s κ κ' (Or.inr hs) hκ ∘ₗ wheelingMap k s hs.1) :=
  (symmetrizationAt_bijective_of_circle hs hκ hall).comp (wheelingMap_bijective s hs.1)

end Jacobi

end
