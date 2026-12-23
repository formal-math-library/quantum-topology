/-
Surfaces between smoothings with potentials, by induction over the marks.
-/
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.ComponentGenus
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.TightNonzero

/-!
# Induction over the marks at the ends of a surface

On circles with a potential two neighbouring marks cancel, by a cap on the upper end or a cup on
the lower end of a surface.  So a property of surfaces that passes from the surface with the cap or
cup to the surface without it has to be proved between circles without marks only.

## Main results

* `ClarkMorrisonWalker.DisorientedSurface.induction_marks`: the induction.
* `ClarkMorrisonWalker.DisorientedSurface.even_eulerChar_add`: with discs on the circles of its ends
  a surface has an even Euler characteristic.
-/

noncomputable section

namespace ClarkMorrisonWalker

open Sum DisorientedSurface PairCancel

/-- **Induction over the marks** at the ends of surfaces between smoothings with potentials. -/
theorem DisorientedSurface.induction_marks
    {P : ∀ {S T : DisorientedSmoothing}, DisorientedSurface S T → Prop}
    (circles : ∀ {S T : DisorientedSmoothing} [IsEmpty S.Source] [IsEmpty S.Sink] [IsEmpty T.Source]
      [IsEmpty T.Sink] (Y : DisorientedSurface S T), P Y)
    (cap : ∀ {S T : DisorientedSmoothing} (Y : DisorientedSurface S T) x hx,
      P (Y.comp (cap x hx)) → P Y)
    (cup : ∀ {S T : DisorientedSmoothing} (Y : DisorientedSurface S T) x hx,
      P ((cup x hx).comp Y) → P Y)
    {S T : DisorientedSmoothing} (hS : HasPotential S) (hT : HasPotential T)
    (Y : DisorientedSurface S T) : P Y := by
  induction hn : Nat.card S.Source + Nat.card T.Source using Nat.strong_induction_on
    generalizing S T with | _ n ih => ?_
  have less : ∀ {U : DisorientedSmoothing} (x : U.Source × Bool) (hx : (U.interval x).2 = x.2),
      Nat.card (cancel x hx).Source < Nat.card U.Source := fun x hx =>
    Finite.card_subtype_lt (x := x.1) fun h => h rfl
  rcases isEmpty_or_nonempty S.Source with hS₀ | hS₀
  · rcases isEmpty_or_nonempty T.Source with hT₀ | hT₀
    · have : IsEmpty S.Sink := ⟨fun t => hS₀.elim (S.interval.symm (t, true)).1⟩
      have : IsEmpty T.Sink := ⟨fun t => hT₀.elim (T.interval.symm (t, true)).1⟩
      exact circles Y
    · obtain ⟨x, hx⟩ := hT.exists_interval
      have := less x hx
      exact cap Y x hx (ih _ (by omega) hS (hT.cancel x hx) _ rfl)
  · obtain ⟨x, hx⟩ := hS.exists_interval
    have := less x hx
    exact cup Y x hx (ih _ (by omega) (hS.cancel x hx) hT _ rfl)

variable {S T : DisorientedSmoothing}

/-- Between circles without marks a surface closed by discs has an even Euler characteristic. -/
theorem DisorientedSurface.even_eulerChar_add_circles [IsEmpty S.Source]
    [IsEmpty S.Sink] [IsEmpty T.Source] [IsEmpty T.Sink] (Y : DisorientedSurface S T) :
    Even (Y.eulerChar + Nat.card S.EndCycle + Nat.card T.EndCycle) := by
  classical
  let _ : Fintype Y.Component := Fintype.ofFinite _
  choose g hg using FurtherTheory.ClarkMorrisonWalker.exists_component_genus Y
  have hc : ∑ k, Nat.card {c // FurtherTheory.ClarkMorrisonWalker.circleComp Y c = k} =
      Nat.card S.Circle + Nat.card T.Circle := by
    rw [← Nat.card_sum, ← Nat.card_sigma]
    exact Nat.card_congr (Equiv.sigmaFiberEquiv _)
  rw [eulerChar, natCard_entry, Nat.card_of_isEmpty, Nat.card_of_isEmpty,
    ← finsum_fiberSum Y.euler Y.compOf, finsum_eq_sum_of_fintype,
    Finset.sum_congr rfl fun k _ => hg k, Finset.sum_sub_distrib, ← Nat.cast_sum, hc,
    DisCob.natCard_endCycle, DisCob.natCard_endCycle]
  obtain ⟨m, hm⟩ := Finset.even_sum (s := Finset.univ) _ fun k _ =>
    even_two.sub (even_two_mul (g k : ℤ))
  exact ⟨m, by push_cast; linarith⟩

/-- **With discs on the circles of its ends a surface has an even Euler characteristic.** -/
theorem DisorientedSurface.even_eulerChar_add (hS : HasPotential S) (hT : HasPotential T)
    (Y : DisorientedSurface S T) :
    Even (Y.eulerChar + Nat.card S.EndCycle + Nat.card T.EndCycle) := by
  refine induction_marks even_eulerChar_add_circles (fun Y x hx h => ?_) (fun Y x hx h => ?_)
    hS hT Y
  · rwa [eulerChar_comp, eulerChar_cap, add_zero,
      ← (connects_cap x hx).natCard_eq (eulerChar_cap x hx)] at h
  · rwa [eulerChar_comp, eulerChar_cup, zero_add,
      (connects_cup x hx).natCard_eq (eulerChar_cup x hx)] at h

end ClarkMorrisonWalker
