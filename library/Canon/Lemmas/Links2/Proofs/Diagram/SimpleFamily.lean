import Canon.Diagram.MoveBound.Proofs.Tower.Follows
import Canon.Published2.TopologicalLink
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Simple families of closed curves

The proofs call a family of curves on the line simple when its curves pass through no point twice in
one period.  For periodic curves in a Hausdorff space this says, together with continuity, that the
family, read on circles, is an official link.

## Main results

* `Published2.Links.Diagram.simpleFamily_iff`: simple families of closed curves are links.
-/

namespace Published2.Links.Diagram

open LowDimensionalTopology.Tower Function

variable {M : Type*} [TopologicalSpace M] [T2Space M] {k : ℕ} {c : Fin k → ℝ → M} {per : Fin k → ℝ}

/-- A family of closed curves on circles is a link when the same curves on the line are continuous
and form a simple family. -/
theorem simpleFamily_iff_of_forall (hper : ∀ i, 0 < per i)
    {L : Fin k → Circle → M} (hL : ∀ i t, L i (Circle.exp (2 * Real.pi * (t / per i))) = c i t) :
    SimpleFamily c per ∧ (∀ i, Continuous (c i)) ↔ IsTopologicalLink L := by
  have hπ := Real.pi_ne_zero
  have hs : ∀ i (z : Circle), ∃ t, Circle.exp (2 * Real.pi * (t / per i)) = z := fun i z => by
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    refine ⟨s * per i / (2 * Real.pi), congrArg _ ?_⟩
    have := (hper i).ne'
    field_simp
  have hexp : ∀ i s t, Circle.exp (2 * Real.pi * (s / per i)) =
      Circle.exp (2 * Real.pi * (t / per i)) ↔ ∃ z : ℤ, t = s + z * per i := fun i s t => by
    have := (hper i).ne'
    rw [Circle.exp_eq_exp]
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨-m, ?_⟩
      push_cast
      field_simp at hm
      linear_combination -hm
    · rintro ⟨m, rfl⟩
      refine ⟨-m, ?_⟩
      push_cast
      field_simp
      ring
  constructor
  · rintro ⟨h, hc⟩
    refine (Continuous.isClosedEmbedding (continuous_sigma fun i => ?_) ?_).isEmbedding
    · rw [Circle.isAddQuotientCoveringMap_exp.toIsQuotientMap.continuous_iff]
      have h1 : L i ∘ Circle.exp = fun s => c i (per i * (s / (2 * Real.pi))) := funext fun s => by
        have := (hper i).ne'
        rw [← hL]
        refine congrArg (fun s => L i (Circle.exp s)) ?_
        field_simp
      rw [h1]
      exact (hc i).comp (by fun_prop)
    · rintro ⟨i, z⟩ ⟨j, w⟩ hzw
      obtain ⟨s, rfl⟩ := hs i z
      obtain ⟨t, rfl⟩ := hs j w
      obtain ⟨rfl, hz⟩ := h i j s t ((hL i s).symm.trans (hzw.trans (hL j t)))
      exact congrArg _ ((hexp i s t).2 hz)
  · refine fun h => ⟨fun i j s t hst => ?_, fun i => ?_⟩
    swap
    · rw [← funext (hL i)]
      exact h.continuous.comp (continuous_sigmaMk.comp (by fun_prop))
    have h1 := @h.injective ⟨i, _⟩ ⟨j, _⟩ ((hL i s).trans (hst.trans (hL j t).symm))
    obtain rfl : i = j := congrArg Sigma.fst h1
    exact ⟨rfl, (hexp i s t).1 (eq_of_heq (Sigma.mk.inj h1).2)⟩

/-- **Simple families of closed curves are links**: curves `c i` of periods `per i` in a Hausdorff
space are continuous and form a simple family in the sense of the proofs exactly when the same
curves, read on the unit circle, are an official link. -/
theorem simpleFamily_iff (hper : ∀ i, 0 < per i) (hp : ∀ i, Periodic (c i) (per i)) :
    SimpleFamily c per ∧ (∀ i, Continuous (c i)) ↔
      IsTopologicalLink fun i (z : Circle) => c i (per i * (Complex.arg z / (2 * Real.pi))) := by
  refine simpleFamily_iff_of_forall hper fun i t => ?_
  have := (hper i).ne'
  have hπ := Real.pi_ne_zero
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp (2 * Real.pi * (t / per i))))
  rw [hm, ← (hp i).int_mul m t]
  refine congrArg (c i) ?_
  field_simp

end Published2.Links.Diagram
