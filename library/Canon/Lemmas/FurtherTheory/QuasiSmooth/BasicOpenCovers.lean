import Canon.Lemmas.DerivedGeometry.PrincipalOpens.Basic
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.BasicOpen
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence

/-!
# Covers of an affine derived scheme by basic opens

Basic opens of an affine derived scheme cover it exactly when their functions generate the unit
ideal of the classical algebra.

## Main results

* `DerivedGeometry.Prestack.exists_basicOpens`.
-/

universe u

open CategoryTheory CommDGAlgCat Simplicial Opposite InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The basic opens of an affine derived scheme, given by a chart `c` whose point is initial, cover
exactly when their functions generate the unit ideal. -/
theorem exists_basicOpens {Y : Prestack k} (c : AffineChart Y) (hc : IsStronglyInitial c.1.1.1) :
    ∃ D : c.algebra.1.zeroCycles → AffineChart Y,
      (∀ a, (D a).algebra.1 = Localisation.algebra a) ∧
        ∀ s, Y.IsCoveredByCharts (D '' s) ↔ Ideal.span (c.algebra.1.toZeroHomology '' s) = ⊤ := by
  choose D hD _ hD' using
    exists_basicOpen (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) c
  refine ⟨D, hD, fun s => ⟨fun h => ?_, fun h x hx => ?_⟩⟩
  · by_contra hs
    obtain ⟨m, hm, hsm⟩ := Ideal.exists_le_maximal _ hs
    have := hm.isPrime
    obtain ⟨x, e, hx, he⟩ := c.exists_field_point m
    obtain ⟨_, ⟨a, ha, rfl⟩, hy⟩ := h x hx
    obtain ⟨l, hl⟩ := (hD' a x).1 hy
    have hle := pointMap_comp_of_isStronglyInitial (π := animatedAlgebras.piZero k) (q := Y.proj) hc
      l (SSet.Edge.id x) e
    rw [pointMap_edge_id, Category.comp_id] at hle
    rw [hle] at hl
    exact (he _).1 hl (hsm (Ideal.subset_span ⟨a, ha, rfl⟩))
  · obtain ⟨e⟩ := hc.nonempty_edge x
    let := hx.toField
    let f := (pointMap (animatedAlgebras.piZero k) Y.proj e).hom.comp c.piZeroEquiv.toAlgHom
    by_contra hs
    have : Ideal.span (c.algebra.1.toZeroHomology '' s) ≤ RingHom.ker f := by
      rw [Ideal.span_le]
      rintro _ ⟨a, ha, rfl⟩
      by_contra h'
      exact hs ⟨D a, ⟨a, ha, rfl⟩, (hD' a x).2 ⟨e, isUnit_iff_ne_zero.2 h'⟩⟩
    exact RingHom.ker_ne_top f.toRingHom (top_unique (h.symm.trans_le this))

end DerivedGeometry.Prestack

end
