import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.SectionAlgebra
import Mathlib.RingTheory.Smooth.Locus

/-!
# The orbit points are smooth over the base

Where a function of the orbit is invertible, the invariant functions on a torsor times an orbit
chart are smooth over the base, as they are after the faithfully flat base change to the torsor.

## Main results

* `LanglandsSpectral.OrbitChart.smooth_away_sectionAlgebra`
-/

noncomputable section

universe u

open TensorProduct HopfAlgebra

namespace LanglandsSpectral

/-- Smoothness of a principal open descends along a faithfully flat map of bases. -/
theorem smooth_away_of_algEquiv {B A E D : Type u} [CommRing B] [CommRing A] [Algebra B A]
    [Module.FaithfullyFlat B A] [CommRing E] [Algebra B E] [CommRing D] [Algebra A D]
    (eq : A ⊗[B] E ≃ₐ[A] D) (g : E) [Algebra.Smooth A (Localization.Away (eq (1 ⊗ₜ g)))] :
    Algebra.Smooth B (Localization.Away g) := by
  let x : D := eq (1 ⊗ₜ g)
  let C := Localization.Away x
  let _ : Algebra (A ⊗[B] E) C :=
    ((algebraMap D C).comp eq.toRingEquiv.toRingHom).toAlgebra
  have : IsScalarTower A (A ⊗[B] E) C := .of_algebraMap_eq fun a ↦ by
    show algebraMap A C a = algebraMap D C (eq (algebraMap A _ a))
    rw [eq.commutes, ← IsScalarTower.algebraMap_apply]
  have : IsLocalization ((Submonoid.powers g).map
      (Algebra.TensorProduct.includeRight (R := B) (A := A) (B := E))) C := by
    rw [Submonoid.map_powers, Algebra.TensorProduct.includeRight_apply,
      show (1 : A) ⊗ₜ[B] g = eq.symm x from (eq.symm_apply_apply _).symm]
    convert IsLocalization.isLocalization_of_base_ringEquiv (Submonoid.powers x) C
      eq.symm.toRingEquiv using 2
    · rw [Submonoid.map_powers]
      rfl
    · exact congrArg _ (RingHom.ext fun _ ↦ rfl)
  have : Algebra.Smooth A (A ⊗[B] Localization.Away g) :=
    .of_equiv (IsLocalization.tensorProductEquivOfMapIncludeRight B A (Submonoid.powers g)
      (Localization.Away g) C).symm
  exact .of_smooth_tensorProduct_of_faithfullyFlat A

namespace OrbitChart

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {π : H →ₐc[k] H'} (O : OrbitChart π)

/-- Over any algebra the product with the chart is smooth where a function of the orbit does not
vanish. -/
theorem smooth_away_of_mem_span (A : Type u) [CommRing A] [Algebra k A] {x : A ⊗[k] O.Q}
    (hx : x ∈ Ideal.span (Set.range fun j ↦ (1 : A) ⊗ₜ[k] O.q j)) :
    Algebra.Smooth A (Localization.Away x) := by
  have : Algebra.FiniteType k O.Q := (Subalgebra.fg_iff_finiteType _).1 O.fg
  have : Algebra.FinitePresentation k O.Q := Algebra.FinitePresentation.of_finiteType.1 this
  rw [← Algebra.basicOpen_subset_smoothLocus_iff_smooth]
  intro p hp
  obtain ⟨j, hj⟩ : ∃ j, (1 : A) ⊗ₜ[k] O.q j ∉ p.asIdeal := by
    by_contra! h
    exact hp (Ideal.span_le.2 (Set.range_subset_iff.2 h) hx)
  refine Algebra.basicOpen_subset_smoothLocus_iff_smooth.2 ?_ hj
  have := O.smooth j
  have : IsLocalization ((Submonoid.powers (O.q j)).map
      (Algebra.TensorProduct.includeRight (R := k) (A := A)))
      (Localization.Away ((1 : A) ⊗ₜ[k] O.q j)) := by
    rw [Submonoid.map_powers]
    exact inferInstanceAs (IsLocalization (Submonoid.powers ((1 : A) ⊗ₜ[k] O.q j)) _)
  exact .of_equiv (IsLocalization.tensorProductEquivOfMapIncludeRight k A
    (Submonoid.powers (O.q j)) (Localization.Away (O.q j))
    (Localization.Away ((1 : A) ⊗ₜ[k] O.q j)))

variable {B : Type u} [CommRing B] [Algebra k B] (T : AffineTorsor k H B)

/-- **The orbit points are smooth over the base.** -/
theorem smooth_away_sectionAlgebra {g : O.sectionAlgebra T}
    (hg : (g : T.A ⊗[k] O.Q) ∈ Ideal.span (Set.range fun j ↦ (1 : T.A) ⊗ₜ[k] O.q j)) :
    Algebra.Smooth B (Localization.Away g) := by
  have := T.isTorsor.faithfullyFlat
  have := O.smooth_away_of_mem_span T.A hg
  have h1 : O.descentEquiv T ((1 : T.A) ⊗ₜ[B] g) = (g : T.A ⊗[k] O.Q) := by
    rw [O.descentEquiv_tmul T 1 g, ← Algebra.TensorProduct.one_def, one_mul]
  have : Algebra.Smooth T.A (Localization.Away (O.descentEquiv T ((1 : T.A) ⊗ₜ[B] g))) := by
    rw [h1]
    infer_instance
  exact smooth_away_of_algEquiv (O.descentEquiv T) g

end OrbitChart

end LanglandsSpectral
