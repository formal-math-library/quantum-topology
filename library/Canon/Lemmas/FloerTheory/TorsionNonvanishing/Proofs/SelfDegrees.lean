/-
The degrees of a generator over itself from the periodic domains.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Invariant.Laws
import Canon.Lemmas.FloerAnalysis.CLS.DiagramPeriodic
import Canon.Lemmas.FloerAnalysis.CLS.DiagramRealisation
import Canon.Lemmas.FloerAnalysis.CLS.DiagramRealisationOne
import Canon.Lemmas.FloerAnalysis.CLS.IndexShift

/-!
# Degrees of a generator over itself

On a pointed diagram with one base point a class from a generator to itself is a periodic domain
plus the multiplicity at the base point, so its degree is the Euler measure of the periodic domain
plus twice the point measure at the generator.  So the generator has torsion when this number is
zero for every periodic domain.

## Main results

* `FloerTheory.TorsionNonvanishing.hasDegreeDifference_self_iff`: the degrees.
* `FloerTheory.TorsionNonvanishing.isTorsionAt_iff`: torsion.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerTheory.AbsoluteGrading (IsTorsionAt)

noncomputable section

namespace FloerTheory.TorsionNonvanishing

variable {D : PointedDiagram}

/-- The index of the periodic domain `P` at the generator `x`. -/
def periodicIndex (D : PointedDiagram) (P : D.Surface → ℤ) (x : D.Generator) : ℚ :=
  eulerMeasure (range ∘ D.lower) (range ∘ D.upper) P +
    2 * pointMeasure (range ∘ D.lower) (range ∘ D.upper) P x.1

/-- The index of a periodic domain at a generator is the difference of degrees of a class. -/
theorem maslov_sub_two_mul_eq_periodicIndex (hk : D.k = 1) (x : D.Generator)
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 x.1}
    {μ c : ℤ} {P : D.Surface → ℤ} (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ fun p => P p + c) :
    ((μ - 2 * c : ℤ) : ℚ) = periodicIndex D P x := by
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  have hχ : (AlgebraicTopology.eulerCharacteristic D.Surface : ℚ) = 2 - 2 * D.d := by
    have := congrArg (fun i : ℤ => (i : ℚ)) D.isOfType.eulerCharacteristic_eq_of_punctured
    have hg : D.d = D.genus := by have := D.d_add_one; omega
    simpa [hg] using this
  have hreg : ∀ R ∈ regions (range ∘ D.lower) (range ∘ D.upper), ∀ q ∈ R,
      P q = regionValue P R := fun R hR q hq => by
    have hv : ∀ r ∈ R, P r + c = regionValue (fun p => P p + c) R := fun r hr =>
      hf.eqOn_region D.isCurveFamily_lower.isClosed_range D.isCurveFamily_upper.isClosed_range
        hR hr
    have hne : R.Nonempty := ⟨q, hq⟩
    rw [regionValue, dif_pos hne]
    linarith [hv q hq, hv _ hne.some_mem]
  have h := D.maslovIndex_eq_measures x x hμ hf
  rw [eulerMeasure_add_const D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    D.contMDiff_lower D.contMDiff_upper hreg,
    pointMeasure_add_const P c fun p hp => D.isCrossing_of_mem_points x hp, hχ] at h
  rw [periodicIndex]
  push_cast
  linarith

/-- Each periodic domain gives a degree of a generator over itself. -/
theorem exists_hasDegreeDifference_periodicIndex (hk : D.k = 1) (x : D.Generator)
    {P : D.Surface → ℤ} (hP : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower)
      (Manifold3.circleSet D.upper) (range D.w) P) :
    ∃ m : ℤ, D.HasDegreeDifference x x m ∧ (m : ℚ) = periodicIndex D P x := by
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  obtain ⟨φ, c, hf⟩ : ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      x.1 x.1) (c : ℤ), IsDomain (range ∘ D.lower) (range ∘ D.upper) φ fun p => P p + c := by
    rcases (show 2 ≤ D.d ∨ D.d = 1 by have := D.d_pos; omega) with h2 | h1
    · obtain ⟨φ, hφ⟩ := PointedDiagram.exists_isDomain_of_isPeriodicDomain h2 x hP
      exact ⟨φ, 0, by simpa using hφ⟩
    · exact PointedDiagram.exists_isDomain_add_of_isPeriodicDomain h1 x.2 hP
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses φ
  refine ⟨μ - 2 * c, ⟨φ, μ, fun _ => c, hμ, fun i => (hf (D.w i) (D.w_notMem i) _).2 (by
    simp [hP.2.1 (D.w i) ⟨i, rfl⟩]), ?_⟩, maslov_sub_two_mul_eq_periodicIndex hk x hμ hf⟩
  simp [maslovDifference, hk]

/-- **The degrees of a generator over itself.** -/
theorem hasDegreeDifference_self_iff (hk : D.k = 1) (x : D.Generator) (m : ℤ) :
    D.HasDegreeDifference x x m ↔ ∃ P : D.Surface → ℤ,
      Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower) (Manifold3.circleSet D.upper)
        (range D.w) P ∧ (m : ℚ) = periodicIndex D P x := by
  constructor
  · rintro ⟨φ, μ, nw, hμ, hnw, rfl⟩
    obtain ⟨f, hf⟩ := exists_isDomain φ
    have hw : ∀ i, f (D.w i) = nw i := fun i => ((hf (D.w i) (D.w_notMem i) _).1 (hnw i)).symm
    set i₀ : Fin D.k := ⟨0, hk ▸ Nat.one_pos⟩
    have hi : ∀ i, i = i₀ := fun i => Fin.ext (by have := i.2; simp only [i₀]; omega)
    refine ⟨fun p => f p - nw i₀, D.isPeriodicDomain_sub_const hf fun i => by rw [hw, hi i], ?_⟩
    rw [← maslov_sub_two_mul_eq_periodicIndex hk x (c := nw i₀) (P := fun p => f p - nw i₀) hμ
      (by simpa using hf), maslovDifference, Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ _)
        fun i _ h => absurd (hi i) h]
  · rintro ⟨P, hP, hm⟩
    obtain ⟨m', h, hm'⟩ := exists_hasDegreeDifference_periodicIndex hk x hP
    rw [show m = m' by exact_mod_cast hm.trans hm'.symm]
    exact h

/-- **Torsion generators** are those with all indices of periodic domains zero. -/
theorem isTorsionAt_iff (hk : D.k = 1) (x : D.Generator) :
    IsTorsionAt D x ↔ ∀ P : D.Surface → ℤ,
      Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower) (Manifold3.circleSet D.upper)
        (range D.w) P → periodicIndex D P x = 0 := by
  refine ⟨fun h P hP => ?_, fun h m hm => ?_⟩
  · obtain ⟨m, hm, hc⟩ := exists_hasDegreeDifference_periodicIndex hk x hP
    rw [← hc, h m hm, Int.cast_zero]
  · obtain ⟨P, hP, hc⟩ := (hasDegreeDifference_self_iff hk x m).1 hm
    rw [h P hP] at hc
    exact_mod_cast hc

end FloerTheory.TorsionNonvanishing
