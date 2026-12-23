import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.SelfDegrees
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.AdmissibleWeights
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.Flavours.Proofs.IndexPairing

/-!
# Torsion from a spanning set of periodic domains

The index at a generator is additive in the periodic domain and sees only its values off the
circles.  So when every periodic domain is an integral combination of some of index zero off the
circles, the generator has torsion.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.periodicIndex_sub`: additivity.
* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.isTorsionAt_of_spanning`: torsion.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FurtherProofs.DInvariant.FloerAnalysis

open FloerTheory.AbsoluteGrading (IsTorsionAt)

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

open _root_.FloerTheory.TorsionNonvanishing

variable {D : PointedDiagram}

/-- The index of a periodic domain sees only the values off the circles. -/
theorem periodicIndex_congr {P Q : D.Surface → ℤ} (x : D.Generator)
    (h : EqOn P Q (offCurves (range ∘ D.lower) (range ∘ D.upper))) :
    periodicIndex D P x = periodicIndex D Q x := by
  rw [periodicIndex, periodicIndex, eulerMeasure_congr h, pointMeasure_congr h]

/-- **The index is additive** in the periodic domain. -/
theorem periodicIndex_sub {P Q : D.Surface → ℤ} (x : D.Generator) {b : Set D.Surface}
    (hP : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower)
      (Manifold3.circleSet D.upper) b P)
    (hQ : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower)
      (Manifold3.circleSet D.upper) b Q) :
    periodicIndex D (P - Q) x = periodicIndex D P x - periodicIndex D Q x := by
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  have hreg : ∀ {f : D.Surface → ℤ}, Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower)
      (Manifold3.circleSet D.upper) b f →
      ∀ R ∈ regions (range ∘ D.lower) (range ∘ D.upper), ∀ s ∈ R, f s = regionValue f R := by
    rintro f hf _ ⟨p, hp, rfl⟩ s hs
    have hne : (connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) p).Nonempty :=
      ⟨s, hs⟩
    have hc : ∀ r ∈ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) p,
        f r = f p := fun r hr => hf.1 p ⟨mem_univ p, hp⟩ r (by
      rw [← compl_eq_univ_sdiff]
      exact hr)
    rw [regionValue, dif_pos hne, hc s hs, hc _ hne.some_mem]
  rw [periodicIndex, periodicIndex, periodicIndex, pointMeasure_sub,
    eulerMeasure_sub D.isCurveFamily_lower D.isCurveFamily_upper D.crosses D.contMDiff_lower
      D.contMDiff_upper (hreg hP) (hreg hQ)]
  ring

/-- **Torsion from a spanning set.** -/
theorem isTorsionAt_of_spanning (hk : D.k = 1) {x : D.Generator} {ι : Type*} {s : Finset ι}
    {P : ι → D.Surface → ℤ}
    (hP : ∀ i ∈ s, Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower)
      (Manifold3.circleSet D.upper) (range D.w) (P i))
    (h0 : ∀ i ∈ s, periodicIndex D (P i) x = 0)
    (hspan : ∀ f, Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower)
      (Manifold3.circleSet D.upper) (range D.w) f → ∃ e : ι → ℤ,
        ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f p = ∑ i ∈ s, e i * P i p) :
    IsTorsionAt D x := by
  have hsub : ∀ {f g : D.Surface → ℤ}, Manifold3.IsPeriodicDomain univ
      (Manifold3.circleSet D.lower) (Manifold3.circleSet D.upper) (range D.w) f →
      Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower) (Manifold3.circleSet D.upper)
        (range D.w) g →
      Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower) (Manifold3.circleSet D.upper)
        (range D.w) (f - g) := fun hf hg => by
    simpa [sub_eq_add_neg, Pi.add_def, Pi.sub_def] using
      SpinAdmissible.isPeriodicDomain_add hf (isPeriodicDomain_neg hg)
  let H : AddSubgroup (D.Surface → ℤ) := AddSubgroup.ofSub
    {f | Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower)
      (Manifold3.circleSet D.upper) (range D.w) f ∧ periodicIndex D f x = 0}
    ⟨0, SpinAdmissible.isPeriodicDomain_zero, by
      have h := periodicIndex_sub x (b := range D.w) SpinAdmissible.isPeriodicDomain_zero
        SpinAdmissible.isPeriodicDomain_zero
      rw [sub_self, sub_self] at h
      exact h⟩
    fun f hf g hg => ⟨by simpa [sub_eq_add_neg] using hsub hf.1 hg.1, by
      have h := periodicIndex_sub x hf.1 hg.1
      rw [hf.2, hg.2, sub_zero] at h
      simpa [sub_eq_add_neg] using h⟩
  refine (isTorsionAt_iff hk x).2 fun f hf => ?_
  obtain ⟨e, he⟩ := hspan f hf
  have hmem : (fun p => ∑ i ∈ s, e i * P i p) ∈ H := by
    rw [show (fun p => ∑ i ∈ s, e i * P i p) = ∑ i ∈ s, e i • P i from
      funext fun p => by simp [Finset.sum_apply]]
    exact H.sum_mem fun i hi => H.zsmul_mem ⟨hP i hi, h0 i hi⟩ _
  rw [periodicIndex_congr x he]
  exact hmem.2

end FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

end
