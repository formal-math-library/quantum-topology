/-
Lemmas only: circles and a small wave of their bands have zero differential modulo two.
-/
import Canon.Lemmas.FloerApplications.Based.ComplexStructureIndependence.Proofs
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.SwitchedPairs
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Proofs.TopCycle
import Canon.Lemmas.FloerTheory.BorderedUniqueness.UnitCycle
import Canon.Lemmas.FloerAnalysis.ALG.FilteredEquivalence

/-!
# Circles and a small wave of their bands

Near the complex structure the differential modulo two of a band pair is zero, so there its hat
homology has the dimension of the complex.  By invariance it has that dimension at generic paths
of any data, so the differential is zero there too (Ozsváth and Szabó, *Holomorphic disks and
topological invariants for closed three-manifolds*, Section 9.1).

## Main results

* `FloerTheory.BorderedUniqueness.Lower.eventually_coreWave_hatMatrix_eq_zero`: the vanishing for
  the lower circles and a small wave of their bands.
-/

open Set Filter Function HeegaardFloer FloerAnalysis
open FloerAnalysis.Isotopy (IsBandFamily bandCurve)
open FarFloer.Based (BasedDiagram AnalyticData)
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles isDiagramFamily_lower)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

/-- An endomorphism with homology as large as the whole space is zero. -/
theorem eq_zero_of_differentialHomology_equiv {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] {d : V →ₗ[ZMod 2] V}
    (e : differentialHomology d ≃ₗ[ZMod 2] differentialHomology (0 : V →ₗ[ZMod 2] V)) : d = 0 := by
  have h0 : Module.finrank (ZMod 2) (↥(LinearMap.ker (0 : V →ₗ[ZMod 2] V)) ⧸
      (LinearMap.range (0 : V →ₗ[ZMod 2] V)).comap
        (LinearMap.ker (0 : V →ₗ[ZMod 2] V)).subtype) = Module.finrank (ZMod 2) V := by
    have hbot : (LinearMap.range (0 : V →ₗ[ZMod 2] V)).comap
        (LinearMap.ker (0 : V →ₗ[ZMod 2] V)).subtype = ⊥ := by simp
    rw [(Submodule.quotEquivOfEqBot _ hbot).finrank_eq, LinearMap.ker_zero, finrank_top]
  have hle := Submodule.finrank_quotient_le
    ((LinearMap.range d).comap (LinearMap.ker d).subtype)
  have h : Module.finrank (ZMod 2) (↥(LinearMap.ker d) ⧸
      (LinearMap.range d).comap (LinearMap.ker d).subtype) = Module.finrank (ZMod 2) V :=
    Eq.trans e.finrank_eq h0
  exact LinearMap.ker_eq_top.1 (Submodule.eq_top_of_finrank_eq
    (le_antisymm (Submodule.finrank_le _) (h ▸ hle)))

/-- **A band pair has zero differential modulo two at generic paths** of any data. -/
theorem holdsForGenericPath_hatMatrix_eq_zero_of_isBandPair {D : BasedDiagram}
    {G : Fin D.d → ℝ × ℝ → D.Surface} (h : FarFloer.Based.Isotopy.IsBandPair D G)
    (A : AnalyticData D) : A.HoldsForGenericPath fun J => hatMatrix D J = 0 := by
  have : Finite D.Generator := D.finite_generator
  obtain ⟨⟨P, P', hP, hP', hPP⟩, -⟩ :=
    FarFloer.Based.areEquivalentForGenericPaths_of_isPointedDiffeomorphism D D _
      D.isPointedDiffeomorphism_refl (isAdmissible_of_isBandPair h) A A ∅
      fun p hp => absurd hp (Finset.notMem_empty p)
  obtain ⟨O, hO, hzero⟩ := eventually_iff_exists_mem.1
    (eventually_nhdsWithin_iff.1 (eventually_hatDifferential_eq_zero h A))
  obtain ⟨J', hJO, hJp, hJP⟩ := A.toNearlySymmetricData.exists_generic_near_complexStructure hP' hO
  refine FarFloer.Based.NearlySymmetricData.HoldsForGenericPath.mono hP fun J hJ => ?_
  obtain ⟨-, -, _, _, -, -, e⟩ := hPP J J' hJ hJP
  obtain ⟨e'⟩ := e.nonempty_homologyEquiv
  rw [hzero J' hJO hJp] at e'
  funext x y
  exact DFunLike.congr_fun
    (LinearMap.congr_fun (eq_zero_of_differentialHomology_equiv e') (Finsupp.single x 1)) y

/-- **The core pair has zero differential**: the lower circles and a small wave of their bands
have zero differential modulo two at generic paths. -/
theorem eventually_coreWave_hatMatrix_eq_zero {D : BasedDiagram} {Q : Set D.Surface}
    {G : Fin D.d → ℝ × ℝ → D.Surface} (hG : IsBandFamily (range D.w ∪ Q) G)
    (hcore : ∀ k, range (D.lower k) = range fun u => G k (u, 0)) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ (hM : IsDiagramFamily D (bandCurve G (τ, 0)))
      (hx : CurveFamily.Crosses D.lower (bandCurve G (τ, 0)))
      (A : AnalyticData (withCircles (isDiagramFamily_lower D) hM hx)),
      A.HoldsForGenericPath fun J =>
        hatMatrix (withCircles (isDiagramFamily_lower D) hM hx) J = 0 := by
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos)]
    with τ (hτ0 : 0 < τ) (hτ1 : τ < 1) hM hx A
  have hG' : IsBandFamily (range D.w) G :=
    ⟨hG.isBand, hG.eq_of_apply_eq, fun k p hp hm => hG.notMem k p hp (Or.inl hm)⟩
  obtain ⟨G', hG'', -⟩ := FarFloer.Based.Isotopy.exists_isBandPair_wave
    (D := withCircles (isDiagramFamily_lower D) hM hx) hG' (v := (0, 0)) (v' := (τ, 0))
    (by simp) (by simpa [abs_of_pos hτ0] using hτ1) (by simpa using hτ0.ne)
    (fun k => (hcore k).trans (hG'.range_bandCurve_zero k).symm) fun k => rfl
  exact holdsForGenericPath_hatMatrix_eq_zero_of_isBandPair hG'' A

end FloerTheory.BorderedUniqueness.Lower

end
