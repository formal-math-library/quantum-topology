/-
Lemmas only: the entries of the hat differential modulo two that a finger needs.
-/
import Canon.Lemmas.FloerApplications.Based.Signs.Finger.HatClasses
import Canon.Lemmas.FloerApplications.Based.Sutured.NotTaut.Proofs.PolygonPersistence
import Canon.Lemmas.FloerTheory.BorderedUniqueness.UnitCycle
import Canon.Lemmas.FloerAnalysis.HS.NiceCounts

/-!
# Entries of the hat differential at a finger

A non-zero entry of the hat differential modulo two has a non-negative domain that vanishes at
the basepoints.  Where a witness is off a polygon of index one without flat domains below, the
entry between its ends is one at every path near the complex structure: the hat classes with
discs have the domain of the polygon, and there is one orbit in these.

## Main results

* `FloerTheory.BorderedUniqueness.Finger.exists_domain_of_hatMatrix_ne_zero`: the domains.
* `FloerTheory.BorderedUniqueness.Finger.eventually_hatMatrix_eq_one`: the polygons.
-/

open Set Filter Topology HeegaardFloer Manifold3 FloerAnalysis FarFloer.Based
open FloerAnalysis.Isotopy (IsCircleWitness)
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.BorderedUniqueness.Finger

variable {D : BasedDiagram} {x y : D.Generator}

/-- An entry of the differential as a count of discs. -/
theorem hatMatrix_apply
    (J : ℝ → ∀ q : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q) :
    hatMatrix D J x y = diskCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) J
      x.1 y.1 (IsHatClass D x y) := by
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ D.lower) ∩
      torus.model SymmetricProductSpace.mk (range ∘ D.upper)) := D.finite_generator
  refine (HatDifferential.single_apply x y).trans (HatDifferential.diskCount_congr fun φ hφ => ?_)
  exact and_congr ⟨fun h μ => ⟨h μ, fun e => e ▸ hφ⟩, fun h μ => (h μ).1⟩ Iff.rfl

/-- A non-zero entry of the differential has a non-negative domain which vanishes at the
basepoints. -/
theorem exists_domain_of_hatMatrix_ne_zero (A : AnalyticData D)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) (h : hatMatrix D J x y ≠ 0) :
    ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y) (f : D.Surface → ℤ),
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧ (∀ v ∈ range D.w, f v = 0) ∧
        ∀ v ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f v := by
  replace h := (hatMatrix_apply J).symm.trans_ne h
  obtain ⟨φ, -, hφ, O, hO⟩ := HatDifferential.exists_class_of_diskCount_ne_zero h
  obtain ⟨u, hu, -⟩ := id hO
  obtain ⟨f, hf⟩ := exists_isDomain φ
  refine ⟨φ, f, hf, ?_, fun v hv =>
    GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ hu hv ((hf v hv _).2 rfl)⟩
  rintro _ ⟨i, rfl⟩
  exact ((hf _ (D.w_notMem i) 0).1 ((hφ.2 i 0).2 rfl)).symm

variable {Q : Set D.Surface} {f : D.Surface → ℤ}
  {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
    (x : SymmetricProductSpace D.Surface D.d) y}

/-- **One polygon counts one.**  Near the complex structure the entry between the ends of a
polygon of index one, off the basepoints and a witness and without flat domains below, is one. -/
theorem eventually_hatMatrix_eq_one (A : AnalyticData D)
    (hwit : IsCircleWitness (range D.w) Q D.lower D.upper)
    (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f) (hfw : ∀ m, f (D.w m) = 0)
    (hfQ : ∀ q ∈ Q, f q = 0) (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1)
    (hflat : Cells.HasNoFlatDomainsBelow D f)
    (hpoly : IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 f ∨
      IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 f) :
    ∀ᶠ (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[{J | A.IsPath J}] complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d),
      hatMatrix D J x y = 1 := by
  classical
  filter_upwards [eventually_ncard_eq_one_of_below A hf hfw hμ hflat hpoly,
    self_mem_nhdsWithin] with J hcard hJ
  obtain ⟨O, hU⟩ := Set.ncard_eq_one.1 hcard
  obtain ⟨ψ₀, hψ₀, hO⟩ := mem_iUnion₂.1 (hU.ge (mem_singleton O))
  -- a hat class with a disc has the domain of the polygon, so it is that class
  have huniq : ∀ ψ, IsHatClass D x y ψ → ∀ O' ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 ψ, ψ = ψ₀ := by
    intro ψ hψ O' hO'
    obtain ⟨u, hu, -⟩ := id hO'
    obtain ⟨g, hg⟩ := exists_isDomain ψ
    have hgw : ∀ m, g (D.w m) = 0 := fun m =>
      ((hg _ (D.w_notMem m) 0).1 ((hψ.2 m 0).2 rfl)).symm
    have hψf : IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f := fun v hv n => by
      rw [← eq_of_isCircleWitness hwit hf hg (fun m => by rw [hfw m, hgw m]) hfQ
        (fun v hv =>
          GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ hu hv ((hg v hv _).2 rfl))
        v hv]
      exact hg v hv n
    obtain rfl : O' = O := hU.le (mem_iUnion₂.2 ⟨ψ, hψf, hO'⟩)
    exact eq_of_mem_unparametrizedModuli hO' hO
  have hhat := isHatClass_of_isDomain hf hμ hfw hψ₀
  refine (hatMatrix_apply J).trans ?_
  unfold diskCount
  refine (finsum_eq_single _ ψ₀ fun ψ hne => ?_).trans ((if_pos ⟨(hhat.1 1).2 rfl, hhat⟩).trans
    ((congrArg Nat.cast (Set.ncard_eq_one.2 ⟨O, Set.Subset.antisymm
      (fun O' hO' => hU.le (mem_iUnion₂.2 ⟨ψ₀, hψ₀, hO'⟩)) (singleton_subset_iff.2 hO)⟩)).trans
        Nat.cast_one))
  split_ifs with h
  · exact (congrArg Nat.cast ((congrArg Set.ncard
      (eq_empty_of_forall_notMem fun O' hO' => hne (huniq ψ h.2 O' hO'))).trans
        (Set.ncard_empty _))).trans Nat.cast_zero
  · rfl

end FloerTheory.BorderedUniqueness.Finger

end
