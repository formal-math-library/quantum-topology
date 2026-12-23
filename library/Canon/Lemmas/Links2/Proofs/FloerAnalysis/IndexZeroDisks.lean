import Canon.Lemmas.FloerApplications.Signs.Balanced.Proofs.BasedBalance
import Canon.Published2.IndexZeroDisks

/-!
# Solutions of index zero that avoid the basepoints

The proofs on signs in Heegaard Floer homology count, for a family of almost complex structures, the
holomorphic disks of index zero in the classes that avoid the basepoints.  These are the official
disks of index zero with multiplicity zero at all basepoints.

## Main results

* `Published2.Links.IndexZeroDisks.avoids_zero_iff`: the classes.
* `Published2.Links.IndexZeroDisks.hatMemberEquiv`: the disks.
-/

open Set FloerAnalysis HeegaardFloer FarFloer.Based FarFloer.Signs
open scoped Manifold

noncomputable section

namespace Published2.Links.IndexZeroDisks

open Published2.IndexZeroDisks

variable {D : BasedDiagram}

/-- A class of Whitney disks between generators of a diagram has index zero and avoids the
basepoints in the sense of the proofs exactly when officially it has index zero and multiplicity
zero at all basepoints. -/
theorem avoids_zero_iff {x y : D.Generator}
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) (y : SymmetricProductSpace D.Surface D.d)) :
    Avoids 0 φ ↔ IsIndexZeroOver (range ∘ D.lower) (range ∘ D.upper) D.w 0 φ := by
  refine and_comm.trans (and_congr_left fun _ => ⟨fun h μ => ⟨fun h' => ?_, fun h' => h' ▸ h⟩,
    fun h => (h 0).2 rfl⟩)
  exact (DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses φ).unique h' h

/-- **The disks are the same**: for every family of almost complex structures, the solutions of
index zero from `x` to `y` that avoid the basepoints in the sense of the proofs are the official
disks with multiplicity zero at all basepoints.  The proofs take the coordinates of the strip in the
other order. -/
def hatMemberEquiv
    (K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (x y : D.Generator) : HatMember K x y ≃
      disksOver (range ∘ D.lower) (range ∘ D.upper) (fun s t => K t s) D.w x.1 y.1 0 :=
  Equiv.ofBijective (fun m => ⟨m.2.1, m.1.1, (avoids_zero_iff _).1 m.1.2, m.2.2⟩) <| by
    constructor
    · rintro ⟨⟨φ, hφ⟩, u, hu⟩ ⟨⟨ψ, hψ⟩, v, hv⟩ h
      obtain rfl : u = v := congrArg Subtype.val h
      obtain rfl : φ = ψ := hu.2.choose_spec.1.symm.trans hv.2.choose_spec.1
      rfl
    · rintro ⟨u, φ, hφ, hu⟩
      exact ⟨⟨⟨φ, (avoids_zero_iff φ).2 hφ⟩, u, hu⟩, rfl⟩

/-- The bijection keeps the disks. -/
@[simp]
theorem coe_hatMemberEquiv
    (K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (x y : D.Generator) (m : HatMember K x y) :
    (hatMemberEquiv K x y m : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) =
      m.2.1 :=
  rfl

end Published2.Links.IndexZeroDisks
