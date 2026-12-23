/-
The tangent vectors of crossed homomorphisms and the official identification of the tangent space.
-/
import Canon.Lemmas.SU2Rep.LocusTangent
import Canon.SU2Rep.TangentSpace
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-!
# The tangent spaces of the irreducible locus

At an irreducible representation `ρ` of `Γ` in `SU(2)` the proofs give every crossed homomorphism
a tangent vector of the irreducible locus, by its coordinates in a chart of trace functions.
Officially the tangent space is identified with the first cohomology of `Γ` by the derivatives of
all trace functions.

## Main results

* `Published2.Links.SU2Rep.IsTangentMap.apply_mk`: for every group for which the official
  identification exists, it sends the class of a crossed homomorphism to the tangent vector of the
  proofs.
* `Published2.Links.SU2Rep.existsUnique_isTangentMap`: it exists, and is unique, for the groups for
  which the proofs use these tangent vectors, for instance free groups and surface groups.
-/

open scoped Manifold

namespace Published2.Links.SU2Rep

open _root_.SU2Rep

variable {Γ : Type*} [Group Γ] {n : ℕ} [HasTraceCharts Γ n]
  {ρ : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ}

/-- The derivatives of a trace coordinate and of the trace function. -/
theorem mfderiv_traceCoord_apply {k : ℕ} (γ : Fin k → Γ) (x : irreducibleLocus Γ)
    (v : TangentSpace (𝓡 n) x) (i : Fin k) :
    (show EuclideanSpace ℝ (Fin k) from mfderiv (𝓡 n) (𝓡 k) (traceCoord γ) x v) i =
      mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun z : irreducibleLocus Γ => RepSpace.trace (γ i) z.1) x v := by
  let p : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ := EuclideanSpace.proj i
  have h := mfderiv_comp x (g := p) (f := traceCoord γ) p.mdifferentiableAt
    ((contMDiff_traceCoord_locus (n := n) γ).mdifferentiableAt (by simp))
  rw [p.mfderiv_eq] at h
  exact (congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L v) h).symm

/-- **The tangent vectors of crossed homomorphisms agree**: for every group `Γ` for which the
official identification of the first cohomology with the tangent space at the class of `ρ` exists,
it sends the class of a crossed homomorphism `u` to the tangent vector that the proofs give to
`u`. -/
theorem IsTangentMap.apply_mk {hρ : RepSpace.mk ρ ∈ irreducibleLocus Γ}
    {Φ : FirstCohomology ρ ≃ₗ[ℝ] TangentSpace (𝓡 n) (⟨RepSpace.mk ρ, hρ⟩ : irreducibleLocus Γ)}
    (h : IsTangentMap ⟨RepSpace.mk ρ, hρ⟩ Φ) (u : cocycles ρ) :
    Φ (Submodule.Quotient.mk u) = tangentOfCocycle hρ u.1 := by
  let x : irreducibleLocus Γ := ⟨RepSpace.mk ρ, hρ⟩
  let v : EuclideanSpace ℝ (Fin n) := Φ (Submodule.Quotient.mk u)
  have he : (chartAt (EuclideanSpace ℝ (Fin n)) x : irreducibleLocus Γ → _) =ᶠ[nhds x]
      traceCoord (chartWords (n := n) x) := by
    filter_upwards [(chartAt (EuclideanSpace ℝ (Fin n)) x).open_source.mem_nhds
      (mem_chart_source _ x)] with z hz
    exact chartAt_eq_traceCoord x hz
  have h1 : (mfderiv (𝓡 n) (𝓡 n) (traceCoord (chartWords (n := n) x)) x :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) v = v := by
    refine (congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L v)
      (he.mfderiv_eq.symm.trans
        (mfderiv_chartAt_eq_tangentCoordChange (mem_chart_source _ x)))).trans ?_
    exact tangentCoordChange_self (mem_extChartAt_source x)
  refine PiLp.ext fun j => ?_
  refine (congrArg (fun w : EuclideanSpace ℝ (Fin n) => w j) h1).symm.trans ?_
  exact (mfderiv_traceCoord_apply (n := n) _ x v j).trans (h.2 u _)

/-- **The official identification exists and is unique** for the groups for which the proofs use
the tangent vectors of crossed homomorphisms. -/
theorem existsUnique_isTangentMap (hΓ : HasTangentCharts Γ n)
    (hρ : RepSpace.mk ρ ∈ irreducibleLocus Γ) :
    ∃! Φ : FirstCohomology ρ ≃ₗ[ℝ]
      TangentSpace (𝓡 n) (⟨RepSpace.mk ρ, hρ⟩ : irreducibleLocus Γ),
      IsTangentMap ⟨RepSpace.mk ρ, hρ⟩ Φ := by
  let T : cocycles ρ →ₗ[ℝ] TangentSpace (𝓡 n) (⟨RepSpace.mk ρ, hρ⟩ : irreducibleLocus Γ) :=
    (tangentOfCocycle hρ).comp (cocycles ρ).subtype
  have hker : LinearMap.ker T = (coboundaries ρ).submoduleOf (cocycles ρ) :=
    Submodule.ext fun u => hΓ.tangentOfCocycle_eq_zero_iff hρ u.2
  have hsurj : Function.Surjective T := fun v => by
    obtain ⟨f, hf, h⟩ := hΓ.exists_tangentOfCocycle_eq hρ v
    exact ⟨⟨f, hf⟩, h⟩
  let Φ := (Submodule.quotEquivOfEq _ _ hker.symm).trans (T.quotKerEquivOfSurjective hsurj)
  have hΦ : IsTangentMap ⟨RepSpace.mk ρ, hρ⟩ Φ := ⟨rfl, fun u δ => by
    refine (mfderiv_traceCoord_apply (fun _ : Fin 1 => δ) _ _ 0).symm.trans ?_
    exact congrArg (fun w : EuclideanSpace ℝ (Fin 1) => w 0)
      (hΓ.mfderiv_traceCoord hρ (fun _ : Fin 1 => δ) u.2)⟩
  refine ⟨Φ, hΦ, fun Ψ hΨ => LinearEquiv.ext fun q => ?_⟩
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact (IsTangentMap.apply_mk hΨ u).trans (IsTangentMap.apply_mk hΦ u).symm

end Published2.Links.SU2Rep
