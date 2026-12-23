/-
Floer data on a complex manifold, where their submanifolds are a straight pair with phases.
-/
import Canon.Lemmas.FurtherNotions.KahlerFloer.OrientationSigns

/-!
# Floer data on a complex manifold

The manifold of Floer data is a smooth manifold embedded as a complex submanifold of a Hermitian
space.  It is the image of a complex manifold under a diffeomorphism with complex linear
derivatives, and there the two submanifolds and the path of almost complex structures satisfy the
hypotheses of the results on orientations.

## Main results

* `SpinFloer.exists_straightModel`: the complex manifold.
-/

open Set EmbeddedKahler SeidelSmith HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open HeegaardFloer.ModuliTransport HeegaardFloer.NearlySymmetricTransport
open SeidelSmith.StripIndex (IsPhasedPair)
open FurtherNotions.KahlerFloer
open scoped Manifold ContDiff

noncomputable section

namespace SpinFloer

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ} {Y L₀ L₁ : Set E}
  {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {θ₀ θ₁ : E → ℝ} (D : FloerData Y η L₀ θ₀ L₁ θ₁)

/-- **Floer data on a complex manifold.**  A diffeomorphism that respects the complex structures
carries a path of tamed structures to that of the data, and the preimages of the two submanifolds
are a straight pair with phases. -/
theorem exists_straightModel : ∃ (N : Type) (_ : TopologicalSpace N)
    (_ : ChartedSpace (Fin d → ℂ) N) (_ : IsManifold 𝓘(ℂ, Fin d → ℂ) ω N) (_ : T2Space N)
    (e : N ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ D.M) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) N)
    (ν : N → (Fin d → ℂ) [⋀^Fin d]→ₗ[ℂ] ℂ) (g₀ g₁ : N → ℝ),
    Intertwines e (complexPath d N) (complexPath d D.M) ∧ Intertwines e J D.J ∧
      IsStraightPair (d := d) (e ⁻¹' D.firstSet) (e ⁻¹' D.secondSet) ∧
      IsClosed (e ⁻¹' D.firstSet) ∧ IsClosed (e ⁻¹' D.secondSet) ∧
      IsTamedPath (e ⁻¹' D.firstSet) (e ⁻¹' D.secondSet) J ∧
      IsPhasedPair ν (e ⁻¹' D.firstSet) (e ⁻¹' D.secondSet) g₀ g₁ := by
  have := D.finiteDimensional
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  obtain ⟨N, _, _, _, e, J, K, θ, hκ, -, hJ, hJD, hη, h₀, h₁⟩ := exists_complexModel D
  -- the structures for all times, and the complex structure
  have hJ₁ : Intertwines e (transport e.symm D.J) D.J := (intertwines_transport e.symm D.J).symm
  have hJJ : ∀ s ∈ Icc (0 : ℝ) 1, transport e.symm D.J s = J s := fun s hs => funext fun p =>
    ContinuousLinearMap.ext fun v => ModuliTransport.mfderiv_injective e p
      ((hJ₁ s p v).trans (hJD s hs p trivial v))
  have hI : Intertwines e (complexPath d N) (complexPath d D.M) := fun _ p v => by
    have hD (v : Fin d → ℂ) : differentialAt D.ι (e p)
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) e p v) = differentialAt (D.ι ∘ e) p v :=
      (DFunLike.congr_fun (mfderiv_comp p ((D.isKahlerEmbedding.1.contMDiff _).mdifferentiableAt
        (by simp)) ((e.contMDiff p).mdifferentiableAt (by simp))) v).symm
    exact injective_mfderiv_of_isKahlerEmbedding D.isKahlerEmbedding (e p) ((hD _).trans
      ((hκ.2.2 p v).trans ((congrArg (Complex.I • ·) (hD v).symm).trans
        (D.isKahlerEmbedding.2.2 _ _).symm)))
  have hJ' : IsTamedStructure (D.ι ∘ e) K (transport e.symm D.J) :=
    ⟨isAlmostComplexPath_congr (fun s hs => (hJJ s hs).symm) hJ.1,
      fun s hs => hJJ s hs ▸ hJ.pos s hs, fun s hs => hJJ s hs ▸ hJ.eq_complexStructure s hs⟩
  have hs := isStraightPair_preimage hκ h₀.2.1 h₁.2.1 h₀.1 h₁.1 D.isRegularPath.2.1
  have hν := isPhasedPair_pullbackVolume hκ hη h₀.2.2.2.2 h₁.2.2.2.2
  exact ⟨N, _, _, ‹_›, hκ.1.isEmbedding.t2Space, e, _, _, _, _, hI, hJ₁, hs,
    D.isCompact_fst.isClosed.preimage hκ.1.isEmbedding.continuous,
    (exists_isGradedLagrangian D).1.isClosed.preimage hκ.1.isEmbedding.continuous,
    hJ'.isTamedPath_preimage hκ h₀ h₁, hν⟩

end SpinFloer
