/-
Systems of orientations for Floer complexes of simply connected Lagrangian submanifolds.
-/
import Canon.Lemmas.FurtherNotions.KahlerFloer.ComplexCharts
import Canon.Lemmas.FurtherNotions.KahlerFloer.MovedFrame
import Canon.Lemmas.FurtherNotions.KahlerFloer.SignedComplex
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.Invariance
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.OpenEmbedding
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.SameImage
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.TamedPairs

/-!
# Orientations of the Floer complex

Between simply connected Lagrangian submanifolds two systems of orientations differ by signs of the
generators, so the cohomology over a ring does not depend on them.  If the submanifolds are stably
framed too, as spheres and their products are, there are systems of orientations, and for all of
them the square of the differential is zero.

## Main results

* `FurtherNotions.KahlerFloer.exists_signs`
* `FurtherNotions.KahlerFloer.nonempty_orientations`
* `FurtherNotions.KahlerFloer.differentialOver_comp_self`
-/

open Set Function EmbeddedKahler SeidelSmith HeegaardFloer
open FloerAnalysis.Orientation (DiffersAtGenerators)
open scoped Manifold ContDiff

namespace FurtherNotions.KahlerFloer

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ} {Y L₀ L₁ : Set E}
  {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {θ₀ θ₁ : E → ℝ} (D : FloerData Y η L₀ θ₀ L₁ θ₁)

/-- **A complex manifold with the same discs.**  Floer data are carried by a diffeomorphism from a
complex manifold. -/
theorem exists_complexModel : ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (Fin d → ℂ) N)
    (_ : IsManifold 𝓘(ℂ, Fin d → ℂ) ω N)
    (e : N ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ D.M) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) N)
    (K : Set N) (θ : E → ℝ), IsKahlerEmbedding (d := d) (D.ι ∘ e) ∧ IsCompact K ∧
      IsTamedStructure (D.ι ∘ e) K J ∧ IntertwinesOn e univ J D.J ∧
      IsVolumeFormOn (range (D.ι ∘ e)) η ∧ IsGradedLagrangian (range (D.ι ∘ e)) η L₀ θ₀ ∧
      IsGradedLagrangian (range (D.ι ∘ e)) η (D.flow 1 '' L₁) θ := by
  have := D.finiteDimensional
  obtain ⟨N, _, _, _, κ, hκ, hr⟩ := exists_isKahlerEmbedding_complex D.isKahlerEmbedding
  obtain ⟨K, hK, hJ⟩ := exists_eq_complexStructure D.isRegularPath.1
  obtain ⟨e, J, K', he, hK', hJ', hJD⟩ := IsTamedStructure.exists_model hκ D.isKahlerEmbedding hr hK
    ⟨D.isRegularPath.1.1, fun s hs p v => (D.isRegularPath.1.2.1 s hs p v v).2, hJ⟩
  obtain rfl : D.ι ∘ e = κ := funext he
  obtain ⟨-, θ, hθ, -⟩ := exists_isGradedLagrangian D
  refine ⟨N, _, _, ‹_›, e, J, K', θ, hκ, hK', hJ', hJD, ?_⟩
  rw [hr, D.range_eq] at *
  exact ⟨D.isVolumeFormOn, D.isGradedLagrangian_fst, hθ⟩

section Model

variable {D} {N : Type} [TopologicalSpace N] [ChartedSpace (Fin d → ℂ) N]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω N] {e : N ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ D.M}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) N} (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
  (hJD : IntertwinesOn e univ J D.J)
include hJ hJD

/-- Systems of orientations are carried to the complex manifold with the same signed numbers. -/
theorem exists_signedCount_model (o : CoherentOrientation {D.J} D.firstSet D.secondSet) :
    ∃ (o' : CoherentOrientation {J} (e ⁻¹' D.firstSet) (e ⁻¹' D.secondSet))
      (σ : ↥(e ⁻¹' D.firstSet ∩ e ⁻¹' D.secondSet) ≃ D.Generator), (∀ x, (σ x : D.M) = e x) ∧
        ∀ x y, o'.signedCount J x y (fun _ => True) =
          o.signedCount D.J (σ x) (σ y) (fun _ => True) :=
  exists_signedCount_eq_of_isLocalDiffeomorph (j := ⟨e, e.continuous⟩) e.isLocalDiffeomorph
    e.injective (fun s hs p v => (hJD s hs p trivial v).symm) hJ D.isRegularPath.1.1
    (fun x _ => e.surjective x) (fun _ _ _ _ _ _ _ _ => e.surjective _)
    (fun _ hx _ hy => finite_rigidStrips D hx hy) o

/-- The structures on the complex manifold are regular. -/
theorem isRegularFor_model : IsRegularFor J (e ⁻¹' D.firstSet) (e ⁻¹' D.secondSet) := by
  refine isRegularFor_of_image e isOpen_univ hJD hJ D.isRegularPath.1.1
    (fun _ _ _ _ _ _ _ _ => trivial) ?_
  have he : Surjective e := e.surjective
  rw [he.image_preimage, he.image_preimage]
  exact D.isRegularPath.2.2

end Model

variable [SimplyConnectedSpace L₀] [SimplyConnectedSpace L₁]

section Signs

variable {D} (o o' : CoherentOrientation {D.J} D.firstSet D.secondSet)

/-- **Two systems of orientations differ by signs of the generators**, if the submanifolds are
simply connected. -/
theorem exists_signs : ∃ f : D.Generator → ℤˣ, ∀ x y, o'.signedCount D.J x y (fun _ => True) =
    (f x * f y : ℤˣ) * o.signedCount D.J x y (fun _ => True) := by
  have := D.finiteDimensional
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have := simplyConnectedSpace_flow D
  obtain ⟨N, _, _, _, e, J, K, θ, hκ, -, hJ, hJD, hη, h₀, h₁⟩ := exists_complexModel D
  obtain ⟨q, σ, hσ, hq⟩ := exists_signedCount_model hJ.isAlmostComplexPath hJD o
  obtain ⟨q', σ', hσ', hq'⟩ := exists_signedCount_model hJ.isAlmostComplexPath hJD o'
  obtain rfl : σ = σ' := Equiv.ext fun x => Subtype.ext ((hσ x).trans (hσ' x).symm)
  have : T2Space N := hκ.1.isEmbedding.t2Space
  have := simplyConnectedSpace_preimage hκ.1.isEmbedding h₀.1
  have := simplyConnectedSpace_preimage hκ.1.isEmbedding h₁.1
  obtain ⟨f, hf⟩ := (isStraightPair_preimage hκ h₀.2.1 h₁.2.1 h₀.1 h₁.1
    D.isRegularPath.2.1).exists_differsAtGenerators
      (D.isCompact_fst.isClosed.preimage hκ.1.isEmbedding.continuous)
      ((exists_isGradedLagrangian D).1.isClosed.preimage hκ.1.isEmbedding.continuous)
      (hJ.isTamedPath_preimage hκ h₀ h₁)
      (isPhasedPair_pullbackVolume hκ hη h₀.2.2.2.2 h₁.2.2.2.2) q q'
  refine ⟨f ∘ σ.symm, fun x y => ?_⟩
  have h := (hq' (σ.symm x) (σ.symm y)).symm.trans ((hf.signedCount_eq J _ _ _).trans
    (congrArg _ (hq _ _)))
  rwa [σ.apply_symm_apply, σ.apply_symm_apply] at h

/-- **The cohomology does not depend on the system of orientations.** -/
theorem nonempty_cohomologyOver_equiv (R : Type) [CommRing R] (k : ℤ) :
    Nonempty (D.cohomologyOver R o k ≃ₗ[R] D.cohomologyOver R o' k) := by
  obtain ⟨f, hf⟩ := exists_signs o o'
  obtain ⟨e, he⟩ := exists_equiv_mul_sign R f
  refine nonempty_gradedCohomology_equiv e (countMap_mul_sign he hf) (fun i v => ?_) k
  have h1 (x : D.Generator) : e v x = 0 ↔ v x = 0 := by
    rcases Int.units_eq_one_or (f x) with h | h <;> simp [he, h]
  simp only [Finsupp.mem_supported', h1]

end Signs

section Framed

variable (hf₀ : IsStablyFramed d L₀) (hf₁ : IsStablyFramed d L₁)
include hf₀ hf₁

/-- The complex manifold has systems of orientations, all with differentials of square zero. -/
theorem exists_signedInjection_model : ∃ (N : Type) (_ : TopologicalSpace N)
    (_ : ChartedSpace (Fin d → ℂ) N) (_ : IsManifold 𝓘(ℂ, Fin d → ℂ) ω N)
    (e : N ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ D.M) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) N)
    (deg : N → ℤ), IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J ∧ IntertwinesOn e univ J D.J ∧
      (∀ x ∈ e ⁻¹' D.firstSet ∩ e ⁻¹' D.secondSet, ∀ y ∈ e ⁻¹' D.firstSet ∩ e ⁻¹' D.secondSet,
        (rigidStrips J (e ⁻¹' D.firstSet) (e ⁻¹' D.secondSet) x y).Finite) ∧
      ∀ (R : Type) [CommRing R], SignedInjection R J (e ⁻¹' D.firstSet) (e ⁻¹' D.secondSet) deg J
        (e ⁻¹' D.firstSet) (e ⁻¹' D.secondSet) deg := by
  have := D.finiteDimensional
  have := simplyConnectedSpace_flow D
  obtain ⟨N, _, _, _, e, J, K, θ, hκ, hK, hJ, hJD, hη, h₀, h₁⟩ := exists_complexModel D
  have hc := (exists_isGradedLagrangian D).1
  have hr := isRegularFor_model hJ.isAlmostComplexPath hJD
  have ht := D.isRegularPath.2.1
  obtain ⟨deg, hdeg⟩ := exists_maslovDegree hκ h₀ h₁ ht
  exact ⟨N, _, _, ‹_›, e, J, deg, hJ.isAlmostComplexPath, hJD, fun _ hx _ hy =>
    hJ.finite_rigidStrips hK hκ hη h₀ h₁ D.isCompact_fst hc ht hr hx hy, fun R _ =>
      hJ.signedInjection hK hκ hη h₀ h₁ D.isCompact_fst hc ht hr (fun x h h' => hdeg x ⟨h, h'⟩) hf₀
        (isStablyFramed_flow D hf₁) R⟩

/-- **Systems of orientations exist** for simply connected, stably framed submanifolds. -/
theorem nonempty_orientations : Nonempty (CoherentOrientation {D.J} D.firstSet D.secondSet) := by
  obtain ⟨N, _, _, _, e, J, deg, hJ, hJD, hfin, key⟩ := exists_signedInjection_model D hf₀ hf₁
  obtain ⟨q⟩ := (key ℤ).1
  have hI : IntertwinesPaths e.symm D.J J := fun s hs p v =>
    (show ModuliTransport.Intertwines e (fun _ => J s) fun _ => D.J s from
      fun _ p v => (hJD s hs p trivial v).symm).symm 0 p v
  obtain ⟨o, -⟩ := exists_signedCount_eq_of_isLocalDiffeomorph (j := ⟨e.symm, e.symm.continuous⟩)
    e.symm.isLocalDiffeomorph e.symm.injective hI D.isRegularPath.1.1 hJ
    (fun x _ => e.symm.surjective x) (fun _ _ _ _ _ _ _ _ => e.symm.surjective _) hfin q
  have hs : ∀ T : Set D.M, e.symm ⁻¹' (e ⁻¹' T) = T := e.toEquiv.symm_preimage_preimage
  exact hs D.firstSet ▸ hs D.secondSet ▸ ⟨o⟩

variable {D} in
/-- **The square of the differential over a ring is zero**, for all systems of orientations of
simply connected, stably framed submanifolds. -/
theorem differentialOver_comp_self (o : CoherentOrientation {D.J} D.firstSet D.secondSet) (R : Type)
    [CommRing R] : D.differentialOver R o ∘ₗ D.differentialOver R o = 0 := by
  obtain ⟨N, _, _, _, e, J, deg, hJ, hJD, -, key⟩ := exists_signedInjection_model D hf₀ hf₁
  obtain ⟨q, σ, -, hq⟩ := exists_signedCount_model hJ hJD o
  exact (signedCohomology_equiv_of_signedCount_eq σ hq R).1.1 ((key R).2 q).1

end Framed

end FurtherNotions.KahlerFloer
