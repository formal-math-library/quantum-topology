/-
The cup product form on the classes of a surface that vanish on the boundary.
-/
import Canon.Lemmas.Bordism.EndsEmbedding
import Canon.Lemmas.Bordism.FundamentalCycleExists
import Canon.Lemmas.Bordism.FundamentalCycleRel
import Canon.Lemmas.Links2.Cohomology.RelativeImage
import Canon.Lemmas.Manifold.SignatureExistsUnique
import Canon.Published2.Bordism.InteriorCohomology

/-!
# The cup product form of a surface with boundary

On the first real cohomology classes of a compact oriented surface that vanish on the boundary there
is exactly one bilinear form whose values are those of the cup product of relative cocycles on the
fundamental cycles of the surface.

## Main result

* `Published2.Bordism.existsUnique_cupForm`.
-/

open AlgebraicTopology BordismB Manifold
open scoped Manifold

noncomputable section

namespace Published2.Bordism

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- The class of a cocycle relative to the boundary vanishes on the boundary, and every class that
vanishes there is of this kind. -/
theorem interiorCohomology_eq_range_forget (S : BordismB M N) (n : ℕ) :
    interiorCohomology S n = LinearMap.range
      (relativeCohomology.forget ℝ S.carrier ℝ ((𝓡∂ (m + 1)).boundary S.carrier) n) := by
  have hemb : Topology.IsEmbedding (boundaryInclusion S) :=
    S.isClosedEmbedding_sumElim_ends.isEmbedding
  let e := hemb.toHomeomorph.trans (Homeomorph.setCongr S.range_sumElim_ends)
  have h1 : boundaryInclusion S = ((ContinuousMap.id S.carrier).restrict
      ((𝓡∂ (m + 1)).boundary S.carrier)).comp ⟨e, e.continuous⟩ := rfl
  have h2 : (ContinuousMap.id S.carrier).restrict ((𝓡∂ (m + 1)).boundary S.carrier) =
      (boundaryInclusion S).comp ⟨e.symm, e.symm.continuous⟩ :=
    ContinuousMap.ext fun z => (congrArg Subtype.val (e.apply_symm_apply z)).symm
  rw [range_forget]
  refine le_antisymm (fun x hx => ?_) fun x hx => ?_
  · rw [LinearMap.mem_ker, h2, singularCohomologyB.map_comp, LinearMap.comp_apply,
      LinearMap.mem_ker.1 hx, map_zero]
  · rw [interiorCohomology, LinearMap.mem_ker, h1, singularCohomologyB.map_comp,
      LinearMap.comp_apply, LinearMap.mem_ker.1 hx, map_zero]

/-- The class of a relative cocycle as an interior class. -/
def interiorClass (S : BordismB M N) (n : ℕ) :
    relativeCocycles ℝ S.carrier ℝ ((𝓡∂ (m + 1)).boundary S.carrier) n →ₗ[ℝ]
      interiorCohomology S n :=
  (relativeCohomology.forget ℝ S.carrier ℝ ((𝓡∂ (m + 1)).boundary S.carrier) n ∘ₗ
    Submodule.mkQ _).codRestrict _ fun φ => by
      rw [interiorCohomology_eq_range_forget]
      exact LinearMap.mem_range_self _ (Submodule.Quotient.mk φ)

/-- Every interior class is that of a relative cocycle. -/
theorem interiorClass_surjective (S : BordismB M N) (n : ℕ) :
    Function.Surjective (interiorClass S n) := by
  rintro ⟨a, ha⟩
  rw [interiorCohomology_eq_range_forget] at ha
  obtain ⟨c, rfl⟩ := ha
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact ⟨φ, rfl⟩

section Pairing

variable {X : Type} [TopologicalSpace X] {A : Set X} {p : ℕ}
  {z : singularChain X (p + 1 + (p + 1))}
  (hz : singularChainBoundary X (p + 1 + (p + 1)) z ∈ singularChainsIn X A (p + 1 + (p + 1) - 1))
include hz

/-- The pairing of two relative cocycles is zero if the absolute class of the first one is. -/
theorem cupPairing_eq_zero_of_left {φ : relativeCocycles ℝ X ℝ A (p + 1)}
    (hφ : relativeCohomology.forget ℝ X ℝ A (p + 1) (Submodule.Quotient.mk φ) = 0)
    (ψ : relativeCocycles ℝ X ℝ A (p + 1)) : IntersectionForm.cupPairing A z φ ψ = 0 := by
  obtain ⟨χ, hχ⟩ : ∃ χ, singularCoboundary ℝ X ℝ p χ = φ.1 :=
    mem_singularCoboundaries_succ_iff.1 (singularCohomologyB.mk_eq_zero_iff.1 hφ)
  rw [IntersectionForm.cupPairing_apply, ← hχ]
  refine IntersectionForm.linearCombination_cochainCupAux_coboundary_left (by omega) hz χ ψ.2.2
    fun σ hσ => ?_
  rw [cochainCupAux_apply, IntersectionForm.apply_eq_zero_of_mem_relativeCochains ψ.2.1 _
    fun s => by
      rw [IntersectionForm.toMap_map]
      exact hσ _, map_zero]

/-- The pairing of two relative cocycles is zero if the absolute class of the second one is. -/
theorem cupPairing_eq_zero_of_right {φ : relativeCocycles ℝ X ℝ A (p + 1)}
    (hφ : relativeCohomology.forget ℝ X ℝ A (p + 1) (Submodule.Quotient.mk φ) = 0)
    (ψ : relativeCocycles ℝ X ℝ A (p + 1)) : IntersectionForm.cupPairing A z ψ φ = 0 := by
  obtain ⟨χ, hχ⟩ : ∃ χ, singularCoboundary ℝ X ℝ p χ = φ.1 :=
    mem_singularCoboundaries_succ_iff.1 (singularCohomologyB.mk_eq_zero_iff.1 hφ)
  rw [IntersectionForm.cupPairing_apply, ← hχ]
  refine IntersectionForm.linearCombination_cochainCupAux_coboundary_right (by omega) hz χ ψ.2.2
    fun σ hσ => ?_
  rw [cochainCupAux_apply, IntersectionForm.apply_eq_zero_of_mem_relativeCochains ψ.2.1 _
    fun s => by
      rw [IntersectionForm.toMap_map]
      exact hσ _, map_zero, LinearMap.zero_apply]

end Pairing

/-- **The cup product form** of a compact oriented surface with boundary: on the classes of degree
one that vanish on the boundary there is exactly one bilinear form whose value on the classes of two
relative cocycles is that of their cup product on every fundamental cycle. -/
theorem existsUnique_cupForm {M N : ClosedOrientedManifold 1} (S : BordismB M N) :
    ∃! ω : LinearMap.BilinForm ℝ (interiorCohomology S 1), ∀ z : singularChain S.carrier (1 + 1),
      IsFundamentalCycle S.orientation z →
        ∀ φ ψ : relativeCocycles ℝ S.carrier ℝ ((𝓡∂ 2).boundary S.carrier) 1,
          ω (interiorClass S 1 φ) (interiorClass S 1 ψ) =
            Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 1 1 φ.1 ψ.1) z := by
  obtain ⟨z, hz⟩ := S.exists_isFundamentalCycle
  let e := (interiorClass S 1).quotKerEquivOfSurjective (interiorClass_surjective S 1)
  let P := IntersectionForm.cupPairing ((𝓡∂ 2).boundary S.carrier) (m := 1) z
  have h₁ : LinearMap.ker (interiorClass S 1) ≤ LinearMap.ker P := fun φ hφ =>
    LinearMap.ext fun ψ => cupPairing_eq_zero_of_left (p := 0) hz.2.1 (congrArg Subtype.val hφ) ψ
  have h₂ : LinearMap.ker (interiorClass S 1) ≤ LinearMap.ker P.flip := fun φ hφ =>
    LinearMap.ext fun ψ => cupPairing_eq_zero_of_right (p := 0) hz.2.1 (congrArg Subtype.val hφ) ψ
  let ω : LinearMap.BilinForm ℝ (interiorCohomology S 1) :=
    (LinearMap.liftQ₂ _ _ P h₁ h₂).compl₁₂ e.symm.toLinearMap e.symm.toLinearMap
  have hω : ∀ φ ψ, ω (interiorClass S 1 φ) (interiorClass S 1 ψ) = P φ ψ := fun φ ψ => by
    change LinearMap.liftQ₂ _ _ P h₁ h₂ (e.symm (interiorClass S 1 φ))
      (e.symm (interiorClass S 1 ψ)) = _
    rw [LinearMap.quotKerEquivOfSurjective_symm_apply,
      LinearMap.quotKerEquivOfSurjective_symm_apply, LinearMap.liftQ₂_mk]
  refine ⟨ω, fun z' hz' φ ψ => (hω φ ψ).trans ?_, fun ω' h => ?_⟩
  · obtain ⟨b, c, hc, hb⟩ := S.exists_boundary_eq_sub_sub rfl hz hz'
    have h0 := IntersectionForm.linearCombination_singularChainBoundary_real (1 + 1)
      (cochainCup (LinearMap.mul ℝ ℝ) 1 1 φ.1 ψ.1) b
    rw [mem_singularCocycles.1 (cochainCup_mem_singularCocycles (LinearMap.mul ℝ ℝ) φ.2.2 ψ.2.2),
      Finsupp.linearCombination_zero, LinearMap.zero_apply, hb, map_sub, map_sub,
      IntersectionForm.linearCombination_eq_zero_of_mem_singularChainsIn (fun σ hσ => ?_) hc,
      sub_zero, sub_eq_zero] at h0
    · exact h0.symm
    · refine (cochainCupAux_apply _ _ _ _ _ _ _).trans ?_
      rw [IntersectionForm.apply_eq_zero_of_mem_relativeCochains φ.2.1 _ fun s => by
        rw [IntersectionForm.toMap_map]
        exact hσ _, map_zero, LinearMap.zero_apply]
  · ext a b
    obtain ⟨φ, rfl⟩ := interiorClass_surjective S 1 a
    obtain ⟨ψ, rfl⟩ := interiorClass_surjective S 1 b
    exact (h z hz φ ψ).trans (hω φ ψ).symm

end Published2.Bordism
