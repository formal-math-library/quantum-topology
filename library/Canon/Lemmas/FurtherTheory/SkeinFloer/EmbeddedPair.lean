/-
Pairs of Lagrangians in a vector space come from pairs of Lagrangians in a manifold.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.Embedded
import Canon.Lemmas.FurtherTheory.SkeinFloer.LagrangianSubmanifold
import Canon.Lemmas.FurtherTheory.SkeinFloer.VolumeRoot

/-!
# Manifolds of pairs of Lagrangians in a vector space

A pair of Lagrangians with volume forms inside a complex vector space is the image of a pair of
Lagrangians with spin structures in a complex symplectic manifold.

## Main results

* `FurtherTheory.SkeinFloer.exists_isEmbeddedPair`
-/

open Set Function Filter Module Manifold Topology Bundle FurtherTheory.LagrangianFloer
open FarTopology.SkeinFloer (PairData IsLagrangianAt)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.SkeinFloer

variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {C : Type} [TopologicalSpace C] [ChartedSpace (Fin n → ℂ) C] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω C]
  {η : V → V [⋀^Fin n]→ₗ[ℂ] ℂ} {Λ : Set V}

variable [FiniteDimensional ℂ V] {M : Type} [TopologicalSpace M]
  [ChartedSpace (Coord n × Coord n) M] [IsManifold 𝓘(ℂ, Coord n × Coord n) ω M]
  {σ : (x : M) → TangentSpace 𝓘(ℂ, Coord n × Coord n) x [⋀^Fin 2]→L[ℂ] ℂ}

/-- **Lagrangians of the vector space are Lagrangians of the manifold**, with a spin structure that
has a section whose square is the given volume form. -/
theorem exists_spinLagrangian (hσ : IsHolomorphicSymplecticForm σ) {j : M → V}
    (hj : IsSmoothEmbedding 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, V) ω j) {β : V → LinearMap.BilinForm ℂ V}
    (hβ : ∀ (x : M) (v w : TangentSpace 𝓘(ℂ, Coord n × Coord n) x), σ x ![v, w] =
      β (j x) (mfderiv 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, V) j x v)
        (mfderiv 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, V) j x w))
    (hη : ContinuousOn (fun p : V × (Fin n → V) => η p.1 p.2) (Λ ×ˢ univ)) (hΛ : Λ ⊆ range j)
    (h : ∀ x ∈ Λ, IsLagrangianAt n Λ β η x) :
    ∃ (L : SpinLagrangian hσ) (s : ∀ x, L.spin.fibre x), L.carrier = j ⁻¹' Λ ∧
      (Continuous fun x => TotalSpace.mk' ℂ x (s x)) ∧ (∀ x, s x ≠ 0) ∧
      ∀ (x : L.carrier) (v : Fin n → TangentSpace 𝓘(ℂ, Coord n) x),
        L.spin.square x (s x) v = η (j x) fun i =>
          mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, V) (fun y : L.carrier => j y) x (v i) := by
  have hC : j '' (j ⁻¹' Λ) = Λ := image_preimage_eq_of_subset hΛ
  choose χ hχ hχβ hχη using fun x : ↥(j ⁻¹' Λ) => h (j x) x.2
  obtain ⟨c, hM, hS, hS', hd⟩ := exists_parametrised_submanifold hj (j ⁻¹' Λ) (χ := χ)
    (by rw [hC]; exact hχ)
  have hv : IsVolumeForm (restrictVolume hη (j := j ∘ (Subtype.val : ↥(j ⁻¹' Λ) → M))
      fun x => x.2) := by
    refine isVolumeForm_restrictVolume hη _ hS.contMDiff fun x => ⟨fun i => Pi.single i 1, ?_⟩
    exact (congrArg (η (j x)) (funext fun i => hd x (Pi.single i 1))).trans_ne (hχη x)
  refine ⟨⟨j ⁻¹' Λ, hS', fun x v w => ?_, volumeRoot hv⟩, fun x => (1 : ℂ), rfl, ?_, fun x => ?_,
    fun x v => ?_⟩
  · have hjv : ∀ u : TangentSpace 𝓘(ℂ, Coord n) x, mfderiv 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, V) j x
        (mfderiv 𝓘(ℂ, Coord n) 𝓘(ℂ, Coord n × Coord n) Subtype.val x u) =
          fderiv ℂ (χ x) 0 u := fun u =>
      (congrArg (fun f : TangentSpace 𝓘(ℂ, Coord n) x →L[ℂ] V => f u) (mfderiv_comp x
        (hj.contMDiff.mdifferentiableAt (by simp)) (hS'.contMDiff.mdifferentiableAt
          (by simp)))).symm.trans (hd x u)
    refine (hβ _ _ _).trans ((congrArg₂ (fun a b : V => β (j x) a b) (hjv v) (hjv w)).trans ?_)
    rw [← (hχ x).2.1]
    exact hχβ x v w
  · exact (Bundle.Trivial.homeomorphProd _ ℂ).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  · exact one_ne_zero (α := ℂ)
  · show (1 : ℂ) ^ 2 * _ = _
    rw [one_pow, one_mul]
    rfl

/-- **Pairs in a vector space come from pairs in a manifold**: the symplectic manifold is the
subset of the vector space with its charts, and the spin structures are the square roots of the
volume forms. -/
theorem exists_isEmbeddedPair (L : PairData V) : ∃ (A : LagrangianPair L.halfDim)
    (ι : A.ambient → V) (s₀ : ∀ x, A.fst.spin.fibre x) (s₁ : ∀ x, A.snd.spin.fibre x),
      IsEmbeddedPair (L := L) ι s₀ s₁ := by
  choose e he hx hana hcl hnd using fun x : L.ambient =>
    exists_symplecticChart x (L.isSymplecticAt x x.2)
  let c : ChartedSpace (Coord L.halfDim × Coord L.halfDim) L.ambient :=
    { atlas := immersedCharts _ (Subtype.val : L.ambient → V)
      chartAt := e
      mem_chart_source := hx
      chart_mem_atlas := he }
  have hM : IsManifold 𝓘(ℂ, Coord L.halfDim × Coord L.halfDim) ω L.ambient :=
    isManifold_of_immersedCharts subset_rfl
  have hS : IsSmoothEmbedding 𝓘(ℂ, Coord L.halfDim × Coord L.halfDim) 𝓘(ℂ, V) ω
      (Subtype.val : L.ambient → V) :=
    isSmoothEmbedding_of_immersedCharts subset_rfl IsEmbedding.subtypeVal
  have hσ : IsHolomorphicSymplecticForm (restrictForm L.form L.form_isAlt
      (Subtype.val : L.ambient → V)) :=
    isHolomorphicSymplecticForm_restrictForm L.form_isAlt hS.contMDiff hana hcl hnd
  obtain ⟨L₀, s₀, h₀, hs₀, hn₀, hq₀⟩ := exists_spinLagrangian hσ hS (fun _ _ _ => rfl)
    L.fstVolume_continuousOn (by rw [Subtype.range_coe]; exact L.fst_subset) L.fst_isLagrangianAt
  obtain ⟨L₁, s₁, h₁, hs₁, hn₁, hq₁⟩ := exists_spinLagrangian hσ hS (fun _ _ _ => rfl)
    L.sndVolume_continuousOn (by rw [Subtype.range_coe]; exact L.snd_subset) L.snd_isLagrangianAt
  exact ⟨⟨L₀, L₁⟩, Subtype.val, s₀, s₁, hS, Subtype.range_coe, fun _ _ _ => rfl,
    fun x => by rw [h₀]; rfl, fun x => by rw [h₁]; rfl, ⟨hs₀, hn₀⟩, ⟨hs₁, hn₁⟩, hq₀, hq₁⟩

end FurtherTheory.SkeinFloer

end
