/-
Compact exact Lagrangian submanifolds of a Kähler submanifold are a confined pair.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Bounds.Confinement
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Compactness.ConfinedPair
import Canon.Lemmas.FurtherProofs.SeidelSmith.GradedImages
import Canon.Lemmas.FurtherProofs.SeidelSmith.Gluing.Kahler
import Canon.Lemmas.FurtherProofs.SeidelSmith.TransverseIsotopy

/-!
# Compact exact Lagrangian submanifolds are a confined pair

Two transverse compact exact Lagrangian submanifolds of a closed Kähler submanifold of a Hermitian
vector space, with a path of almost complex structures that the Kähler form tames, are a confined
pair: the Liouville form tames the path, and by the maximum principle holomorphic discs stay in a
ball.

## Main results

* `SeidelSmith.exists_isConfinedPair_of_pos`: this for paths that the Kähler form tames.
* `SeidelSmith.exists_isConfinedPair`: this for admissible paths.
-/

open Set HeegaardFloer EmbeddedKahler
open FurtherTheory.SymplecticKhovanov (exists_norm_holomorphicDisk_le)
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace SeidelSmith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {ι : M → E} {L₀ L₁ : Set E} {θ₀ θ₁ : E → ℝ}
  {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}

/-- **Compact exact Lagrangian submanifolds are a confined pair** for a path that the Kähler form
tames. -/
theorem exists_isConfinedPair_of_pos (hι : IsKahlerEmbedding (d := d) ι)
    (hJ : FloerAnalysis.Orientation.IsTamedPath (ι ⁻¹' L₀) (ι ⁻¹' L₁) J)
    (hpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (p : M) (v : Fin d → ℂ), v ≠ 0 → 0 < inducedForm ι p v (J s p v))
    {K : Set M} (hK : IsCompact K)
    (hstd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∉ K, J s p = complexStructure M p)
    (h₀ : IsGradedLagrangian (range ι) η L₀ θ₀) (h₁ : IsGradedLagrangian (range ι) η L₁ θ₁)
    (hc₀ : IsCompact L₀) (hc₁ : IsCompact L₁)
    (ht : ∀ y ∈ L₀ ∩ L₁, tangent L₀ y ⊓ tangent L₁ y = ⊥) :
    ∃ θ gα gβ K, IsConfinedPair (ι ⁻¹' L₀) (ι ⁻¹' L₁) J ι θ gα gβ K := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  obtain ⟨k₀, hk₀, hL₀⟩ := exists_contDiff_primitive h₀ hc₀.isClosed
  obtain ⟨k₁, hk₁, hL₁⟩ := exists_contDiff_primitive h₁ hc₁.isClosed
  obtain ⟨R, hR⟩ := exists_norm_holomorphicDisk_le hι hK hstd (hc₀.union hc₁).isBounded
  have hemb : Topology.IsClosedEmbedding ι := ⟨hι.1.isEmbedding, hι.2.1⟩
  set θ : E →L[ℝ] E →L[ℝ] ℝ := (1 / 2 : ℝ) • imInner E with hθ
  have hθe : ∀ y v, θ y v = liouvilleForm y v := fun y v => by
    rw [hθ, liouvilleForm, symplecticForm, smul_apply, smul_apply, imInner_apply, smul_eq_mul,
      one_div_mul_eq_div]
  have hprim : ∀ {L : Set E} {k : E → ℝ},
      (∀ y ∈ L, ∀ v ∈ tangent L y, fderiv ℝ k y v = liouvilleForm y v) →
      IsPrimitiveOn θ k (ι '' (ι ⁻¹' L)) := fun {L k} hk y hy w hw => by
    have hy' := image_preimage_subset ι L hy
    rw [hθe, hk y hy' w (Submodule.subset_span (tangentConeAt_mono (image_preimage_subset ι L) hw))]
  exact ⟨θ, k₀, k₁, ι ⁻¹' Metric.closedBall 0 R,
    { straight := isStraightPair_preimage hι h₀.2.1 h₁.2.1 h₀.1 h₁.1 ht
      tamedPath := hJ
      isClosed_fst := hc₀.isClosed.preimage hemb.continuous
      isClosed_snd := hc₁.isClosed.preimage hemb.continuous
      finite_inter := show (ι ⁻¹' (L₀ ∩ L₁)).Finite from
        (finite_inter_of_transverse h₀.2.1 h₁.2.1 hc₀ hc₁ ht).preimage hemb.injective.injOn
      contMDiff := hι.1.contMDiff
      isClosedEmbedding := hemb
      injective_mfderiv := injective_mfderiv_of_isKahlerEmbedding hι
      contDiff_form := θ.contDiff
      contDiff_fst := hk₀
      contDiff_snd := hk₁
      isPrimitiveOn_fst := hprim hL₀
      isPrimitiveOn_snd := hprim hL₁
      isCompact := hemb.isCompact_preimage (ProperSpace.isCompact_closedBall 0 R)
      taming_pos := fun s hs x _ a ha => by
        have h2 : taming ι θ (J s x) a = inducedForm ι x a (J s x a) := by
          rw [taming, curl, θ.fderiv, hθe, hθe, liouvilleForm, liouvilleForm, symplecticForm,
            symplecticForm, im_inner_symm (derivAt ι x a)]
          show _ = (⟪derivAt ι x a, derivAt ι x (J s x a)⟫_ℂ).im
          ring
        exact h2 ▸ hpos s hs x a ha
      mem_of_disc := fun x _ y _ u hu hol z => mem_closedBall_zero_iff.2
        (hR u hol (fun w hw => (le_total 0 (w : ℂ).re).imp (hu.2.2.1 w hw) (hu.2.2.2 w hw)) z) }⟩

/-- **Compact exact Lagrangian submanifolds are a confined pair.** -/
theorem exists_isConfinedPair (hι : IsKahlerEmbedding (d := d) ι) (hJ : IsFloerPath ι J)
    (h₀ : IsGradedLagrangian (range ι) η L₀ θ₀) (h₁ : IsGradedLagrangian (range ι) η L₁ θ₁)
    (hc₀ : IsCompact L₀) (hc₁ : IsCompact L₁)
    (ht : ∀ y ∈ L₀ ∩ L₁, tangent L₀ y ⊓ tangent L₁ y = ⊥) :
    ∃ θ gα gβ K, IsConfinedPair (ι ⁻¹' L₀) (ι ⁻¹' L₁) J ι θ gα gβ K :=
  let ⟨_, hK, hstd⟩ := exists_eq_complexStructure hJ
  exists_isConfinedPair_of_pos hι (isTamedPath_of_isFloerPath hι hJ h₀.2.2.1 h₁.2.2.1)
    (fun s hs p v => (hJ.2.1 s hs p v v).2) hK hstd h₀ h₁ hc₀ hc₁ ht

end SeidelSmith
