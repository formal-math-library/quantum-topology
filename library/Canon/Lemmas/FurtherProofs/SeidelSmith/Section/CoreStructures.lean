/-
Almost complex structures for which a submanifold is the core of two subsets.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.CorePath
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.NearbyRegular
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.PotentialTaming

/-!
# Structures for a core

The core of two subsets carries regular paths of almost complex structures near `i`, and these come
from tamed structures on the whole space, which are `i` off a neighbourhood of the common points.

## Main results

* `SeidelSmith.IsCore.exists_isCoreFor`
-/

open Filter Set Metric HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis Manifold
open FloerAnalysis.Scaling FurtherTheory.FloerNaturality EmbeddedKahler
open scoped ContDiff Topology

noncomputable section

namespace SeidelSmith

variable {m d : ℕ} {Z X : Type*} [TopologicalSpace Z] [ChartedSpace (Fin m → ℂ) Z]
  [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ Z] [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {ι' : Z → E}
  {η' : E → E [⋀^Fin m]→ₗ[ℂ] ℂ} {A B : Set E} {a₀ a₁ : E → ℝ}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] {ι : X → F}
  {Ψ : F → ℝ} {j : C(Z, X)} {π : X → Z} {a : X → ℂ} {V Tα Tβ : Set X}

omit [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ Z] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- A product path is `i` on the kernel of the derivative of `π`. -/
theorem IsProductRegion.productPath_apply {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {z : X → W} {N : Set X} (h : IsProductRegion m d π z N)
    {J' : W → EndomorphismPath 𝓘(ℝ, Fin m → ℂ) Z} (s : ℝ) {x : X} {w : Fin d → ℂ}
    (hw : (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) π x w : Fin m → ℂ) = 0) :
    (productPath π z N J' s x w : Fin d → ℂ) = Complex.I • w := by
  by_cases hx : x ∈ N
  · refine (h.isInvertible x hx).injective (Eq.trans ?_ (h.pairDeriv_I_smul x hx w).symm)
    have h1 := apply_sumConj (h.isInvertible x hx) (A := endAt (J' (z x)) s (π x)) w
    rw [← endAt_productPath hx] at h1
    have h2 : (pairDeriv π z x w : (Fin m → ℂ) × W).1 = 0 := hw
    refine h1.trans (Prod.ext ?_ rfl)
    rw [Prod.smul_fst, h2, map_zero, smul_zero]
  · exact DFunLike.congr_fun (if_neg hx) w

/-- **Structures for a core**: a regular path of structures on it, and structures on the whole space
for which it is the core; off it they are `i` in the directions of the retraction. -/
theorem IsCore.exists_isCoreFor (h : IsCore m d j π a V Tα Tβ)
    (hι' : IsKahlerEmbedding (d := m) ι') (hA : IsGradedLagrangian (range ι') η' A a₀)
    (hB : IsGradedLagrangian (range ι') η' B a₁) (hcA : IsCompact A) (hcB : IsCompact B)
    (ht' : ∀ y ∈ A ∩ B, tangent A y ⊓ tangent B y = ⊥) (hι : IsKahlerEmbedding (d := d) ι)
    (hΨ : ContDiff ℝ ∞ Ψ)
    (hpos : ∀ y ∈ range ι, ∀ v ∈ tangent (range ι) y, v ≠ 0 → 0 < levi Ψ y v)
    (hV : ∀ ζ, ι' ζ ∈ A ∩ B → j ζ ∈ V) {O : Set X} (hO : IsOpen O)
    (hPO : ∀ ζ, ι' ζ ∈ A ∩ B → j ζ ∈ O) :
    ∃ (J' : EndomorphismPath 𝓘(ℝ, Fin m → ℂ) Z) (C' : Set Z)
      (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (C : Set X), IsCompact C' ∧
      IsRegularPath ι' J' A B ∧ (∀ s ∈ Icc (0 : ℝ) 1, ∀ ζ ∉ C', J' s ζ = complexStructure Z ζ) ∧
      IsCompact C ∧ C ⊆ O ∧ IsTamedFor ι Ψ C J ∧ IsCoreFor J' J j π a V Tα Tβ ∧
      ∀ s x (w : Fin d → ℂ), (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) π x w : Fin m → ℂ) = 0 →
        (J s x w : Fin d → ℂ) = Complex.I • w := by
  have : T2Space X := hι.1.isEmbedding.t2Space
  have hP : (ι' ⁻¹' (A ∩ B)).Finite :=
    (finite_inter_of_transverse hA.2.1 hB.2.1 hcA hcB ht').preimage
      hι'.1.isEmbedding.injective.injOn
  obtain ⟨z, N, L, δ, hδ, hNV, hNO, hL, hPL, hLN, hK, hz⟩ := h.exists_box hP hV hO hPO
  set K : Set X := N ∩ {x | π x ∈ L ∧ ‖z x‖ ≤ δ} with hKdef
  let f : ContDiffBump (0 : ℂ × ℂ) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  have hf0 : f 0 = 1 := f.one_of_mem_closedBall (mem_closedBall_self (half_pos hδ).le)
  have hfδ : ∀ w, δ < ‖w‖ → f w = 0 := fun w hw =>
    f.zero_of_le_dist (by rw [dist_zero_right]; exact hw.le)
  have hf : ∀ w, f w ∈ Icc (0 : ℝ) 1 := fun w => ⟨f.nonneg, f.le_one⟩
  have hZ := (isFloerPath_complexStructurePath hι').1
  have hX := (isFloerPath_complexStructurePath hι).1
  let J₀ : smoothEndomorphismPaths m Z := ⟨complexStructurePath Z, contDiffOn_coefficients hZ.2⟩
  have hi := isTamingForm_potentialKahlerForm hι hΨ hpos
  obtain ⟨⟨J', hJs⟩, hreg, hoff, htam⟩ := exists_isRegularPath_near hι' hA hB hcA hcB ht' hL hPL
    (J₀ := J₀) rfl (hz.isProductRegion.eventually_taming_productPath (χ := f) f.continuous
      (J₀ := J₀) rfl hι.1.contMDiff ((contDiff_potentialOneForm hΨ).of_le (by simp)) hK
      inter_subset_left fun x hx v hv => (hi x).pos v hv)
  have hn : IsNearI J' := isNearI_of_pos fun s hs ζ => ⟨fun v => kahlerForm ι' ζ v, fun v hv =>
    ⟨(hreg.1.2.1 s hs ζ v v).2 hv, (isTamingForm_kahlerForm hι' ζ).pos v hv⟩⟩
  have hsq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ ζ, endAt J' s ζ * endAt J' s ζ = -1 := fun s hs ζ =>
    ContinuousLinearMap.ext fun v => hreg.1.1.1 s hs ζ v
  have hi' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ ζ ∉ L, endAt J' s ζ = mulI (Fin m → ℂ) := fun s hs ζ hζ =>
    hoff s hs ζ hζ
  have hoffK : ∀ x ∉ K, ∀ s ∈ Icc (0 : ℝ) 1, (endAt (productPath π z N (cutPath f J')) s x :
      (Fin d → ℂ) →L[ℝ] Fin d → ℂ) = mulI (Fin d → ℂ) := fun x hx s hs =>
    hz.isProductRegion.endAt_productPath_of_eq (endAt_cutPath_of_notMem hfδ hi' hs hx)
  refine ⟨J', L, productPath π z N (cutPath f J'), K, hL, hreg, hoff, hK,
    inter_subset_left.trans hNO, ⟨?_, fun s hs x v hv => ?_, fun s hs x hx => hoffK x hx s hs⟩,
    isCoreFor_productPath h hz hNV hLN hK hf0 hfδ hn hsq hi',
    fun s x w hw => hz.isProductRegion.productPath_apply s hw⟩
  · exact hz.isProductRegion.isAlmostComplexPath_productPath hX
      (fun w s hs ζ => hn.endAt_cutPath_mul_self hf w hs ζ)
      (hn.contDiffOn_coefficients_cutPath hreg.1.1 hZ f.contDiff hf) hK inter_subset_left
      fun x hx hxK s hs => endAt_cutPath_of_notMem hfδ hi' hs hxK hx
  · refine lt_of_lt_of_eq ?_ (potentialKahlerForm_apply hΨ x v _)
    by_cases hx : x ∈ K
    · exact htam s hs x hx v hv
    · exact lt_of_lt_of_eq ((hi x).pos v hv) (congrArg (fun T : (Fin d → ℂ) →L[ℝ] Fin d → ℂ =>
        potentialKahlerForm ι Ψ x v (T v)) (hoffK x hx s hs)).symm

end SeidelSmith
