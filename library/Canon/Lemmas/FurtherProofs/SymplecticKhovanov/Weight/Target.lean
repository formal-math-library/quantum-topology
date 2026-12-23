/-
The manifold in which the strips with poles are honest strips.
-/
import Canon.Lemmas.Manifold.ConnectedSum.Interior
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.OpenGluingDesc
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.DiscsInSubmanifold
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.ComplexStructure
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.ComplexExtension
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleFibre

/-!
# The target of the strips with poles

A fibre of the slice is extended by the points at which the lower left entry is infinite.  A map
into the fibre whose second row has a simple pole then is a map into the extension which meets the
hypersurface of the new points once.

## Main definitions

* `SymplecticKhovanov.IsPoleTarget ι κ j i`: the manifold `X` extends a fibre by this hypersurface.

## Main results

* `SymplecticKhovanov.exists_isPoleTarget`: every fibre has such an extension.
* `SymplecticKhovanov.IsPoleTarget.isAlmostComplexPath_complexStructurePath`: its complex structure
  is smooth.
-/

open Set EmbeddedKahler HeegaardFloer FurtherProofs.SeidelSmith
open scoped Manifold ContDiff Polynomial

noncomputable section

universe u v

namespace SymplecticKhovanov

variable {n : ℕ} {M N : Type*} [TopologicalSpace M] [ChartedSpace (Fin (2 * n) → ℂ) M]
  [TopologicalSpace N] [ChartedSpace (Fin (2 * n) → ℂ) N]

/-- The points of the fibre `M` with a lower left entry of degree `n - 1` are glued to their
coordinates near the poles. -/
structure IsPoleGluing (ι : M → Slice n) (κ : N → Slice n) (D : Manifold.OpenGluing M N) :
    Prop where
  isSmooth : D.IsSmooth 𝓘(ℝ, Fin (2 * n) → ℂ) ∞
  mem_left_iff : ∀ x, x ∈ D.U ↔ (blockPolynomial (ι x) 1 0).coeff (n - 1) ≠ 0
  mem_right_iff : ∀ z, z ∈ D.V ↔ poleFunction n (κ z) ≠ 0
  apply_eq : ∀ z ∈ D.V, ι (D.τ z) = poleMap (κ z)

/-- The derivative of a map which is `poleMap` in the coordinates. -/
theorem differentialAt_comp_mfderiv [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ M]
    [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ N] (hn : n ≠ 0) {ι : M → Slice n} {κ : N → Slice n}
    (hι : IsKahlerEmbedding (d := 2 * n) ι) (hκ : IsKahlerEmbedding (d := 2 * n) κ) {τ : N → M}
    {z : N} (hz : poleFunction n (κ z) ≠ 0)
    (hτ : MDifferentiableAt 𝓘(ℝ, Fin (2 * n) → ℂ) 𝓘(ℝ, Fin (2 * n) → ℂ) τ z)
    (h : ∀ᶠ z' in nhds z, ι (τ z') = poleMap (κ z')) (v : Fin (2 * n) → ℂ) :
    differentialAt (d := 2 * n) ι (τ z)
      (mfderiv 𝓘(ℝ, Fin (2 * n) → ℂ) 𝓘(ℝ, Fin (2 * n) → ℂ) τ z v) =
        fderiv ℂ poleMap (κ z) (differentialAt (d := 2 * n) κ z v) := by
  have h1 := (hι.1.contMDiff.mdifferentiableAt (by simp) (x := τ z)).hasMFDerivAt.comp z
    hτ.hasMFDerivAt
  have h2 := ((((contDiffAt_poleMap hn hz).differentiableAt
    (by simp)).hasFDerivAt.restrictScalars ℝ).hasMFDerivAt.comp z
      (hκ.1.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt).congr_of_eventuallyEq h
  exact congrArg (fun L => L v) (hasMFDerivAt_unique h1 h2)

/-- The gluing data exist. -/
theorem exists_isPoleGluing [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ M]
    [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ N]
    (hn : n ≠ 0) {ι : M → Slice n} {κ : N → Slice n} (hι : IsKahlerEmbedding (d := 2 * n) ι)
    (hκ : IsKahlerEmbedding (d := 2 * n) κ) {μ : Fin (2 * n) → ℂ} (hY : range ι = fibre n μ)
    (hZ : range κ = poleSet n (fibrePolynomial μ)) : ∃ D, IsPoleGluing ι κ D := by
  have hmem : ∀ z, poleFunction n (κ z) ≠ 0 → poleMap (κ z) ∈ range ι := fun z hz => by
    rw [hY, poleMap_mem_fibre_iff hn hz, ← hZ]
    exact mem_range_self z
  obtain ⟨z₀, hz₀⟩ : ∃ z, poleFunction n (κ z) = 1 := by
    obtain ⟨z, hz, hz'⟩ := exists_mem_poleSet hn μ 1
    obtain ⟨z, rfl⟩ : z ∈ range κ := hZ ▸ hz
    exact ⟨z, hz'⟩
  have : Nonempty N := ⟨z₀⟩
  have : Nonempty M := let ⟨x, _⟩ := hmem z₀ (hz₀ ▸ one_ne_zero); ⟨x⟩
  let τ : N → M := fun z => Function.invFun ι (poleMap (κ z))
  have hτ : ∀ z, poleFunction n (κ z) ≠ 0 → ι (τ z) = poleMap (κ z) := fun z hz =>
    Function.invFun_eq (hmem z hz)
  let V : TopologicalSpace.Opens N := ⟨{z | poleFunction n (κ z) ≠ 0}, isOpen_ne_fun
    ((LinearMap.toContinuousLinearMap (poleFunction n)).continuous.comp
      hκ.1.isEmbedding.continuous) continuous_const⟩
  have hev : ∀ z ∈ V, ∀ᶠ z' in nhds z, ι (τ z') = poleMap (κ z') := fun z hz =>
    Filter.eventually_of_mem (V.isOpen.mem_nhds hz) hτ
  have hmap : ∀ z ∈ V, ContMDiffAt 𝓘(ℝ, Fin (2 * n) → ℂ) 𝓘(ℝ, Slice n) ∞ (fun z => ι (τ z)) z :=
    fun z hz => ((((contDiffAt_poleMap hn hz).restrict_scalars ℝ).of_le
      (by exact_mod_cast le_top)).contMDiffAt.comp z (hκ.1.contMDiff z)).congr_of_eventuallyEq
        (hev z hz)
  have hsm : ∀ z ∈ V, ContMDiffAt 𝓘(ℝ, Fin (2 * n) → ℂ) 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ τ z :=
    fun z hz => (ContMDiffAt.iff_comp_isImmersionAt (hι.1.isImmersion.isImmersionAt _)).2
      ⟨hι.1.isEmbedding.continuousAt_iff.2 (hmap z hz).continuousAt, hmap z hz⟩
  have hloc : ∀ z ∈ V, IsLocalDiffeomorphAt 𝓘(ℝ, Fin (2 * n) → ℂ) 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ τ z := by
    intro z hz
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Filter.eventually_of_mem (V.isOpen.mem_nhds hz) hsm) ?_
    have h := differentialAt_comp_mfderiv hn hι hκ hz ((hsm z hz).mdifferentiableAt (by simp))
      (hev z hz)
    let L : (Fin (2 * n) → ℂ) →L[ℝ] (Fin (2 * n) → ℂ) :=
      mfderiv 𝓘(ℝ, Fin (2 * n) → ℂ) 𝓘(ℝ, Fin (2 * n) → ℂ) τ z
    have hinj : Function.Injective L := fun v w hvw =>
      (hκ.1.isImmersion.isImmersionAt z).mfderiv_injective (by simp)
        (injective_fderiv_poleMap hn hz ((h v).symm.trans
          ((congrArg (differentialAt (d := 2 * n) ι (τ z)) hvw).trans (h w))))
    exact ⟨hinj, LinearMap.injective_iff_surjective (f := L.toLinearMap) |>.1 hinj⟩
  obtain ⟨D, hU, hV, hD, hs⟩ := Manifold.OpenGluing.exists_of_isLocalDiffeomorphAt V τ
    (fun z hz w hw h => hκ.1.isEmbedding.injective (injOn_poleMap hn hz hw (by
      rw [← hτ z hz, ← hτ w hw, h]))) hloc
  refine ⟨D.swap, ⟨hs.2, hs.1⟩, fun x => ?_, fun z => by
    change z ∈ D.U ↔ _
    rw [hU]
    rfl, fun z hz => by
    change ι (D.σ z) = _
    rw [hD]
    exact hτ z (hU ▸ hz : z ∈ V)⟩
  change x ∈ (D.V : Set M) ↔ _
  rw [hV]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [hτ z hz, coeff_blockPolynomial_poleMap hn]
    exact inv_ne_zero hz
  · intro hx
    obtain ⟨z, hz', hz, hzx⟩ := exists_mem_poleSet_eq hn (hY ▸ mem_range_self x) hx
    obtain ⟨z, rfl⟩ := hZ ▸ hz'
    exact ⟨z, hz, hι.1.isEmbedding.injective ((hτ z hz).trans hzx)⟩
/-- The manifold `X` extends the fibre `M` by the hypersurface of the points near which the second
row has a pole: it is covered by `M` and the manifold `N` of the coordinates near the poles. -/
structure IsPoleTarget {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (2 * n) → ℂ) X]
    (ι : M → Slice n) (κ : N → Slice n) (j : M → X) (i : N → X) : Prop where
  isChartExtension : Manifold.IsChartExtension (Fin (2 * n) → ℂ) j
  isLocalDiffeomorph : IsLocalDiffeomorph 𝓘(ℝ, Fin (2 * n) → ℂ) 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ i
  injective : Function.Injective i
  intertwinesPaths :
    SeidelSmith.IntertwinesPaths i (complexStructurePath (d := 2 * n) N)
      (complexStructurePath (d := 2 * n) X)
  apply_eq_iff : ∀ x z, j x = i z ↔ poleFunction n (κ z) ≠ 0 ∧ ι x = poleMap (κ z)
  range_union_range : range j ∪ range i = univ

/-- The points of the fibre with a lower left entry of degree `n - 1` have coordinates near the
poles. -/
theorem IsPoleTarget.exists_apply_eq {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin (2 * n) → ℂ) X] {ι : M → Slice n} {κ : N → Slice n} {j : M → X} {i : N → X}
    (h : IsPoleTarget ι κ j i) (hn : n ≠ 0) {μ : Fin (2 * n) → ℂ} (hY : range ι = fibre n μ)
    (hZ : range κ = poleSet n (fibrePolynomial μ)) {x : M}
    (hx : (blockPolynomial (ι x) 1 0).coeff (n - 1) ≠ 0) : ∃ z, j x = i z := by
  obtain ⟨z, hz', hz, hzx⟩ := exists_mem_poleSet_eq hn (hY ▸ mem_range_self x) hx
  obtain ⟨z, rfl⟩ := hZ ▸ hz'
  exact ⟨z, (h.apply_eq_iff x z).2 ⟨hz, hzx.symm⟩⟩

namespace IsPoleTarget

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (2 * n) → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ M]
  [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ N] {ι : M → Slice n} {κ : N → Slice n} {j : M → X}
  {i : N → X} (h : IsPoleTarget ι κ j i)

include h

/-- The complex structure of the target is smooth. -/
theorem isAlmostComplexPath_complexStructurePath (hι : IsKahlerEmbedding (d := 2 * n) ι)
    (hκ : IsKahlerEmbedding (d := 2 * n) κ) :
    IsAlmostComplexPath 𝓘(ℝ, Fin (2 * n) → ℂ) (complexStructurePath X) := by
  have hj := h.isChartExtension
  refine SeidelSmith.isAlmostComplexPath_complexStructurePath_of_contDiffAt fun x₀ s y hy => ?_
  obtain hq | hq : (extChartAt 𝓘(ℝ, Fin (2 * n) → ℂ) x₀).symm y ∈ range j ∪ range i :=
    h.range_union_range ▸ mem_univ _
  · have h1 : Function.extend j ι 0 ∘ j = ι :=
      funext fun x => hj.isOpenEmbedding.injective.extend_apply ι 0 x
    have h2 : ∀ x, ContMDiffAt 𝓘(ℝ, Fin (2 * n) → ℂ) 𝓘(ℝ, Slice n) ∞ (Function.extend j ι 0)
      (j x) :=
      fun x => hj.contMDiffAt_of_comp (by rw [h1]; exact hι.1.contMDiff x)
    have h3 : ∀ x, differentialAt (d := 2 * n) (Function.extend j ι 0) (j x) = differentialAt ι x :=
      fun x => (hj.mfderiv_comp ((h2 x).mdifferentiableAt (by simp))).symm.trans (by rw [h1]; rfl)
    refine SeidelSmith.contDiffAt_coefficients_complexStructurePath x₀ s hy
      (g := Function.extend j ι 0) ?_ ?_
    · filter_upwards [hj.isOpenEmbedding.isOpen_range.mem_nhds hq]
      rintro _ ⟨x, rfl⟩
      exact ⟨h2 x, fun v => by rw [h3]; exact hι.2.2 x v⟩
    · obtain ⟨x, hx⟩ := hq
      rw [← hx, h3]
      exact (hι.1.isImmersion.isImmersionAt x).mfderiv_injective (by simp)
  · have h1 : Function.extend i κ 0 ∘ i = κ := funext fun z => h.injective.extend_apply κ 0 z
    have h2 : ∀ z, ContMDiffAt 𝓘(ℝ, Fin (2 * n) → ℂ) 𝓘(ℝ, Slice n) ∞ (Function.extend i κ 0)
      (i z) :=
      fun z => (h.isLocalDiffeomorph z).contMDiffAt_comp_iff.1 (by rw [h1]; exact hκ.1.contMDiff z)
    let e : ∀ z, (Fin (2 * n) → ℂ) ≃L[ℝ] (Fin (2 * n) → ℂ) := fun z =>
      (h.isLocalDiffeomorph z).mfderivToContinuousLinearEquiv (by simp)
    have h3 : ∀ z v, differentialAt (d := 2 * n) (Function.extend i κ 0) (i z) (e z v) =
        differentialAt κ z v := fun z v => by
      have h4 := mfderiv_comp z ((h2 z).mdifferentiableAt (by simp))
        ((h.isLocalDiffeomorph z).mdifferentiableAt (by simp))
      rw [h1] at h4
      exact (congrArg (fun L => L v) h4).symm
    have h4 : ∀ z v, e z (Complex.I • v) = Complex.I • e z v := h.intertwinesPaths 0 (by simp)
    refine SeidelSmith.contDiffAt_coefficients_complexStructurePath x₀ s hy
      (g := Function.extend i κ 0) ?_ ?_
    · filter_upwards [h.isLocalDiffeomorph.isOpen_range.mem_nhds hq]
      rintro _ ⟨z, rfl⟩
      refine ⟨h2 z, fun v => ?_⟩
      obtain ⟨v, rfl⟩ := (e z).surjective v
      rw [← h4, h3, h3]
      exact hκ.2.2 z v
    · obtain ⟨z, hz⟩ := hq
      rw [← hz]
      intro v w hvw
      obtain ⟨v, rfl⟩ := (e z).surjective v
      obtain ⟨w, rfl⟩ := (e z).surjective w
      rw [h3, h3] at hvw
      rw [(hκ.1.isImmersion.isImmersionAt z).mfderiv_injective (by simp) hvw]

end IsPoleTarget

section Extension

variable {ι : M → Slice n} {κ : N → Slice n} {D : Manifold.OpenGluing M N}

theorem IsPoleGluing.extend_eq_iff (h : IsPoleGluing ι κ D) (hι : Function.Injective ι) (x : M)
    (z : N) :
    D.extend x = D.extendRight z ↔ poleFunction n (κ z) ≠ 0 ∧ ι x = poleMap (κ z) := by
  refine D.inl_eq_inr_iff.trans ⟨?_, fun hx => ?_⟩
  · rintro ⟨hx, rfl⟩
    have hz := D.σ_mem x hx
    exact ⟨(h.mem_right_iff _).1 hz, by rw [← h.apply_eq _ hz, D.τ_σ x hx]⟩
  · have hz := (h.mem_right_iff z).2 hx.1
    obtain rfl : D.τ z = x := hι ((h.apply_eq z hz).trans hx.2.symm)
    exact ⟨D.τ_mem z hz, D.σ_τ z hz⟩

theorem IsPoleGluing.t2Space [T2Space M] [T2Space N] (hn : n ≠ 0) (h : IsPoleGluing ι κ D)
    (hι : Continuous ι) (hκ : Continuous κ) : T2Space D.Extension := by
  refine D.t2Space fun x z hx hz => ?_
  have hc : Continuous fun y : Slice n => ‖poleFunction n y‖ :=
    (LinearMap.toContinuousLinearMap (poleFunction n)).continuous.norm
  have h1 : ∀ y : Slice n, (blockPolynomial y 1 0).coeff (n - 1) = -poleFunction n y := fun y => by
    rw [blockPolynomial, Matrix.sub_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply_ne _ one_ne_zero, zero_sub, Polynomial.coeff_neg, poleFunction_apply]
  have hx' : ‖poleFunction n (ι x)‖ = 0 := by
    rwa [h.mem_left_iff, not_not, h1, neg_eq_zero, ← norm_eq_zero] at hx
  have hz' : ‖poleFunction n (κ z)‖ = 0 := by
    rwa [h.mem_right_iff, not_not, ← norm_eq_zero] at hz
  refine ⟨{x | ‖poleFunction n (ι x)‖ < 1}, {z | ‖poleFunction n (κ z)‖ < 1},
    isOpen_lt (hc.comp hι) continuous_const, isOpen_lt (hc.comp hκ) continuous_const, 
    hx'.trans_lt one_pos, hz'.trans_lt one_pos, fun y hy hyU hy' => ?_⟩
  have h2 := D.σ_mem y hyU
  have h3 := coeff_blockPolynomial_poleMap hn (κ (D.σ y))
  rw [← h.apply_eq _ h2, D.τ_σ y hyU, h1] at h3
  have h4 := congrArg norm h3
  rw [norm_neg, norm_inv] at h4
  exact hy.not_gt (h4 ▸ (one_lt_inv₀ (norm_pos_iff.2 ((h.mem_right_iff _).1 h2))).2 hy')

/-- The inclusion of the coordinates near the poles is complex linear. -/
theorem IsPoleGluing.intertwinesPaths [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ M]
    [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ N] (hn : n ≠ 0) (h : IsPoleGluing ι κ D)
    (hι : IsKahlerEmbedding (d := 2 * n) ι) (hκ : IsKahlerEmbedding (d := 2 * n) κ) :
    SeidelSmith.IntertwinesPaths D.extendRight (complexStructurePath (d := 2 * n) N)
      (complexStructurePath (d := 2 * n) D.Extension) := by
  intro s _ z v
  by_cases hz : z ∈ D.V
  · have hτ : MDifferentiableAt 𝓘(ℝ, Fin (2 * n) → ℂ) 𝓘(ℝ, Fin (2 * n) → ℂ) D.τ z :=
      (h.isSmooth.2 z hz).mdifferentiableAt (by simp)
    let T : (Fin (2 * n) → ℂ) →L[ℝ] (Fin (2 * n) → ℂ) :=
      mfderiv 𝓘(ℝ, Fin (2 * n) → ℂ) 𝓘(ℝ, Fin (2 * n) → ℂ) D.τ z
    have h1 : mfderiv 𝓘(ℝ, Fin (2 * n) → ℂ) 𝓘(ℝ, Fin (2 * n) → ℂ) D.extendRight z = T :=
      (((D.isChartExtension.hasMFDerivAt (D.τ z)).comp z hτ.hasMFDerivAt).congr_of_eventuallyEq
        ((D.inl_τ_eventuallyEq hz).mono fun _ h => h.symm)).mfderiv
    have hz' := (h.mem_right_iff z).1 hz
    have h2 := differentialAt_comp_mfderiv hn hι hκ hz' hτ
      (Filter.eventually_of_mem (D.V.isOpen.mem_nhds hz) h.apply_eq)
    rw [h1]
    refine (hι.1.isImmersion.isImmersionAt (D.τ z)).mfderiv_injective (by simp) ?_
    refine (h2 _).trans (Eq.trans ?_ (hι.2.2 (D.τ z) (T v)).symm)
    refine (congrArg (fderiv ℂ poleMap (κ z)) (hκ.2.2 z v)).trans ?_
    rw [map_smul]
    exact congrArg (fun w => Complex.I • w) (h2 v).symm
  · rw [D.hasMFDerivAt_extendRight hz |>.mfderiv]
    rfl

/-- The extension of the fibre is a target. -/
theorem IsPoleGluing.isPoleTarget [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ M]
    [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ N] (hn : n ≠ 0) (h : IsPoleGluing ι κ D)
    (hι : IsKahlerEmbedding (d := 2 * n) ι) (hκ : IsKahlerEmbedding (d := 2 * n) κ) :
    IsPoleTarget ι κ D.extend D.extendRight where
  isChartExtension := D.isChartExtension
  isLocalDiffeomorph := Manifold.OpenGluing.isLocalDiffeomorph_extendRight h.isSmooth
  injective := D.isOpenEmbedding_extendRight.injective
  intertwinesPaths := h.intertwinesPaths hn hι hκ
  apply_eq_iff := h.extend_eq_iff hι.1.isEmbedding.injective
  range_union_range := eq_univ_of_forall fun _ => or_iff_not_imp_left.2 fun hq =>
    let ⟨z, _, hz⟩ := D.exists_extendRight_eq hq; ⟨z, hz⟩

end Extension

/-- **Every fibre has a target** for strips with poles. -/
theorem exists_isPoleTarget {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (Fin (2 * n) → ℂ) M] [ChartedSpace (Fin (2 * n) → ℂ) N]
    [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ M] [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ N]
    [IsManifold 𝓘(ℂ, Fin (2 * n) → ℂ) ω M] [IsManifold 𝓘(ℂ, Fin (2 * n) → ℂ) ω N]
    (hn : n ≠ 0) {ι : M → Slice n} {κ : N → Slice n} (hι : IsKahlerEmbedding (d := 2 * n) ι)
    (hκ : IsKahlerEmbedding (d := 2 * n) κ) {μ : Fin (2 * n) → ℂ} (hY : range ι = fibre n μ)
    (hZ : range κ = poleSet n (fibrePolynomial μ)) :
    ∃ (X : Type max u v) (_ : TopologicalSpace X) (_ : ChartedSpace (Fin (2 * n) → ℂ) X)
      (_ : IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ X) (_ : IsManifold 𝓘(ℂ, Fin (2 * n) → ℂ) ω X)
      (_ : T2Space X) (_ : SecondCountableTopology X) (j : M → X) (i : N → X),
      IsPoleTarget ι κ j i := by
  obtain ⟨D, hD⟩ := exists_isPoleGluing hn hι hκ hY hZ
  have := hι.1.isEmbedding.t2Space
  have := hκ.1.isEmbedding.t2Space
  have := hι.1.isEmbedding.secondCountableTopology
  have := hκ.1.isEmbedding.secondCountableTopology
  exact ⟨D.Extension, inferInstance, inferInstance, D.isManifold_extension hD.isSmooth,
    D.isManifold_complex_extension hD.isSmooth (hD.intertwinesPaths hn hι hκ),
    hD.t2Space hn hι.1.isEmbedding.continuous hκ.1.isEmbedding.continuous,
    D.secondCountableTopology, D.extend, D.extendRight, hD.isPoleTarget hn hι hκ⟩

end SymplecticKhovanov
