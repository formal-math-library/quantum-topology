/-
Paths that are products on split tuples.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.GoodNecks.SplitCoefficients

/-!
# Limits of products

At a split tuple let a path be the product of an endomorphism with `i`.  In a chart its coefficients
are the product of those of the endomorphism with `i`, conjugated by the derivative of the split
coordinates.  So paths that are products of other paths with `i` converge when these paths do.

## Main definitions

* `FurtherProofs.FloerNaturality.IsScaledProduct`: the path is the product of a scaled path with
  `i`.

## Main results

* `FurtherProofs.FloerNaturality.coefficients_of_product`: the coefficients.
* `FurtherProofs.FloerNaturality.tendsto_of_isScaledProduct`: the limits.
-/

open Set Filter SymmetricProductSpace HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis
  FloerAnalysis.Stab FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}
  (f : OpenPartialHomeomorph S S') {W : Set S'} (hW : IsOpen W) (hd : Disjoint f.target W)
  (hf : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f f.source) (hf' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f.symm f.target)

include hf hf' in
/-- **The coefficients of a product.** -/
theorem coefficients_of_product
    {R : EndomorphismPath 𝓘(ℝ, Fin (d + 1) → ℂ) (SymmetricProductSpace S' (d + 1))} {s : ℝ}
    {x₀ : SymmetricProductSpace S' (d + 1)} {x₁ : SymmetricProductSpace S d} {e₁ : S'}
    {y : Fin (d + 1) → ℂ} (hy : y ∈ splitDomain f hW hd x₀ x₁ e₁)
    {p : SymmetricProductSpace S d × S'}
    (hp : (splitChart f hW hd).symm ((extChartAt 𝓘(ℝ, Fin (d + 1) → ℂ) x₀).symm y) = p)
    {B B' : (Fin d → ℂ) →L[ℝ] Fin d → ℂ}
    (hR : ∀ (ξ : Fin d → ℂ) (τ : ℂ), R s (splitChart f hW hd p) (splitDeriv f hW hd p (ξ, τ)) =
      splitDeriv f hW hd p (B ξ, Complex.I * τ))
    (hB : ∀ ξ : Fin d → ℂ, (show Fin d → ℂ from mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
      (extChartAt 𝓘(ℝ, Fin d → ℂ) x₁) p.1 (B ξ)) = B' (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
        (extChartAt 𝓘(ℝ, Fin d → ℂ) x₁) p.1 ξ)) :
    coefficients R x₀ (s, y) = (fderiv ℝ (splitCoordinates f hW hd x₀ x₁ e₁) y).inverse.comp
      ((prodMulI B').comp (fderiv ℝ (splitCoordinates f hW hd x₀ x₁ e₁) y)) := by
  have hsrc : p ∈ (splitChart (d := d) f hW hd).source :=
    hp ▸ (splitChart f hW hd).map_target hy.2.1
  have hΦ : splitChart f hW hd p = (extChartAt 𝓘(ℝ, Fin (d + 1) → ℂ) x₀).symm y := by
    rw [← hp, (splitChart f hW hd).right_inv hy.2.1]
  have key : ∀ z : SymmetricProductSpace S' (d + 1), splitChart f hW hd p = z →
      ∀ u : Fin (d + 1) → ℂ, splitDerivInv f hW hd z (R s z u) =
        (B (splitDerivInv f hW hd z u).1, Complex.I * (splitDerivInv f hW hd z u).2) := by
    rintro _ rfl u
    obtain ⟨h1, h2⟩ := splitDeriv_inverse f hW hd hf hf' hsrc
    exact (congrArg (fun w => splitDerivInv f hW hd (splitChart f hW hd p)
      (R s (splitChart f hW hd p) w)) (h2 u).symm).trans
        ((congrArg (splitDerivInv f hW hd (splitChart f hW hd p)) (hR _ _)).trans (h1 _))
  have he : p.2 ∈ (chartAt ℂ e₁).source := hp ▸ hy.2.2.2
  refine ContinuousLinearMap.ext fun v => ((isInvertible_fderiv_splitCoordinates f hW hd hf hf'
    hy).inverse_apply_eq.2 ?_).symm
  refine Eq.symm ((fderiv_splitCoordinates f hW hd hf hf' hy hp _ ((congrArg _
    (PathSpace.mfderiv_chart_symm_apply x₀ hy.1 _)).trans (key _ hΦ _))).trans
      ((Prod.ext (hB _) ?_).trans
        (congrArg (prodMulI B') (fderiv_splitCoordinates f hW hd hf hf' hy hp v rfl)).symm))
  exact Scaling.mfderiv_chart_smul_I he _

section Limit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {N : Set E}
  {T : E → E →L[ℝ] (Fin d → ℂ) × ℂ} {r : E → ℝ}

/-- The points and endomorphisms at which scaling towards a moving structure is smooth. -/
def blendRegion (N : Set E) (r : E → ℝ) :
    Set (E × (((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)))) :=
  N ×ˢ univ ∩ {w | IsUnit (blendDiff (1 - r w.1) w.2.1 w.2.1 w.2.2 w.2.1 + (w.2.1 + w.2.1))}

/-- The product of an endomorphism, scaled towards another one, with `i`, conjugated by a linear
map. -/
def conjugateBlend (T : E → E →L[ℝ] (Fin d → ℂ) × ℂ) (r : E → ℝ)
    (w : E × (((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)))) : E →L[ℝ] E :=
  (T w.1).inverse.comp ((prodMulI (blendStructure (1 - r w.1) w.2.1 w.2.1 w.2.2 w.2.1 w.2.1)).comp
    (T w.1))

omit [CompleteSpace E] in
/-- The difference from the moving structure is smooth. -/
private theorem contDiffOn_blendDiff (hr : ContDiffOn ℝ ∞ r N) : ContDiffOn ℝ ∞
    (fun w : E × (((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))) =>
      blendDiff (1 - r w.1) w.2.1 w.2.1 w.2.2 w.2.1) (N ×ˢ univ) := by
  have h1 : ContDiffOn ℝ ∞ (fun w : E × (((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) ×
      ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))) => r w.1) (N ×ˢ univ) :=
    hr.comp contDiffOn_fst fun w hw => hw.1
  exact ((contDiffOn_const.sub (contDiffOn_const.sub h1)).smul
    (contDiff_snd.fst.sub contDiff_snd.fst).contDiffOn).add ((contDiffOn_const.sub h1).smul
      (contDiff_snd.snd.sub contDiff_snd.fst).contDiffOn)

omit [CompleteSpace E] in
/-- Scaling towards a moving structure is smooth on an open set. -/
theorem isOpen_blendRegion (hN : IsOpen N) (hr : ContDiffOn ℝ ∞ r N) :
    IsOpen (blendRegion (d := d) N r) :=
  ((contDiffOn_blendDiff hr).add (contDiff_snd.fst.add contDiff_snd.fst).contDiffOn).continuousOn
    |>.isOpen_inter_preimage (hN.prod isOpen_univ) Units.isOpen

/-- A product with `i`, conjugated by a linear map, is smooth. -/
private theorem contDiffOn_conjugate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {O : Set F} {T : F → E →L[ℝ] (Fin d → ℂ) × ℂ} (hT : ContDiffOn ℝ ∞ T O)
    (hT' : ∀ y ∈ O, (T y).IsInvertible) {B : F → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hB : ContDiffOn ℝ ∞ B O) :
    ContDiffOn ℝ ∞ (fun w => (T w).inverse.comp ((prodMulI (B w)).comp (T w))) O := by
  have h2 : ContDiffOn ℝ ∞ (fun w => (T w).inverse) O := fun w hw =>
    ContDiffAt.comp_contDiffWithinAt (g := ContinuousLinearMap.inverse) w
      (hT' w hw).contDiffAt_map_inverse (hT w hw)
  have h4 := (ContinuousLinearMap.prodMapL ℝ (Fin d → ℂ) (Fin d → ℂ) ℂ ℂ).contDiff.comp_contDiffOn
    (hB.prodMk (contDiffOn_const (c := Scaling.mulI ℂ)))
  exact h2.clm_comp (h4.clm_comp hT)

/-- The conjugate product is smooth. -/
theorem contDiffOn_conjugateBlend (hT : ContDiffOn ℝ ∞ T N) (hT' : ∀ y ∈ N, (T y).IsInvertible)
    (hr : ContDiffOn ℝ ∞ r N) :
    ContDiffOn ℝ ∞ (conjugateBlend T r) (blendRegion (d := d) N r) := by
  have h1 : ContDiffOn ℝ ∞ (fun w : E × (((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) ×
      ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))) => (blendDiff (1 - r w.1) w.2.1 w.2.1 w.2.2 w.2.1, w.2.1))
      (blendRegion N r) := ((contDiffOn_blendDiff hr).mono inter_subset_left).prodMk
    contDiff_snd.fst.contDiffOn
  have h2 := (contDiffOn_deformStructure (A := (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))).comp h1
    fun w hw => hw.2
  have h3 : ContDiffOn ℝ ∞ (fun w : E × (((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) ×
      ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))) => T w.1) (blendRegion N r) :=
    hT.comp contDiffOn_fst fun w hw => hw.1.1
  exact contDiffOn_conjugate h3 (fun w hw => hT' w.1 hw.1.1) h2

end Limit

variable {f hW hd}

/-- At the split tuples in `u` the path `R` is the product with `i` of the path `M`, scaled by `ρ`
towards the path `K`. -/
structure IsScaledProduct (f : OpenPartialHomeomorph S S') (hW : IsOpen W)
    (hd : Disjoint f.target W) (ρ : S' → ℝ) (u : Set (SymmetricProductSpace S' (d + 1)))
    (M K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
    (R : EndomorphismPath 𝓘(ℝ, Fin (d + 1) → ℂ) (SymmetricProductSpace S' (d + 1))) : Prop where
  /-- The path can be scaled. -/
  isUnit : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ (splitChart f hW hd).source, splitChart f hW hd p ∈ u →
    IsUnit (endAt (blendSum (1 - ρ p.2) M M K M M) s p.1)
  /-- The product. -/
  apply_eq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ (splitChart f hW hd).source, splitChart f hW hd p ∈ u →
    ∀ (ξ : Fin d → ℂ) (τ : ℂ), R s (splitChart f hW hd p) (splitDeriv f hW hd p (ξ, τ)) =
      splitDeriv f hW hd p (blendPath (1 - ρ p.2) M M K M M s p.1 ξ, Complex.I * τ)

include hf hf' in
/-- The coefficients of products converge. -/
theorem isSmoothLimit_of_isScaledProduct {ι : Type*} {l : Filter ι}
    {M K : ι → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {M₀ K₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hM : ∀ x₁, IsSmoothLimit l (PathSpace.chartDomain (Fin d → ℂ) x₁)
      (fun i => coefficients (M i) x₁) (coefficients M₀ x₁))
    (hK : ∀ x₁, IsSmoothLimit l (PathSpace.chartDomain (Fin d → ℂ) x₁)
      (fun i => coefficients (K i) x₁) (coefficients K₀ x₁))
    {ρ : S' → ℝ} (hρ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ρ)
    {u : Set (SymmetricProductSpace S' (d + 1))} (hu : IsOpen u)
    {R : ι → EndomorphismPath 𝓘(ℝ, Fin (d + 1) → ℂ) (SymmetricProductSpace S' (d + 1))}
    {R₀ : EndomorphismPath 𝓘(ℝ, Fin (d + 1) → ℂ) (SymmetricProductSpace S' (d + 1))}
    (hR : ∀ i, IsScaledProduct f hW hd ρ u (M i) (K i) (R i))
    (hR₀ : IsScaledProduct f hW hd ρ u M₀ K₀ R₀) (x₀ : SymmetricProductSpace S' (d + 1))
    {q : ℝ × (Fin (d + 1) → ℂ)} (hq : q ∈ PathSpace.chartDomain (Fin (d + 1) → ℂ) x₀)
    (hqu : (extChartAt 𝓘(ℝ, Fin (d + 1) → ℂ) x₀).symm q.2 ∈ u)
    (hqt : (extChartAt 𝓘(ℝ, Fin (d + 1) → ℂ) x₀).symm q.2 ∈ (splitChart f hW hd).target) :
    ∃ O, IsOpen O ∧ q ∈ O ∧ IsSmoothLimit l (PathSpace.chartDomain (Fin (d + 1) → ℂ) x₀ ∩ O)
      (fun i => coefficients (R i) x₀) (coefficients R₀ x₀) := by
  set φ := extChartAt 𝓘(ℝ, Fin (d + 1) → ℂ) x₀ with hφ
  set Φ := splitChart (d := d) f hW hd with hΦ
  set p₀ := Φ.symm (φ.symm q.2) with hp₀
  set N := splitDomain f hW hd x₀ p₀.1 p₀.2 ∩ (φ.target ∩ φ.symm ⁻¹' u) with hNdef
  set m := splitCoordinates f hW hd x₀ p₀.1 p₀.2 with hmdef
  have hNs : N ⊆ splitDomain f hW hd x₀ p₀.1 p₀.2 := inter_subset_left
  have hN : IsOpen N := (isOpen_splitDomain f hW hd x₀ p₀.1 p₀.2).inter
    ((continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀) hu)
  have hm : ContDiffOn ℝ ∞ m N := (contDiffOn_splitCoordinates f hW hd hf hf' x₀ _ _).mono hNs
  have hm' : ContDiffOn ℝ ∞ (fderiv ℝ m) N := hm.fderiv_of_isOpen hN (by simp)
  let r : (Fin (d + 1) → ℂ) → ℝ := fun y => ρ (Φ.symm (φ.symm y)).2
  have hr : ContDiffOn ℝ ∞ r N := (contMDiffOn_iff_contDiffOn.1 (hρ.comp_contMDiffOn
    (contMDiff_snd.comp_contMDiffOn
      (contMDiffOn_splitChart_symm_comp f hW hd hf hf' x₀ p₀.1 p₀.2)))).mono hNs
  have hinv : ∀ y ∈ N, (fderiv ℝ m y).IsInvertible := fun y hy =>
    isInvertible_fderiv_splitCoordinates f hW hd hf hf' (hNs hy)
  have hG := contDiffOn_conjugateBlend hm' hinv hr
  have hval : ∀ M K R, IsScaledProduct f hW hd ρ u M K R → ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ N,
      (y, coefficients M p₀.1 (s, (m y).1), coefficients K p₀.1 (s, (m y).1)) ∈ blendRegion N r ∧
        coefficients R x₀ (s, y) = conjugateBlend (fderiv ℝ m) r
          (y, coefficients M p₀.1 (s, (m y).1), coefficients K p₀.1 (s, (m y).1)) := by
    intro M K R h s hs y hy
    set p := Φ.symm (φ.symm y) with hp
    have hyt : φ.symm y ∈ Φ.target := (hNs hy).2.1
    have hsrc : p ∈ Φ.source := Φ.map_target hyt
    have hpu : Φ p ∈ u := by
      rw [hp, Φ.right_inv hyt]
      exact hy.2.2
    have hx : p.1 ∈ (chartAt (Fin d → ℂ) p₀.1).source := (hNs hy).2.2.1
    have hx' : p.1 ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) p₀.1).source := by rwa [extChartAt_source]
    have hmy : (m y).1 = extChartAt 𝓘(ℝ, Fin d → ℂ) p₀.1 p.1 := rfl
    have hmt : (s, (m y).1).2 ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) p₀.1).target :=
      (extChartAt 𝓘(ℝ, Fin d → ℂ) p₀.1).map_source hx'
    refine ⟨⟨⟨hy, mem_univ _⟩, ?_⟩, ?_⟩
    · have h1 := (isUnit_coefficients (N := blendSum (1 - r y) M M K M M) hmt).2 (by
        rw [hmy, (extChartAt 𝓘(ℝ, Fin d → ℂ) p₀.1).left_inv hx']
        exact h.isUnit s hs p hsrc hpu)
      rwa [coefficients_blendSum p₀.1 hmt] at h1
    · refine coefficients_of_product f hW hd hf hf' (hNs hy) rfl (h.apply_eq s hs p hsrc hpu)
        fun ξ => ?_
      have h1 := coefficients_mfderiv (blendPath (1 - r y) M M K M M) s hx ξ
      rw [← hmy, coefficients_blendPath p₀.1 hmt] at h1
      exact h1.symm
  refine ⟨Prod.snd ⁻¹' N, hN.preimage continuous_snd,
    ⟨⟨hq.2, hqt, mem_chart_source _ _, mem_chart_source _ _⟩, hq.2, hqu⟩, ?_⟩
  set t := PathSpace.chartDomain (Fin (d + 1) → ℂ) x₀ ∩ Prod.snd ⁻¹' N
  have ht : UniqueDiffOn ℝ t := (uniqueDiffOn_chartDomain x₀).inter (hN.preimage continuous_snd)
  have hθ : IsSmoothLimit l t (fun _ q => (q.1, (m q.2).1)) fun q => (q.1, (m q.2).1) :=
    .const ht (contDiffOn_fst.prodMk (contDiff_fst.comp_contDiffOn
      (hm.comp contDiffOn_snd fun q hq => hq.2)))
  have hθt : MapsTo (fun q : ℝ × (Fin (d + 1) → ℂ) => (q.1, (m q.2).1)) t
      (PathSpace.chartDomain (Fin d → ℂ) p₀.1) := fun q hq =>
    ⟨hq.1.1, (extChartAt 𝓘(ℝ, Fin d → ℂ) p₀.1).map_source (by
      rw [extChartAt_source]
      exact (hNs hq.2).2.2.1)⟩
  have h1 := (hM p₀.1).comp ht (uniqueDiffOn_chartDomain p₀.1) hθ (fun _ => hθt) hθt
  have h2 := (hK p₀.1).comp ht (uniqueDiffOn_chartDomain p₀.1) hθ (fun _ => hθt) hθt
  exact (((IsSmoothLimit.const ht contDiffOn_snd).prodMk ht (h1.prodMk ht h2)).comp_left ht
    (isOpen_blendRegion hN hr) hG
    (fun i q hq => (hval _ _ _ (hR i) q.1 hq.1.1 q.2 hq.2).1)
    fun q hq => (hval _ _ _ hR₀ q.1 hq.1.1 q.2 hq.2).1).congr
      (fun i q hq => (hval _ _ _ (hR i) q.1 hq.1.1 q.2 hq.2).2)
      fun q hq => (hval _ _ _ hR₀ q.1 hq.1.1 q.2 hq.2).2

include hf hf' in
/-- **Limits of products.**  Paths converge if they are products of convergent paths off an open set
on which they agree with convergent paths. -/
theorem tendsto_of_isScaledProduct {ι : Type*} {l : Filter ι}
    {M K : ι → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {M₀ K₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hM : ∀ x₁, IsSmoothLimit l (PathSpace.chartDomain (Fin d → ℂ) x₁)
      (fun i => coefficients (M i) x₁) (coefficients M₀ x₁))
    (hK : ∀ x₁, IsSmoothLimit l (PathSpace.chartDomain (Fin d → ℂ) x₁)
      (fun i => coefficients (K i) x₁) (coefficients K₀ x₁))
    {ρ : S' → ℝ} (hρ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ρ)
    {u : Set (SymmetricProductSpace S' (d + 1))} (hu : IsOpen u)
    {R P : ι → EndomorphismPath 𝓘(ℝ, Fin (d + 1) → ℂ) (SymmetricProductSpace S' (d + 1))}
    {R₀ P₀ : EndomorphismPath 𝓘(ℝ, Fin (d + 1) → ℂ) (SymmetricProductSpace S' (d + 1))}
    (hR : ∀ i, IsScaledProduct f hW hd ρ u (M i) (K i) (R i))
    (hR₀ : IsScaledProduct f hW hd ρ u M₀ K₀ R₀)
    (hP : ∀ x₀, IsSmoothLimit l (PathSpace.chartDomain (Fin (d + 1) → ℂ) x₀)
      (fun i => coefficients (P i) x₀) (coefficients P₀ x₀))
    {G : Set (SymmetricProductSpace S' (d + 1))} (hG : IsOpen G)
    (hRP : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ G, R i s y = P i s y)
    (hRP₀ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ G, R₀ s y = P₀ s y)
    (hcov : ∀ y ∉ G, y ∈ u ∧ y ∈ (splitChart f hW hd).target) :
    Tendsto (β := EndomorphismPath 𝓘(ℝ, Fin (d + 1) → ℂ) (SymmetricProductSpace S' (d + 1)))
      R l (𝓝 R₀) := by
  refine tendsto_path_of_isSmoothLimit fun x₀ => isSmoothLimit_of_inter fun q hq => ?_
  set φ := extChartAt 𝓘(ℝ, Fin (d + 1) → ℂ) x₀
  by_cases hy : φ.symm q.2 ∈ G
  · set T := φ.target ∩ φ.symm ⁻¹' G
    have hT : IsOpen T := (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage
      (isOpen_extChartAt_target x₀) hG
    refine ⟨Prod.snd ⁻¹' T, hT.preimage continuous_snd, ⟨hq.2, hy⟩, ?_⟩
    have ht := (uniqueDiffOn_chartDomain x₀).inter (hT.preimage continuous_snd)
    have hcoef : ∀ {R P : EndomorphismPath 𝓘(ℝ, Fin (d + 1) → ℂ)
          (SymmetricProductSpace S' (d + 1))}, (∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ G, R s y = P s y) →
        EqOn (coefficients R x₀) (coefficients P x₀)
          (PathSpace.chartDomain (Fin (d + 1) → ℂ) x₀ ∩ Prod.snd ⁻¹' T) := fun h q hq =>
      congrArg (fun L : (Fin (d + 1) → ℂ) →L[ℝ] Fin (d + 1) → ℂ =>
        (mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) φ (φ.symm q.2) :
          _ →L[ℝ] Fin (d + 1) → ℂ).comp (L.comp
            (mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) φ.symm q.2)))
        (h q.1 hq.1.1 _ hq.2.2)
    exact ((hP x₀).comp ht (uniqueDiffOn_chartDomain x₀) (.const ht contDiffOn_id)
      (fun _ q hq => hq.1) fun q hq => hq.1).congr (fun i => hcoef (hRP i)) (hcoef hRP₀)
  · exact isSmoothLimit_of_isScaledProduct hf hf' hM hK hρ hu hR hR₀ x₀ hq (hcov _ hy).1
      (hcov _ hy).2

end FurtherProofs.FloerNaturality

end
