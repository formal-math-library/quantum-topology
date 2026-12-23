/-
Multiplicative signs of framed links at trivial framed knots.
-/
import Canon.Lemmas.Manifold.BallNormalise
import Canon.Lemmas.Skein.BallSign
import Canon.Lemmas.Skein.Fibred.Implant
import Canon.Lemmas.Skein.Kink.Triple
import Canon.Lemmas.Skein.LinkingSign
import Canon.Lemmas.Skein.TrivialKnot

/-!
# Signs of trivial framed knots

A sign of framed links that isotopies keep, that changes when a crossing is smoothed and that is
multiplicative for disjoint unions is `1` at every trivial framed knot. For the two smoothings of a
kink are one trivial framed knot and two of them.

## Main statements

* `Published2.SkeinSign.isotopicB_of_isOrientedBall`: any two trivial framed knots of three-space
  are isotopic.
* `Published2.SkeinSign.eq_of_isTrivialUnion`: a further trivial framed knot leaves such a sign
  unchanged.
-/

open Function Metric Set
open scoped Manifold ContDiff
open Skein

namespace Published2.SkeinSign

/-- The image of the standard flat annulus under an oriented coordinate ball of three-space is
isotopic to the annulus at half its size. -/
theorem bandIsotopic_half {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hφ : IsOrientedBall (Manifold.Orientation.euclidean 3) φ)
    {L K₀ K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hL : (L : Set (EuclideanSpace ℝ (Fin 3))) = standardAnnulus)
    (hK₀ : (K₀ : Set (EuclideanSpace ℝ (Fin 3))) = (fun x => (2⁻¹ : ℝ) • x) '' standardAnnulus)
    (hK : (K : Set (EuclideanSpace ℝ (Fin 3))) = φ '' standardAnnulus) : K₀.BandIsotopic K := by
  have hψ : ContDiff ℝ ∞ fun x => φ ((2 : ℝ) • x) := hφ.contDiff.comp (contDiff_const_smul _)
  have hd (x : EuclideanSpace ℝ (Fin 3)) :
      fderiv ℝ (fun x => φ ((2 : ℝ) • x)) x = (2 : ℝ) • fderiv ℝ φ ((2 : ℝ) • x) :=
    fderiv_comp_smul _
  obtain ⟨Θ, hΘ, h1⟩ := Manifold.exists_supportedFamily_eqOn_ball (ψ := fun x => φ ((2 : ℝ) • x))
    (W := {x | ∀ k, |x k| < 3 / 2})
    (by
      simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun k => isOpen_lt (by fun_prop) continuous_const)
    (fun x hx k => ((PiLp.norm_apply_le x k).trans (mem_closedBall_zero_iff.1 hx)).trans_lt
      (by norm_num)) hψ.contDiffOn
    (fun x hx y hy h => smul_right_injective _ two_ne_zero <| hφ.2.2
      (fun k => by simpa [abs_mul] using (by linarith [hx k] : 2 * |x k| ≤ 3))
      (fun k => by simpa [abs_mul] using (by linarith [hy k] : 2 * |y k| ≤ 3)) h)
    (fun x _ => by
      rw [hd]
      have h : Injective ((2 : ℝ) • fderiv ℝ φ ((2 : ℝ) • x)) := fun v w h =>
        hφ.injective_fderiv _ (smul_right_injective _ (two_ne_zero (α := ℝ)) h)
      exact ⟨h, LinearMap.surjective_of_injective (f := ((2 : ℝ) • fderiv ℝ φ ((2 : ℝ) • x) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).toLinearMap) h⟩)
    (by
      rw [hd, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul]
      refine mul_pos (by positivity) ?_
      rcases hφ.det_fderiv_cases ((2 : ℝ) • 0) with h | h
      · exact h.1
      · exact absurd h.2 (Module.Ray.ne_neg_self _))
  have hu (u : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
      fderiv ℝ (fun x => Θ u ((2⁻¹ : ℝ) • x)) x = (2⁻¹ : ℝ) • fderiv ℝ (Θ u) ((2⁻¹ : ℝ) • x) :=
    fderiv_comp_smul _
  refine FramedLink.bandIsotopic_of_family (L := L) (fun u x => Θ u ((2⁻¹ : ℝ) • x)) ?_
    (fun u _ => ((hΘ.bijective u).1.comp (smul_right_injective _ (by norm_num))).injOn)
    (fun u _ x _ => ?_) (fun _ _ _ _ => BoundarylessManifold.isInteriorPoint) ?_ ?_
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (hΘ.1.comp (contDiff_fst.prodMk (contDiff_snd.const_smul (2⁻¹ : ℝ)))).contMDiff
  · rw [mfderiv_eq_fderiv, hu]
    exact fun v w h => (hΘ.bijective_fderiv u _).1
      (smul_right_injective _ (inv_ne_zero (two_ne_zero (α := ℝ))) h)
  · simp only [hΘ.2.1]
    rw [hK₀, hL]
  · rw [hK, hL]
    refine image_congr fun x hx => ?_
    have hx' : (2⁻¹ : ℝ) • x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      have h2 : ‖x‖ ^ 2 ≤ 2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hx.1]
        norm_num [sq_abs]
        linarith [hx.2.2]
      have := abs_le_of_sq_le_sq h2 two_pos.le
      rw [abs_norm] at this
      rw [mem_closedBall_zero_iff, norm_smul]
      norm_num
      linarith
    rw [h1.self_of_nhdsSet _ hx', smul_inv_smul₀ two_ne_zero]

/-- Any two trivial framed knots of three-space are isotopic. -/
theorem isotopicB_of_isOrientedBall {φ φ' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hφ : IsOrientedBall (Manifold.Orientation.euclidean 3) φ)
    (hφ' : IsOrientedBall (Manifold.Orientation.euclidean 3) φ')
    {K K' : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hK : (K : Set (EuclideanSpace ℝ (Fin 3))) = φ '' standardAnnulus)
    (hK' : (K' : Set (EuclideanSpace ℝ (Fin 3))) = φ' '' standardAnnulus) : K.IsotopicB K' := by
  let L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
    ⟨standardAnnulus, 1, _, isBandFamily_tiltedBand 0, bandSet_tiltedBand_zero.symm⟩
  obtain ⟨n, b, hb, h⟩ := L.exists_bands_image (J := 𝓡 3)
    (f := fun x : EuclideanSpace ℝ (Fin 3) => (2⁻¹ : ℝ) • x)
    (contDiff_const_smul _).contMDiff (smul_right_injective _ (by norm_num)).injOn
    (fun x _ => by
      rw [mfderiv_eq_fderiv, fderiv_fun_const_smul differentiableAt_fun_id, fderiv_fun_id]
      exact smul_right_injective _ (inv_ne_zero (two_ne_zero (α := ℝ))))
    (fun _ _ => BoundarylessManifold.isInteriorPoint)
  have := bandIsotopic_half hφ (L := L) (K₀ := ⟨_, n, b, hb, h⟩) rfl rfl hK
  exact (Relation.EqvGen.symm _ _ this.isotopic).trans _ _ _
    (bandIsotopic_half hφ' (L := L) (K₀ := ⟨_, n, b, hb, h⟩) rfl rfl hK').isotopic

/-- The value of a sign at a trivial framed knot of three-space is `1`: the sign is unchanged by
isotopies, it changes when a crossing is smoothed, and it is multiplicative for disjoint unions. -/
theorem eq_one_of_isOrientedBall {s : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) → ℤˣ}
    (hi : ∀ K K', K.IsotopicB K' → s K = s K')
    (ht : ∀ K K₀ K₁, IsSkeinTriple (Manifold.Orientation.euclidean 3) K K₀ K₁ →
      s K₀ = -s K ∧ s K₁ = -s K)
    (hu : ∀ K K' K'' : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      Disjoint (K : Set (EuclideanSpace ℝ (Fin 3))) K' →
      (K'' : Set (EuclideanSpace ℝ (Fin 3))) = ↑K ∪ ↑K' → s K'' = s K * s K')
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hφ : IsOrientedBall (Manifold.Orientation.euclidean 3) φ)
    {K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hK : (K : Set (EuclideanSpace ℝ (Fin 3))) = φ '' standardAnnulus) : s K = 1 := by
  let L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
    ⟨standardAnnulus, 1, _, isBandFamily_tiltedBand 0, bandSet_tiltedBand_zero.symm⟩
  obtain ⟨φ₁, hφ₁, -, h₁⟩ := Kink.isTrivialUnion_roundRing
  obtain ⟨φ₂, hφ₂, -, h₂⟩ := Kink.isTrivialUnion_bigAnnulus
  obtain ⟨φ₃, hφ₃, hd, h₃⟩ := Kink.isTrivialUnion_twoAnnuli
  obtain ⟨n, b, hb, h⟩ := L.exists_bands_image (J := 𝓡 3) hφ₃.1
    (hφ₃.2.2.mono standardAnnulus_subset_standardBall)
    (fun x _ => by rw [mfderiv_eq_fderiv]; exact hφ₃.injective_fderiv x)
    (fun _ _ => BoundarylessManifold.isInteriorPoint)
  have e₁ : s Kink.roundRing = s K :=
    hi _ _ (isotopicB_of_isOrientedBall hφ₁ hφ (by simpa using h₁) hK)
  have e₂ : s Kink.bigAnnulus = s K :=
    hi _ _ (isotopicB_of_isOrientedBall hφ₂ hφ (by simpa using h₂) hK)
  have e₃ : s ⟨φ₃ '' standardAnnulus, n, b, hb, h⟩ = s K :=
    hi _ _ (isotopicB_of_isOrientedBall hφ₃ hφ rfl hK)
  have hk := ht _ _ _ Kink.isSkeinTriple_kink
  rw [hi _ _ Kink.isotopic_kinkZero, hi _ _ Kink.isotopic_kinkInfty, e₁,
    hu Kink.bigAnnulus ⟨φ₃ '' standardAnnulus, n, b, hb, h⟩ _
      (hd.symm.mono_right (image_mono standardAnnulus_subset_standardBall)) h₃, e₂, e₃,
    Int.units_mul_self] at hk
  exact hk.2.trans hk.1.symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- A further trivial framed knot does not change a sign of the framed links of an oriented
3-manifold that is unchanged by isotopies, changes when a crossing is smoothed, and is
multiplicative for disjoint unions. -/
theorem eq_of_isTrivialUnion {o : Manifold.Orientation I M} {s : FramedLink I M → ℤˣ}
    (hi : ∀ K K', K.IsotopicB K' → s K = s K')
    (ht : ∀ K K₀ K₁, IsSkeinTriple o K K₀ K₁ → s K₀ = -s K ∧ s K₁ = -s K)
    (hu : ∀ K K' K'' : FramedLink I M, Disjoint (K : Set M) K' →
      (K'' : Set M) = ↑K ∪ ↑K' → s K'' = s K * s K')
    {K K' : FramedLink I M} (h : IsTrivialUnion o K K') : s K' = s K := by
  obtain ⟨φ, hφ, hd, hK'⟩ := h
  obtain ⟨ψ, hψ, hinj, heq⟩ := hφ.exists_injective
  let L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
    ⟨standardAnnulus, 1, _, isBandFamily_tiltedBand 0, bandSet_tiltedBand_zero.symm⟩
  have hL : ((L.map ψ : FramedLink I M) : Set M) = φ '' standardAnnulus :=
    (FramedLink.coe_map hψ.1 hinj hψ.2.1 L).trans
      (image_congr fun x hx => heq x (standardAnnulus_subset_standardBall hx))
  have h1 : s (L.map ψ) = 1 := eq_one_of_isOrientedBall (s := fun K => s (K.map ψ))
    (fun K K' h => hi _ _ (h.map hψ.1 hinj hψ.2.1))
    (fun K K₀ K₁ h => ht _ _ _ (h.map hψ.1 hinj hψ.2.1))
    (fun K K' K'' h h' => hu _ _ _
      (by
        rw [FramedLink.coe_map hψ.1 hinj hψ.2.1, FramedLink.coe_map hψ.1 hinj hψ.2.1]
        exact (disjoint_image_iff hinj).2 h)
      (by
        rw [FramedLink.coe_map hψ.1 hinj hψ.2.1, FramedLink.coe_map hψ.1 hinj hψ.2.1,
          FramedLink.coe_map hψ.1 hinj hψ.2.1, h', image_union]))
    isOrientedBall_id (image_id _).symm
  rw [hu K (L.map ψ) K' (hL ▸ hd.symm.mono_right (image_mono standardAnnulus_subset_standardBall))
    (hL ▸ hK'), h1, mul_one]

end Published2.SkeinSign
