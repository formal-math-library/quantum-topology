/-
The sphere of the straight cap in a small ball about a point of the sphere of square zero.
-/
import Canon.Lemmas.Bordism.EulerContractible
import Canon.Lemmas.Lasagna.SphereSquare.Dots.FibreTube
import Canon.Lemmas.Lasagna.SphereSquare.Dots.Radius

/-!
# The sphere of the cap near `{north} × S²`

In a small ball about `(0, w)` the sphere of the straight cap leaves the bidisc of a large radius
`R` in the two discs `w' = w ± ε / 2`, `‖ξ‖ < 1 / R`, with constant fields and opposite signs.

## Main results

* `Lasagna.SphereSquare.tubeMap_image_sphere_diff`: the two discs.
* `Lasagna.SphereSquare.tubeMap_frames_normal`: their frames and fields.
* `Lasagna.SphereSquare.tubeMap_capBall_subset`: the ball of the cap stays in the bidisc.
-/

open scoped Manifold ContDiff ComplexConjugate
open Metric Set Function AlgebraicTopology

noncomputable section

namespace Lasagna.SphereSquare

open CapDiagram

/-- The surface of the cap, a closed disc, has Euler characteristic one. -/
theorem eulerCharacteristic_range_capDisc : eulerCharacteristic (range capDisc) = 1 := by
  have hr : range capDisc = param '' closedBall (0 : Plane) 1 := by
    ext X
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨s.val, mem_closedBall_zero_iff.2 s.norm_val_le, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨Kirby.UnknotZeroTrace.Disc.mk y (mem_closedBall_zero_iff.1 hy),
        congrArg param (Kirby.UnknotZeroTrace.Disc.val_mk _ _)⟩
  have : CompactSpace (closedBall (0 : Plane) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have : ContractibleSpace (closedBall (0 : Plane) 1) :=
    (convex_closedBall (0 : Plane) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have hc : Continuous ((closedBall (0 : Plane) 1).domRestrict param) :=
    contDiff_param.continuous.comp continuous_subtype_val
  have hi : Injective ((closedBall (0 : Plane) 1).domRestrict param) := fun a b h =>
    Subtype.ext ((paramInv_param a).symm.trans ((congrArg paramInv h).trans (paramInv_param b)))
  have e : closedBall (0 : Plane) 1 ≃ₜ range capDisc :=
    (hc.isClosedEmbedding hi).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (by rw [Set.range_domRestrict, hr]))
  rw [← AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph e]
  exact BordismB.eulerCharacteristic_eq_one_of_contractibleSpace _

variable {w ε σ R : ℝ}

/-- The image under `tubeMap` of a tangent vector, in the chart along `{north} × S²`. -/
theorem tangentMap_tubeMap {w : ℂ} {ε σ : ℝ} (X v : Space) :
    tangentMap (𝓡 4) ((𝓡 2).prod (𝓡 2)) (tubeMap w ε σ) ⟨X, v⟩ =
      tangentMap 𝓘(ℝ, ℂ × ℂ) ((𝓡 2).prod (𝓡 2)) fibreEndChart
        ⟨tubeCoords w ε σ X, fderiv ℝ (tubeCoords w ε σ) X v⟩ := by
  have hd := (contDiff_tubeCoords (w := w) (ε := ε) (σ := σ)).differentiable (by simp) X
  rw [show tubeMap w ε σ = fibreEndChart ∘ tubeCoords w ε σ from rfl,
    tangentMap_comp_at (I := 𝓡 4) (⟨X, v⟩ : TangentBundle (𝓡 4) Space)
      ((contMDiff_fibreEndChart.mdifferentiable (by simp)) _) hd.mdifferentiableAt]
  refine congrArg _ (Bundle.TotalSpace.ext rfl (heq_of_eq ?_))
  simp only [tangentMap, mfderiv_eq_fderiv]
  rfl

/-- The points of a small ball about `(0, w)`. -/
theorem tubeCoords_bounds (hw : 0 ≤ w) (hε : 0 < ε) (hσ : σ = 1 ∨ σ = -1) {X : Space}
    (hX : X ∈ closedBall (0 : Space) 1) :
    ‖(tubeCoords (w : ℂ) ε σ X).1‖ ≤ ε ∧ w - 2 * ε ≤ ‖(tubeCoords (w : ℂ) ε σ X).2‖ ∧
      ‖(tubeCoords (w : ℂ) ε σ X).2‖ ≤ w + 2 * ε := by
  obtain ⟨h1, h2⟩ := norm_tubeCoords_le (w := (w : ℂ)) hε hσ (mem_closedBall_zero_iff.1 hX)
  have hn : ‖(w : ℂ)‖ = w := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
  have h3 := norm_sub_norm_le (tubeCoords (w : ℂ) ε σ X).2 (w : ℂ)
  have h4 := norm_sub_norm_le (w : ℂ) (tubeCoords (w : ℂ) ε σ X).2
  rw [norm_sub_rev] at h4
  rw [hn] at h3 h4
  exact ⟨h1, by linarith, by linarith⟩

/-- In a small ball the product of the two coordinates is small. -/
theorem tubeCoords_mul_le (hw : 0 ≤ w) (hε : 0 < ε) (hσ : σ = 1 ∨ σ = -1)
    (hsmall : 2 * ε * (w + 2 * ε) ≤ 1) {X : Space} (hX : X ∈ closedBall (0 : Space) 1) :
    2 * ‖(tubeCoords (w : ℂ) ε σ X).1‖ * ‖(tubeCoords (w : ℂ) ε σ X).2‖ ≤ 1 := by
  obtain ⟨h1, -, h3⟩ := tubeCoords_bounds hw hε hσ hX
  nlinarith [mul_le_mul h1 h3 (norm_nonneg _) hε.le]

/-- A small ball about `(0, w)` avoids the bidiscs of radius below `1 / ε`. -/
theorem tubeMap_notMem_closedBidisc (hw : 0 ≤ w) (hε : 0 < ε) (hσ : σ = 1 ∨ σ = -1)
    (hsmall : 2 * ε * (w + 2 * ε) ≤ 1) {S : ℝ} (hS : ε < S⁻¹) {X : Space}
    (hX : X ∈ closedBall (0 : Space) 1) :
    tubeMap (w : ℂ) ε σ X ∉ plainChart '' {z | ‖z.1‖ ≤ S ∧ ‖z.2‖ ≤ S} := fun hm =>
  absurd (((tubeCoords_bounds hw hε hσ hX).1.trans_lt hS).trans_le
    (inv_le_norm_of_fibreEndChart_mem (tubeCoords_mul_le hw hε hσ hsmall hX) hm)) (lt_irrefl _)

/-- The ball of the cap lands in the open bidisc of radius `R`. -/
theorem tubeMap_capBall_subset (hw : 0 ≤ w) (hε : 0 < ε) (hσ : σ = 1 ∨ σ = -1)
    (hsmall : 2 * ε * (w + 2 * ε) ≤ 1) (hR : R⁻¹ < ε / 8) (hR' : 8 * (w + 1) < R) (hε1 : ε ≤ 1)
    {X : Space} (hX : X ∈ closedBall (0 : Space) 1) (hax : 1 / 50 ≤ axisSq X) :
    tubeMap (w : ℂ) ε σ X ∈ plainChart '' {z | ‖z.1‖ < R ∧ ‖z.2‖ < R} := by
  obtain ⟨h1, -, h3⟩ := tubeCoords_bounds hw hε hσ hX
  have hs := tubeCoords_mul_le hw hε hσ hsmall hX
  set ξ := (tubeCoords (w : ℂ) ε σ X).1 with hξdef
  set w' := (tubeCoords (w : ℂ) ε σ X).2
  have hlow : ε / 8 < ‖ξ‖ := by
    have h := norm_tubeCoords_fst_sq (w := (w : ℂ)) (ε := ε) (σ := σ) X
    rw [← hξdef] at h
    nlinarith [norm_nonneg ξ, mul_le_mul_of_nonneg_left hax (sq_nonneg ε)]
  have hξ0 : ξ ≠ 0 := norm_pos_iff.1 (lt_trans (by positivity) hlow)
  have hw' : w' * conj ξ + 1 ≠ 0 := fun h => by
    have : ‖w' * conj ξ‖ = 1 := by rw [eq_neg_of_add_eq_zero_left h, norm_neg, norm_one]
    rw [norm_mul, Complex.norm_conj] at this
    nlinarith
  refine ⟨(ξ⁻¹, endHeight ξ w'), ⟨?_, ?_⟩, plainChart_eq_fibreEndChart hξ0 hw'⟩
  · show ‖ξ⁻¹‖ < R
    rw [norm_inv, inv_lt_comm₀ (norm_pos_iff.2 hξ0) (by linarith)]
    exact hR.trans hlow
  · exact lt_of_le_of_lt (norm_endHeight_le hs) (show _ < R by linarith)

/-- A point of the sphere with `‖ξ‖` small is near the axis. -/
theorem axisSq_lt_of_norm_tubeCoords_fst {w : ℂ} {X : Space}
    (h : ‖(tubeCoords w ε σ X).1‖ < ε / 8) : axisSq X < 1 / 64 := by
  have h' : ε ^ 2 * axisSq X < ε ^ 2 * (1 / 64) := by
    rw [← norm_tubeCoords_fst_sq (w := w) (σ := σ)]
    nlinarith [norm_nonneg (tubeCoords w ε σ X).1]
  exact lt_of_mul_lt_mul_left h' (sq_nonneg ε)

/-- The place of the disc of the sign `s`. -/
def discPlace (w ε s : ℝ) : ℂ := (w : ℂ) + ((s * (ε / 2) : ℝ) : ℂ)

/-- The surface of the straight cap leaves the bidisc of radius `R` in the two discs. -/
theorem tubeMap_image_sphere_diff (hw : 0 ≤ w) (hε : 0 < ε) (hσ : σ = 1 ∨ σ = -1)
    (hsmall : 2 * ε * (w + 2 * ε) ≤ 1) (hR : R⁻¹ < ε / 8) (hR' : 8 * (w + 1) < R) (hε1 : ε ≤ 1) :
    tubeMap (w : ℂ) ε σ '' range capDisc \ plainChart '' {z | ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ R} =
      ⋃ j : Fin 2, fibreEndChart '' {z | ‖z.1‖ < R⁻¹ ∧ z.2 = discPlace w ε (![1, -1] j)} := by
  have hball : ∀ X ∈ twoSphere, X ∈ closedBall (0 : Space) 1 := fun X hX =>
    mem_closedBall_zero_iff.2 (by rw [hX.1]; norm_num)
  refine Subset.antisymm ?_ (iUnion_subset fun j => ?_)
  · rintro _ ⟨⟨X, hX, rfl⟩, hn⟩
    have hXs : X ∈ twoSphere := (range_capDisc.subset hX).1
    obtain ⟨h1, -, h3⟩ := tubeCoords_bounds hw hε hσ (hball X hXs)
    have hlt : ‖(tubeCoords (w : ℂ) ε σ X).1‖ < R⁻¹ := not_le.1 fun hle =>
      hn ((fibreEndChart_mem_closedBidisc_iff (by linarith)
        (tubeCoords_mul_le hw hε hσ hsmall (hball X hXs)) (by linarith)).2 hle)
    rcases tubeCoords_of_mem_twoSphere (w := (w : ℂ)) (ε := ε) (σ := σ) hXs
      (axisSq_lt_of_norm_tubeCoords_fst (hlt.trans hR)).le with ⟨-, he⟩ | ⟨-, he⟩
    · exact mem_iUnion.2 ⟨0, _, ⟨hlt, he.trans (by simp [discPlace])⟩, rfl⟩
    · exact mem_iUnion.2 ⟨1, _, ⟨hlt, he.trans (by simp [discPlace])⟩, rfl⟩
  · rintro _ ⟨⟨ξ, v⟩, ⟨hξ, hv⟩, rfl⟩
    change ‖ξ‖ < R⁻¹ at hξ
    change v = discPlace w ε (![1, -1] j) at hv
    obtain ⟨X, hX, hax, -, he⟩ := exists_mem_twoSphere (w := (w : ℂ)) (σ := σ) hε (hξ.trans hR)
      (s := ![1, -1] j) (by fin_cases j <;> simp)
    have hXc : X ∈ range capDisc := range_capDisc.symm.subset ⟨hX, fun h => by
      have := one_div_fifty_le_axisSq (image_mono ball_subset_closedBall h)
      linarith⟩
    have e : tubeMap (w : ℂ) ε σ X = fibreEndChart (ξ, v) := by rw [tubeMap, he, hv, discPlace]
    refine ⟨⟨X, hXc, e⟩, fun hm => ?_⟩
    have hs := tubeCoords_mul_le hw hε hσ hsmall (hball X hX)
    rw [he] at hs
    rw [hv, discPlace] at hm
    exact absurd hξ (not_lt.2 (inv_le_norm_of_fibreEndChart_mem hs hm))

/-- The fields and frames of the two discs are those of the straight cap. -/
theorem tubeMap_frames_normal {E : Diagram (fun _ : Unit => roundUnknot) SphereLink.empty}
    (hE : ∀ X ∈ twoSphere, axisSq X ≤ 1 / 64 → ∃ y : Plane, ‖y‖ ≤ 1 ∧ param y = X ∧
      (⟨X, (-2 * X 0) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)⟩ :
        TangentBundle (𝓡 4) Space) ∈ E.surface.normal ∧
      ∀ u v : ℝ × ℝ, X 0 * (u.1 * v.2 - u.2 * v.1) < 0 → ∃ u' v' : Plane,
        ((⟨param y, fderiv ℝ param y u'⟩, ⟨param y, fderiv ℝ param y v'⟩) :
          TangentBundle (𝓡 4) Space × TangentBundle (𝓡 4) Space) ∈ E.surface.frames ∧
        (fderiv ℝ param y u') 1 = u.1 ∧ (fderiv ℝ param y u') 2 = u.2 ∧
        (fderiv ℝ param y v') 1 = v.1 ∧ (fderiv ℝ param y v') 2 = v.2)
    (hε : 0 < ε) (hR : R⁻¹ < ε / 8) (j : Fin 2) {z : ℂ × ℂ} (hz₁ : ‖z.1‖ < R⁻¹)
    (hz₂ : z.2 = discPlace w ε (![1, -1] j)) :
    tangentMap 𝓘(ℝ, ℂ × ℂ) ((𝓡 2).prod (𝓡 2)) fibreEndChart
        ⟨z, ((0, ((-(![1, -1] j * ε) : ℝ) : ℂ)) : ℂ × ℂ)⟩ ∈
      tangentMap (𝓡 4) ((𝓡 2).prod (𝓡 2)) (tubeMap (w : ℂ) ε σ) '' E.surface.normal ∧
    (tangentMap 𝓘(ℝ, ℂ × ℂ) ((𝓡 2).prod (𝓡 2)) fibreEndChart ⟨z, ((1, 0) : ℂ × ℂ)⟩,
      tangentMap 𝓘(ℝ, ℂ × ℂ) ((𝓡 2).prod (𝓡 2)) fibreEndChart
        ⟨z, ((((-![1, -1] j : ℝ) : ℂ) * Complex.I, 0) : ℂ × ℂ)⟩) ∈
      Prod.map (tangentMap (𝓡 4) ((𝓡 2).prod (𝓡 2)) (tubeMap (w : ℂ) ε σ))
        (tangentMap (𝓡 4) ((𝓡 2).prod (𝓡 2)) (tubeMap (w : ℂ) ε σ)) '' E.surface.frames := by
  set s : ℝ := ![1, -1] j with hsdef
  obtain ⟨X, hX, hax, hpos, he⟩ := exists_mem_twoSphere (w := (w : ℂ)) (σ := σ) hε
    (hz₁.trans hR) (s := s) (by fin_cases j <;> simp [s])
  have he' : tubeCoords (w : ℂ) ε σ X = z := he.trans (Prod.ext rfl hz₂.symm)
  obtain ⟨y, -, hyX, hn, hfr⟩ := hE X hX hax.le
  constructor
  · refine ⟨_, hn, ?_⟩
    rw [tangentMap_tubeMap, he', fderiv_tubeCoords_axis]
    refine congrArg (fun v : ℂ × ℂ => tangentMap 𝓘(ℝ, ℂ × ℂ) ((𝓡 2).prod (𝓡 2)) fibreEndChart
      ⟨z, v⟩) (Prod.ext rfl (congrArg Complex.ofReal ?_))
    have h2 := congrArg Complex.re (congrArg Prod.snd he)
    simp [tubeCoords, ((mem_twoSphere_iff X).1 hX).2] at h2
    linear_combination (-2 : ℝ) * h2
  · have hd : X 0 * ((1 / ε) * (-s / ε) - 0 * 0) < 0 := by
      have : 0 < (s * X 0) * (1 / ε * (1 / ε)) := mul_pos hpos (by positivity)
      have e : X 0 * ((1 / ε) * (-s / ε) - 0 * 0) = -((s * X 0) * (1 / ε * (1 / ε))) := by ring
      linarith
    obtain ⟨u', v', hf, hu1, hu2, hv1, hv2⟩ := hfr (1 / ε, 0) (0, -s / ε) hd
    refine ⟨_, hf, Prod.ext ?_ ?_⟩
    · show tangentMap (𝓡 4) _ (tubeMap (w : ℂ) ε σ) ⟨param y, fderiv ℝ param y u'⟩ = _
      rw [tangentMap_tubeMap, fderiv_tubeCoords_param (hyX ▸ hax), hu1, hu2, hyX, he',
        mul_one_div_cancel hε.ne']
      simp
    · show tangentMap (𝓡 4) _ (tubeMap (w : ℂ) ε σ) ⟨param y, fderiv ℝ param y v'⟩ = _
      rw [tangentMap_tubeMap, fderiv_tubeCoords_param (hyX ▸ hax), hv1, hv2, hyX, he',
        mul_div_cancel₀ _ hε.ne']
      simp

end Lasagna.SphereSquare

end
