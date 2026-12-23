/-
Making annuli at the ends of a surface holomorphic.
-/
import Canon.Lemmas.FurtherNotions.CircleCapping.AnnulusTopology
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.HolomorphicStrips
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.OffEnds

/-!
# Holomorphic annuli

Let annuli contain some ends of a surface. A complex structure for which these ends are holomorphic
can be changed off the ends such that the annuli become holomorphic.

## Main results

* `FurtherNotions.CircleCapping.IsAnnuli.exists_structure`
-/

open Set Filter Topology Function Manifold TopologicalSpace OpenClosedTFT
open StatementNotions.OpenModuli
open scoped ContDiff

noncomputable section

namespace FurtherNotions.CircleCapping

attribute [local instance] inhabitedExtendedSimplex

/-- The points of the half-plane come from the half-turn and the dilation. -/
theorem exists_dilate_halfTurn_eq {x : EuclideanHalfSpace 2} (hx : x.1 ≠ 0) :
    ∃ z : EuclideanHalfSpace 2, dilate (halfTurn z) = x ∧ ‖z.1‖ = 160 / ‖x.1‖ := by
  have h : dilate (halfTurn (halfTurn (dilate.symm x))) = x := by
    rw [halfTurn_halfTurn, Diffeomorph.apply_symm_apply]
    intro h
    refine hx ?_
    rw [← dilate.apply_symm_apply x, coe_dilation, h, smul_zero]
  refine ⟨_, h, ?_⟩
  conv_rhs => rw [← h, norm_dilate_halfTurn]
  rw [div_div_cancel₀ (by norm_num)]

/-- The half-turn and the dilation are holomorphic. -/
theorem mfderiv_dilate_halfTurn_planeI {z : EuclideanHalfSpace 2} (hz : z.1 ≠ 0) (v : Plane) :
    mfderiv (𝓡∂ 2) (𝓡∂ 2) (dilate ∘ halfTurn) z (planeI v) =
      planeI (mfderiv (𝓡∂ 2) (𝓡∂ 2) (dilate ∘ halfTurn) z v) := by
  have h := (map_ne_zero_iff _ toComplex.injective).2 hz
  have hd := hasMFDerivAt_of_hasDerivAt (f := dilate ∘ halfTurn)
    ((hasDerivAt_inv h).const_mul (-160)) (Eventually.of_forall fun y => by
      rw [comp_apply, coe_dilation, map_smul, toComplex_halfTurn, Complex.real_smul]
      push_cast
      ring)
  have h1 : ∀ c : ℂ, toComplex.symm (c * toComplex (planeI v)) =
      planeI (toComplex.symm (c * toComplex v)) := fun c => toComplex.injective <| by
    rw [toComplex_planeI, toComplex_planeI, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply]
    ring
  rw [hd.mfderiv]
  exact h1 _

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {ι κ : Type} {o : Manifold.Orientation (𝓡∂ 2) S} {R ρ : ℝ}
  {e : ι → EuclideanHalfSpace 2 → S} {s : κ → ι} {g : κ → EuclideanHalfSpace 2 → S}

/-- The ends that lie in annuli are different. -/
theorem IsAnnuli.injective (hg : IsAnnuli o R ρ e s g) (hρ : ρ < 11) : Injective s := by
  intro k k' h
  let z : EuclideanHalfSpace 2 := ⟨EuclideanSpace.single 1 2, by simp⟩
  have hz : ‖z.1‖ = 2 := by simp [z]
  have h1 : 1 < ‖z.1‖ := by linarith
  have h2 : ‖z.1‖ ≤ 8 := by linarith
  have h3 := dilate_halfTurn_mem hρ h1 h2
  exact (hg.eq_of_eq k k' _ h3 _ h3 (by rw [hg.eq_end k z h1 h2, hg.eq_end k' z h1 h2, h])).1

/-- The annuli are closed up to each inner radius. -/
theorem IsAnnuli.isClosed_iUnion [T2Space S] [Finite ι] (hg : IsAnnuli o R ρ e s g)
    (he : IsEnds R o e) (hρ : ρ < 11) {r : ℝ} (hr : ρ < r) :
    IsClosed (⋃ k, g k '' {x ∈ annulus ρ | r ≤ ‖x.1 - !₂[9, 0]‖}) := by
  have : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 2)
  have : Finite κ := .of_injective s (hg.injective hρ)
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
  obtain ⟨K, hK, hxK⟩ := exists_compact_mem_nhds x
  obtain ⟨t, ht, h1⟩ := he.exists_notMem hK
  have ht' : 1 < min t 8 := lt_min ht (by norm_num)
  have h0 : 0 < 160 / min t 8 := by positivity
  let C : Set (EuclideanHalfSpace 2) :=
    {x | ‖x.1‖ ≤ 160 / min t 8} ∩ {x | r ≤ ‖x.1 - !₂[9, 0]‖}
  have hC : ∀ w ∈ C, w ∈ annulus ρ := fun w hw =>
    ⟨hr.trans_le hw.2, hw.1.trans_lt (div_lt_self (by norm_num) ht')⟩
  have h2 : IsCompact (⋃ k, g k '' C) := isCompact_iUnion fun k =>
    ((CappedSurface.isCompact_halfPlane _).inter_right (isClosed_le continuous_const
      (continuous_subtype_val.sub continuous_const).norm)).image_of_continuousOn fun w hw =>
        (hg.isLocalDiffeomorphAt k w (hC w hw)).contMDiffAt.continuousAt.continuousWithinAt
  have h3 : x ∉ ⋃ k, g k '' C := fun h3 => by
    obtain ⟨k, w, hw, rfl⟩ := mem_iUnion.1 h3
    exact hx (mem_iUnion.2 ⟨k, w, ⟨hC w hw, hw.2⟩, rfl⟩)
  filter_upwards [hxK, h2.isClosed.isOpen_compl.mem_nhds h3] with y hy hy' h4
  obtain ⟨k, w, hw, rfl⟩ := mem_iUnion.1 h4
  refine hy' (mem_iUnion.2 ⟨k, w, ⟨show ‖w.1‖ ≤ _ from le_of_not_gt fun h5 => ?_, hw.2⟩, rfl⟩)
  have hw0 : 0 < ‖w.1‖ := h0.trans h5
  obtain ⟨z, hzw, hz⟩ := exists_dilate_halfTurn_eq (norm_pos_iff.1 hw0)
  have h6 : 1 < ‖z.1‖ := by
    rw [hz, lt_div_iff₀ hw0, one_mul]
    exact hw.1.2
  have h7 : ‖z.1‖ < min t 8 := by
    rwa [hz, div_lt_comm₀ hw0 (one_pos.trans ht')]
  refine h1 (s k) z h6 (h7.trans_le (min_le_left _ _)) ?_
  rwa [← hg.eq_end k z h6 (h7.le.trans (min_le_right _ _)), hzw]

/-- Complex structures that agree up to orientation have the same orientation. -/
theorem isComplexOrientation_of_exists_eq
    {J₀ J : ∀ x : S, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x}
    (ho : IsComplexOrientation o J₀)
    (h : ∀ x v, ∃ s t : ℝ, 0 < t ∧ J x v = s • v + t • J₀ x v) : IsComplexOrientation o J :=
  fun x => by
    obtain ⟨s, t, ht, h⟩ := h x (EuclideanSpace.single 1 1 : Plane)
    have h1 : complexSign (J x) = t * complexSign (J₀ x) := by
      refine (congrArg (fun v : Plane => v 0) h).trans ?_
      show s * (EuclideanSpace.single 1 1 : Plane) 0 + t * complexSign (J₀ x) = _
      simp
    exact (ho x).trans (if_congr (by rw [h1, mul_pos_iff_of_pos_left ht]) rfl rfl)

/-- A smooth function of an annulus that is `0` near its inner circle and `1` off the disc of radius
`1` about `9 i`. -/
theorem exists_annulusCutoff {P : Opens (EuclideanHalfSpace 2)} {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ∃ χ : P → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ χ ∧
      (∀ p : P, 1 ≤ ‖p.1.1 - !₂[9, 0]‖ → χ p = 1) ∧
        ∀ p : P, ‖p.1.1 - !₂[9, 0]‖ < r → χ p = 0 := by
  have h0 : 0 < 1 - r ^ 2 := by nlinarith
  refine ⟨fun p => Real.smoothTransition ((‖p.1.1 - !₂[9, 0]‖ ^ 2 - r ^ 2) / (1 - r ^ 2)), ?_,
    fun p hp => Real.smoothTransition.one_of_one_le ?_,
    fun p hp => Real.smoothTransition.zero_of_nonpos ?_⟩
  · have h1 : ContDiff ℝ ∞ fun x : Plane =>
        Real.smoothTransition ((‖x - !₂[9, 0]‖ ^ 2 - r ^ 2) / (1 - r ^ 2)) :=
      Real.smoothTransition.contDiff.comp
        ((((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const).div_const _)
    exact h1.contMDiff.comp ((𝓡∂ 2).contMDiff.comp contMDiff_subtype_val)
  · rw [le_div_iff₀ h0]
    nlinarith
  · refine div_nonpos_of_nonpos_of_nonneg ?_ h0.le
    have := norm_nonneg (p.1.1 - !₂[9, 0])
    nlinarith

/-- **Holomorphic annuli**: a complex structure can be changed such that given annuli become
holomorphic. -/
theorem IsAnnuli.exists_structure [T2Space S] [Finite ι] (hg : IsAnnuli o R ρ e s g)
    (he : IsEnds R o e) (hR : 8 < R) (hρ : ρ < 1)
    {J₀ : ∀ x : S, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x}
    (hJ₀ : IsComplexFamily (n := 0) fun _ => J₀) (ho : IsComplexOrientation o J₀)
    (h : ∀ k z, 1 < ‖z.1‖ → ‖z.1‖ < 8 → ∀ v : Plane, mfderiv (𝓡∂ 2) (𝓡∂ 2) (e (s k)) z (planeI v) =
      J₀ (e (s k) z) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (e (s k)) z v)) :
    ∃ J : ∀ x : S, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x,
      IsComplexFamily (n := 0) (fun _ => J) ∧ IsComplexOrientation o J ∧
        (∀ i z, 1 < ‖z.1‖ → ‖z.1‖ < 8 → J (e i z) = J₀ (e i z)) ∧
        ∀ k, ∀ x ∈ annulus 1, ∀ v : Plane, mfderiv (𝓡∂ 2) (𝓡∂ 2) (g k) x (planeI v) =
          J (g k x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (g k) x v) := by
  have b₀ : ExtendedSimplex 0 := default
  obtain ⟨r, hr, hr1⟩ := exists_between (max_lt hρ one_pos)
  have hr0 : 0 < r := (le_max_right _ _).trans_lt hr
  have hρr : ρ < r := (le_max_left _ _).trans_lt hr
  let P : Opens (EuclideanHalfSpace 2) := ⟨annulus ρ, isOpen_annulus ρ⟩
  let f : κ → P → S := fun k p => g k p.1
  have hf : ∀ k, IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (f k) := fun k p =>
    IsLocalDiffeomorphAt.comp (hf := isLocalDiffeomorph_subtype_val P p)
      (hg := hg.isLocalDiffeomorphAt k p.1 p.2)
  have hfi : ∀ k k' p q, f k p = f k' q → k = k' ∧ p = q := fun k k' p q h =>
    (hg.eq_of_eq k k' p.1 p.2 q.1 q.2 h).imp_right Subtype.ext
  have hfe : ∀ k, IsEmbeddingFamily fun _ : ExtendedSimplex 0 => f k := fun k =>
    .const 0 (hf k) fun p q h => (hfi k k p q h).2
  let K : κ → ∀ p : P, TangentSpace (𝓡∂ 2) p →L[ℝ] TangentSpace (𝓡∂ 2) p := fun k =>
    pullbackEnd (fun _ : ExtendedSimplex 0 => f k) (fun _ => J₀) b₀
  have hK : ∀ k, IsComplexFamily (n := 0) fun _ => K k := fun k => hJ₀.pullback (hfe k)
  have hKf : ∀ k p v, mfderiv (𝓡∂ 2) (𝓡∂ 2) (f k) p (K k p v) =
      J₀ (f k p) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (f k) p v) := fun k => mfderiv_pullbackEnd (hfe k) b₀
  have hI : IsComplexFamily (n := 0) fun _ (p : P) =>
      (planeI : TangentSpace (𝓡∂ 2) p →L[ℝ] TangentSpace (𝓡∂ 2) p) :=
    isComplexFamily_planeI 0 fun _ _ => rfl
  have hIo : IsComplexOrientation (planeOrientation.restrictOpens P) fun _ => planeI := fun x =>
    isComplexOrientation_planeOrientation (K := planeI)
      (show 0 < (EuclideanSpace.single 1 1 : Plane) 1 by simp) x.1
  have hfo : ∀ k p, (planeOrientation.restrictOpens P).PreservesAt o (f k) p := fun k p =>
    (hg.preservesAt k p.1 p.2).comp (planeOrientation.restrictOpens_preserves P p)
      ((hg.isLocalDiffeomorphAt k p.1 p.2).mdifferentiableAt (by simp))
      ((isLocalDiffeomorph_subtype_val P p).mdifferentiableAt (n := ∞) (by simp))
  have hKI : ∀ k (p : P) (v : TangentSpace (𝓡∂ 2) p), ∃ s t : ℝ, 0 < t ∧
      (planeI v : TangentSpace (𝓡∂ 2) p) = s • v + t • K k p v := fun k p v => by
    obtain ⟨s, t, ht, h⟩ := hIo.exists_eq ho (fun _ => planeI_planeI) (hJ₀.comp_self b₀) (hfo k p) v
    refine ⟨s, t, ht, ((hfe k).isInvertible_mfderiv b₀ p).injective (h.trans ?_)⟩
    rw [← hKf]
    exact ((map_add _ _ _).trans (congrArg₂ (· + ·) (map_smul _ _ _) (map_smul _ _ _))).symm
  obtain ⟨χ, hχ, hχ1, hχ0⟩ := exists_annulusCutoff (P := P) hr0 hr1
  choose T hT hTo hT0 hT1 using fun k => exists_interpolation (hK k) hI (hKI k) hχ
  have hC : IsClosed (⋃ k, f k '' {p | r ≤ ‖p.1.1 - !₂[9, 0]‖}) := by
    convert hg.isClosed_iUnion he (by linarith) hρr using 3 with k
    exact Subset.antisymm (fun x ⟨p, hp, h⟩ => ⟨p.1, ⟨p.2, hp⟩, h⟩)
      fun x ⟨w, hw, h⟩ => ⟨⟨w, hw.1⟩, hw.2, h⟩
  obtain ⟨J, hJ, hJX, hJT⟩ := exists_implant hJ₀ hf hfi hT hC fun k p hp v => by
    rw [hT0 k p (hχ0 p (not_le.1 hp))]
    exact hKf k p v
  have hJg : ∀ k, ∀ x ∈ annulus 1, ∀ v : Plane, mfderiv (𝓡∂ 2) (𝓡∂ 2) (g k) x (planeI v) =
      J (g k x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (g k) x v) := fun k x hx v => by
    have hxP : x ∈ P := ⟨hρ.trans hx.1, hx.2⟩
    have h3 : HasMFDerivAt (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : P → EuclideanHalfSpace 2) ⟨x, hxP⟩
        (ContinuousLinearMap.id ℝ Plane) := by
      rw [← mfderiv_opens_subtype_val]
      exact ((contMDiff_subtype_val (n := 1) _).mdifferentiableAt one_ne_zero).hasMFDerivAt
    have h4 := (((hg.isLocalDiffeomorphAt k x hxP).mdifferentiableAt (by simp)).hasMFDerivAt.comp
      (⟨x, hxP⟩ : P) h3).mfderiv
    have h := hJT k ⟨x, hxP⟩ v
    rw [hT1 k ⟨x, hxP⟩ (hχ1 _ hx.1.le)] at h
    exact (DFunLike.congr_fun h4 (planeI v)).symm.trans
      (h.trans (congrArg (J (g k x)) (DFunLike.congr_fun h4 v)))
  refine ⟨J, hJ, isComplexOrientation_of_exists_eq ho fun x v => ?_, fun i z hz hz' => ?_, hJg⟩
  · by_cases hx : x ∈ ⋃ k, f k '' {p | r ≤ ‖p.1.1 - !₂[9, 0]‖}
    · obtain ⟨k, p, hp, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨u, rfl⟩ := ((hfe k).isInvertible_mfderiv b₀ p).surjective v
      obtain ⟨s, t, ht, h⟩ := hTo k p u
      refine ⟨s, t, ht, (hJT k p u).symm.trans ?_⟩
      rw [h, ← hKf]
      exact (map_add _ _ _).trans (congrArg₂ (· + ·) (map_smul _ _ _) (map_smul _ _ _))
    · exact ⟨0, 1, one_pos, by rw [hJX x hx]; simp⟩
  · by_cases hi : i ∈ range s
    · obtain ⟨k, rfl⟩ := hi
      have hz0 : z.1 ≠ 0 := norm_pos_iff.1 (by linarith)
      have hx := dilate_halfTurn_mem (ρ := 1) (by norm_num) hz hz'.le
      have h1 : e (s k) =ᶠ[𝓝 z] g k ∘ dilate ∘ halfTurn := by
        filter_upwards [(isOpen_lt continuous_const continuous_subtype_val.norm).mem_nhds hz,
          (isOpen_lt continuous_subtype_val.norm continuous_const).mem_nhds hz'] with y hy hy'
        exact (hg.eq_end k y hy (le_of_lt hy')).symm
      have h2 : ∀ v : Plane, (mfderiv (𝓡∂ 2) (𝓡∂ 2) (e (s k)) z v : Plane) =
          mfderiv (𝓡∂ 2) (𝓡∂ 2) (g k) (dilate (halfTurn z))
            (mfderiv (𝓡∂ 2) (𝓡∂ 2) (dilate ∘ halfTurn) z v) := DFunLike.congr_fun <|
        h1.mfderiv_eq.trans <| mfderiv_comp z
          ((hg.isLocalDiffeomorphAt k _ ⟨hρ.trans hx.1, hx.2⟩).mdifferentiableAt (by simp))
          ((dilate.mdifferentiable (by simp) _).comp z
            ((isLocalDiffeomorphAt_halfTurn hz0).mdifferentiableAt (by simp)))
      have h3 := he.isLocalDiffeomorphAt (s k) z hz (hz'.trans hR)
      refine ContinuousLinearMap.ext fun w => ?_
      obtain ⟨v, rfl⟩ := (h3.mfderivToContinuousLinearEquiv (by simp)).surjective w
      have h4 : ∀ y, y = e (s k) z → ∀ u : Plane, (J y u : Plane) = J (e (s k) z) u := by
        rintro _ rfl u
        rfl
      refine Eq.trans ?_ (h k z hz hz' v)
      refine ((congrArg (J (e (s k) z)) (h2 v)).trans ?_).trans (h2 (planeI v)).symm
      exact ((h4 _ (hg.eq_end k z hz hz'.le) _).symm.trans (hJg k _ hx _).symm).trans
        (congrArg (mfderiv (𝓡∂ 2) (𝓡∂ 2) (g k) (dilate (halfTurn z)))
          (mfderiv_dilate_halfTurn_planeI hz0 v).symm)
    · refine hJX _ fun hx => ?_
      obtain ⟨k, p, hp, hx⟩ := mem_iUnion.1 hx
      exact hg.ne_end k p.1 p.2 i hi z hz (hz'.trans hR) hx

end FurtherNotions.CircleCapping
