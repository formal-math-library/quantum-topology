/-
The compact cut model as a sutured manifold.
-/
import Canon.Bridge.Proofs.Sutured.EndFlow.InteriorModel
import Canon.Bridge.Proofs.Sutured.PieceBridge.OfSide
import Canon.Lemmas.FactorizationHomology.OpensEmbedding
import Canon.Lemmas.FloerTheory.SuturedDecomposition.DecomposedDiagram.SteepProfile
import Canon.Lemmas.Sutured.Decomposition.DecomposedDiagram.EndFunction
import Canon.Lemmas.Sutured.Decomposition.DecomposedDiagram.Model

/-!
# The model as a sutured manifold

A regular cut model, with its profile made even and steep, bounds a compact region of the
complement of the surface in the interior.  The region is a sutured manifold without tori: the
height is proportional to the coordinate across the annuli, and is beyond their width on `R±`.

## Main definitions

* `FarFloer.Sutured.CutData`: an end function with a regular cut model.
* `FarFloer.Sutured.CutData.IsModelCopy`: a sutured manifold identified with the region.

## Main results

* `FarFloer.Sutured.exists_cutData`
* `FarFloer.Sutured.CutData.exists_modelCopy`
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.Sutured

open _root_.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- An end function and a regular cut model of an adapted surface. -/
structure CutData (D : BalancedDiagram γ) (C : SurfaceCut D.Surface)
    (S : DecomposingSurface γ) where
  /-- The distance to the ends. -/
  rho : C.Decomposed → ℝ
  /-- The lines into the ends. -/
  line : C.Decomposed → ℝ → C.Decomposed
  /-- The ends. -/
  endPoint : C.Decomposed → M
  /-- The function on the pieces. -/
  radius : M → ℝ
  /-- The height along the pieces. -/
  level : M → ℝ
  /-- The least value of the profile. -/
  width : ℝ
  /-- The profile. -/
  profile : ℝ → ℝ
  /-- The surface is adapted. -/
  adapted : D.IsAdaptedTo C S
  /-- The end function. -/
  isEndFunction : D.IsEndFunction C rho line endPoint
  /-- The cut model. -/
  isCutModel : D.IsCutModel C S rho radius level width profile
  /-- The cut model is regular. -/
  isRegular : D.IsRegularCutModel S radius level width profile

/-- An adapted surface has an end function with a regular cut model. -/
theorem exists_cutData {D : BalancedDiagram γ} {C : SurfaceCut D.Surface}
    {S : DecomposingSurface γ} (ha : D.IsAdaptedTo C S) : Nonempty (CutData D C S) := by
  obtain ⟨ρ, L, E, hE⟩ := BalancedDiagram.exists_isEndFunction ha
  obtain ⟨R, H, δ, b, hM, hR⟩ := hE.exists_regularCutModel ha
  exact ⟨⟨ρ, L, E, R, H, δ, b, ha, hE, hM, hR⟩⟩

namespace CutData

variable {D : BalancedDiagram γ} {C : SurfaceCut D.Surface} {S : DecomposingSurface γ}
  (K : CutData D C S)

/-- The profile is a band profile. -/
theorem isBandProfile : IsBandProfile K.width K.profile where
  delta_mem := K.isCutModel.delta_mem
  contDiff := K.isRegular.contDiff_profile
  eq_on_band := K.isCutModel.profile_of_abs_le
  deriv_pos := K.isRegular.deriv_profile_pos
  deriv_neg := K.isRegular.deriv_profile_neg
  one_lt := K.isCutModel.one_lt_profile

/-- The compact region cut out by the steep profile. -/
def region : Set M :=
  {x | x ∈ (𝓡∂ 3).interior M \ S.carrier ∧
    steepProfile K.width K.profile (K.level x) ≤ K.radius x}

/-- The domain of the height. -/
def domain : Set M :=
  {x | x ∈ (𝓡∂ 3).interior M \ S.carrier ∧ K.width / 2 < K.radius x}

theorem isOpen_domain : IsOpen K.domain :=
  K.isCutModel.continuousOn_piece.isOpen_inter_preimage S.isOpen_interior_diff_carrier isOpen_Ioi

theorem radius_mem {x : M} (hx : x ∈ K.region) : K.radius x ∈ Icc K.width 1 :=
  ⟨(K.isBandProfile.delta_le_steepProfile _).trans hx.2, (K.isCutModel.mem_Ioc x hx.1).2⟩

theorem region_subset_domain : K.region ⊆ K.domain := fun x hx =>
  ⟨hx.1, by linarith [(K.radius_mem hx).1, K.isCutModel.delta_mem.1]⟩

theorem isCompact_region : IsCompact K.region := by
  have hle : K.region ⊆ {x | x ∈ (𝓡∂ 3).interior M \ S.carrier ∧
      K.profile (K.level x) ≤ K.radius x} :=
    fun x hx => ⟨hx.1, (K.isBandProfile.le_steepProfile _).trans hx.2⟩
  refine K.isCutModel.isCompact_model.of_isClosed_subset ?_ hle
  set A := {x | x ∈ (𝓡∂ 3).interior M \ S.carrier ∧ K.profile (K.level x) ≤ K.radius x}
  have hA : A ⊆ K.domain := fun x hx => ⟨hx.1, by
    linarith [K.isBandProfile.delta_le (K.level x), hx.2, K.isCutModel.delta_mem.1]⟩
  have he : K.region = A ∩ (fun x => steepProfile K.width K.profile (K.level x) - K.radius x) ⁻¹'
      Iic 0 := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Iic, sub_nonpos]
    exact ⟨fun hx => ⟨hle hx, hx.2⟩, fun hx => ⟨hx.1.1, hx.2⟩⟩
  rw [he]
  refine ContinuousOn.preimage_isClosed_of_isClosed ?_ K.isCutModel.isCompact_model.isClosed
    isClosed_Iic
  exact ((K.isBandProfile.contDiff_steepProfile.continuous.comp_continuousOn
    K.isCutModel.continuousOn_height).sub
      (K.isCutModel.continuousOn_piece.mono fun x hx => hx.1)).mono hA

/-- Zeros of the field are above every value of the profile at their height. -/
theorem steepProfile_lt_of_zero {x : M} (h0 : D.field x = 0) :
    steepProfile K.width K.profile (K.level x) < K.radius x := by
  obtain ⟨hH, hR⟩ := K.isCutModel.apply_zero x h0
  have hd := K.isCutModel.delta_mem
  rw [hR, K.isBandProfile.steepProfile_of_abs_le (by linarith)]
  have h2 : K.level x ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (K.level x)]
  nlinarith [mul_le_mul_of_nonneg_left h2 hd.1.le, hd.2]

variable {MN : Type} [TopologicalSpace MN] [ChartedSpace (EuclideanHalfSpace 3) MN]
  [IsManifold (𝓡∂ 3) ∞ MN] [CompactSpace MN] [T2Space MN]
  {oN : Manifold.Orientation (𝓡∂ 3) MN}

/-- The map `e` identifies the sutured manifold with the region, the coordinate across the annuli
being the level divided by `a`. -/
structure IsModelCopy (γN : SuturedManifold oN) (e : MN → M) (a : ℝ) : Prop where
  /-- The width is positive and small. -/
  width_mem : a ∈ Ioc (0 : ℝ) (1 / 4)
  /-- It is smooth. -/
  contMDiff : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ e
  /-- It is an immersion, also at the boundary. -/
  injective_mfderiv : ∀ x, Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) e x)
  /-- It is an embedding. -/
  isEmbedding : Topology.IsEmbedding e
  /-- Its image is the region. -/
  range_eq : range e = K.region
  /-- The boundary goes to the edge of the region. -/
  mem_boundary_iff : ∀ x, x ∈ (𝓡∂ 3).boundary MN ↔
    steepProfile K.width K.profile (K.level (e x)) = K.radius (e x)
  /-- It keeps the orientation in the interior. -/
  preservesAt : ∀ x, (𝓡∂ 3).IsInteriorPoint x → oN.PreservesAt o e x
  /-- There are no tori. -/
  tori_eq : γN.tori = ∅
  /-- The level is proportional to the coordinate across the annuli. -/
  level_collar : ∀ i z, ∀ t ∈ Icc (-1 : ℝ) 1, K.level (e (γN.collar i (z, t))) = a * t
  /-- It is beyond the width on `R₊`. -/
  le_level : ∀ x ∈ γN.rPlus, a ≤ K.level (e x)
  /-- It is below the width on `R₋`. -/
  level_le : ∀ x ∈ γN.rMinus, K.level (e x) ≤ -a

/-- The region is a sutured manifold. -/
theorem exists_modelCopy :
    ∃ (MN : Type) (_ : TopologicalSpace MN) (_ : ChartedSpace (EuclideanHalfSpace 3) MN)
      (_ : IsManifold (𝓡∂ 3) ∞ MN) (_ : CompactSpace MN) (_ : T2Space MN)
      (oN : Manifold.Orientation (𝓡∂ 3) MN) (γN : SuturedManifold oN) (e : MN → M) (a : ℝ),
      K.IsModelCopy γN e a := by
  obtain ⟨P, _, _, _, _, κ, hκ⟩ := EndFlow.exists_interiorModel M
  have : IsManifold (𝓡 3) 1 P := IsManifold.of_le (n := ∞) (by simp)
  let N : TopologicalSpace.Opens P :=
    ⟨κ ⁻¹' K.domain, K.isOpen_domain.preimage hκ.contMDiff.continuous⟩
  let ι : N → M := κ ∘ Subtype.val
  have hιl : IsLocalDiffeomorph (𝓡 3) (𝓡∂ 3) ∞ ι := fun x =>
    IsLocalDiffeomorphAt.comp (𝓡∂ 3) M (FactorizationHomology.isLocalDiffeomorph_opens_val N x)
      (hκ.isLocalDiffeomorph x.1)
  have hι : ContMDiff (𝓡 3) (𝓡∂ 3) ∞ ι := hιl.contMDiff
  have hιd : ∀ x, Bijective (mfderiv (𝓡 3) (𝓡∂ 3) ι x) := fun x =>
    (hιl.mfderivToContinuousLinearEquiv (by simp) x).bijective
  have hιe : Topology.IsEmbedding ι :=
    hκ.isOpenEmbedding.isEmbedding.comp Topology.IsEmbedding.subtypeVal
  have hιr : range ι = K.domain := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.2
    · intro hx
      obtain ⟨p, rfl⟩ := hκ.range_eq.superset hx.1.1
      exact ⟨⟨p, hx⟩, rfl⟩
  have : SecondCountableTopology (EuclideanHalfSpace 3) := (𝓡∂ 3).secondCountableTopology
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have : SecondCountableTopology N := hιe.secondCountableTopology
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  let o₀ : Manifold.Orientation (𝓡 3) N := o.comap ι (hι.of_le (by simp)) hιd
  have hb := K.isBandProfile
  set R : N → ℝ := K.radius ∘ ι
  set H : N → ℝ := K.level ∘ ι
  set B : ℝ → ℝ := steepProfile K.width K.profile
  have hRat : ∀ y : N, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ K.radius (ι y) := fun y =>
    K.isRegular.contMDiffOn_piece.contMDiffAt (S.isOpen_interior_diff_carrier.mem_nhds y.2.1)
  have hHat : ∀ y : N, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ K.level (ι y) := fun y =>
    K.isRegular.contMDiffOn_height.contMDiffAt (K.isOpen_domain.mem_nhds y.2)
  have hR : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ R := fun y => (hRat y).comp y (hι y)
  have hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H := fun y => (hHat y).comp y (hι y)
  set h : N → ℝ := fun y => R y - B (H y)
  set s : N → ℝ := fun y => 4 * H y
  have hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h :=
    hR.sub (hb.contDiff_steepProfile.contMDiff.comp hH)
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s := contMDiff_const.mul hH
  -- the differentials on the edge
  have key : ∀ y : N, h y = 0 → ∃ (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ)
      (w : EuclideanSpace ℝ (Fin 3)),
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun x => (h x, s x)) y = L ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h y = (ContinuousLinearMap.fst ℝ ℝ ℝ).comp L ∧
      (H y ≠ 0 → (L w).1 ≠ 0) ∧ (|H y| ≤ 1 / 4 → Surjective L) := by
    intro y hy
    set q := ι y
    have hq : q ∈ K.domain := y.2
    have hne : D.field q ≠ 0 := fun h0 => by
      have := K.steepProfile_lt_of_zero h0
      simp only [h, R, H, B, comp_apply] at hy
      linarith
    let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡 3) (𝓡∂ 3) ι y
    let Fq : EuclideanSpace ℝ (Fin 3) := D.field q
    obtain ⟨w, hw⟩ : ∃ w, A w = Fq := (hιd y).2 Fq
    let r : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) K.radius q
    let l : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) K.level q
    have hr : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) R y (r.comp A) :=
      ((hRat y).mdifferentiableAt (by simp)).hasMFDerivAt.comp y
        ((hι y).mdifferentiableAt (by simp)).hasMFDerivAt
    have hl : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) H y (l.comp A) :=
      ((hHat y).mdifferentiableAt (by simp)).hasMFDerivAt.comp y
        ((hι y).mdifferentiableAt (by simp)).hasMFDerivAt
    set k : ℝ := deriv B (H y)
    have hB : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun x => B (H x)) y (k • l.comp A) := by
      have hd' := ((hb.contDiff_steepProfile.differentiable (by simp)) (H y)).hasDerivAt
      refine (hd'.hasFDerivAt.hasMFDerivAt.comp y hl).congr_mfderiv ?_
      ext v
      show (l (A v)) * k = k * l (A v)
      exact mul_comm _ _
    have hdh : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) h y (r.comp A - k • l.comp A) := hr.sub hB
    have hds : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) s y ((4 : ℝ) • l.comp A) := hl.const_smul (4 : ℝ)
    refine ⟨(r.comp A - k • l.comp A).prod ((4 : ℝ) • l.comp A), w, ?_,
      hdh.mfderiv, fun hH0 => ?_, fun hsmall v => ?_⟩
    · have hp := hdh.prodMk hds
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hp
      refine HasMFDerivAt.mfderiv ?_
      exact hp
    · show r (A w) - k * l (A w) ≠ 0
      have hrw : r Fq = 0 := K.isRegular.mfderiv_piece_field q hq.1
      have hlw : 0 < l Fq := K.isRegular.mfderiv_height_pos q hq.1 hq.2 hne
      have hk : k ≠ 0 := by
        rcases lt_or_gt_of_ne hH0 with h' | h'
        · exact (hb.deriv_steepProfile_neg h').ne
        · exact (hb.deriv_steepProfile_pos h').ne'
      rw [hw, hrw, zero_sub, neg_ne_zero]
      exact mul_ne_zero hk hlw.ne'
    · have hsmall' : |K.level q| ≤ 1 / 4 := hsmall
      have hR2 : K.radius q ≤ 1 / 2 := by
        have he : K.radius q = B (H y) := sub_eq_zero.1 hy
        rw [he, show B (H y) = _ from
          hb.steepProfile_of_abs_le
            (show |H y| ≤ 1 / 2 by linarith [show |H y| ≤ 1 / 4 from hsmall])]
        have hd := K.isCutModel.delta_mem
        have h2 : H y ^ 2 ≤ 1 := by
          rw [← sq_abs]
          nlinarith [abs_nonneg (H y), show |H y| ≤ 1 / 4 from hsmall]
        nlinarith [mul_le_mul_of_nonneg_left h2 hd.1.le, hd.2]
      obtain ⟨u, hu⟩ : ∃ u, r u ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact K.isRegular.mfderiv_piece_ne_zero q hq.1 hR2 (ContinuousLinearMap.ext hcon)
      obtain ⟨u', hu'⟩ : ∃ u', A u' = u := (hιd y).2 u
      have hrw : r Fq = 0 := K.isRegular.mfderiv_piece_field q hq.1
      have hlw : 0 < l Fq := K.isRegular.mfderiv_height_pos q hq.1 hq.2 hne
      set α : ℝ := (v.1 + k * (v.2 / 4)) / r u
      set β : ℝ := (v.2 / 4 - α * l u) / l Fq
      refine ⟨α • u' + β • w, Prod.ext ?_ ?_⟩
      · show r (A (α • u' + β • w)) - k * l (A (α • u' + β • w)) = v.1
        simp only [map_add, map_smul, hu', hw, hrw, smul_eq_mul]
        simp only [α, β]
        field_simp
        ring
      · show (4 : ℝ) * l (A (α • u' + β • w)) = v.2
        simp only [map_add, map_smul, hu', hw, smul_eq_mul]
        simp only [β]
        field_simp
        ring
  have hside : Canon.Chartwise.IsCompactSide h := by
    refine ⟨hh, fun y hy h0 => ?_, ?_⟩
    · obtain ⟨L, w, hL, hL1, hw, hsurj⟩ := key y hy
      rw [hL1] at h0
      by_cases hH0 : H y = 0
      · obtain ⟨v, hv⟩ := hsurj (by rw [hH0]; norm_num) (1, 0)
        have h1 : (L v).1 = 0 := DFunLike.congr_fun h0 v
        rw [hv] at h1
        exact one_ne_zero h1
      · exact hw hH0 (DFunLike.congr_fun h0 w)
    · refine hιe.isInducing.isCompact_iff.2 ?_
      have he : ι '' {y | 0 ≤ h y} = K.region := by
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨y.2.1, sub_nonneg.1 hy⟩
        · intro hx
          obtain ⟨y, rfl⟩ := hιr.superset (K.region_subset_domain hx)
          exact ⟨y, sub_nonneg.2 hx.2, rfl⟩
      rw [he]
      exact K.isCompact_region
  obtain ⟨MN, _, _, _, _, _, oN, γN, eN, hc⟩ := exists_sideCopy o₀ hside hs fun y hy hsy => by
    obtain ⟨L, w, hL, -, -, hsurj⟩ := key y hy
    rw [hL]
    refine hsurj ?_
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 4 by norm_num)] at hsy
    linarith
  obtain ⟨η, hη, hA, hP, hm⟩ := hc.exists_width
  refine ⟨MN, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, oN, γN,
    ι ∘ eN, η / 4, ⟨⟨by linarith [hη.1], by linarith [hη.2]⟩, hι.comp hc.contMDiff, fun x => ?_,
    hιe.comp hc.isEmbedding, ?_, fun x => ?_, fun x hx => ?_, hc.tori_eq, fun i z t ht => ?_,
    fun x hx => ?_, fun x hx => ?_⟩⟩
  · rw [mfderiv_comp x ((hι _).mdifferentiableAt (by simp))
      ((hc.contMDiff x).mdifferentiableAt (by simp))]
    exact (hιd _).1.comp (hc.injective_mfderiv x)
  · rw [range_comp, hc.range_eq]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2.1, sub_nonneg.1 hy⟩
    · intro hx
      obtain ⟨y, rfl⟩ := hιr.superset (K.region_subset_domain hx)
      exact ⟨y, sub_nonneg.2 hx.2, rfl⟩
  · show _ ↔ B (H (eN x)) = R (eN x)
    rw [← hc.isEmbedding.injective.mem_set_image, hc.image_boundary]
    show h (eN x) = 0 ↔ _
    rw [sub_eq_zero, eq_comm]
  · exact (Manifold.Orientation.preserves_comap o ι (hι.of_le (by simp)) hιd (eN x)).comp
      (hc.preservesAt x hx) ((hι _).mdifferentiableAt (by simp))
      ((hc.contMDiff x).mdifferentiableAt (by simp))
  · have h1 : 4 * H (eN (γN.collar i (z, t))) = η * t := hA i z t ht
    show H (eN (γN.collar i (z, t))) = η / 4 * t
    linarith
  · have h1 : η ≤ 4 * H (eN x) := hP x hx
    show η / 4 ≤ H (eN x)
    linarith
  · have h1 : 4 * H (eN x) ≤ -η := hm x hx
    show H (eN x) ≤ -(η / 4)
    linarith

end CutData

end FarFloer.Sutured

end
