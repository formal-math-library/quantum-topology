/-
Compact surfaces with circles of directions in the place of punctures.
-/
import Canon.Lemmas.FurtherTheorems.FibredClass.RayMap
import Canon.Lemmas.Surface.CompletionPieces
import Canon.Lemmas.Surface.FlatCover.Model
import Canon.Lemmas.Surface.GenusReduction
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Blowing up the punctures of a pair of foliations

A transverse pair of measured foliations on a punctured surface `S` has coordinates at the
punctures in which stretched maps carry rays to rays.  So `S` can be completed by a circle of
directions at every puncture, and every stretched map extends to the completion.

## Main definitions and results

* `FurtherTheorems.FibredClass.IsBlowUp`: a completion whose collars are rays of the coordinates.
* `FurtherTheorems.FibredClass.exists_isBlowUp_comp`: every compact completion of the surface by
  circles is one, after a change of the embedding within its homotopy class.
* `FurtherTheorems.FibredClass.IsBlowUp.exists_homeomorph`: stretched maps extend.
* `FurtherTheorems.FibredClass.exists_isBlowUp_homotopic`: a homeomorphism of a compact surface which
  is homotopic to a stretched map on the open piece is homotopic to such an extension.
-/

open Complex Filter Jordan Metric RadialCollapse Set Surface Topology
open scoped NNReal

universe u

namespace FurtherTheorems.FibredClass

section Points

/-- Extended by the identity, a map read in an open embedding is continuous where it is continuous
in the embedding, if it is the identity off a set with closed image. -/
theorem continuousAt_extend {E M : Type*} [TopologicalSpace E] [TopologicalSpace M] {D : E → M}
    (hD : IsOpenEmbedding D) {f : E → E} {K : Set E} (hK : IsClosed (D '' K))
    (hf : ∀ x ∉ K, f x = x) {y : M} (hy : ∀ x, D x = y → ContinuousAt f x) :
    ContinuousAt (Function.extend D (D ∘ f) id) y := by
  by_cases h : y ∈ range D
  · obtain ⟨x, rfl⟩ := h
    rw [← hD.continuousAt_iff, Function.extend_comp hD.injective]
    exact hD.continuous.continuousAt.comp (hy x rfl)
  · refine continuousAt_id.congr ?_
    filter_upwards [hK.isOpen_compl.mem_nhds fun h' => h (image_subset_range _ _ h')] with z hz
    by_cases hzr : z ∈ range D
    · obtain ⟨x, rfl⟩ := hzr
      rw [hD.injective.extend_apply, Function.comp_apply, hf x fun hx => hz ⟨x, hx, rfl⟩, id]
    · rw [Function.extend_apply' _ _ _ hzr]

/-- Polar coordinates outside the unit disc. -/
noncomputable def polarOutside (κ : Type*) [TopologicalSpace κ] :
    κ × Circle × ℝ≥0 ≃ₜ {y : κ × ℂ // 1 ≤ ‖y.2‖} where
  toFun y := ⟨(y.1, (1 + y.2.2 : ℝ) * y.2.1), by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real]
    exact le_abs.2 (Or.inl (le_add_of_nonneg_right y.2.2.2))⟩
  invFun y := (y.1.1, dir y.1.2,
    ⟨‖y.1.2‖ - 1, sub_nonneg.2 y.2⟩)
  left_inv y := by
    have h : (0 : ℝ) < 1 + y.2.2 := by positivity
    refine Prod.ext rfl (Prod.ext (Circle.ext ?_) (NNReal.coe_injective ?_))
    · exact congrArg _ (dir_ofReal_mul h y.2.1)
    · change ‖((1 + y.2.2 : ℝ) : ℂ) * y.2.1‖ - 1 = y.2.2
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg h.le,
        add_sub_cancel_left]
  right_inv y := by
    refine Subtype.ext (Prod.ext rfl ?_)
    change ((1 + (‖y.1.2‖ - 1) : ℝ) : ℂ) * dir y.1.2 = y.1.2
    rw [add_sub_cancel, norm_mul_dir (norm_pos_iff.1 (one_pos.trans_le y.2))]
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_fst.prodMk ?_) _
    fun_prop
  continuous_invFun := by
    refine (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuousOn_dir.comp_continuous (by fun_prop) fun y =>
        norm_pos_iff.1 (one_pos.trans_le y.2)).prodMk (Continuous.subtype_mk (by fun_prop) _))

/-- **Blowing up points.**  Points of a compact surface may be replaced by circles of
directions. -/
theorem exists_blowUp_points {M : Type u} {S κ : Type*} [TopologicalSpace M] [CompactSpace M]
    [T2Space M] [TopologicalSpace S] [TopologicalSpace κ] [CompactSpace κ] {D : κ × ℂ → M}
    (hD : IsOpenEmbedding D) {ι : S → M} (hι : IsOpenEmbedding ι)
    (hr : range ι = (D '' {y | y.2 = 0})ᶜ) :
    ∃ (F : Type u) (_ : TopologicalSpace F) (_ : CompactSpace F) (_ : T2Space F) (j : S → F)
      (c : κ × Circle × ℝ≥0 → F), IsCircleCompletion j c ∧
        ∀ x y, j x = c y → ι x = D (y.1, (push 1 (1 + y.2.2) : ℝ) * y.2.1) := by
  have hN : IsOpen (D '' {y | ‖y.2‖ < 1}) :=
    hD.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)
  have hK : IsClosed (D '' (univ ×ˢ closedBall 0 2)) :=
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image hD.continuous).isClosed
  have hKn : ∀ y : κ × ℂ, y ∉ univ ×ˢ closedBall 0 2 → 1 + 1 ≤ ‖y.2‖ := fun y hy => by
    have : ¬ ‖y.2‖ ≤ 2 := fun h => hy ⟨mem_univ _, mem_closedBall_zero_iff.2 h⟩
    linarith
  set f : κ × ℂ → κ × ℂ := Prod.map id (pushMap 1) with hf
  set g : κ × ℂ → κ × ℂ := Prod.map id (pullMap 1) with hg
  set U := Function.extend D (D ∘ f) id with hU
  set V := Function.extend D (D ∘ g) id with hV
  have hUD : ∀ y, U (D y) = D (f y) := hD.injective.extend_apply _ _
  have hVD : ∀ y, V (D y) = D (g y) := hD.injective.extend_apply _ _
  have hU' : ∀ z ∉ range D, U z = z := fun z hz => Function.extend_apply' _ _ _ hz
  have hV' : ∀ z ∉ range D, V z = z := fun z hz => Function.extend_apply' _ _ _ hz
  have hUV : ∀ x, U (V (ι x)) = ι x := fun x => by
    by_cases hx : ι x ∈ range D
    · obtain ⟨y, hy⟩ := hx
      have hy0 : y.2 ≠ 0 := fun h => by
        have : ι x ∈ (D '' {y | y.2 = 0})ᶜ := hr ▸ mem_range_self x
        exact this ⟨y, h, hy⟩
      rw [← hy, hVD, hUD]
      exact congrArg D (Prod.ext rfl (pushMap_pullMap one_pos hy0))
    · rw [hV' _ hx, hU' _ hx]
  have hVm : ∀ x, V (ι x) ∈ (D '' {y | ‖y.2‖ < 1})ᶜ := fun x => by
    by_cases hx : ι x ∈ range D
    · obtain ⟨y, hy⟩ := hx
      have hy0 : y.2 ≠ 0 := fun h => by
        have : ι x ∈ (D '' {y | y.2 = 0})ᶜ := hr ▸ mem_range_self x
        exact this ⟨y, h, hy⟩
      rw [← hy, hVD, mem_compl_iff, hD.injective.mem_set_image]
      change ¬ ‖pullMap 1 y.2‖ < 1
      rw [norm_pullMap one_pos hy0, not_lt]
      exact (one_lt_pull one_pos (norm_pos_iff.2 hy0)).le
    · rw [hV' _ hx]
      exact fun h => hx (image_subset_range _ _ h)
  -- the collapse
  have hFc : IsCompact (D '' {y | ‖y.2‖ < 1})ᶜ := hN.isClosed_compl.isCompact
  have := isCompact_iff_compactSpace.1 hFc
  have hmem : ∀ y, D y ∈ (D '' {y | ‖y.2‖ < 1})ᶜ ↔ 1 ≤ ‖y.2‖ := fun y => by
    rw [mem_compl_iff, hD.injective.mem_set_image, mem_ofPred_eq, not_lt]
  have hπ : Continuous fun z : ↥(D '' {y | ‖y.2‖ < 1})ᶜ => U z := by
    refine continuous_iff_continuousAt.2 fun z => ContinuousAt.comp (g := U) ?_
      continuous_subtype_val.continuousAt
    refine continuousAt_extend (f := f) hD hK
      (fun y hy => Prod.ext rfl (pushMap_of_le one_pos (hKn y hy))) fun y hy => ?_
    have hy0 : y.2 ≠ 0 := norm_pos_iff.1 (one_pos.trans_le ((hmem y).1 (hy ▸ z.2)))
    exact continuousAt_fst.prodMk (((continuousOn_pushMap 1).continuousAt
      (isOpen_ne.mem_nhds hy0)).comp continuousAt_snd)
  set c : κ × Circle × ℝ≥0 → ↥(D '' {y | ‖y.2‖ < 1})ᶜ := fun y =>
    ⟨D (polarOutside κ y), (hmem _).2 (polarOutside κ y).2⟩ with hc
  have hcD : IsEmbedding fun y => D (polarOutside κ y) :=
    hD.isEmbedding.comp (IsEmbedding.subtypeVal.comp (polarOutside κ).isEmbedding)
  have hce : IsOpenEmbedding c := by
    refine ⟨IsEmbedding.of_comp (hcD.continuous.subtype_mk _) continuous_subtype_val hcD, ?_⟩
    have : range c = Subtype.val ⁻¹' range D := by
      ext z
      refine ⟨?_, ?_⟩
      · rintro ⟨y, rfl⟩
        exact mem_range_self _
      · rintro ⟨y, hy⟩
        obtain ⟨x, hx⟩ := (polarOutside κ).surjective ⟨y, (hmem y).1 (hy ▸ z.2)⟩
        exact ⟨x, Subtype.ext (by rw [hc]; dsimp only; rw [hx, hy])⟩
    rw [this]
    exact hD.isOpen_range.preimage continuous_subtype_val
  set j : S → ↥(D '' {y | ‖y.2‖ < 1})ᶜ := fun x => ⟨V (ι x), hVm x⟩ with hj
  have hjc : Continuous j := by
    refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun x =>
      ContinuousAt.comp (g := V) ?_ hι.continuous.continuousAt) _
    refine continuousAt_extend (f := g) hD hK
      (fun y hy => Prod.ext rfl (pullMap_of_le one_pos (hKn y hy))) fun y hy => ?_
    have hy0 : y.2 ≠ 0 := fun h => by
      have : ι x ∈ (D '' {y | y.2 = 0})ᶜ := hr ▸ mem_range_self x
      exact this ⟨y, h, hy⟩
    exact continuousAt_fst.prodMk (((continuousOn_pullMap 1).continuousAt
      (isOpen_ne.mem_nhds hy0)).comp continuousAt_snd)
  have hπj : (fun z : ↥(D '' {y | ‖y.2‖ < 1})ᶜ => U z) ∘ j = ι := funext hUV
  have hje : IsEmbedding j := IsEmbedding.of_comp hjc hπ (hπj ▸ hι.isEmbedding)
  -- the collapse undone off the circles
  have hπc : ∀ y, U (c y) = D (y.1, (push 1 (1 + y.2.2) : ℝ) * y.2.1) := fun y => by
    have h : (0 : ℝ) < 1 + y.2.2 := by positivity
    have hn : ‖((1 + y.2.2 : ℝ) : ℂ) * y.2.1‖ = 1 + y.2.2 := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg h.le]
    refine (hUD _).trans (congrArg D (Prod.ext rfl ?_))
    change pushMap 1 (((1 + y.2.2 : ℝ) : ℂ) * y.2.1) = _
    rw [pushMap, hn, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ h.ne']
  have hVU : ∀ z : ↥(D '' {y | ‖y.2‖ < 1})ᶜ, z ∉ c '' {y | y.2.2 = 0} →
      V (U z) = z ∧ U z ∈ range ι := fun z hz => by
    by_cases hzr : (z : M) ∈ range D
    · obtain ⟨y, hy⟩ := hzr
      have hy1 : 1 ≤ ‖y.2‖ := (hmem y).1 (hy ▸ z.2)
      have hy2 : 1 < ‖y.2‖ := hy1.lt_of_ne fun h => hz (by
        obtain ⟨x, hx⟩ := (polarOutside κ).surjective ⟨y, hy1⟩
        refine ⟨x, ?_, Subtype.ext (by rw [hc]; dsimp only; rw [hx, hy])⟩
        have h1 := congrArg (fun y => ((polarOutside κ).symm y).2.2) hx
        simp only [Homeomorph.symm_apply_apply] at h1
        exact h1.trans (NNReal.coe_injective (sub_eq_zero.2 h.symm)))
      rw [← hy, hUD, hVD]
      refine ⟨congrArg D (Prod.ext rfl (pullMap_pushMap one_pos hy2)), ?_⟩
      rw [hr, mem_compl_iff, hD.injective.mem_set_image]
      change ¬ pushMap 1 y.2 = 0
      rw [← norm_eq_zero, norm_pushMap one_pos hy2]
      exact (push_pos one_pos hy2).ne'
    · rw [hU' _ hzr, hV' _ hzr, hr]
      exact ⟨rfl, fun h => hzr (image_subset_range _ _ h)⟩
  have hjr : range j = (c '' {y | y.2.2 = 0})ᶜ := by
    refine Subset.antisymm ?_ fun z hz => ?_
    · rintro _ ⟨x, rfl⟩ ⟨y, hy, hyx⟩
      have h1 : ι x = U (c y) := by rw [hyx]; exact (hUV x).symm
      have h2 : ι x ∈ (D '' {y | y.2 = 0})ᶜ := hr ▸ mem_range_self x
      refine h2 ⟨_, ?_, (h1.trans (hπc y)).symm⟩
      have : push 1 1 = 0 := by simp [push]
      simp [show y.2.2 = 0 from hy, this]
    · obtain ⟨h1, x, hx⟩ := hVU z hz
      exact ⟨x, Subtype.ext (by rw [hj]; dsimp only; rw [hx, h1])⟩
  refine ⟨_, _, this, inferInstance, j, c, ⟨⟨hje, ?_⟩, hce, fun z => ?_⟩, fun x y h => ?_⟩
  · rw [hjr]
    have h1 : {y : κ × Circle × ℝ≥0 | y.2.2 = 0} = univ ×ˢ univ ×ˢ {0} := by ext; simp
    rw [h1]
    exact ((isCompact_univ.prod (isCompact_univ.prod isCompact_singleton)).image
      hce.continuous).isClosed.isOpen_compl
  · rw [hjr]
    exact ⟨fun h q u hz => h ⟨(q, u, 0), rfl, hz⟩, fun h ⟨y, hy, hyz⟩ =>
      h y.1 y.2.1 (by rw [← show y.2.2 = 0 from hy, hyz])⟩
  · rw [← hπc, ← h]
    exact (hUV x).symm

end Points

section Extension

variable {S F S' F' : Type*} [TopologicalSpace S] [TopologicalSpace F] [TopologicalSpace S']
  [TopologicalSpace F'] {j : S → F} {j' : S' → F'}

/-- A homeomorphism between dense subspaces which has limits everywhere, as has its inverse,
extends to a homeomorphism. -/
theorem exists_homeomorph_of_tendsto [T3Space F] [T3Space F'] (hj : IsDenseInducing j)
    (hj' : IsDenseInducing j') (φ : S ≃ₜ S')
    (h : ∀ b, ∃ b', Tendsto (fun x => j' (φ x)) (comap j (𝓝 b)) (𝓝 b'))
    (h' : ∀ b, ∃ b', Tendsto (fun x => j (φ.symm x)) (comap j' (𝓝 b)) (𝓝 b')) :
    ∃ Φ : F ≃ₜ F', ∀ x, Φ (j x) = j' (φ x) := by
  have h1 := fun x => hj.extend_eq (hj'.continuous.comp φ.continuous) x
  have h2 := fun x => hj'.extend_eq (hj.continuous.comp φ.symm.continuous) x
  have h3 := hj.continuous_extend h
  have h4 := hj'.continuous_extend h'
  refine ⟨⟨⟨hj.extend fun x => j' (φ x), hj'.extend fun x => j (φ.symm x), fun b => ?_,
    fun b => ?_⟩, h3, h4⟩, h1⟩
  · refine congrFun (Continuous.ext_on hj.dense (h4.comp h3) continuous_id ?_) b
    rintro _ ⟨x, rfl⟩
    exact (congrArg _ (h1 x)).trans ((h2 _).trans (congrArg j (φ.symm_apply_apply x)))
  · refine congrFun (Continuous.ext_on hj'.dense (h3.comp h4) continuous_id ?_) b
    rintro _ ⟨x, rfl⟩
    exact (congrArg _ (h2 x)).trans ((h1 _).trans (congrArg j' (φ.apply_symm_apply x)))

end Extension

/-- Disjoint coordinate discs as one open embedding. -/
theorem isOpenEmbedding_discs {κ M : Type*} [TopologicalSpace κ] [DiscreteTopology κ]
    [TopologicalSpace M] {H : κ → OpenPartialHomeomorph M ℂ}
    (hd : Pairwise fun q q' => Disjoint (H q).source (H q').source) {R : κ → ℝ} (hR : ∀ q, 0 < R q)
    (hRH : ∀ q, ball 0 (R q) ⊆ (H q).target) :
    IsOpenEmbedding fun y : κ × ℂ =>
      (H y.1).symm (OpenPartialHomeomorph.univBall (0 : ℂ) (R y.1) y.2) := by
  have h1 : ∀ q z, OpenPartialHomeomorph.univBall (0 : ℂ) (R q) z ∈ ball 0 (R q) := fun q z => by
    have := (OpenPartialHomeomorph.univBall (0 : ℂ) (R q)).map_source (x := z) (by simp)
    rwa [OpenPartialHomeomorph.univBall_target _ (hR q)] at this
  have h2 : ∀ q, IsOpenEmbedding fun z => (H q).symm
      (OpenPartialHomeomorph.univBall (0 : ℂ) (R q) z) := fun q => by
    refine OpenPartialHomeomorph.isOpenEmbedding
      ((OpenPartialHomeomorph.univBall (0 : ℂ) (R q)).trans (H q).symm) ?_
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.univBall_source, univ_inter]
    exact eq_univ_of_forall fun z => hRH q (h1 q z)
  refine .of_continuous_injective_isOpenMap
    (continuous_prod_of_discrete_left.2 fun q => (h2 q).continuous) ?_ ?_
  · rintro ⟨q, z⟩ ⟨q', z'⟩ h
    have hq : q = q' := by
      by_contra hne
      refine disjoint_left.1 (hd hne) ((H q).map_target (hRH q (h1 q z))) ?_
      dsimp only at h
      rw [h]
      exact (H q').map_target (hRH q' (h1 q' z'))
    subst hq
    exact Prod.ext rfl ((h2 q).injective h)
  · refine isOpenMap_iff_nhds_le.2 ?_
    rintro ⟨q, z⟩
    rw [nhds_prod_eq, nhds_discrete κ, pure_prod, map_map]
    exact ((h2 q).map_nhds_eq z).ge

/-- The radial homeomorphism onto a disc on a ray. -/
theorem univBall_real_mul {R : ℝ} (hR : 0 < R) (s : ℝ) (u : Circle) :
    OpenPartialHomeomorph.univBall (0 : ℂ) R (s * u) = (R * s / √(1 + s ^ 2) : ℝ) * u := by
  rw [OpenPartialHomeomorph.univBall, dif_pos hR]
  change OpenPartialHomeomorph.unitBallBall (0 : ℂ) R hR (OpenPartialHomeomorph.univUnitBall _) = _
  rw [OpenPartialHomeomorph.unitBallBall_apply, OpenPartialHomeomorph.univUnitBall_apply]
  rw [norm_mul, norm_real, Circle.norm_coe, mul_one, Real.norm_eq_abs, sq_abs, vadd_eq_add,
    add_zero, real_smul, real_smul]
  push_cast
  ring

section Foliations

variable {S : Type*} {Sbar : Type u} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar}
  {F : TransverseMeasuredFoliations ι}

/-- The inverse of a stretched map is stretched by the inverse factor. -/
theorem isStretchedBy_symm {φ : S ≃ₜ S} {d : ℝ} (hd : d ≠ 0) (h : F.IsStretchedBy φ d) :
    F.IsStretchedBy φ.symm d⁻¹ := by
  refine ⟨?_, fun e he e' he' x hx hx' => ?_⟩
  · conv_lhs => rw [← h.1, ← image_comp]
    simp
  · obtain ⟨σ, τ, a, b, hab⟩ := h.2 e' he' e he (φ.symm x) hx' (by simpa using hx)
    have hs : ∀ σ : ℤˣ, ((σ : ℤ) : ℝ) * (σ : ℤ) = 1 := fun σ => by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
    refine ⟨σ, τ, -((σ : ℤ) * d⁻¹ * a), -((τ : ℤ) * d * b), ?_⟩
    filter_upwards [φ.symm.continuous.continuousAt.eventually hab] with w ⟨h1, h2⟩
    rw [φ.apply_symm_apply] at h1 h2
    rw [h1, h2]
    rw [inv_inv]
    constructor
    · linear_combination (-(e' (φ.symm w)).re) * (d⁻¹ * d) * hs σ -
        (e' (φ.symm w)).re * inv_mul_cancel₀ hd
    · linear_combination (-(e' (φ.symm w)).im) * (d * d⁻¹) * hs τ -
        (e' (φ.symm w)).im * mul_inv_cancel₀ hd

/-- A homeomorphism of a punctured surface extends over the punctures. -/
theorem exists_extension [CompactSpace Sbar] (F : TransverseMeasuredFoliations ι) (φ : S ≃ₜ S) :
    ∃ φb : Sbar ≃ₜ Sbar, (∀ x, φb (ι x) = ι (φ x)) ∧ ∀ q ∉ range ι, φb q ∉ range ι := by
  have := F.t2Space
  have hι := F.isOpenEmbedding
  have hE : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat
  have hch : ∀ q ∈ (range ι)ᶜ, ∃ e : OpenPartialHomeomorph Sbar ℂ, q ∈ e.source := fun q hq => by
    obtain ⟨-, e, -, -, h, -⟩ := F.prongs q (Or.inr hq)
    exact ⟨e, h⟩
  set e : S ≃ₜ ↥(range ι)ᶜᶜ := hι.toHomeomorph.trans (Homeomorph.setCongr (compl_compl _).symm)
  obtain ⟨φb, h1, h2⟩ := PunctureExtension.exists_homeomorph_extending_of_charts hE hE
    F.finite_punctures F.finite_punctures hch hch (e.symm.trans (φ.trans e))
  refine ⟨φb, fun x => ?_, fun q hq => h2.subset (mem_image_of_mem φb hq)⟩
  have h3 := h1 (e x)
  simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply] at h3
  exact h3

/-- A puncture as a special point. -/
def cusp (q : ↥(range ι)ᶜ) : flatSpecial F := ⟨q, Or.inr q.2⟩

/-- The special point of a puncture is the puncture. -/
@[simp]
theorem coe_cusp (q : ↥(range ι)ᶜ) : (cusp q : flatSpecial F).1 = q := rfl

/-- Different punctures are different special points. -/
theorem cusp_injective : Function.Injective (cusp : ↥(range ι)ᶜ → flatSpecial F) := fun _ _ h =>
  Subtype.ext (congrArg (fun q : flatSpecial F => (q : Sbar)) h)

/-- The space `X` completes the punctured surface `S` by a circle of directions at every puncture:
the collars consist of rays in the coordinates of the stars. -/
structure IsBlowUp {X : Type*} [TopologicalSpace X] (M : FlatStars F) (j : S → X)
    (c : ↥(range ι)ᶜ × Circle × ℝ≥0 → X) : Prop extends IsCircleCompletion j c where
  /-- The radius of a point of a collar. -/
  exists_radius : ∀ q : ↥(range ι)ᶜ, ∃ μ : ℝ≥0 → ℝ, Continuous μ ∧ μ 0 = 0 ∧
    ∀ x u t, j x = c (q, u, t) → 0 < μ t ∧ ι x ∈ (M.star (cusp q)).source ∧
      M.star (cusp q) (ι x) = μ t * u

/-- **The compact surface of a pair of foliations.**  A punctured surface with a transverse pair of
measured foliations has a compact completion by circles of directions. -/
theorem exists_isBlowUp [CompactSpace Sbar] (M : FlatStars F) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X) (j : S → X)
      (c : ↥(range ι)ᶜ × Circle × ℝ≥0 → X), IsBlowUp M j c := by
  have := F.t2Space
  have : Finite ↥(range ι)ᶜ := F.finite_punctures.to_subtype
  set R : ↥(range ι)ᶜ → ℝ := fun q => M.radius ^ (2 / M.prong (cusp q) : ℝ) with hR
  have hR0 : ∀ q, 0 < R q := fun q => Real.rpow_pos_of_pos M.radius_pos _
  have hRM : ∀ q, ball 0 (R q) ⊆ (M.star (cusp q)).target := fun q =>
    ball_subset_closedBall.trans (M.ball_subset _)
  have h0 : ∀ q, (M.star (cusp q)).symm 0 = q := fun q => by
    rw [← M.apply_self, (M.star _).left_inv (M.mem_source _), coe_cusp]
  have hr : range ι = ((fun y : ↥(range ι)ᶜ × ℂ => (M.star (cusp y.1)).symm
      (OpenPartialHomeomorph.univBall (0 : ℂ) (R y.1) y.2)) '' {y | y.2 = 0})ᶜ := by
    ext z
    refine ⟨?_, fun hz => ?_⟩
    · rintro ⟨x, rfl⟩ ⟨⟨q, w⟩, rfl, h⟩
      refine q.2 ⟨x, ?_⟩
      rw [← h]
      dsimp only
      rw [OpenPartialHomeomorph.univBall_apply_zero, h0]
    · by_contra hz'
      refine hz ⟨(⟨z, hz'⟩, 0), rfl, ?_⟩
      dsimp only
      rw [OpenPartialHomeomorph.univBall_apply_zero, h0]
  have hD := isOpenEmbedding_discs (H := fun q => M.star (cusp q))
    (fun q q' h => M.disjoint (cusp_injective.ne h)) hR0 hRM
  obtain ⟨X, _, _, _, j, c, hj, hx⟩ := exists_blowUp_points hD F.isOpenEmbedding hr
  set P : ℝ≥0 → ℝ := fun t => push 1 (1 + t) with hP
  have hsq : ∀ t, 0 < √(1 + P t ^ 2) := fun t => Real.sqrt_pos.2 (by positivity)
  refine ⟨X, _, ‹_›, ‹_›, j, c, hj, fun q => ⟨fun t => R q * P t / √(1 + P t ^ 2), ?_, ?_,
    fun x u t h => ?_⟩⟩
  · have hPc : Continuous P := (continuous_push 1).comp (by fun_prop)
    exact (continuous_const.mul hPc).div (by fun_prop) fun t => (hsq t).ne'
  · have : P 0 = 0 := by simp [hP, push]
    simp [this]
  · have ht : t ≠ 0 := hj.apply_mem_range_iff.1 ⟨x, h⟩
    have h1 := (OpenPartialHomeomorph.univBall (0 : ℂ) (R q)).map_source (x := P t * u) (by simp)
    rw [OpenPartialHomeomorph.univBall_target _ (hR0 q), univBall_real_mul (hR0 q)] at h1
    have h2 := hx x _ h
    dsimp only at h2
    rw [univBall_real_mul (hR0 q)] at h2
    refine ⟨div_pos (mul_pos (hR0 q) (push_pos one_pos (lt_add_of_pos_right _
      (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht))))) (hsq t), ?_⟩
    rw [h2]
    exact ⟨(M.star _).map_target (hRM q h1), (M.star _).right_inv (hRM q h1)⟩

namespace IsBlowUp

variable {X : Type*} [TopologicalSpace X] {M : FlatStars F} {j : S → X}
  {c : ↥(range ι)ᶜ × Circle × ℝ≥0 → X} {q : ↥(range ι)ᶜ} {u : Circle}

/-- Points with a small coordinate lie in the collar. -/
theorem exists_eq (h : IsBlowUp M j c) (q : ↥(range ι)ᶜ) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ (x : S) (u : Circle), ∀ r ∈ Ioo 0 ε, ι x ∈ (M.star (cusp q)).source →
      M.star (cusp q) (ι x) = (r : ℝ) * u → ∃ t < δ, j x = c (q, u, t) := by
  obtain ⟨μ, hμ, hμ0, hμj⟩ := h.exists_radius q
  have hex : ∀ u, ∀ t ≠ 0, ∃ x, j x = c (q, u, t) := fun u t ht => h.apply_mem_range_iff.2 ht
  obtain ⟨x₀, hx₀⟩ := hex 1 δ hδ.ne'
  refine ⟨μ δ, (hμj _ _ _ hx₀).1, fun x u r hr hx hxr => ?_⟩
  obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc hδ.le hμ.continuousOn
    ⟨hμ0.trans_le hr.1.le, hr.2.le⟩
  have ht0 : t ≠ 0 := fun h => hr.1.ne' (by rw [h, hμ0])
  obtain ⟨x', hx'⟩ := hex u t ht0
  obtain ⟨-, h1, h2⟩ := hμj _ _ _ hx'
  obtain rfl : x = x' := F.isOpenEmbedding.injective ((M.star _).injOn hx h1 (hxr.trans h2.symm))
  exact ⟨t, ht.2.lt_of_ne fun h => hr.2.ne (by rw [h]), hx'⟩

/-- Points whose coordinates tend to zero in a direction tend to the point of the circle. -/
theorem tendsto {α : Type*} {l : Filter α} {g : α → S} {r : α → ℝ} {v : α → Circle}
    (h : IsBlowUp M j c) (hr : Tendsto r l (𝓝[>] 0)) (hv : Tendsto v l (𝓝 u))
    (hg : ∀ᶠ a in l, ι (g a) ∈ (M.star (cusp q)).source ∧
      M.star (cusp q) (ι (g a)) = r a * v a) :
    Tendsto (fun a => j (g a)) l (𝓝 (c (q, u, 0))) := by
  intro W hW
  have h1 : ∀ᶠ y : Circle × ℝ≥0 in 𝓝 (u, 0), c (q, y) ∈ W :=
    (h.collar.continuous.comp (Continuous.prodMk_right q)).continuousAt.eventually hW
  rw [nhds_prod_eq] at h1
  obtain ⟨V, hV, T, hT, hVT⟩ := eventually_prod_iff.1 h1
  obtain ⟨δ, hδ, hδT⟩ := exists_Ico_subset_of_mem_nhds hT ⟨1, zero_lt_one⟩
  obtain ⟨ε, hε, hx⟩ := h.exists_eq q hδ
  rw [mem_map]
  filter_upwards [hr.eventually (Ioo_mem_nhdsGT hε), hv.eventually hV, hg] with a h1 h2 h3
  obtain ⟨t, ht, h4⟩ := hx _ _ _ h1 h3.1 h3.2
  rw [mem_preimage, h4]
  exact hVT h2 (hδT ⟨zero_le, ht⟩)

/-- Near a point of a circle the coordinate is small and has nearly the direction of the point. -/
theorem tendsto_star (h : IsBlowUp M j c) (q : ↥(range ι)ᶜ) (u : Circle) :
    Tendsto (fun x => (‖M.star (cusp q) (ι x)‖, dir (M.star (cusp q) (ι x))))
        (comap j (𝓝 (c (q, u, 0)))) (𝓝[>] 0 ×ˢ 𝓝 u) ∧
      ∀ᶠ x in comap j (𝓝 (c (q, u, 0))), ι x ∈ (M.star (cusp q)).source := by
  have := F.t2Space
  have : Finite ↥(range ι)ᶜ := F.finite_punctures.to_subtype
  obtain ⟨μ, hμ, hμ0, hμj⟩ := h.exists_radius q
  have key : ∀ P : ℝ × Circle → Prop, (∀ᶠ z in 𝓝 (0, u), P z) →
      ∀ᶠ x in comap j (𝓝 (c (q, u, 0))), ∃ (v : Circle) (t : ℝ≥0), j x = c (q, v, t) ∧
        P (μ t, v) := fun P hP => by
    have h1 : ∀ᶠ z : ↥(range ι)ᶜ × Circle × ℝ≥0 in 𝓝 (q, u, 0), z.1 = q ∧ P (μ z.2.2, z.2.1) := by
      refine (continuousAt_fst.eventually ((isOpen_discrete {q}).mem_nhds (mem_singleton q))).and ?_
      have h2 : Continuous fun z : ↥(range ι)ᶜ × Circle × ℝ≥0 => (μ z.2.2, z.2.1) := by fun_prop
      have h3 := h2.tendsto (q, u, 0)
      dsimp only at h3
      rw [hμ0] at h3
      exact h3.eventually hP
    refine mem_comap.2 ⟨c '' {z | z.1 = q ∧ P (μ z.2.2, z.2.1)}, ?_, ?_⟩
    · rw [← h.collar.map_nhds_eq]
      exact image_mem_map h1
    · rintro x ⟨⟨_, v, t⟩, ⟨rfl, hz⟩, hzx⟩
      exact ⟨v, t, hzx.symm, hz⟩
  have hpolar : ∀ x v t, j x = c (q, v, t) → ‖M.star (cusp q) (ι x)‖ = μ t ∧
      dir (M.star (cusp q) (ι x)) = v := fun x v t hx => by
    obtain ⟨h1, -, h2⟩ := hμj _ _ _ hx
    rw [h2]
    exact ⟨norm_ofReal_mul_circle h1.le v, dir_ofReal_mul h1 v⟩
  refine ⟨(tendsto_nhdsWithin_iff.2 ⟨fun W hW => ?_, ?_⟩).prodMk fun W hW => ?_, ?_⟩
  · rw [mem_map]
    filter_upwards [key (fun z => z.1 ∈ W) (continuousAt_fst.eventually hW)] with x ⟨v, t, hx, h1⟩
    rwa [mem_preimage, (hpolar x v t hx).1]
  · filter_upwards [key (fun _ => True) (.of_forall fun _ => trivial)] with x ⟨v, t, hx, _⟩
    rw [(hpolar x v t hx).1]
    exact (hμj _ _ _ hx).1
  · rw [mem_map]
    filter_upwards [key (fun z => z.2 ∈ W) (continuousAt_snd.eventually hW)] with x ⟨v, t, hx, h1⟩
    rwa [mem_preimage, (hpolar x v t hx).2]
  · filter_upwards [key (fun _ => True) (.of_forall fun _ => trivial)] with x ⟨v, t, hx, _⟩
    exact (hμj _ _ _ hx).2.1

/-- **Stretched maps extend to the circles of directions.** -/
theorem exists_homeomorph [CompactSpace Sbar] [CompactSpace X] [T2Space X] (h : IsBlowUp M j c)
    {φ : S ≃ₜ S} {d : ℝ} (hd : d ≠ 0) (hφ : F.IsStretchedBy φ d) :
    ∃ Φ : X ≃ₜ X, ∀ x, Φ (j x) = j (φ x) := by
  have key : ∀ (φ : S ≃ₜ S) (d : ℝ), d ≠ 0 → F.IsStretchedBy φ d →
      ∀ z, ∃ z', Tendsto (fun x => j (φ x)) (comap j (𝓝 z)) (𝓝 z') := by
    intro φ d hd hφ z
    by_cases hz : z ∈ range j
    · obtain ⟨x, rfl⟩ := hz
      rw [← h.interior.isInducing.nhds_eq_comap]
      exact ⟨_, (h.interior.continuous.comp φ.continuous).tendsto x⟩
    rw [h.mem_range_iff] at hz
    push Not at hz
    obtain ⟨q, u, rfl⟩ := hz
    obtain ⟨φb, hφb, hφq⟩ := exists_extension F φ
    set q' : ↥(range ι)ᶜ := ⟨φb q, hφq q q.2⟩
    obtain ⟨ε, hε, g, hg, hray⟩ := exists_ray_map hφ hd (M.prong_ne_zero (cusp q))
      (M.prong_ne_zero (cusp q')) (M.sq_eq (cusp q)) (M.sq_eq (cusp q')) hφb
      φb.continuous.continuousAt (M.mem_source (cusp q)) (M.apply_self (cusp q))
      (M.mem_source (cusp q')) (M.apply_self (cusp q')) q'.2
    obtain ⟨h1, h2⟩ := h.tendsto_star q u
    have h3 : Tendsto (fun x => ‖M.star (cusp q) (ι x)‖) (comap j (𝓝 (c (q, u, 0)))) (𝓝[>] 0) :=
      tendsto_fst.comp h1
    have h4 : Tendsto ι (comap j (𝓝 (c (q, u, 0)))) (𝓝 q) := by
      have h5 := tendsto_zero_iff_norm_tendsto_zero.2 (h3.mono_right nhdsWithin_le_nhds)
      rw [← M.apply_self (cusp q)] at h5
      refine (((M.star (cusp q)).tendsto_symm (M.mem_source (cusp q))).comp h5).congr' ?_
      filter_upwards [h2] with x hx using (M.star (cusp q)).left_inv hx
    have h5 : ∀ᶠ x in comap j (𝓝 (c (q, u, 0))), ι (φ x) ∈ (M.star (cusp q')).source ∧
        ∃ r : ℝ, 0 < r ∧ M.star (cusp q') (ι (φ x)) = r * g (dir (M.star (cusp q) (ι x))) := by
      filter_upwards [h2, h3.eventually (Ioo_mem_nhdsGT hε)] with x hx hr
      have h6 := hray _ hr (dir (M.star (cusp q) (ι x)))
      rwa [norm_mul_dir (norm_pos_iff.1 hr.1), (M.star (cusp q)).left_inv hx, hφb] at h6
    have h6 : ∀ᶠ x in comap j (𝓝 (c (q, u, 0))), 0 < ‖M.star (cusp q') (ι (φ x))‖ ∧
        M.star (cusp q') (ι (φ x)) =
          ‖M.star (cusp q') (ι (φ x))‖ * g (dir (M.star (cusp q) (ι x))) := by
      filter_upwards [h5] with x ⟨_, r, hr, hx⟩
      rw [hx, norm_ofReal_mul_circle hr.le]
      exact ⟨hr, rfl⟩
    refine ⟨_, h.tendsto (q := q') (tendsto_nhdsWithin_iff.2 ⟨?_, h6.mono fun x hx => hx.1⟩)
      ((hg.tendsto u).comp (tendsto_snd.comp h1)) (h5.mp (h6.mono fun x h6 h5 => ⟨h5.1, h6.2⟩))⟩
    have h7 := ((M.star (cusp q')).continuousAt (M.mem_source (cusp q'))).tendsto.comp
      ((φb.continuous.tendsto q).comp h4)
    rw [M.apply_self] at h7
    simpa [Function.comp_def, hφb] using h7.norm
  exact exists_homeomorph_of_tendsto ⟨h.interior.isInducing, h.toIsCircleCompletion.denseRange⟩
    ⟨h.interior.isInducing, h.toIsCircleCompletion.denseRange⟩ φ (key φ d hd hφ)
    (key φ.symm d⁻¹ (inv_ne_zero hd) (isStretchedBy_symm hd hφ))

/-- A homeomorphic space is another completion. -/
theorem comp_homeomorph {Y : Type*} [TopologicalSpace Y] (h : IsBlowUp M j c) (e : X ≃ₜ Y) :
    IsBlowUp M (e ∘ j) (e ∘ c) where
  interior := e.isOpenEmbedding.comp h.interior
  collar := e.isOpenEmbedding.comp h.collar
  mem_range_iff y := by
    rw [range_comp, ← e.apply_symm_apply y, e.injective.mem_set_image, h.mem_range_iff]
    simp only [Function.comp_apply, e.injective.ne_iff]
  exists_radius q := by
    obtain ⟨μ, hμ, hμ0, h1⟩ := h.exists_radius q
    exact ⟨μ, hμ, hμ0, fun x u t hx => h1 x u t (e.injective hx)⟩

end IsBlowUp

/-- **Every compact completion is one by circles of directions**, after a change of the embedding of
the surface within its homotopy class. -/
theorem exists_isBlowUp_comp [CompactSpace Sbar] (M : FlatStars F) {X κ : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace κ] [Finite κ]
    [DiscreteTopology κ] {j : S → X} {c : κ × Circle × ℝ≥0 → X} (h : IsCircleCompletion j c) :
    ∃ (β : S ≃ₜ S) (c' : ↥(range ι)ᶜ × Circle × ℝ≥0 → X),
      (β : C(S, S)).Homotopic (.id S) ∧ IsBlowUp M (j ∘ β) c' := by
  have := F.t2Space
  have : Finite ↥(range ι)ᶜ := F.finite_punctures.to_subtype
  rcases isEmpty_or_nonempty ↥(range ι)ᶜ with h1 | h1
  · have h2 : range ι = univ := compl_empty_iff.1 (isEmpty_coe_sort.1 h1)
    have h3 : IsCompact (univ : Set S) := F.isOpenEmbedding.isEmbedding.isCompact_iff.2 (by
      rw [image_univ, h2]
      exact isCompact_univ)
    have h4 : range j = univ := by
      rw [← h.denseRange.closure_range, ← image_univ]
      exact (h3.image h.interior.continuous).isClosed.closure_eq.symm
    exact ⟨.refl S, fun y => (h1.false y.1).elim, .refl _, ⟨⟨h.interior, .of_isEmpty _, fun x =>
      iff_of_true (h4.symm.subset (mem_univ x)) fun q => (h1.false q).elim⟩,
      fun q => (h1.false q).elim⟩⟩
  · obtain ⟨Y, _, _, _, k, d, hk⟩ := exists_isBlowUp M
    obtain ⟨e, β, he, -, hβ⟩ := hk.toIsCircleCompletion.exists_homeomorph h (.refl S) one_pos
    refine ⟨β, e ∘ d, hβ, ?_⟩
    rw [show j ∘ β = e ∘ k from funext fun x => (he x).symm]
    exact hk.comp_homeomorph e

/-- **The pseudo-Anosov model of a homeomorphism of a compact surface.**  If a homeomorphism `p` of
a compact surface is homotopic to a stretched map on the open piece, then it is homotopic to a
homeomorphism which is a stretched map there. -/
theorem exists_isBlowUp_homotopic [CompactSpace Sbar] (M : FlatStars F) {X κ : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace κ] [Finite κ]
    [DiscreteTopology κ] {j : S → X} {c : κ × Circle × ℝ≥0 → X} (h : IsCircleCompletion j c)
    {p : X ≃ₜ X} {P φ : S ≃ₜ S} (hp : ∀ x, p (j x) = j (P x))
    (hP : (P : C(S, S)).Homotopic (φ : C(S, S))) {d : ℝ} (hd : d ≠ 0) (hφ : F.IsStretchedBy φ d) :
    ∃ (k : S → X) (c' : ↥(range ι)ᶜ × Circle × ℝ≥0 → X) (r : X ≃ₜ X), IsBlowUp M k c' ∧
      range k = range j ∧ (∀ x, r (k x) = k (φ x)) ∧ (r : C(X, X)).Homotopic (p : C(X, X)) := by
  obtain ⟨β, c', hβ, hc'⟩ := exists_isBlowUp_comp M h
  obtain ⟨r, hr⟩ := hc'.exists_homeomorph hd hφ
  refine ⟨j ∘ β, c', r, hc', β.surjective.range_comp j, hr, ?_⟩
  obtain ⟨ρ, hρ, -, -⟩ := h.exists_homotopic_id
  let J : C(S, X) := ⟨j, h.interior.continuous⟩
  have h1 : ((r : C(X, X)).comp J).Homotopic ((p : C(X, X)).comp J) := by
    have h2 : ((r : C(X, X)).comp J).comp (β : C(S, S)) =
        (J.comp (β : C(S, S))).comp (φ : C(S, S)) := ContinuousMap.ext hr
    have h3 := (ContinuousMap.Homotopic.refl ((r : C(X, X)).comp J)).comp hβ
    rw [h2] at h3
    rw [show (p : C(X, X)).comp J = J.comp (P : C(S, S)) from ContinuousMap.ext hp]
    exact h3.symm.trans (((ContinuousMap.Homotopic.refl J).comp hβ).comp hP.symm)
  exact (((ContinuousMap.Homotopic.refl (r : C(X, X))).comp hρ).symm.trans
    (h1.comp (.refl ρ))).trans ((ContinuousMap.Homotopic.refl (p : C(X, X))).comp hρ)

end Foliations

end FurtherTheorems.FibredClass
