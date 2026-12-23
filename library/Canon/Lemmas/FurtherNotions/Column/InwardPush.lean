/-
Inward pushes of a three-manifold with a dent under a disc of a column.
-/
import Canon.Lemmas.FurtherNotions.Column.Push
import Canon.Lemmas.FurtherNotions.TransverseEnds.Push
import Canon.Lemmas.Skein.Relative.Push

/-!
# Pushing the side of a dent inwards

Let `Φ : plane × [0, 1] → W` be a column in a three-manifold, and let `N` be a region of `W` which
in the column below the height `3/4` is the complement of the open disc times `[0, 1]`: this
complement (`FurtherNotions.Column.outer Φ`), its union with the handle (`FurtherNotions.Column.dented Φ`),
or this union without some cocores of the handle.  The region is pushed inwards near the side
`Φ (unit circle × [0, 5/8])` of the dent, the edge of height `0` included: a point `(v, t)` moves
towards the point `(2 v, 1/2)`.  The push keeps the part of the column below the height `3/4` and is
the identity above, and off the disc of radius `2`.

## Main results

* `FurtherNotions.Column.IsColumn.isInwardPush_dentPush`: it pushes the region inwards near the side of
  the dent.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.Column

open Skein TransverseEnds

/-! ### The push of the plane times the line -/

/-- The speed of the push at a point of the plane times the line: `1` on the closed unit disc up to
the height `5/8`, and `0` from the radius `2` and from the height `3/4` on. -/
def dentSpeed (z : EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  Real.smoothTransition (4 - ‖z.1‖ ^ 2) * (1 - heightCut z.2)

/-- The speed lies in `[0, 1]`. -/
theorem dentSpeed_mem (z : EuclideanSpace ℝ (Fin 2) × ℝ) : dentSpeed z ∈ Icc (0 : ℝ) 1 := by
  have h := heightCut_mem z.2
  have h0 : 0 ≤ 1 - heightCut z.2 := sub_nonneg.2 h.2
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) h0,
    mul_le_one₀ (Real.smoothTransition.le_one _) h0 (by linarith [h.1])⟩

/-- The speed vanishes from the height `3/4` on. -/
theorem dentSpeed_of_ge {z : EuclideanSpace ℝ (Fin 2) × ℝ} (hz : 3 / 4 ≤ z.2) :
    dentSpeed z = 0 := by
  rw [dentSpeed, heightCut_of_ge hz, sub_self, mul_zero]

/-- The speed vanishes outside the disc of radius `2`. -/
theorem dentSpeed_of_notMem {z : EuclideanSpace ℝ (Fin 2) × ℝ}
    (hz : z.1 ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) : dentSpeed z = 0 := by
  rw [mem_closedBall_zero_iff, not_le] at hz
  rw [dentSpeed, Real.smoothTransition.zero_of_nonpos (by nlinarith), zero_mul]

/-- The speed is `1` on the unit circle up to the height `5/8`. -/
theorem dentSpeed_eq_one {z : EuclideanSpace ℝ (Fin 2) × ℝ} (hz : ‖z.1‖ = 1) (ht : z.2 ≤ 5 / 8) :
    dentSpeed z = 1 := by
  rw [dentSpeed, hz, heightCut_of_le ht, Real.smoothTransition.one_of_one_le (by norm_num),
    sub_zero, mul_one]

/-- The speed is smooth. -/
theorem contDiff_dentSpeed : ContDiff ℝ ∞ dentSpeed :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_norm_sq ℝ).comp
    contDiff_fst))).mul (contDiff_const.sub (contDiff_heightCut.comp contDiff_snd))

/-- The push of time `τ` of the plane times the line: the point `(v, t)` moves towards the point
`(2 v, 1/2)`. -/
def dentShift (τ : ℝ) (z : EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  z + (τ * dentSpeed z) • (((2 : ℝ) • z.1, (1 / 2 : ℝ)) - z)

/-- The push of the plane times the line is smooth. -/
theorem contDiff_dentShift :
    ContDiff ℝ ∞ fun q : ℝ × (EuclideanSpace ℝ (Fin 2) × ℝ) => dentShift q.1 q.2 :=
  contDiff_snd.add ((contDiff_fst.mul (contDiff_dentSpeed.comp contDiff_snd)).smul
    (((contDiff_snd.fst.const_smul (2 : ℝ)).prodMk contDiff_const).sub contDiff_snd))

/-- The push moves the points of the plane away from the centre. -/
theorem norm_le_norm_dentShift {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (z : EuclideanSpace ℝ (Fin 2) × ℝ) : ‖z.1‖ ≤ ‖(dentShift τ z).1‖ := by
  have h : 0 ≤ τ * dentSpeed z := mul_nonneg hτ.1 (dentSpeed_mem z).1
  have h1 : (dentShift τ z).1 = (1 + τ * dentSpeed z) • z.1 := by
    show z.1 + (τ * dentSpeed z) • ((2 : ℝ) • z.1 - z.1) = _
    module
  rw [h1, norm_smul, Real.norm_of_nonneg (by linarith)]
  nlinarith [norm_nonneg z.1]

/-- The push keeps the intervals of heights around `1/2`. -/
theorem dentShift_snd_mem {S : Set ℝ} (hS : Convex ℝ S) (hS2 : (1 / 2 : ℝ) ∈ S) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) {z : EuclideanSpace ℝ (Fin 2) × ℝ} (hz : z.2 ∈ S) :
    (dentShift τ z).2 ∈ S := by
  have h := dentSpeed_mem z
  exact hS.add_smul_sub_mem hz hS2 ⟨mul_nonneg hτ.1 h.1, mul_le_one₀ hτ.2 h.1 h.2⟩

/-! ### The push of the three-manifold -/

/-- The push of the three-manifold: in the column it is the push `FurtherNotions.Column.dentShift` of
the plane times the line, and it fixes the other points. -/
def dentPush {W : Type*} (Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W) (q : ℝ × W) : W :=
  Manifold.implant Φ (invFun Φ) (fun p => ((dentShift q.1 (p.1, (p.2 : ℝ))).1,
    projIcc 0 1 zero_le_one (dentShift q.1 (p.1, (p.2 : ℝ))).2)) q.2

section Coordinates

variable {W : Type*} {Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W}

/-- The push at a point of the column. -/
theorem dentPush_apply (hΦ : Injective Φ) (τ : ℝ) (p : EuclideanSpace ℝ (Fin 2) × unitInterval) :
    dentPush Φ (τ, Φ p) = Φ ((dentShift τ (p.1, (p.2 : ℝ))).1,
      projIcc 0 1 zero_le_one (dentShift τ (p.1, (p.2 : ℝ))).2) :=
  Manifold.implant_apply (leftInverse_invFun hΦ) _ p

/-- The push at a point of the column, with its new height. -/
theorem exists_dentPush_eq (hΦ : Injective Φ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (p : EuclideanSpace ℝ (Fin 2) × unitInterval) :
    ∃ q : EuclideanSpace ℝ (Fin 2) × unitInterval, dentPush Φ (τ, Φ p) = Φ q ∧
      (q.1, (q.2 : ℝ)) = dentShift τ (p.1, (p.2 : ℝ)) := by
  have h : (dentShift τ (p.1, (p.2 : ℝ))).2 ∈ Icc (0 : ℝ) 1 :=
    dentShift_snd_mem (convex_Icc 0 1) (by norm_num) hτ p.2.2
  refine ⟨_, dentPush_apply hΦ τ p, Prod.ext rfl ?_⟩
  show ((projIcc 0 1 zero_le_one (dentShift τ (p.1, (p.2 : ℝ))).2 : unitInterval) : ℝ) = _
  rw [projIcc_of_mem zero_le_one h]

/-- Where the speed vanishes nothing moves. -/
theorem dentPush_of_speed_eq_zero (hΦ : Injective Φ) (τ : ℝ) {x : W}
    (h : x ∈ range Φ → τ * dentSpeed (shadow Φ x, height Φ x) = 0) : dentPush Φ (τ, x) = x := by
  by_cases hx : x ∈ range Φ
  · obtain ⟨p, rfl⟩ := hx
    have h1 := h (mem_range_self p)
    rw [shadow_apply hΦ, height_apply hΦ] at h1
    rw [dentPush_apply hΦ, dentShift, h1, zero_smul, add_zero]
    exact congrArg Φ (Prod.ext rfl (projIcc_val zero_le_one p.2))
  · exact Manifold.implant_of_notMem _ hx

end Coordinates

namespace IsColumn

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W}

/-- The points of a column strictly between the heights `0` and `1` are interior points of the
manifold. -/
theorem isInteriorPoint_apply (hΦ : IsColumn I Φ) {p : EuclideanSpace ℝ (Fin 2) × unitInterval}
    (hp : (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1) : I.IsInteriorPoint (Φ p) := by
  refine ((hΦ.contMDiff p).mdifferentiableAt
    (by simp)).isInteriorPoint_of_surjective_mfderiv (hΦ.bijective_mfderiv p).2 ?_
  have h2 : p ∈ (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 1)).interior
      (EuclideanSpace ℝ (Fin 2) × unitInterval) := by
    rw [ModelWithCorners.interior_prod]
    refine ⟨BoundarylessManifold.isInteriorPoint, ?_⟩
    have h3 : p.2 ∉ (𝓡∂ 1).boundary unitInterval := by
      rw [boundary_Icc]
      rintro (h | h)
      · exact hp.1.ne' (congrArg Subtype.val h)
      · exact hp.2.ne (congrArg Subtype.val h)
    rwa [← ModelWithCorners.compl_interior, notMem_compl_iff] at h3
  exact h2

/-- The column with the heights projected to `[0, 1]` is smooth at the heights in `[0, 1]`. -/
theorem contMDiffOn_projIcc (hΦ : IsColumn I Φ) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) I ∞
      (fun z => Φ (z.1, projIcc 0 1 zero_le_one z.2)) (univ ×ˢ Icc 0 1) :=
  hΦ.contMDiff.comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prodMk
    (_root_.contMDiffOn_projIcc.comp contDiff_snd.contMDiff.contMDiffOn fun _ hz => hz.2))

/-- The push is smooth in the time and the point together. -/
theorem contMDiffOn_dentPush [T2Space W] (hΦ : IsColumn I Φ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (dentPush Φ) (Icc 0 1 ×ˢ univ) := by
  have hC : IsClosed (Φ '' (Metric.closedBall 0 2 ×ˢ univ)) :=
    (((isCompact_closedBall _ _).prod isCompact_univ).image hΦ.contMDiff.continuous).isClosed
  intro q hq
  by_cases hr : q.2 ∈ range Φ
  · have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (𝓡∂ 1)) ∞
        (fun r : ℝ × W => invFun Φ r.2) q :=
      (hΦ.contMDiffAt_invFun _ hr).comp q contMDiffAt_snd
    have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) ∞
        (fun r : ℝ × W => (r.1, (invFun Φ r.2).1, ((invFun Φ r.2).2 : ℝ))) q :=
      contMDiffAt_fst.prodMk_space ((contMDiffAt_fst.comp q h1).prodMk_space
        (contMDiff_subtypeVal_Icc.contMDiffAt.comp q (contMDiffAt_snd.comp q h1)))
    have h3 := (contDiff_dentShift.contMDiff.contMDiffAt.comp q h2).contMDiffWithinAt
      (s := Icc 0 1 ×ˢ univ)
    have hm : MapsTo (fun r : ℝ × W => dentShift r.1 ((invFun Φ r.2).1, ((invFun Φ r.2).2 : ℝ)))
        (Icc 0 1 ×ˢ univ) (univ ×ˢ Icc 0 1) := fun r hr => ⟨mem_univ _,
      dentShift_snd_mem (convex_Icc 0 1) (by norm_num) hr.1 (invFun Φ r.2).2.2⟩
    have h4 := (hΦ.contMDiffOn_projIcc _ (hm hq)).comp q h3 hm
    refine h4.congr_of_eventuallyEq ?_ (Manifold.implant_of_mem _ hr)
    filter_upwards [nhdsWithin_le_nhds ((isOpen_univ.prod hΦ.isOpen_range).mem_nhds
      (⟨mem_univ _, hr⟩ : q ∈ (univ : Set ℝ) ×ˢ range Φ))] with r hr'
    exact Manifold.implant_of_mem _ hr'.2
  · have hq' : q.2 ∉ Φ '' (Metric.closedBall 0 2 ×ˢ univ) := fun h =>
      hr (image_subset_range _ _ h)
    refine (contMDiffAt_snd.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [(isOpen_univ.prod hC.isOpen_compl).mem_nhds
      (⟨mem_univ _, hq'⟩ : q ∈ (univ : Set ℝ) ×ˢ (Φ '' (Metric.closedBall 0 2 ×ˢ univ))ᶜ)]
      with r hr'
    refine dentPush_of_speed_eq_zero hΦ.injective r.1 fun hrr => ?_
    rw [dentSpeed_of_notMem, mul_zero]
    obtain ⟨p, hp⟩ := hrr
    intro hmem
    rw [← hp, shadow_apply hΦ.injective] at hmem
    exact hr'.2 ⟨p, ⟨hmem, mem_univ _⟩, hp⟩

/-- The points of the column below the height `3/4` outside the closed disc lie in the interior of
the region. -/
theorem apply_mem_interior (hΦ : IsColumn I Φ) {N : Set W}
    (hN : ∀ p : EuclideanSpace ℝ (Fin 2) × unitInterval, (p.2 : ℝ) < 3 / 4 →
      (Φ p ∈ N ↔ 1 ≤ ‖p.1‖)) {p : EuclideanSpace ℝ (Fin 2) × unitInterval} (hp : 1 < ‖p.1‖)
    (ht : (p.2 : ℝ) < 3 / 4) : Φ p ∈ interior N := by
  have hU : IsOpen (Φ '' ({v | 1 < ‖v‖} ×ˢ {t : unitInterval | (t : ℝ) < 3 / 4})) :=
    hΦ.isOpenEmbedding.isOpenMap _ ((isOpen_lt continuous_const continuous_norm).prod
      (isOpen_lt continuous_subtype_val continuous_const))
  refine interior_maximal ?_ hU ⟨p, ⟨hp, ht⟩, rfl⟩
  rintro _ ⟨q, hq, rfl⟩
  exact (hN q hq.2).2 (le_of_lt hq.1)

/-- A function with nonzero differential at a point of the column has, in the coordinates of the
column, a nonzero derivative there. -/
theorem exists_hasFDerivWithinAt (hΦ : IsColumn I Φ)
    {p : EuclideanSpace ℝ (Fin 2) × unitInterval} {f : W → ℝ}
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f (Φ p)) (hf0 : mfderiv I 𝓘(ℝ, ℝ) f (Φ p) ≠ 0) :
    ∃ g' : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℝ, g' ≠ 0 ∧
      HasFDerivWithinAt (fun z => f (Φ (z.1, projIcc 0 1 zero_le_one z.2))) g' (univ ×ˢ Icc 0 1)
        (p.1, (p.2 : ℝ)) := by
  have hinj : Injective Φ := hΦ.injective
  -- the coordinates of the column
  set G : EuclideanSpace ℝ (Fin 2) × ℝ → W := fun z => Φ (z.1, projIcc 0 1 zero_le_one z.2) with hG
  set K : W → EuclideanSpace ℝ (Fin 2) × ℝ := fun x => (shadow Φ x, height Φ x)
  set S : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := univ ×ˢ Icc 0 1
  have hGz : G (p.1, (p.2 : ℝ)) = Φ p := congrArg Φ (Prod.ext rfl (projIcc_val zero_le_one p.2))
  have hKz : K (Φ p) = (p.1, (p.2 : ℝ)) := Prod.ext (shadow_apply hinj _) (height_apply hinj _)
  have hz : (p.1, (p.2 : ℝ)) ∈ S := ⟨mem_univ _, p.2.2⟩
  -- the function read in these coordinates
  obtain ⟨g', hg'⟩ : DifferentiableWithinAt ℝ (f ∘ G) S (p.1, (p.2 : ℝ)) := by
    have h1 : ContMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) 𝓘(ℝ, ℝ) ∞ (f ∘ G) S
        (p.1, (p.2 : ℝ)) :=
      ContMDiffAt.comp_contMDiffWithinAt (p.1, (p.2 : ℝ)) (by rw [hGz]; exact hf)
        (hΦ.contMDiffOn_projIcc _ hz)
    exact (contMDiffWithinAt_iff_contDiffWithinAt.1 h1).differentiableWithinAt (by simp)
  refine ⟨g', ?_, hg'⟩
  rintro rfl
  refine hf0 ?_
  have h1 : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) K (Φ p) :=
    ((hΦ.contMDiffAt_shadow (mem_range_self _)).prodMk_space
      (hΦ.contMDiffAt_height (mem_range_self _))).mdifferentiableAt (by simp)
  have h2 : HasMFDerivWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) 𝓘(ℝ, ℝ) (f ∘ G) S
      (K (Φ p)) 0 := by
    rw [hKz]
    exact hg'.hasMFDerivWithinAt
  have h3 := h2.comp (Φ p) h1.hasMFDerivAt.hasMFDerivWithinAt
    (fun x (_ : x ∈ univ) => (⟨mem_univ _, (invFun Φ x).2.2⟩ : K x ∈ S))
  rw [hasMFDerivWithinAt_univ] at h3
  have h4 : f =ᶠ[𝓝 (Φ p)] (f ∘ G) ∘ K := by
    filter_upwards [hΦ.isOpen_range.mem_nhds (mem_range_self p)] with x hx
    obtain ⟨q, rfl⟩ := hx
    show f (Φ q) = f (G (K (Φ q)))
    refine congrArg (f ∘ Φ) (Prod.ext (shadow_apply hinj q).symm ?_)
    show q.2 = projIcc 0 1 zero_le_one (height Φ (Φ q))
    rw [height_apply hinj, projIcc_val]
  rw [(h3.congr_of_eventuallyEq h4).mfderiv]
  exact ContinuousLinearMap.zero_comp _

/-- A function that supports the region at a point of the side of the dent grows with positive speed
along the push of this point. -/
theorem derivWithin_dentPush_pos (hΦ : IsColumn I Φ) {N : Set W}
    (hN : ∀ p : EuclideanSpace ℝ (Fin 2) × unitInterval, (p.2 : ℝ) < 3 / 4 →
      (Φ p ∈ N ↔ 1 ≤ ‖p.1‖)) {p : EuclideanSpace ℝ (Fin 2) × unitInterval} (hp : ‖p.1‖ = 1)
    (ht : (p.2 : ℝ) ≤ 5 / 8) {f : W → ℝ} (hf : IsSupportFunction I N (Φ p) f) :
    0 < derivWithin (fun τ => f (dentPush Φ (τ, Φ p))) (Icc 0 1) 0 := by
  have hinj : Injective Φ := hΦ.injective
  obtain ⟨g', hne, hg'⟩ := hΦ.exists_hasFDerivWithinAt hf.contMDiffAt hf.mfderiv_ne
  obtain ⟨u, t⟩ := p
  dsimp only at hp ht hg'
  set G : EuclideanSpace ℝ (Fin 2) × ℝ → W := fun z => Φ (z.1, projIcc 0 1 zero_le_one z.2) with hG
  set S : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := univ ×ˢ Icc 0 1
  set C : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := {v | 1 ≤ inner ℝ u v} ×ˢ Icc 0 1 with hC
  have hGz : G (u, t) = Φ (u, t) := congrArg Φ (Prod.ext rfl (projIcc_val zero_le_one t))
  have hGs : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) I ∞ G S := hΦ.contMDiffOn_projIcc
  have hz : (u, (t : ℝ)) ∈ S := ⟨mem_univ _, t.2⟩
  replace hg' : HasFDerivWithinAt (f ∘ G) g' S (u, (t : ℝ)) := hg'
  -- the region contains a convex set with the same corner
  have hCS : C ⊆ S := prod_mono (subset_univ _) subset_rfl
  have huu : inner ℝ u u = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  have hzC : (u, (t : ℝ)) ∈ C := ⟨huu.ge, t.2⟩
  have hCconv : Convex ℝ C :=
    (convex_halfSpace_ge (innerSL ℝ u).toLinearMap.isLinear 1).prod (convex_Icc 0 1)
  have hcC : ((2 : ℝ) • u, (1 / 2 : ℝ)) ∈ interior C := by
    have hopen : IsOpen {v : EuclideanSpace ℝ (Fin 2) | 1 < inner ℝ u v} :=
      isOpen_lt continuous_const (innerSL ℝ u).continuous
    have hsub : {v : EuclideanSpace ℝ (Fin 2) | 1 < inner ℝ u v} ⊆ {v | 1 ≤ inner ℝ u v} :=
      fun v hv => le_of_lt (show (1 : ℝ) < inner ℝ u v from hv)
    rw [hC, interior_prod_eq, interior_Icc]
    refine ⟨interior_maximal hsub hopen ?_, by norm_num, by norm_num⟩
    show 1 < inner ℝ u ((2 : ℝ) • u)
    rw [real_inner_smul_right, huu]
    norm_num
  have hgn : ∀ᶠ z in 𝓝[C] (u, (t : ℝ)), 0 ≤ (f ∘ G) z := by
    suffices h : Tendsto G (𝓝[C] (u, (t : ℝ))) (𝓝[N] (Φ (u, t))) from h.eventually hf.nonneg
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 := (hGs _ hz).continuousWithinAt.mono hCS
      rw [ContinuousWithinAt, hGz] at h1
      exact h1
    · have h1 : ∀ᶠ z in 𝓝[C] (u, (t : ℝ)), z.2 < 3 / 4 :=
        nhdsWithin_le_nhds ((isOpen_lt continuous_snd continuous_const).mem_nhds
          (show (t : ℝ) < 3 / 4 by linarith))
      filter_upwards [h1, self_mem_nhdsWithin] with z hz1 hzC
      refine (hN _ ?_).2 ?_
      · show ((projIcc 0 1 zero_le_one z.2 : unitInterval) : ℝ) < 3 / 4
        rwa [projIcc_of_mem zero_le_one hzC.2]
      · have h3 : (1 : ℝ) ≤ inner ℝ u z.1 := hzC.1
        have h4 := real_inner_le_norm u z.1
        rw [hp, one_mul] at h4
        exact h3.trans h4
  have hpos := apply_sub_pos_of_mem_interior hCconv hzC hcC (hg'.mono hCS)
    (by rw [comp_apply, hGz, hf.apply_eq]) hgn hne
  -- the path of the point
  set c : EuclideanSpace ℝ (Fin 2) × ℝ := ((2 : ℝ) • u, (1 / 2 : ℝ)) with hc
  have hpath : HasDerivWithinAt (fun τ : ℝ => (u, (t : ℝ)) + τ • (c - (u, (t : ℝ))))
      (c - (u, (t : ℝ))) (Icc 0 1) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (c - (u, (t : ℝ)))).const_add
      (u, (t : ℝ))).hasDerivWithinAt
  have hmaps : MapsTo (fun τ : ℝ => (u, (t : ℝ)) + τ • (c - (u, (t : ℝ)))) (Icc 0 1) S :=
    fun τ hτ => hCS (hCconv.add_smul_sub_mem hzC (interior_subset hcC) hτ)
  have h1 := HasFDerivWithinAt.comp_hasDerivWithinAt (0 : ℝ) (l := f ∘ G) (t := S)
    (by rw [zero_smul, add_zero]; exact hg') hpath hmaps
  have h2 : (fun τ => f (dentPush Φ (τ, Φ (u, t)))) = (f ∘ G) ∘ fun τ : ℝ =>
      (u, (t : ℝ)) + τ • (c - (u, (t : ℝ))) := by
    funext τ
    have h3 : dentSpeed (u, (t : ℝ)) = 1 := dentSpeed_eq_one (z := (u, (t : ℝ))) hp ht
    rw [dentPush_apply hinj, dentShift, h3, mul_one]
    rfl
  rw [h2, h1.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.2 zero_le_one))]
  exact hpos

/-- **The side of a dent is pushed inwards.**  Let `N` be a region of the three-manifold which in
the column below the height `3/4` is the complement of the open disc times `[0, 1]`.  The maps
`FurtherNotions.Column.dentPush Φ` push `N` inwards near the side of the dent up to the height `5/8`. -/
theorem isInwardPush_dentPush [T2Space W] (hΦ : IsColumn I Φ) {N : Set W}
    (hN : ∀ p : EuclideanSpace ℝ (Fin 2) × unitInterval, (p.2 : ℝ) < 3 / 4 →
      (Φ p ∈ N ↔ 1 ≤ ‖p.1‖)) :
    IsInwardPush I N (Φ '' (Metric.sphere 0 1 ×ˢ {t : unitInterval | (t : ℝ) ≤ 5 / 8}))
      (dentPush Φ) := by
  have hinj : Injective Φ := hΦ.injective
  -- the points that move
  have hmove : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x, dentPush Φ (τ, x) = x ∨
      ∃ p : EuclideanSpace ℝ (Fin 2) × unitInterval, Φ p = x ∧ (p.2 : ℝ) < 3 / 4 := by
    intro τ hτ x
    by_cases hx : x ∈ range Φ
    · obtain ⟨p, rfl⟩ := hx
      refine (le_or_gt (3 / 4) (p.2 : ℝ)).imp (fun h => ?_) fun h => ⟨p, rfl, h⟩
      refine dentPush_of_speed_eq_zero hinj τ fun _ => ?_
      rw [height_apply hinj, dentSpeed_of_ge h, mul_zero]
    · exact Or.inl (dentPush_of_speed_eq_zero hinj τ fun h => absurd h hx)
  refine ⟨hΦ.contMDiffOn_dentPush, fun x => dentPush_of_speed_eq_zero hinj 0 fun _ => zero_mul _,
    fun τ hτ x hx => ?_, fun τ hτ x hx hxb => ?_, ?_⟩
  · rcases hmove τ hτ x with h | ⟨p, rfl, h⟩
    · rwa [h]
    · obtain ⟨q, hq, hq'⟩ := exists_dentPush_eq hinj hτ p
      have h1 := norm_le_norm_dentShift hτ (p.1, (p.2 : ℝ))
      have h2 := dentShift_snd_mem (convex_Iio (3 / 4 : ℝ)) (by norm_num) hτ
        (z := (p.1, (p.2 : ℝ))) h
      rw [← hq'] at h1 h2
      rw [hq, hN q h2]
      exact ((hN p h).1 hx).trans h1
  · rcases hmove τ hτ x with h | ⟨p, rfl, h⟩
    · rwa [h]
    · obtain ⟨hxi, hxW⟩ := mem_diff_regionBoundary_iff.1 ⟨hx, hxb⟩
      have hp1 : 1 < ‖p.1‖ := by
        refine lt_of_le_of_ne ((hN p h).1 hx) fun h1 => ?_
        have hopen : IsOpen ((fun w => Φ (w, p.2)) ⁻¹' interior N) :=
          isOpen_interior.preimage (hΦ.contMDiff.continuous.comp (by fun_prop))
        have hsub : (fun w => Φ (w, p.2)) ⁻¹' interior N ⊆ (Metric.ball 0 1)ᶜ := fun w hw hwb =>
          not_lt.2 ((hN (w, p.2) h).1 (interior_subset hw)) (mem_ball_zero_iff.1 hwb)
        have hmem : p.1 ∈ interior (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ :=
          interior_maximal hsub hopen hxi
        rw [interior_compl, closure_ball _ one_ne_zero] at hmem
        exact hmem (mem_closedBall_zero_iff.2 h1.ge)
      obtain ⟨q, hq, hq'⟩ := exists_dentPush_eq hinj hτ p
      have h1 := norm_le_norm_dentShift hτ (p.1, (p.2 : ℝ))
      have h2 := dentShift_snd_mem (convex_Iio (3 / 4 : ℝ)) (by norm_num) hτ
        (z := (p.1, (p.2 : ℝ))) h
      have h3 := dentShift_snd_mem (convex_Ioo (0 : ℝ) 1) (by norm_num) hτ
        (z := (p.1, (p.2 : ℝ))) (hΦ.mem_Ioo_of_isInteriorPoint hxW)
      rw [← hq'] at h1 h2 h3
      rw [hq]
      exact (mem_diff_regionBoundary_iff.2 ⟨hΦ.apply_mem_interior hN (hp1.trans_le h1) h2,
        hΦ.isInteriorPoint_apply h3⟩).2
  · rintro _ ⟨p, ⟨hp, ht⟩, rfl⟩ f hf
    exact hΦ.derivWithin_dentPush_pos hN (mem_sphere_zero_iff_norm.1 hp) ht hf

end IsColumn

end FurtherNotions.Column
