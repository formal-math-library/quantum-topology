/-
Inward pushes of a thickened surface with a dent under a disc.
-/
import Canon.Lemmas.FurtherNotions.TransverseEnds.Push
import Canon.Lemmas.Skein.Relative.CocorePush.Map
import Canon.Lemmas.Skein.Relative.Push
import Canon.Lemmas.Manifold.ConnectedSum.Interior
import Canon.Lemmas.Manifold.IccCurve

/-!
# Pushing the side of a dent inwards

Let `D` be a smooth embedding of the plane in a surface `F` and let `N` be a region of the thickened
surface `F × [0, 1]` which below the height `3/4` is the complement of the open disc `D (unit disc)`
times `[0, 1]`: this complement (`Skein.Dent.outer D`), its union with the handle over the disc
(`Skein.Dent.dented D`), or this union without some cocores of the handle.  The region is pushed
inwards near the side `D (unit circle) × [0, 5/8]` of the dent, the edge `D (unit circle) × {0}`
included: the points move away from the disc along its radii and towards the height `1/2`.  The push
keeps the part of `F × [0, 1]` below the height `3/4` and is the identity above.

## Main results

* `FurtherNotions.TransverseEnds.dentPush_of_ge`, `FurtherNotions.TransverseEnds.dentPush_snd_lt`: the push
  is the identity from the height `3/4` on and keeps the part below.
* `FurtherNotions.TransverseEnds.isInwardPush_dentPush`: it pushes the region inwards near the side of
  the dent.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.TransverseEnds

open Skein Skein.CocorePush

/-! ### The push -/

/-- A smooth function on the plane which is `1` on the closed unit disc and `0` from the radius `2`
on. -/
def planeCut (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.smoothTransition (4 - ‖v‖ ^ 2)

/-- The function `planeCut` is not negative. -/
theorem planeCut_nonneg (v : EuclideanSpace ℝ (Fin 2)) : 0 ≤ planeCut v :=
  Real.smoothTransition.nonneg _

/-- The function `planeCut` is `1` on the unit circle. -/
theorem planeCut_of_norm_eq {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1) : planeCut v = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [hv]; norm_num)

/-- The function `planeCut` vanishes outside the disc of radius `2`. -/
theorem planeCut_of_notMem {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) : planeCut v = 0 := by
  rw [mem_closedBall_zero_iff, not_le] at hv
  exact Real.smoothTransition.zero_of_nonpos (by nlinarith)

/-- The function `planeCut` is smooth. -/
theorem contDiff_planeCut : ContDiff ℝ ∞ planeCut :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

/-- The speed `τ (1 - heightCut t)` of the push of time `τ` at the height `t`. -/
def dentSpeed (τ t : ℝ) : ℝ :=
  τ * (1 - heightCut t)

/-- The speed lies in `[0, 1]`. -/
theorem dentSpeed_mem {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (t : ℝ) : dentSpeed τ t ∈ Icc (0 : ℝ) 1 := by
  have h := heightCut_mem t
  have h0 : 0 ≤ 1 - heightCut t := sub_nonneg.2 h.2
  exact ⟨mul_nonneg hτ.1 h0, mul_le_one₀ hτ.2 h0 (by linarith [h.1])⟩

/-- The speed vanishes from the height `3/4` on. -/
theorem dentSpeed_of_ge (τ : ℝ) {t : ℝ} (ht : 3 / 4 ≤ t) : dentSpeed τ t = 0 := by
  rw [dentSpeed, heightCut_of_ge ht, sub_self, mul_zero]

/-- The speed is the time up to the height `5/8`. -/
theorem dentSpeed_of_le (τ : ℝ) {t : ℝ} (ht : t ≤ 5 / 8) : dentSpeed τ t = τ := by
  rw [dentSpeed, heightCut_of_le ht, sub_zero, mul_one]

/-- The speed is smooth. -/
theorem contDiff_dentSpeed : ContDiff ℝ ∞ fun q : ℝ × ℝ => dentSpeed q.1 q.2 :=
  contDiff_fst.mul (contDiff_const.sub (contDiff_heightCut.comp contDiff_snd))

variable {F : Type*} {D : EuclideanSpace ℝ (Fin 2) → F}

/-- The push of the thickened surface `F × [0, 1]`: the points over the plane move away from the
centre of the disc, and the heights move towards `1/2`. -/
def dentPush (D : EuclideanSpace ℝ (Fin 2) → F) (q : ℝ × (F × unitInterval)) : F × unitInterval :=
  (Manifold.implant D (invFun D) (fun v => v + (dentSpeed q.1 q.2.2 * planeCut v) • v) q.2.1,
    projIcc 0 1 zero_le_one ((q.2.2 : ℝ) + dentSpeed q.1 q.2.2 * (1 / 2 - (q.2.2 : ℝ))))

/-- A height that moves towards `1/2` stays in `[0, 1]`. -/
theorem height_mem {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    t + s * (1 / 2 - t) ∈ Icc (0 : ℝ) 1 :=
  ⟨by nlinarith [hs.1, hs.2, ht.1, ht.2], by nlinarith [hs.1, hs.2, ht.1, ht.2]⟩

/-- The height of a pushed point. -/
theorem dentPush_snd {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (x : F × unitInterval) :
    ((dentPush D (τ, x)).2 : ℝ) = (x.2 : ℝ) + dentSpeed τ x.2 * (1 / 2 - (x.2 : ℝ)) := by
  rw [dentPush, projIcc_of_mem _ (height_mem (dentSpeed_mem hτ _) x.2.2)]

/-- Where the speed vanishes nothing moves. -/
theorem dentPush_of_speed_eq_zero (hD : Injective D) {τ : ℝ} {x : F × unitInterval}
    (h : dentSpeed τ x.2 = 0) : dentPush D (τ, x) = x := by
  have h1 : Manifold.implant D (invFun D)
      (fun v => v + (dentSpeed τ x.2 * planeCut v) • v) x.1 = x.1 := by
    refine Manifold.implant_of_notMem_image (leftInverse_invFun hD) (C := ∅) (fun q _ => ?_)
      (by simp)
    rw [h, zero_mul, zero_smul, add_zero]
  refine Prod.ext h1 ?_
  show projIcc 0 1 zero_le_one ((x.2 : ℝ) + dentSpeed τ x.2 * (1 / 2 - (x.2 : ℝ))) = x.2
  rw [h, zero_mul, add_zero, projIcc_val]

/-- The push is the identity from the height `3/4` on. -/
theorem dentPush_of_ge (hD : Injective D) (τ : ℝ) {x : F × unitInterval}
    (hx : 3 / 4 ≤ (x.2 : ℝ)) : dentPush D (τ, x) = x :=
  dentPush_of_speed_eq_zero hD (dentSpeed_of_ge τ hx)

/-- The push keeps the part of the thickened surface below the height `3/4`. -/
theorem dentPush_snd_lt {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {x : F × unitInterval}
    (hx : (x.2 : ℝ) < 3 / 4) : ((dentPush D (τ, x)).2 : ℝ) < 3 / 4 := by
  have h := dentSpeed_mem hτ x.2
  rw [dentPush_snd hτ]
  rcases eq_or_lt_of_le h.2 with h1 | h1
  · rw [h1]
    linarith
  · nlinarith [h.1]

/-- The push keeps the open interval of heights. -/
theorem dentPush_snd_mem_Ioo {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {x : F × unitInterval}
    (hx : (x.2 : ℝ) ∈ Ioo (0 : ℝ) 1) : ((dentPush D (τ, x)).2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  have h := dentSpeed_mem hτ x.2
  rw [dentPush_snd hτ]
  rcases eq_or_lt_of_le h.2 with h1 | h1
  · rw [h1]
    constructor <;> linarith
  · constructor <;> nlinarith [h.1, hx.1, hx.2]

/-- The push at a point over the image of `D`. -/
theorem dentPush_apply (hD : Injective D) (τ : ℝ) (v : EuclideanSpace ℝ (Fin 2))
    (t : unitInterval) : (dentPush D (τ, (D v, t))).1 = D (v + (dentSpeed τ t * planeCut v) • v) :=
  Manifold.implant_apply (leftInverse_invFun hD) (fun v => v + (dentSpeed τ t * planeCut v) • v) v

/-- Off the image of `D` the push moves only the heights. -/
theorem dentPush_fst_of_notMem (τ : ℝ) {x : F × unitInterval} (hx : x.1 ∉ range D) :
    (dentPush D (τ, x)).1 = x.1 := by
  rw [dentPush, Manifold.implant_of_notMem _ hx]

/-- The push does not shorten the radii. -/
theorem norm_le_norm_add_smul {s : ℝ} (hs : 0 ≤ s) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ≤ ‖v + (s * planeCut v) • v‖ := by
  have h : 0 ≤ s * planeCut v := mul_nonneg hs (planeCut_nonneg v)
  rw [show v + (s * planeCut v) • v = (1 + s * planeCut v) • v by module, norm_smul,
    Real.norm_of_nonneg (by linarith)]
  nlinarith [norm_nonneg v]

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace F] [ChartedSpace H' F] [T2Space F]
  [IsManifold J ∞ F]

/-- The push is smooth in the time and the point together. -/
theorem contMDiffOn_dentPush (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (J.prod (𝓡∂ 1))) (J.prod (𝓡∂ 1)) ∞ (dentPush D)
      (Icc 0 1 ×ˢ univ) := by
  have hinj : Injective D := hD.isEmbedding.injective
  have hh : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2) =>
      z.2 + (dentSpeed z.1.1 z.1.2 * planeCut z.2) • z.2 :=
    contDiff_snd.add (((contDiff_dentSpeed.comp contDiff_fst).mul
      (contDiff_planeCut.comp contDiff_snd)).smul contDiff_snd)
  have key := Manifold.contMDiff_implant (I := J) (V := ℝ × ℝ) hD.contMDiff
    (isOpenEmbedding_of_isSmoothEmbedding_plane hJ hD).isOpen_range (leftInverse_invFun hinj)
    (contMDiffAt_invFun_of_isSmoothEmbedding hJ hD)
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) hh fun v q hq => by
      show q + (dentSpeed v.1 v.2 * planeCut q) • q = q
      rw [planeCut_of_notMem hq, mul_zero, zero_smul, add_zero]
  have hheight : ContMDiff (𝓘(ℝ, ℝ).prod (J.prod (𝓡∂ 1))) 𝓘(ℝ, ℝ) ∞
      fun q : ℝ × (F × unitInterval) =>
        (q.2.2 : ℝ) + dentSpeed q.1 q.2.2 * (1 / 2 - (q.2.2 : ℝ)) := by
    have h1 : ContDiff ℝ ∞ fun z : ℝ × ℝ => z.2 + dentSpeed z.1 z.2 * (1 / 2 - z.2) :=
      contDiff_snd.add (contDiff_dentSpeed.mul (contDiff_const.sub contDiff_snd))
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (J.prod (𝓡∂ 1))) 𝓘(ℝ, ℝ × ℝ) ∞
        fun q : ℝ × (F × unitInterval) => ((q.1, (q.2.2 : ℝ)) : ℝ × ℝ) :=
      contMDiff_fst.prodMk_space
        (contMDiff_subtypeVal_Icc.comp (contMDiff_snd.comp contMDiff_snd))
    exact h1.contMDiff.comp h2
  exact (key.comp contMDiff_paramHeight).contMDiffOn.prodMk
    (contMDiffOn_projIcc.comp hheight.contMDiffOn fun q hq =>
      height_mem (dentSpeed_mem hq.1 _) q.2.2.2)

/-! ### The region -/

omit [TopologicalSpace F] [T2Space F] in
/-- A push keeps the complement of the open disc. -/
theorem dentPush_fst_notMem_ball (hD : Injective D) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    {x : F × unitInterval} (hx : x.1 ∉ D '' Metric.ball 0 1) :
    (dentPush D (τ, x)).1 ∉ D '' Metric.ball 0 1 := by
  by_cases hr : x.1 ∈ range D
  · obtain ⟨v, hv⟩ := hr
    have hx' : x = (D v, x.2) := Prod.ext hv.symm rfl
    rw [← hv, Dent.notMem_image_ball_iff hD] at hx
    rw [hx', dentPush_apply hD, Dent.notMem_image_ball_iff hD]
    exact hx.trans (norm_le_norm_add_smul (dentSpeed_mem hτ _).1 v)
  · rwa [dentPush_fst_of_notMem τ hr]

omit [TopologicalSpace F] [T2Space F] in
/-- A push keeps the complement of the closed disc. -/
theorem dentPush_fst_notMem_closedBall (hD : Injective D) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    {x : F × unitInterval} (hx : x.1 ∉ D '' Metric.closedBall 0 1) :
    (dentPush D (τ, x)).1 ∉ D '' Metric.closedBall 0 1 := by
  by_cases hr : x.1 ∈ range D
  · obtain ⟨v, hv⟩ := hr
    have hx' : x = (D v, x.2) := Prod.ext hv.symm rfl
    rw [← hv, hD.mem_set_image, mem_closedBall_zero_iff, not_le] at hx
    rw [hx', dentPush_apply hD, hD.mem_set_image, mem_closedBall_zero_iff, not_le]
    exact hx.trans_le (norm_le_norm_add_smul (dentSpeed_mem hτ _).1 v)
  · rwa [dentPush_fst_of_notMem τ hr]

omit [T2Space F] [IsManifold J ∞ F] in
/-- The interior points of the thickened surface. -/
theorem isInteriorPoint_thickened_iff (x : F × unitInterval) :
    (J.prod (𝓡∂ 1)).IsInteriorPoint x ↔ J.IsInteriorPoint x.1 ∧ (x.2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  have h1 : x ∈ (J.prod (𝓡∂ 1)).interior (F × unitInterval) ↔
      x.1 ∈ J.interior F ∧ x.2 ∈ (𝓡∂ 1).interior unitInterval := by
    rw [ModelWithCorners.interior_prod]
    exact Iff.rfl
  exact h1.trans (and_congr_right fun _ => Manifold.mem_interior_Icc_iff x.2)

omit [T2Space F] in
/-- The image of the plane lies in the interior of the surface. -/
theorem isInteriorPoint_plane (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    (v : EuclideanSpace ℝ (Fin 2)) : J.IsInteriorPoint (D v) := by
  have : FiniteDimensional ℝ E' := Module.finite_of_finrank_pos (by omega)
  exact (hD.isImmersion.isImmersionAt v).isInteriorPoint_of_finrank_eq (by simp)
    (by rw [hJ, finrank_euclideanSpace_fin])

omit [T2Space F] in
/-- A push keeps the interior of the thickened surface. -/
theorem isInteriorPoint_dentPush (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) {x : F × unitInterval} (hx : (J.prod (𝓡∂ 1)).IsInteriorPoint x) :
    (J.prod (𝓡∂ 1)).IsInteriorPoint (dentPush D (τ, x)) := by
  rw [isInteriorPoint_thickened_iff] at hx ⊢
  refine ⟨?_, dentPush_snd_mem_Ioo hτ hx.2⟩
  by_cases hr : x.1 ∈ range D
  · obtain ⟨v, hv⟩ := hr
    have hx' : x = (D v, x.2) := Prod.ext hv.symm rfl
    rw [hx', dentPush_apply hD.isEmbedding.injective]
    exact isInteriorPoint_plane hJ hD _
  · rw [dentPush_fst_of_notMem τ hr]
    exact hx.1

/-- The points below the height `3/4` outside the closed disc lie in the interior of the region. -/
theorem mem_interior_of_notMem_closedBall (hD : Continuous D) {N : Set (F × unitInterval)}
    (hN : ∀ x : F × unitInterval, (x.2 : ℝ) < 3 / 4 → (x ∈ N ↔ x ∈ Dent.outer D))
    {x : F × unitInterval} (hx : x.1 ∉ D '' Metric.closedBall 0 1) (ht : (x.2 : ℝ) < 3 / 4) :
    x ∈ interior N := by
  have hU : IsOpen ((D '' Metric.closedBall 0 1)ᶜ ×ˢ {t : unitInterval | (t : ℝ) < 3 / 4}) :=
    ((isCompact_closedBall _ _).image hD).isClosed.isOpen_compl.prod
      (isOpen_lt continuous_subtype_val continuous_const)
  exact interior_maximal (fun y hy => (hN y hy.2).2
    ⟨fun hb => hy.1 (image_mono Metric.ball_subset_closedBall hb), mem_univ _⟩) hU ⟨hx, ht⟩

/-! ### The velocity at the side of the dent -/

omit [T2Space F] in
/-- A function that supports the region at a point of the side of the dent grows with positive speed
along the push of this point. -/
theorem derivWithin_dentPush_pos (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    {N : Set (F × unitInterval)}
    (hN : ∀ x : F × unitInterval, (x.2 : ℝ) < 3 / 4 → (x ∈ N ↔ x ∈ Dent.outer D))
    {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) {t : unitInterval} (ht : (t : ℝ) ≤ 5 / 8)
    {f : F × unitInterval → ℝ} (hf : IsSupportFunction (J.prod (𝓡∂ 1)) N (D u, t) f) :
    0 < derivWithin (fun τ => f (dentPush D (τ, (D u, t)))) (Icc 0 1) 0 := by
  have hinj : Injective D := hD.isEmbedding.injective
  -- the coordinates of the thickened surface
  set G : EuclideanSpace ℝ (Fin 2) × ℝ → F × unitInterval := fun z =>
    (D z.1, projIcc 0 1 zero_le_one z.2) with hG
  set K : F × unitInterval → EuclideanSpace ℝ (Fin 2) × ℝ := fun x => (invFun D x.1, (x.2 : ℝ))
  set S : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := univ ×ˢ Icc 0 1
  set C : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := {v | 1 ≤ inner ℝ u v} ×ˢ Icc 0 1 with hC
  have hGz : G (u, t) = (D u, t) := Prod.ext rfl (projIcc_val zero_le_one t)
  have hKz : K (D u, t) = (u, (t : ℝ)) := Prod.ext (leftInverse_invFun hinj u) rfl
  have hGs : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (J.prod (𝓡∂ 1)) ∞ G S :=
    (hD.contMDiff.comp contDiff_fst.contMDiff).contMDiffOn.prodMk
      (contMDiffOn_projIcc.comp contDiff_snd.contMDiff.contMDiffOn fun z hz => hz.2)
  have hz : (u, (t : ℝ)) ∈ S := ⟨mem_univ _, t.2⟩
  -- the function read in these coordinates
  obtain ⟨g', hg'⟩ : DifferentiableWithinAt ℝ (f ∘ G) S (u, (t : ℝ)) := by
    have h1 : ContMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) 𝓘(ℝ, ℝ) ∞ (f ∘ G) S
        (u, (t : ℝ)) :=
      ContMDiffAt.comp_contMDiffWithinAt (u, (t : ℝ)) (by rw [hGz]; exact hf.contMDiffAt)
        (hGs _ hz)
    exact (contMDiffWithinAt_iff_contDiffWithinAt.1 h1).differentiableWithinAt (by simp)
  have hne : g' ≠ 0 := by
    rintro rfl
    refine hf.mfderiv_ne ?_
    have h1 : MDifferentiableAt (J.prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) K (D u, t) := by
      have h2 : ContMDiffAt (J.prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞ K (D u, t) :=
        ((contMDiffAt_invFun_of_isSmoothEmbedding hJ hD (D u) (mem_range_self u)).comp (D u, t)
          contMDiffAt_fst).prodMk_space (contMDiff_subtypeVal_Icc.comp contMDiff_snd).contMDiffAt
      exact h2.mdifferentiableAt (by simp)
    have h2 : HasMFDerivWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) 𝓘(ℝ, ℝ) (f ∘ G) S
        (K (D u, t)) 0 := by
      rw [hKz]
      exact hg'.hasMFDerivWithinAt
    have h3 := h2.comp (D u, t) h1.hasMFDerivAt.hasMFDerivWithinAt
      (fun x (_ : x ∈ univ) => (⟨mem_univ _, x.2.2⟩ : K x ∈ S))
    rw [hasMFDerivWithinAt_univ] at h3
    have h4 : f =ᶠ[𝓝 (D u, t)] (f ∘ G) ∘ K := by
      have hopen := (isOpenEmbedding_of_isSmoothEmbedding_plane hJ hD).isOpen_range
      filter_upwards [(hopen.preimage continuous_fst).mem_nhds
        (show (D u, t) ∈ Prod.fst ⁻¹' range D from mem_range_self u)] with x hx
      show f x = f (G (K x))
      congr 1
      exact Prod.ext (invFun_eq hx).symm (projIcc_val zero_le_one x.2).symm
    rw [(h3.congr_of_eventuallyEq h4).mfderiv]
    exact ContinuousLinearMap.zero_comp _
  -- the region contains a convex set with the same corner
  have hCS : C ⊆ S := prod_mono (subset_univ _) subset_rfl
  have huu : inner ℝ u u = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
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
    suffices h : Tendsto G (𝓝[C] (u, (t : ℝ))) (𝓝[N] (D u, t)) from h.eventually hf.nonneg
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 := (hGs _ hz).continuousWithinAt.mono hCS
      rw [ContinuousWithinAt, hGz] at h1
      exact h1
    · have h1 : ∀ᶠ z in 𝓝[C] (u, (t : ℝ)), z.2 < 3 / 4 :=
        nhdsWithin_le_nhds ((isOpen_lt continuous_snd continuous_const).mem_nhds
          (show (t : ℝ) < 3 / 4 by linarith))
      filter_upwards [h1, self_mem_nhdsWithin] with z hz1 hzC
      have h2 : ((G z).2 : ℝ) = z.2 := congrArg Subtype.val (projIcc_of_mem zero_le_one hzC.2)
      refine (hN _ (by rw [h2]; exact hz1)).2 ⟨(Dent.notMem_image_ball_iff hinj).2 ?_, mem_univ _⟩
      have h3 : (1 : ℝ) ≤ inner ℝ u z.1 := hzC.1
      have h4 := real_inner_le_norm u z.1
      rw [hu, one_mul] at h4
      exact h3.trans h4
  have hpos := apply_sub_pos_of_mem_interior hCconv hzC hcC (hg'.mono hCS)
    (by rw [comp_apply, hGz, hf.apply_eq]) hgn hne
  -- the path of the point
  have hpath : HasDerivWithinAt (fun τ : ℝ => (u, (t : ℝ)) + τ • (((2 : ℝ) • u, (1 / 2 : ℝ)) -
      (u, (t : ℝ)))) (((2 : ℝ) • u, (1 / 2 : ℝ)) - (u, (t : ℝ))) (Icc 0 1) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (((2 : ℝ) • u, (1 / 2 : ℝ)) -
      (u, (t : ℝ)))).const_add (u, (t : ℝ))).hasDerivWithinAt
  have h1 := HasFDerivWithinAt.comp_hasDerivWithinAt (0 : ℝ) (l := f ∘ G) (t := S)
    (by rw [zero_smul, add_zero]; exact hg') hpath fun τ hτ => hCS
      (hCconv.add_smul_sub_mem hzC (interior_subset hcC) hτ)
  have h2 : (fun τ => f (dentPush D (τ, (D u, t)))) = (f ∘ G) ∘ fun τ : ℝ =>
      (u, (t : ℝ)) + τ • (((2 : ℝ) • u, (1 / 2 : ℝ)) - (u, (t : ℝ))) := by
    funext τ
    have h3 : dentPush D (τ, (D u, t)) = G ((u, (t : ℝ)) + τ • (((2 : ℝ) • u, (1 / 2 : ℝ)) -
        (u, (t : ℝ)))) := by
      refine Prod.ext ?_ ?_
      · rw [dentPush_apply hinj, dentSpeed_of_le τ ht, planeCut_of_norm_eq hu, mul_one, hG]
        show D (u + τ • u) = D (u + τ • ((2 : ℝ) • u - u))
        congr 2
        module
      · show projIcc 0 1 zero_le_one ((t : ℝ) + dentSpeed τ t * (1 / 2 - (t : ℝ))) = _
        rw [dentSpeed_of_le τ ht]
        rfl
    rw [comp_apply, comp_apply, h3]
  rw [h2, h1.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.2 zero_le_one))]
  exact hpos

/-! ### The inward push -/

omit [TopologicalSpace F] [T2Space F] in
/-- Below the height `3/4` the dented thickened surface without a set above this height is the
complement of the open disc times `[0, 1]`. -/
theorem mem_dented_diff_iff {C : Set (F × unitInterval)} (hC : ∀ x ∈ C, 3 / 4 ≤ (x.2 : ℝ))
    {x : F × unitInterval} (hx : (x.2 : ℝ) < 3 / 4) : x ∈ Dent.dented D \ C ↔ x ∈ Dent.outer D :=
  ⟨fun h => h.1.resolve_right fun h1 => absurd hx (not_lt.2 h1.2),
    fun h => ⟨Or.inl h, fun h1 => absurd hx (not_lt.2 (hC x h1))⟩⟩

/-- **The side of a dent is pushed inwards.**  Let `N` be a region of the thickened surface
`F × [0, 1]` which below the height `3/4` is the complement of the open disc `D (unit disc)` times
`[0, 1]`.  The maps `dentPush D` push `N` inwards near the part of the side of the dent up to the
height `5/8`. -/
theorem isInwardPush_dentPush (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    {N : Set (F × unitInterval)}
    (hN : ∀ x : F × unitInterval, (x.2 : ℝ) < 3 / 4 → (x ∈ N ↔ x ∈ Dent.outer D)) :
    IsInwardPush (J.prod (𝓡∂ 1)) N
      ((D '' Metric.sphere 0 1) ×ˢ {t : unitInterval | (t : ℝ) ≤ 5 / 8}) (dentPush D) := by
  have hinj : Injective D := hD.isEmbedding.injective
  refine ⟨contMDiffOn_dentPush hJ hD, fun x => dentPush_of_speed_eq_zero hinj (zero_mul _),
    fun τ hτ x hx => ?_, fun τ hτ x hx hxb => ?_, ?_⟩
  · rcases le_or_gt (3 / 4) (x.2 : ℝ) with h | h
    · rwa [dentPush_of_ge hinj τ h]
    · rw [hN x h] at hx
      exact (hN _ (dentPush_snd_lt hτ h)).2 ⟨dentPush_fst_notMem_ball hinj hτ hx.1, mem_univ _⟩
  · rcases le_or_gt (3 / 4) (x.2 : ℝ) with h | h
    · rwa [dentPush_of_ge hinj τ h]
    · obtain ⟨hxi, hxW⟩ := mem_diff_regionBoundary_iff.1 ⟨hx, hxb⟩
      have hDc : Continuous D := hD.contMDiff.continuous
      have hxc : x.1 ∉ D '' Metric.closedBall 0 1 := by
        rintro ⟨v, hv, hvx⟩
        have hopen : IsOpen ((fun w => ((D w, x.2) : F × unitInterval)) ⁻¹' interior N) :=
          isOpen_interior.preimage (hDc.prodMk continuous_const)
        have hsub : (fun w => ((D w, x.2) : F × unitInterval)) ⁻¹' interior N ⊆
            (Metric.ball 0 1)ᶜ := fun w hw hwb =>
          ((hN (D w, x.2) h).1 (interior_subset hw)).1 (mem_image_of_mem D hwb)
        have hmem : v ∈ interior (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ :=
          interior_maximal hsub hopen (show (D v, x.2) ∈ interior N by rwa [hvx])
        rw [interior_compl, closure_ball _ one_ne_zero] at hmem
        exact hmem hv
      exact (mem_diff_regionBoundary_iff.2 ⟨mem_interior_of_notMem_closedBall hDc hN
        (dentPush_fst_notMem_closedBall hinj hτ hxc) (dentPush_snd_lt hτ h),
        isInteriorPoint_dentPush hJ hD hτ hxW⟩).2
  · rintro ⟨_, t⟩ ⟨⟨u, hu, rfl⟩, ht⟩ f hf
    exact derivWithin_dentPush_pos hJ hD hN (mem_sphere_zero_iff_norm.1 hu) ht hf

end FurtherNotions.TransverseEnds
