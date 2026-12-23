/-
The lifts of straightened webs to a bigon and a triangle.
-/
import Canon.Lemmas.FurtherTheory.CornerGeneration.Squeeze
import Canon.Lemmas.Skein.SLnCut.LiftsTransverse
import Canon.Lemmas.Skein.SLnCut.Summand
import Canon.Lemmas.Skein.SLnSkein.StackRelators
import Canon.Lemmas.Skein.TangleDisjointSum
import Canon.Lemmas.Surface.EdgeGluingCut

/-!
# The lifts of straightened webs to a bigon and a triangle

Let the triangle be cut along its middle line into a bigon and a copy of itself.  A web that
consists of lines near the left edge can be squeezed to the right half; then the bigon part of
every lift consists of lines, and the triangle part is the web with any states at the left edge.

## Main results

* `FurtherTheory.CornerGeneration.IsTriangleCut.lifts_nonempty`: webs that can be cut.
* `FurtherTheory.CornerGeneration.IsTriangleCut.webPart_frames_eq_lineFrames`: parts of lifts that
  consist of lines.
* `FurtherTheory.CornerGeneration.IsTriangleCut.webPart_inr_frames`,
  `FurtherTheory.CornerGeneration.IsTriangleCut.webPart_inr_vertices`: triangle parts.
* `FurtherTheory.CornerGeneration.IsTriangleCut.exists_webPart_inr_eq`,
  `FurtherTheory.CornerGeneration.IsTriangleCut.eq_of_webPart_inr_eq`: exactly one lift has the web
  as its triangle part.
-/

open scoped Manifold ContDiff Topology
open Set Function Surface

noncomputable section

namespace FurtherTheory.CornerGeneration

open Skein Skein.SLnTriangle

/-- Lines at the same positions. -/
theorem Line.image_move_id (A : Set Line) : Line.move (fun y => y) '' A = A :=
  image_id' A

/-- Every pair of tangent vectors at an image comes from one before the map. -/
theorem exists_tangentPairMap_eq {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] {S' : Type*} [TopologicalSpace S']
    [ChartedSpace (EuclideanHalfSpace 2) S'] {Γ : S × ℝ → S' × ℝ}
    (h : IsPushMap (𝓡∂ 2) (𝓡∂ 2) Γ) {y : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S' × ℝ)}
    (hy : y.1 ∈ range Γ) : ∃ x, tangentPairMap (J := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Γ x = y := by
  obtain ⟨_, v, w⟩ := y
  obtain ⟨p, rfl⟩ := hy
  let L : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Γ p
  have hL : Surjective L :=
    (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 (h.injective_mfderiv p)
  obtain ⟨v', hv⟩ := hL v
  obtain ⟨w', hw⟩ := hL w
  exact ⟨⟨p, v', w'⟩, tangentPair_ext rfl hv hw⟩

namespace IsStrip

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {M : Set ℝ} {X Y : S → ℝ} {P : ℝ × ℝ → S}

/-- There are tangent vectors with given derivatives of the coordinates. -/
theorem exists_slope (h : IsStrip M X Y P) (z : S) (a b : ℝ) :
    ∃ v : EuclideanSpace ℝ (Fin 2), slope X z v = a ∧ slope Y z v = b := by
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ × ℝ :=
    (show EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) X z).toLinearMap.prod
      (show EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) Y z).toLinearMap
  have hL : Injective L := (injective_iff_map_eq_zero L).2 fun v hv =>
    h.eq_zero_of_slope (congrArg Prod.fst hv) (congrArg Prod.snd hv)
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp)).1 hL (a, b)
  exact ⟨v, congrArg Prod.fst hv, congrArg Prod.snd hv⟩

/-- The points of lines. -/
theorem mem_fst_image_lineFrames (h : IsStrip M X Y P) {A : Set Line} {p : S × ℝ} :
    p ∈ Sigma.fst '' lineFrames X Y A ↔ ∃ a ∈ A, Y p.1 = a.pos ∧ p.2 = a.height := by
  constructor
  · rintro ⟨⟨q, v, w⟩, hx, rfl⟩
    obtain ⟨a, ha, h1, h2, -⟩ :=
      (mem_lineFrames_iff h.mdifferentiableAt_fst h.mdifferentiableAt_snd).1 hx
    exact ⟨a, ha, h1, h2⟩
  · rintro ⟨a, ha, h1, h2⟩
    obtain ⟨v, hv1, hv2⟩ := h.exists_slope p.1 a.sign 0
    refine ⟨⟨p, ((v, 0) : EuclideanSpace ℝ (Fin 2) × ℝ),
      ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ)⟩,
      (mem_lineFrames_iff h.mdifferentiableAt_fst h.mdifferentiableAt_snd).2
        ⟨a, ha, h1, h2, ?_, hv2, rfl, map_zero (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) Y p.1), one_pos⟩, rfl⟩
    rw [hv1, a.sign_mul_self]
    exact one_pos

/-- Squeezing is surjective. -/
theorem surjective_squeeze (h : IsStrip M X Y P) {σ : ℝ → ℝ} (hσ : IsSqueeze σ) :
    Surjective (squeeze X Y P σ) := by
  intro z
  have hz := h.mem_region z
  obtain ⟨s, hs, hsz⟩ : X z ∈ σ '' Icc 0 1 := by
    refine intermediate_value_Icc zero_le_one hσ.contDiff.continuous.continuousOn ?_
    rw [hσ.zero, hσ.one]
    exact hz.1
  have hq : (s, Y z) ∈ stripRegion M :=
    ⟨hs, fun h1 => hz.2 (hsz.symm.trans ((congrArg σ h1).trans hσ.one))⟩
  refine ⟨P (s, Y z), h.ext ?_ ?_⟩
  · rw [h.fst_squeeze hσ, h.fst_point _ hq, hsz]
  · rw [h.snd_squeeze hσ, h.snd_point _ hq]

/-- **Squeezing keeps straight lines.** -/
theorem mem_pushWeb_squeeze_iff [IsManifold (𝓡∂ 2) ∞ S] (h : IsStrip M X Y P) {σ : ℝ → ℝ}
    (hσ : IsSqueeze σ) {n : ℕ} {U : FramedWeb (𝓡∂ 2) S n} {A : Set Line} {I : Set ℝ}
    (hU : ∀ x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ), X x.1.1 ∈ I →
      (x ∈ U.frames ↔ x ∈ lineFrames X Y A))
    {y : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} (hy : ∀ t, σ t = X y.1.1 → t ∈ I) :
    y ∈ ((h.isPushMap_squeeze hσ).pushWeb U).frames ↔ y ∈ lineFrames X Y A := by
  obtain ⟨x, rfl⟩ := exists_tangentPairMap_eq (h.isPushMap_squeeze hσ)
    (((h.surjective_squeeze hσ).prodMap surjective_id) y.1)
  have hx : X x.1.1 ∈ I := hy _ (h.fst_squeeze hσ x.1.1).symm
  have h1 := tangentPairMap_mem_lineFrames_iff (A := A) (x := x) h.mdifferentiableAt_fst
    h.mdifferentiableAt_snd h.mdifferentiableAt_fst h.mdifferentiableAt_snd
    ((h.contMDiff_squeeze hσ).mdifferentiableAt (by simp)) (hσ.hasDerivAt _) (hσ.deriv_pos _)
    (hasDerivAt_id' _) one_ne_zero injective_id (.of_forall (h.fst_squeeze hσ))
    (.of_forall (h.snd_squeeze hσ))
  rw [Line.image_move_id] at h1
  rw [h1, ← hU x hx]
  exact (h.isPushMap_squeeze hσ).tangentPairMap_injective.mem_set_image

/-- **Lines are transverse to the vertical lines of the strip.** -/
theorem isTransverseAtB (h : IsStrip M X Y P) {A : Set Line}
    {F : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} {s : Set ℝ} {t : ℝ} (hs : s ∈ 𝓝 t)
    (hF : MDifferentiableWithinAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun t => (F t).proj) s t)
    (hm : (⟨(F t).proj, curveVelocity F s t, (F t).2⟩ :
      TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) ∈ lineFrames X Y A) {c : ℝ} :
    IsTransverseAtB (𝓡∂ 2) {z | X z = c} (fun t => (F t).proj.1) t ∧ ∃ a r : ℝ, 0 < r ∧
      @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) (F t).2
        (a • (show EuclideanSpace ℝ (Fin 2) × ℝ from curveVelocity F s t) + (0, r)) := by
  obtain ⟨a, -, -, -, h3, h4, h5, h6, h7⟩ :=
    (mem_lineFrames_iff h.mdifferentiableAt_fst h.mdifferentiableAt_snd).1 hm
  set v : EuclideanSpace ℝ (Fin 2) × ℝ := curveVelocity F s t with hv
  set w : EuclideanSpace ℝ (Fin 2) × ℝ := (F t).2 with hw
  have hne : slope X (F t).proj.1 v.1 ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at h3
    exact lt_irrefl _ h3
  refine ⟨⟨univ, Filter.univ_mem, fun z => X z - c,
    (h.contMDiff_fst.sub contMDiff_const).contMDiffOn, ?_, _, hne, ?_⟩,
    slope X (F t).proj.1 w.1 / slope X (F t).proj.1 v.1, w.2, h7, ?_⟩
  · ext z
    simp [sub_eq_zero]
  · have h8 := (((h.mdifferentiableAt_fst (z := (F t).proj.1)).hasMFDerivAt.comp (F t).proj
      (hasMFDerivAt_fst (F t).proj)).comp t (hF.mdifferentiableAt hs).hasMFDerivAt)
    let L : ℝ →L[ℝ] ℝ := ((mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) X (F t).proj.1).comp
      (ContinuousLinearMap.fst ℝ (TangentSpace (𝓡∂ 2) (F t).proj.1)
        (TangentSpace 𝓘(ℝ, ℝ) (F t).proj.2))).comp
      (mfderiv 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun t => (F t).proj) t)
    have h9 : HasFDerivAt (fun r => X (F r).proj.1) L t := h8.hasFDerivAt
    refine (h9.hasDerivAt.sub_const c).congr_deriv ?_
    rw [hv, curveVelocity, mfderivWithin_of_mem_nhds hs]
    rfl
  · have hX : ∀ (b : ℝ) (u u' : EuclideanSpace ℝ (Fin 2)) (Z : S → ℝ),
        slope Z (F t).proj.1 (u - b • u') =
          slope Z (F t).proj.1 u - b * slope Z (F t).proj.1 u' := fun b u u' Z =>
      (map_sub (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) Z (F t).proj.1) _ _).trans
        (congrArg (slope Z (F t).proj.1 u - ·)
          (map_smul (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) Z (F t).proj.1) b u'))
    have h8 := h.eq_zero_of_slope (z := (F t).proj.1)
      (v := w.1 - (slope X (F t).proj.1 w.1 / slope X (F t).proj.1 v.1) • v.1)
      (by rw [hX, div_mul_cancel₀ _ hne, sub_self]) (by rw [hX, h6, h4, mul_zero, sub_zero])
    refine Prod.ext ?_ ?_
    · exact (sub_eq_zero.1 h8).trans (add_zero _).symm
    · show w.2 = _ * v.2 + w.2
      rw [h5, mul_zero, zero_add]

/-- Squeezing does not move the end points. -/
theorem pushWeb_squeeze_states [IsManifold (𝓡∂ 2) ∞ S] (h : IsStrip M X Y P) {σ : ℝ → ℝ}
    (hσ : IsSqueeze σ) {n : ℕ} (U : FramedWeb (𝓡∂ 2) S n) :
    ((h.isPushMap_squeeze hσ).pushWeb U).states = U.states := by
  funext k
  have hfix : ∀ p ∈ U.states k, Prod.map (squeeze X Y P σ) (id : ℝ → ℝ) p = p := fun p hp =>
    Prod.ext (h.squeeze_of_mem_boundary hσ (U.states_subset hp).2) rfl
  exact (image_congr hfix).trans (image_id' _)

end IsStrip

namespace IsTriangleCut

variable {B T : Type} [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 2) B]
  [IsManifold (𝓡∂ 2) ∞ B] [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
  [IsManifold (𝓡∂ 2) ∞ T] {oB : Manifold.Orientation (𝓡∂ 2) B}
  {oT : Manifold.Orientation (𝓡∂ 2) T} {τ : IdealTriangulation T Unit (Fin 3)}
  {XB YB : B → ℝ} {PB : ℝ × ℝ → B} {XT YT : T → ℝ} {PT : ℝ × ℝ → T} {pr : B ⊕ T → T}
  {χ : B → T} {n : ℕ} {A : Set Line} {V : FramedWeb (𝓡∂ 2) T n}

/-- The wall of the cut is the middle line. -/
theorem image_wall (h : IsTriangleCut oB oT τ XB YB PB XT YT PT pr χ) :
    pr '' (Sum.inl '' {z | XB z = 1}) = {z | XT z = 1 / 2} := by
  ext z
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact (h.pr_inl y).1.trans (congrArg (· / 2) hy)
  · intro hz
    have hq : ((1 : ℝ), YT z) ∈ stripRegion ∅ := ⟨⟨zero_le_one, le_rfl⟩, fun _ => notMem_empty _⟩
    refine ⟨_, ⟨PB (1, YT z), h.bigon.fst_point _ hq, rfl⟩, h.triangle.ext ?_ ?_⟩
    · rw [(h.pr_inl _).1, h.bigon.fst_point _ hq]
      exact Eq.symm hz
    · rw [(h.pr_inl _).2, h.bigon.snd_point _ hq]

/-- The map that glues the triangle from its parts cuts it along the middle line. -/
theorem isCutMap (h : IsTriangleCut oB oT τ XB YB PB XT YT PT pr χ) :
    IsCutMap pr {z | XT z = 1 / 2} :=
  h.image_wall ▸ h.isEdgeGluing.isCutMap

/-- **A web that consists of lines over the middle line can be cut.** -/
theorem lifts_nonempty (h : IsTriangleCut oB oT τ XB YB PB XT YT PT pr χ) (hn : 0 < n)
    (hA : InjOn Line.height A) (hf : ∀ x ∈ V.frames, XT x.1.1 = 1 / 2 → x ∈ lineFrames XT YT A)
    (hv : ∀ p ∈ V.vertices, XT p.1 ≠ 1 / 2) : (V.lifts pr).Nonempty := by
  have := h.isEdgeGluing.t2Space_source
  obtain ⟨nC, nE, c, e, s, hp, hVf, hVv, hVs⟩ := V.exists_param
  have hm : ∀ (F : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (T × ℝ)) (s : Set ℝ) (t : ℝ),
      t ∈ s → (⟨(F t).proj, (1 : ℝ) • curveVelocity F s t,
        (1 : ℝ) • (F t).2 + (0 : ℝ) • curveVelocity F s t⟩ :
        TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (T × ℝ)) ∈ framedPoints F s := fun F s t ht =>
    ⟨t, ht, 1, 1, 0, one_pos, one_pos, rfl⟩
  simp only [one_smul, zero_smul, add_zero] at hm
  have hmid : ∀ z : T, XT z = 1 / 2 → z ∈ (𝓡∂ 2).interior T := fun z hz => by
    rw [← (𝓡∂ 2).compl_boundary, mem_compl_iff, h.triangle.boundary_iff, hz]
    norm_num
  refine h.isCutMap.lifts_nonempty_of_isTransverseDrawing hn hp ⟨fun x hx => ?_, fun i t ht => ?_,
    fun j t ht htA => ?_, fun p hp q hq hpA hqA _ hpq => ?_⟩ hVf hVv
  · exact hv (endFrame e x).proj (hVv ▸ ⟨hmid _ hx, x, rfl⟩) hx
  · exact h.triangle.isTransverseAtB Filter.univ_mem
      (((hp.1 i).1.1 t (mem_univ t)).mdifferentiableWithinAt (by simp))
      (hf _ (hVf ▸ Or.inl (mem_iUnion.2 ⟨i, hm _ _ t (mem_univ t)⟩)) ht)
  · exact h.triangle.isTransverseAtB (Icc_mem_nhds ht.1 ht.2)
      (((hp.2.1 j).1.1 t (Ioo_subset_Icc_self ht)).mdifferentiableWithinAt (by simp))
      (hf _ (hVf ▸ Or.inr (mem_iUnion.2 ⟨j, hm _ _ t (Ioo_subset_Icc_self ht)⟩)) htA)
  · obtain ⟨x, hx, rfl⟩ := hp
    obtain ⟨y, hy, rfl⟩ := hq
    obtain ⟨a, ha, ha1, ha2⟩ := h.triangle.mem_fst_image_lineFrames.1 ⟨x, hf x (hVf ▸ hx) hpA, rfl⟩
    obtain ⟨b, hb, hb1, hb2⟩ := h.triangle.mem_fst_image_lineFrames.1 ⟨y, hf y (hVf ▸ hy) hqA, rfl⟩
    obtain rfl : a = b := hA ha hb (ha2.symm.trans (hpq.trans hb2))
    exact Prod.ext (h.triangle.ext (hpA.trans hqA.symm) (ha1.trans hb1.symm)) hpq

/-- A map from a strip to the parts of the triangle keeps lines. -/
theorem tangentPairMap_mem_iff (h : IsTriangleCut oB oT τ XB YB PB XT YT PT pr χ)
    {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {M : Set ℝ}
    {X Y : S → ℝ} {P : ℝ × ℝ → S} (hS : IsStrip M X Y P) {j : S → B ⊕ T}
    (hj : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ j) {c : ℝ} (hX : ∀ z, XT (pr (j z)) = (c + X z) / 2)
    (hY : ∀ z, YT (pr (j z)) = Y z) {x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} :
    tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map pr (id : ℝ → ℝ))
      (tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map j (id : ℝ → ℝ)) x) ∈
        lineFrames XT YT A ↔ x ∈ lineFrames X Y A := by
  have hp := h.isCutMap.contMDiff
  have hj' : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (Prod.map j (id : ℝ → ℝ)) :=
    hj.prodMap contMDiff_id
  have hp' : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
    (Prod.map pr (id : ℝ → ℝ)) := hp.prodMap contMDiff_id
  have hc := tangentPairMap_comp (hj'.mdifferentiable (by simp)) (hp'.mdifferentiable (by simp))
  have h1 := tangentPairMap_mem_lineFrames_iff (A := A) (x := x) (G := pr ∘ j)
    hS.mdifferentiableAt_fst hS.mdifferentiableAt_snd h.triangle.mdifferentiableAt_fst
    h.triangle.mdifferentiableAt_snd ((hp.comp hj).mdifferentiableAt (by simp))
    (((hasDerivAt_id' _).const_add c).div_const 2) one_half_pos (hasDerivAt_id' _) one_ne_zero
    injective_id (.of_forall hX) (.of_forall hY)
  rw [Line.image_move_id] at h1
  rw [← h1]
  exact iff_of_eq (congrArg (· ∈ lineFrames XT YT A) (congrFun hc x).symm)

/-- The part of a lift over which the web consists of lines. -/
theorem webPart_frames_eq_lineFrames (h : IsTriangleCut oB oT τ XB YB PB XT YT PT pr χ)
    {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] {M : Set ℝ} {X Y : S → ℝ} {P : ℝ × ℝ → S} (hS : IsStrip M X Y P)
    {j : S → B ⊕ T} {r : B ⊕ T → S} {o : Manifold.Orientation (𝓡∂ 2) S}
    (hj : IsSummand o (oB.sum oT) j r) {c : ℝ} (hX : ∀ z, XT (pr (j z)) = (c + X z) / 2)
    (hY : ∀ z, YT (pr (j z)) = Y z) {W : FramedWeb (𝓡∂ 2) (B ⊕ T) n} (hW : W ∈ V.lifts pr)
    (hV : ∀ x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (T × ℝ), x.1.1 ∈ range (pr ∘ j) →
      (x ∈ V.frames ↔ x ∈ lineFrames XT YT A)) :
    (hj.webPart W).frames = lineFrames X Y A := by
  ext x
  rw [hj.webPart_frames, hW.1, ← h.tangentPairMap_mem_iff hS hj.contMDiff hX hY]
  exact hV _ ⟨x.1.1, rfl⟩

/-- The triangle part of a lift of a web that was squeezed to the right half is the web. -/
theorem webPart_inr_frames (h : IsTriangleCut oB oT τ XB YB PB XT YT PT pr χ)
    {r : B ⊕ T → T} (hj : IsSummand oT (oB.sum oT) Sum.inr r) {σ : ℝ → ℝ} (hσ : IsSqueeze σ)
    {δ : ℝ} (hδ : 0 < δ) (hσδ : ∀ x, δ / 2 ≤ x → σ x = (1 + x) / 2)
    {U : FramedWeb (𝓡∂ 2) T n} (hU : ∀ x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (T × ℝ),
      XT x.1.1 < δ → (x ∈ U.frames ↔ x ∈ lineFrames XT YT A))
    {W : FramedWeb (𝓡∂ 2) (B ⊕ T) n}
    (hW : W ∈ ((h.triangle.isPushMap_squeeze hσ).pushWeb U).lifts pr) :
    (hj.webPart W).frames = U.frames := by
  ext x
  rw [hj.webPart_frames, hW.1]
  rcases lt_or_ge (XT x.1.1) δ with hx | hx
  · rw [hU x hx, ← h.tangentPairMap_mem_iff h.triangle hj.contMDiff (fun z => (h.pr_inr z).1)
      fun z => (h.pr_inr z).2]
    refine h.triangle.mem_pushWeb_squeeze_iff hσ (I := Iio δ) (fun x hx => hU x hx) fun t ht => ?_
    refine hσ.strictMono.lt_iff_lt.1 ?_
    rw [ht, hσδ δ (by linarith)]
    refine ((h.pr_inr x.1.1).1.trans_lt ?_)
    linarith
  · have hj' : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map (Sum.inr : T → B ⊕ T) (id : ℝ → ℝ)) := hj.contMDiff.prodMap contMDiff_id
    have hp' : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map pr (id : ℝ → ℝ)) := h.isCutMap.contMDiff.prodMap contMDiff_id
    have hc := tangentPairMap_comp (hj'.mdifferentiable (by simp)) (hp'.mdifferentiable (by simp))
    have hev : ∀ᶠ p : T × ℝ in 𝓝 x.1, δ / 2 ≤ XT p.1 :=
      ((h.triangle.contMDiff_fst.continuous.comp continuous_fst).continuousAt.eventually
        (lt_mem_nhds (by simp only [comp_apply]; linarith))).mono fun p hp => le_of_lt hp
    have he : Prod.map pr (id : ℝ → ℝ) ∘ Prod.map Sum.inr id =ᶠ[𝓝 x.1]
        Prod.map (squeeze XT YT PT σ) id := hev.mono fun p hp => by
      refine Prod.ext (h.triangle.ext ?_ ?_) rfl
      · exact (h.pr_inr p.1).1.trans ((hσδ _ hp).symm.trans (h.triangle.fst_squeeze hσ _).symm)
      · exact (h.pr_inr p.1).2.trans (h.triangle.snd_squeeze hσ _).symm
    have hd := he.mfderiv_eq (I := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (I' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ))
    have h1 : tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map pr (id : ℝ → ℝ))
        (tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map Sum.inr (id : ℝ → ℝ)) x) =
        tangentPairMap (Prod.map (squeeze XT YT PT σ) id) x :=
      (congrFun hc x).symm.trans (tangentPair_ext he.self_of_nhds
        (congrArg (fun L : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ =>
          L x.2.1) hd)
        (congrArg (fun L : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ =>
          L x.2.2) hd))
    refine (iff_of_eq (congrArg
      (· ∈ ((h.triangle.isPushMap_squeeze hσ).pushWeb U).frames) h1)).trans ?_
    exact (h.triangle.isPushMap_squeeze hσ).tangentPairMap_injective.mem_set_image

/-- The part of a lift over which the web has no vertices. -/
theorem webPart_vertices_eq_empty {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {j : S → B ⊕ T}
    {r : B ⊕ T → S} {o : Manifold.Orientation (𝓡∂ 2) S} (hj : IsSummand o (oB.sum oT) j r)
    {W : FramedWeb (𝓡∂ 2) (B ⊕ T) n} (hW : W ∈ V.lifts pr)
    (hV : ∀ p ∈ V.vertices, p.1 ∉ range (pr ∘ j)) : (hj.webPart W).vertices = ∅ := by
  rw [hj.webPart_vertices, hW.2.1, eq_empty_iff_forall_notMem]
  exact fun p hp => hV _ hp ⟨p.1, rfl⟩

/-- The triangle part of a lift of a web that was squeezed to the right half has its vertices. -/
theorem webPart_inr_vertices (h : IsTriangleCut oB oT τ XB YB PB XT YT PT pr χ)
    {r : B ⊕ T → T} (hj : IsSummand oT (oB.sum oT) Sum.inr r) {σ : ℝ → ℝ} (hσ : IsSqueeze σ)
    {δ : ℝ} (hσδ : ∀ x, δ ≤ x → σ x = (1 + x) / 2) {U : FramedWeb (𝓡∂ 2) T n}
    (hU : ∀ p ∈ U.vertices, δ ≤ XT p.1) {W : FramedWeb (𝓡∂ 2) (B ⊕ T) n}
    (hW : W ∈ ((h.triangle.isPushMap_squeeze hσ).pushWeb U).lifts pr) :
    (hj.webPart W).vertices = U.vertices := by
  have hK : ∀ y : T, δ ≤ XT y → squeeze XT YT PT σ y = pr (Sum.inr y) := fun y hy =>
    h.triangle.ext (((h.triangle.fst_squeeze hσ y).trans (hσδ _ hy)).trans (h.pr_inr y).1.symm)
      ((h.triangle.snd_squeeze hσ y).trans (h.pr_inr y).2.symm)
  ext ⟨z, t⟩
  rw [hj.webPart_vertices, hW.2.1]
  constructor
  · rintro ⟨⟨y, t'⟩, hy, he⟩
    obtain rfl : t' = t := congrArg (fun q : T × ℝ => q.2) he
    have h1 : pr (Sum.inr y) = pr (Sum.inr z) := (hK y (hU _ hy)).symm.trans (congrArg Prod.fst he)
    have h2 := congrArg XT h1
    have h3 := congrArg YT h1
    rw [(h.pr_inr y).1, (h.pr_inr z).1] at h2
    rw [(h.pr_inr y).2, (h.pr_inr z).2] at h3
    rwa [← h.triangle.ext (z := y) (z' := z) (by linarith) h3]
  · exact fun hz => ⟨(z, t), hz, Prod.ext (hK z (hU _ hz)) rfl⟩

/-- The end points of a lift over the right edge of the triangle. -/
theorem mem_webPart_inr_states (h : IsTriangleCut oB oT τ XB YB PB XT YT PT pr χ)
    {r : B ⊕ T → T} (hj : IsSummand oT (oB.sum oT) Sum.inr r)
    {W : FramedWeb (𝓡∂ 2) (B ⊕ T) n} (hW : W ∈ V.lifts pr) {p : T × ℝ} (hp : XT p.1 = 1)
    {k : Fin n} : p ∈ (hj.webPart W).states k ↔ p ∈ V.states k := by
  have h1 : pr (Sum.inr p.1) = p.1 := h.triangle.ext (by rw [(h.pr_inr _).1, hp]; norm_num)
    (h.pr_inr _).2
  have h2 := hW.2.2.1 k (Sum.inr p.1, p.2) (by
    rw [h1]
    exact (h.triangle.boundary_iff _).2 (.inr hp))
  rw [hj.webPart_states]
  refine h2.trans (iff_of_eq (congrArg (· ∈ V.states k) (Prod.ext h1 rfl)))

/-- The end points of a lift over the left edge of the bigon. -/
theorem mem_webPart_inl_states_left (h : IsTriangleCut oB oT τ XB YB PB XT YT PT pr χ)
    {r : B ⊕ T → B} (hj : IsSummand oB (oB.sum oT) Sum.inl r)
    {W : FramedWeb (𝓡∂ 2) (B ⊕ T) n} (hW : W ∈ V.lifts pr) {y t : ℝ} {k : Fin n} :
    (PB (0, y), t) ∈ (hj.webPart W).states k ↔ (PT (0, y), t) ∈ V.states k := by
  have hq : ∀ M : Set ℝ, ((0 : ℝ), y) ∈ stripRegion M := fun M =>
    ⟨⟨le_rfl, zero_le_one⟩, fun h0 => absurd h0 zero_ne_one⟩
  have h1 : pr (Sum.inl (PB (0, y))) = PT (0, y) := by
    refine h.triangle.ext ?_ ?_
    · rw [(h.pr_inl _).1, h.bigon.fst_point _ (hq _), h.triangle.fst_point _ (hq _), zero_div]
    · rw [(h.pr_inl _).2, h.bigon.snd_point _ (hq _), h.triangle.snd_point _ (hq _)]
  have h2 := hW.2.2.1 k (Sum.inl (PB (0, y)), t) (by
    rw [h1]
    exact (h.triangle.boundary_iff _).2 (.inl (h.triangle.fst_point _ (hq _))))
  rw [hj.webPart_states]
  exact h2.trans (iff_of_eq (congrArg (· ∈ V.states k) (Prod.ext h1 rfl)))

/-- The end points of a lift over the wall. -/
theorem mem_webPart_inl_states_right (h : IsTriangleCut oB oT τ XB YB PB XT YT PT pr χ)
    {r : B ⊕ T → B} (hj : IsSummand oB (oB.sum oT) Sum.inl r) {r' : B ⊕ T → T}
    (hj' : IsSummand oT (oB.sum oT) Sum.inr r') {W : FramedWeb (𝓡∂ 2) (B ⊕ T) n}
    (hW : W ∈ V.lifts pr) {y t : ℝ} {k : Fin n} :
    (PB (1, y), t) ∈ (hj.webPart W).states k ↔ (PT (0, y), t) ∈ (hj'.webPart W).states k := by
  have h0 : ((0 : ℝ), y) ∈ stripRegion {1 / 2} :=
    ⟨⟨le_rfl, zero_le_one⟩, fun h0 => absurd h0 zero_ne_one⟩
  have h1 : ((1 : ℝ), y) ∈ stripRegion ∅ := ⟨⟨zero_le_one, le_rfl⟩, fun _ => notMem_empty _⟩
  rw [hj.webPart_states, hj'.webPart_states]
  refine hW.2.2.2 k _ _ t (h.triangle.ext ?_ ?_)
  · rw [(h.pr_inl _).1, (h.pr_inr _).1, h.bigon.fst_point _ h1, h.triangle.fst_point _ h0, add_zero]
  · rw [(h.pr_inl _).2, (h.pr_inr _).2, h.bigon.snd_point _ h1, h.triangle.snd_point _ h0]

/-- **A lift is determined by its triangle part.** -/
theorem eq_of_webPart_inr_eq (h : IsTriangleCut oB oT τ XB YB PB XT YT PT pr χ)
    {r : B ⊕ T → T} (hj : IsSummand oT (oB.sum oT) Sum.inr r)
    {W W' : FramedWeb (𝓡∂ 2) (B ⊕ T) n} (hW : W ∈ V.lifts pr) (hW' : W' ∈ V.lifts pr)
    (he : hj.webPart W = hj.webPart W') : W = W' := by
  have hinr : ∀ k (y : T) (t : ℝ), (Sum.inr y, t) ∈ W.states k ↔ (Sum.inr y, t) ∈ W'.states k := by
    intro k y t
    have h1 := congrArg (fun U : FramedWeb (𝓡∂ 2) T n => (y, t) ∈ U.states k) he
    simp only [hj.webPart_states] at h1
    exact iff_of_eq h1
  refine FramedWeb.ext (hW.1.trans hW'.1.symm) (hW.2.1.trans hW'.2.1.symm)
    (funext fun k => Set.ext ?_)
  rintro ⟨z | y, t⟩
  · by_cases hb : pr (Sum.inl z) ∈ (𝓡∂ 2).boundary T
    · exact (hW.2.2.1 k (Sum.inl z, t) hb).trans (hW'.2.2.1 k (Sum.inl z, t) hb).symm
    by_cases hw : XT (pr (Sum.inl z)) = 1 / 2
    · have h0 : ((0 : ℝ), YB z) ∈ stripRegion {1 / 2} :=
        ⟨⟨le_rfl, zero_le_one⟩, fun h0 => absurd h0 zero_ne_one⟩
      have h1 : pr (Sum.inl z) = pr (Sum.inr (PT (0, YB z))) := by
        refine h.triangle.ext (hw.trans ?_) ?_
        · rw [(h.pr_inr _).1, h.triangle.fst_point _ h0, add_zero]
        · rw [(h.pr_inl _).2, (h.pr_inr _).2, h.triangle.snd_point _ h0]
      exact (hW.2.2.2 k _ _ t h1).trans ((hinr k _ t).trans (hW'.2.2.2 k _ _ t h1).symm)
    · refine iff_of_false (fun hk => ?_) fun hk => ?_ <;>
        exact not_or.2 ⟨hb, hw⟩ ((h.isCutMap.mem_boundary_iff _).1 (FramedWeb.states_subset _ hk).2)
  · exact hinr k y t

/-- **The web itself is the triangle part of a lift** of the web squeezed to the right half. -/
theorem exists_webPart_inr_eq (h : IsTriangleCut oB oT τ XB YB PB XT YT PT pr χ) (hn : 0 < n)
    {r : B ⊕ T → T} (hj : IsSummand oT (oB.sum oT) Sum.inr r) {σ : ℝ → ℝ} (hσ : IsSqueeze σ)
    {δ : ℝ} (hδ : 0 < δ) (hσδ : ∀ x, δ / 2 ≤ x → σ x = (1 + x) / 2) (hA : InjOn Line.height A)
    {U : FramedWeb (𝓡∂ 2) T n} (hU : ∀ x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (T × ℝ),
      XT x.1.1 < δ → (x ∈ U.frames ↔ x ∈ lineFrames XT YT A))
    (hUv : ∀ p ∈ U.vertices, δ ≤ XT p.1) :
    ∃ W ∈ ((h.triangle.isPushMap_squeeze hσ).pushWeb U).lifts pr, hj.webPart W = U := by
  set V := (h.triangle.isPushMap_squeeze hσ).pushWeb U with hV
  have hσδ' := hσδ δ (by linarith)
  have hVA : ∀ x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (T × ℝ), XT x.1.1 = 1 / 2 →
      (x ∈ V.frames ↔ x ∈ lineFrames XT YT A) := fun x hx =>
    h.triangle.mem_pushWeb_squeeze_iff hσ (I := Iio δ) (fun x hx => hU x hx) fun t ht =>
      hσ.strictMono.lt_iff_lt.1 (by rw [ht, hx, hσδ']; linarith)
  obtain ⟨L, hL⟩ := h.isCutMap.exists_liftsEquiv <| h.lifts_nonempty (V := V) hn hA
    (fun x hx hx' => (hVA x hx').1 hx) (by
      rintro _ ⟨p, hp, rfl⟩
      show XT (squeeze XT YT PT σ p.1) ≠ _
      have := hUv p hp
      rw [h.triangle.fst_squeeze hσ, hσδ _ (by linarith)]
      exact (by linarith : 1 / 2 < (1 + XT p.1) / 2).ne')
  have h0 : ∀ y : ℝ, ((0 : ℝ), y) ∈ stripRegion {1 / 2} := fun y =>
    ⟨⟨le_rfl, zero_le_one⟩, fun h0 => absurd h0 zero_ne_one⟩
  -- the states of the crossings are those of the web at the left edge
  have hst : ∀ q : V.crossings {z | XT z = 1 / 2}, ∃ k, (PT (0, YT q.1.1), q.1.2) ∈ U.states k := by
    rintro ⟨q, ⟨x, hx, rfl⟩, hq⟩
    obtain ⟨a, ha, ha1, ha2⟩ := h.triangle.mem_fst_image_lineFrames.1 ⟨x, (hVA x hq).1 hx, rfl⟩
    obtain ⟨y, hy, hy'⟩ := (h.triangle.mem_fst_image_lineFrames
      (p := (PT (0, YT x.1.1), x.1.2))).2 ⟨a, ha, (h.triangle.snd_point _ (h0 _)).trans ha1, ha2⟩
    refine (U.existsUnique_states ⟨y, (hU y ?_).2 hy, hy'⟩ ?_).exists
    · rw [hy', h.triangle.fst_point _ (h0 _)]
      exact hδ
    · exact (h.triangle.boundary_iff _).2 (.inl (h.triangle.fst_point _ (h0 _)))
  choose ρ hρ using hst
  have hf := h.webPart_inr_frames hj hσ hδ hσδ hU (L ρ).2
  refine ⟨L ρ, (L ρ).2, FramedWeb.ext hf (h.webPart_inr_vertices hj hσ
    (fun x hx => hσδ x (by linarith)) hUv (L ρ).2) (funext fun k => Set.ext fun p => ?_)⟩
  by_cases hb : p.1 ∈ (𝓡∂ 2).boundary T
  · rcases (h.triangle.boundary_iff _).1 hb with hp | hp
    · have hw : XT (pr (Sum.inr p.1)) = 1 / 2 := by rw [(h.pr_inr _).1, hp, add_zero]
      have hq : (PT (0, YT (pr (Sum.inr p.1))), p.2) = p := by
        rw [(h.pr_inr _).2, ← hp, h.triangle.point_coord]
      have hmem : ∀ hc : Prod.map pr (id : ℝ → ℝ) (Sum.inr p.1, p.2) ∈
          V.crossings {z | XT z = 1 / 2}, p ∈ U.states (ρ ⟨_, hc⟩) := fun hc =>
        (iff_of_eq (congrArg (· ∈ U.states (ρ ⟨_, hc⟩)) hq)).1 (hρ ⟨_, hc⟩)
      rw [hj.webPart_states]
      refine (hL ρ k (Sum.inr p.1, p.2) hw).trans ⟨?_, fun hk => ?_⟩
      · rintro ⟨hc, rfl⟩
        exact hmem hc
      · have hp' : p ∈ (hj.webPart (L ρ).1).carrier := by
          rw [FramedWeb.carrier, hf]
          exact (U.states_subset hk).1
        rw [hj.webPart_carrier] at hp'
        have hc : Prod.map pr (id : ℝ → ℝ) (Sum.inr p.1, p.2) ∈ V.crossings {z | XT z = 1 / 2} :=
          ⟨(h.isCutMap.mem_carrier_of_mem_lifts (L ρ).2).1 hp', hw⟩
        exact ⟨hc, (U.existsUnique_states (U.states_subset hk).1 hb).unique (hmem hc) hk⟩
    · rw [h.mem_webPart_inr_states hj (L ρ).2 hp, h.triangle.pushWeb_squeeze_states hσ]
  · exact iff_of_false (fun hk => hb (FramedWeb.states_subset _ hk).2)
      fun hk => hb (FramedWeb.states_subset _ hk).2

end IsTriangleCut

end FurtherTheory.CornerGeneration
