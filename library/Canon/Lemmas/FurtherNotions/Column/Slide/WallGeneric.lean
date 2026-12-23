/-
General position of a relative framed link over a segment of the disc of a column.
-/
import Canon.Lemmas.FurtherNotions.Column.Slide.Defs
import Canon.Lemmas.FurtherNotions.Column.Slide.Shear

/-!
# General position of a relative framed link over a segment of the disc

Let `Φ : plane × [0, 1] → W` be a column in a three-manifold, and let a parametrised relative framed
link of the region with a dent have centre lines which pass over the segment from `w` to `w'`
finitely often and with shadows not parallel to the segment.  A shear of the column along the
segment, by an amount proportional to the height, moves the link to one in general position over the
segment (`FurtherNotions.Column.IsWallGeneric`): points of centre lines over one point of the segment
lie at different heights, so the shear separates their shadows, and it tilts the bands which are
vertical over the segment.  The shear preserves the distance of a shadow to the line of the segment,
so the centre lines pass over the segment for the same parameters as before, and their shadows are
still not parallel to it.

## Main results

* `FurtherNotions.Column.IsColumn.fderiv_shadow_ne_zero_or`: the shadow and the height of an immersed
  band cannot both be stationary in one direction.
* `FurtherNotions.Column.IsColumn.fderiv_shadow_planeLift_shift`: the differential of the shadow of a
  sheared band.
* `FurtherNotions.Column.IsColumn.exists_isWallGeneric`: general position over a segment.
-/

open Set Function Skein
open scoped Manifold ContDiff Topology NNReal RealInnerProductSpace

noncomputable section

namespace FurtherNotions.Column

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W}

/-- The centre lines of the bands of a parametrised relative framed link form a compact set. -/
theorem isCompact_relCoreSet [T2Space W] [IsManifold I ∞ W] {N : Set W}
    {k n m : ℕ} {ξ : Fin k → ℝ → W} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    (h : IsRelLinkParam I N ξ b a) : IsCompact (relCoreSet b a) := by
  have heq : relCoreSet b a = (⋃ i, (fun s : ℝ => b i (s, 0)) '' Icc (0 : ℝ) 1) ∪
      ⋃ j, (fun s : ℝ => a j (s, 0)) '' Icc (0 : ℝ) 1 := by
    ext x
    simp only [relCoreSet, mem_ofPred_eq, mem_union, mem_iUnion, mem_image, mem_Icc]
    constructor
    · rintro (⟨i, s, rfl⟩ | ⟨j, s, hs0, hs1, rfl⟩)
      · refine Or.inl ⟨i, Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_⟩
        have h1 := h.1.apply_add_int i (Int.fract s) 0 ⌊s⌋
        rw [Int.fract_add_floor] at h1
        exact h1.symm
      · exact Or.inr ⟨j, s, ⟨hs0, hs1⟩, rfl⟩
    · rintro (⟨i, s, -, rfl⟩ | ⟨j, s, hs, rfl⟩)
      · exact Or.inl ⟨i, s, rfl⟩
      · exact Or.inr ⟨j, s, hs.1, hs.2, rfl⟩
  rw [heq]
  exact (isCompact_iUnion fun i => isCompact_Icc.image (h.contMDiff_bandCore i).continuous).union
    (isCompact_iUnion fun j => isCompact_Icc.image_of_continuousOn (h.continuousOn_arcCore j))

namespace IsColumn

/-- **The shadow and the height of an immersed band.**  Let `g` be a map of the plane into the
manifold which is smooth at `p₀` with injective differential, and let `g p₀` be an interior point in
the column.  Then the plane coordinate and the height of `g` are not both stationary at `p₀` in a
direction `q ≠ 0`. -/
theorem fderiv_shadow_ne_zero_or (hΦ : IsColumn I Φ) {g : ℝ × ℝ → W} {p₀ : ℝ × ℝ}
    (hg : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ g p₀) (hr : g p₀ ∈ range Φ)
    (hint : I.IsInteriorPoint (g p₀))
    (himm : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I g p₀)) {q : ℝ × ℝ} (hq : q ≠ 0) :
    fderiv ℝ (fun p => shadow Φ (g p)) p₀ q ≠ 0 ∨ fderiv ℝ (fun p => height Φ (g p)) p₀ q ≠ 0 := by
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  obtain ⟨hZ0, hT0⟩ := hcon
  have hinj : Injective Φ := hΦ.injective
  have hZ : ContDiffAt ℝ ∞ (fun p => shadow Φ (g p)) p₀ := hΦ.contDiffAt_shadow hg hr
  have hT : ContDiffAt ℝ ∞ (fun p => height Φ (g p)) p₀ := hΦ.contDiffAt_height hg hr
  have hTmem : height Φ (g p₀) ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨x, hx⟩ := hr
    rw [← hx] at hint ⊢
    rw [height_apply hinj]
    exact hΦ.mem_Ioo_of_isInteriorPoint hint
  -- the inverse of the coordinates `(plane coordinate, height)`
  set G : EuclideanSpace ℝ (Fin 2) × ℝ → W :=
    fun y => Φ (y.1, projIcc 0 1 zero_le_one y.2) with hGdef
  have hG : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) I ∞ G
      (shadow Φ (g p₀), height Φ (g p₀)) := by
    have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        (Prod.fst : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2))
        (shadow Φ (g p₀), height Φ (g p₀)) := contDiff_fst.contMDiff.contMDiffAt
    have h2 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) 𝓘(ℝ, ℝ) ∞
        (Prod.snd : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
        (shadow Φ (g p₀), height Φ (g p₀)) := contDiff_snd.contMDiff.contMDiffAt
    have h3 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ (projIcc (0 : ℝ) 1 zero_le_one)
        ((Prod.snd : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) (shadow Φ (g p₀), height Φ (g p₀))) :=
      contMDiffOn_projIcc.contMDiffAt (Icc_mem_nhds hTmem.1 hTmem.2)
    exact hΦ.contMDiff.contMDiffAt.comp _ (h1.prodMk (h3.comp _ h2))
  have heq : g =ᶠ[𝓝 p₀] G ∘ fun p => (shadow Φ (g p), height Φ (g p)) := by
    filter_upwards [hg.continuousAt.preimage_mem_nhds (hΦ.isOpen_range.mem_nhds hr)] with p hp
    obtain ⟨z, hz⟩ := hp
    simp only [hGdef, comp_apply]
    rw [← hz, shadow_apply hinj, height_apply hinj, projIcc_val]
  have hZT : HasFDerivAt (fun p => (shadow Φ (g p), height Φ (g p)))
      ((fderiv ℝ (fun p => shadow Φ (g p)) p₀).prod (fderiv ℝ (fun p => height Φ (g p)) p₀))
      p₀ :=
    (hZ.differentiableAt (by simp)).hasFDerivAt.prodMk (hT.differentiableAt (by simp)).hasFDerivAt
  have hmd : mfderiv 𝓘(ℝ, ℝ × ℝ) I g p₀ =
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) I G
        (shadow Φ (g p₀), height Φ (g p₀))).comp
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ)
          (fun p => (shadow Φ (g p), height Φ (g p))) p₀) := by
    rw [heq.mfderiv_eq]
    exact mfderiv_comp p₀ (hG.mdifferentiableAt (by simp))
      hZT.differentiableAt.mdifferentiableAt
  have h0 : mfderiv 𝓘(ℝ, ℝ × ℝ) I g p₀ q = 0 := by
    rw [hmd, mfderiv_eq_fderiv, hZT.fderiv]
    have h2 : ((fderiv ℝ (fun p => shadow Φ (g p)) p₀).prod
        (fderiv ℝ (fun p => height Φ (g p)) p₀)) q = 0 := by
      rw [ContinuousLinearMap.prod_apply, hZ0, hT0]
      rfl
    change (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) I G
        (shadow Φ (g p₀), height Φ (g p₀))) (((fderiv ℝ (fun p => shadow Φ (g p)) p₀).prod
        (fderiv ℝ (fun p => height Φ (g p)) p₀)) q) = 0
    rw [h2]
    exact map_zero _
  exact hq (himm (h0.trans (map_zero _).symm))

/-- **The shadow of a sheared band.**  Let `g` be a map of the plane into the manifold, smooth at
`p₀`, with `g p₀` in the column, and let the cut-off `β` be the height, up to the height `1`, near
the plane coordinate and the height of `g p₀`.  Then the lift of the cut-off translation by `β v`
adds to the differential of the plane coordinate of `g` at `p₀` the differential of the height times
`v`. -/
theorem fderiv_shadow_planeLift_shift (hΦ : IsColumn I Φ)
    {β : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ} (v : EuclideanSpace ℝ (Fin 2)) {g : ℝ × ℝ → W}
    {p₀ : ℝ × ℝ} (hg : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ g p₀) (hr : g p₀ ∈ range Φ)
    (hβ : ∀ᶠ q in 𝓝 (shadow Φ (g p₀), height Φ (g p₀)), q.2 ≤ 1 → β q = q.2) :
    fderiv ℝ (fun p => shadow Φ (planeLift Φ (shift β v 1) (g p))) p₀ =
      fderiv ℝ (fun p => shadow Φ (g p)) p₀ +
        (fderiv ℝ (fun p => height Φ (g p)) p₀).smulRight v := by
  have hinj : Injective Φ := hΦ.injective
  have hZ : ContDiffAt ℝ ∞ (fun p => shadow Φ (g p)) p₀ := hΦ.contDiffAt_shadow hg hr
  have hT : ContDiffAt ℝ ∞ (fun p => height Φ (g p)) p₀ := hΦ.contDiffAt_height hg hr
  have h1 : ∀ᶠ p in 𝓝 p₀, g p ∈ range Φ :=
    hg.continuousAt.preimage_mem_nhds (hΦ.isOpen_range.mem_nhds hr)
  have hcont : ContinuousAt (fun p => (shadow Φ (g p), height Φ (g p))) p₀ :=
    hZ.continuousAt.prodMk hT.continuousAt
  have heq : (fun p => shadow Φ (planeLift Φ (shift β v 1) (g p))) =ᶠ[𝓝 p₀]
      fun p => shadow Φ (g p) + height Φ (g p) • v := by
    filter_upwards [h1, hcont.eventually hβ] with p hp hβp
    obtain ⟨q, hq⟩ := hp
    rw [← hq, shadow_apply hinj, height_apply hinj] at hβp ⊢
    rw [planeLift_apply hinj, shadow_apply hinj]
    simp only [shift, one_mul]
    rw [hβp q.2.2.2]
  rw [heq.fderiv_eq]
  exact ((hZ.differentiableAt (by simp)).hasFDerivAt.add
    ((hT.differentiableAt (by simp)).hasFDerivAt.smul_const v)).fderiv

/-- The velocity of the shadow of a centre line is the differential of the shadow of the band in
the direction of the centre line. -/
theorem deriv_shadow_eq_fderiv (hΦ : IsColumn I Φ) {g : ℝ × ℝ → W} {s : ℝ}
    (hg : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ g (s, 0)) (hr : g (s, 0) ∈ range Φ) :
    deriv (fun s => shadow Φ (g (s, 0))) s = fderiv ℝ (fun p => shadow Φ (g p)) (s, 0) (1, 0) := by
  have hZ : ContDiffAt ℝ ∞ (fun p => shadow Φ (g p)) (s, 0) := hΦ.contDiffAt_shadow hg hr
  have h1 : HasDerivAt (fun s' : ℝ => ((s', (0 : ℝ)) : ℝ × ℝ)) (1, 0) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s 0)
  exact ((hZ.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s h1).deriv

/-- **A shear along `e` keeps the shadows of the centre lines off the direction `e`.**  In the
situation of `FurtherNotions.Column.IsColumn.fderiv_shadow_planeLift_shift`, for the translation by
`ν β e`: if the shadow of the centre line of `g` is not parallel to `e` at the parameter `s`,
neither is the shadow of the centre line of the sheared band. -/
theorem fderiv_shadow_planeLift_shift_ne_smul (hΦ : IsColumn I Φ)
    {β : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ} (e : EuclideanSpace ℝ (Fin 2)) (ν : ℝ) {g : ℝ × ℝ → W}
    {s : ℝ} (hg : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ g (s, 0)) (hr : g (s, 0) ∈ range Φ)
    (hβ : ∀ᶠ q in 𝓝 (shadow Φ (g (s, 0)), height Φ (g (s, 0))), q.2 ≤ 1 → β q = q.2)
    (ht : ∀ x : ℝ, deriv (fun s => shadow Φ (g (s, 0))) s ≠ x • e) (x : ℝ) :
    fderiv ℝ (fun p => shadow Φ (planeLift Φ (shift β (ν • e) 1) (g p))) (s, 0) (1, 0) ≠
      x • e := by
  rw [hΦ.fderiv_shadow_planeLift_shift (ν • e) hg hr hβ]
  intro h0
  refine ht (x - fderiv ℝ (fun p => height Φ (g p)) (s, 0) (1, 0) * ν) ?_
  rw [hΦ.deriv_shadow_eq_fderiv hg hr, sub_smul, ← h0]
  simp [smul_smul]

/-- **All shears along `e` but one tilt a band off the vertical.**  In the situation of
`FurtherNotions.Column.IsColumn.fderiv_shadow_planeLift_shift`, let `g` be immersed at `(s, 0)`, with
`g (s, 0)` an interior point, and let the shadow of its centre line not be parallel to `e ≠ 0` at
the parameter `s`.  Then for all `ν` but at most one the shadow of the band sheared by `ν β e` is a
local diffeomorphism at `(s, 0)`. -/
theorem subsingleton_setOf_not_injective_fderiv_shadow (hΦ : IsColumn I Φ)
    {β : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ} {e : EuclideanSpace ℝ (Fin 2)} (he : e ≠ 0)
    {g : ℝ × ℝ → W} {s : ℝ} (hg : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ g (s, 0)) (hr : g (s, 0) ∈ range Φ)
    (hβ : ∀ᶠ q in 𝓝 (shadow Φ (g (s, 0)), height Φ (g (s, 0))), q.2 ≤ 1 → β q = q.2)
    (hint : I.IsInteriorPoint (g (s, 0))) (himm : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I g (s, 0)))
    (ht : ∀ x : ℝ, deriv (fun s => shadow Φ (g (s, 0))) s ≠ x • e) :
    {ν : ℝ | ¬ Injective (fderiv ℝ
      (fun p => shadow Φ (planeLift Φ (shift β (ν • e) 1) (g p))) (s, 0))}.Subsingleton := by
  simp only [hΦ.fderiv_shadow_planeLift_shift _ hg hr hβ]
  refine subsingleton_setOf_not_injective_add_smulRight he (fun x => ?_)
    fun q hq => hΦ.fderiv_shadow_ne_zero_or hg hr hint himm hq
  rw [← hΦ.deriv_shadow_eq_fderiv hg hr]
  exact ht x

/-- **Small shears keep a compact set off a closed set.**  Let the cut-off `β` vanish at the
points `(z, t)` with `z` outside a compact set.  If the compact set `L` of the manifold misses the
closed set `C₀`, so do its images under the lifts of the cut-off translations by `c β e`, for all
small `c`. -/
theorem exists_forall_planeLift_shift_notMem [T2Space W] (hΦ : IsColumn I Φ)
    {β : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ} (hβ : ContDiff ℝ ∞ β)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K) (hβK : ∀ z t, z ∉ K → β (z, t) = 0)
    (e : EuclideanSpace ℝ (Fin 2)) {L C₀ : Set W} (hL : IsCompact L) (hC₀ : IsClosed C₀)
    (hd : Disjoint L C₀) :
    ∃ η > 0, ∀ c : ℝ, |c| < η → ∀ x ∈ L, planeLift Φ (shift β e c) x ∉ C₀ := by
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
      fun q : ℝ × W => planeLift Φ (shift β e q.1) q.2 :=
    hΦ.contMDiff_planeLift (G := fun q => shift β e q.1 q.2) (contDiff_shift hβ e) hK
      fun τ z t hz => shift_of_eq_zero e τ (hβK z t hz)
  have hopen : IsOpen ((fun q : ℝ × W => planeLift Φ (shift β e q.1) q.2) ⁻¹' C₀ᶜ) :=
    hC₀.isOpen_compl.preimage hsm.continuous
  have hsub : ({0} : Set ℝ) ×ˢ L ⊆
      (fun q : ℝ × W => planeLift Φ (shift β e q.1) q.2) ⁻¹' C₀ᶜ := by
    rintro ⟨c, x⟩ ⟨hc, hx⟩
    obtain rfl : c = 0 := hc
    simp only [mem_preimage, mem_compl_iff]
    rw [shift_zero, planeLift_fst hΦ.injective]
    exact Set.disjoint_left.1 hd hx
  obtain ⟨u, v, hu, -, h0u, hLv, huv⟩ := generalized_tube_lemma isCompact_singleton hL hopen hsub
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hu 0 (h0u rfl)
  refine ⟨η, hη, fun c hc x hx => ?_⟩
  exact huv (⟨hball (by rwa [Metric.mem_ball, Real.dist_eq, sub_zero]), hLv hx⟩ :
    ((c, x) : ℝ × W) ∈ u ×ˢ v)

/-- **The centre lines keep a distance from the ends of a segment.**  If no centre line of a
parametrised relative framed link passes over the ends `w`, `w'` of a segment of the plane, then
the points of the line through `w` and `w'`, in a disc, under the centre lines keep a distance
from `w` and `w'`, measured along the line. -/
theorem exists_segment_margin [T2Space W] [IsManifold I ∞ W] (hΦ : IsColumn I Φ) {N : Set W}
    {k n m : ℕ} {ξ : Fin k → ℝ → W} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    (h : IsRelLinkParam I N ξ b a) {w w' : EuclideanSpace ℝ (Fin 2)} (hne : w ≠ w')
    (hw : ∀ x ∈ relCoreSet b a, x ∉ line Φ w ∧ x ∉ line Φ w') (r : ℝ) :
    ∃ η > 0, ∀ x ∈ relCoreSet b a, x ∈ range Φ → ‖shadow Φ x‖ ≤ r →
      ⟪shadow Φ x - w, turn (w' - w)⟫ = 0 →
        η ≤ |⟪shadow Φ x - w, w' - w⟫| ∧ η ≤ |⟪shadow Φ x - w, w' - w⟫ - ⟪w' - w, w' - w⟫| := by
  have hinj : Injective Φ := hΦ.injective
  have he : w' - w ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  set Lw : Set (EuclideanSpace ℝ (Fin 2)) :=
    {z | ⟪z - w, turn (w' - w)⟫ = 0} ∩ Metric.closedBall 0 r with hLw
  have hLwc : IsCompact Lw := (isCompact_closedBall 0 r).inter_left
    (isClosed_eq (by fun_prop) continuous_const)
  set P : Set W := relCoreSet b a ∩ Φ '' (Lw ×ˢ univ) with hP
  have hPc : IsCompact P := (isCompact_relCoreSet h).inter_right
    ((hLwc.prod isCompact_univ).image hΦ.contMDiff.continuous).isClosed
  have hPmem : ∀ x ∈ relCoreSet b a, x ∈ range Φ → ‖shadow Φ x‖ ≤ r →
      ⟪shadow Φ x - w, turn (w' - w)⟫ = 0 → x ∈ P := by
    rintro _ hx ⟨p, rfl⟩ hr h0
    rw [shadow_apply hinj] at hr h0
    exact ⟨hx, mem_image_of_mem Φ ⟨⟨h0, mem_closedBall_zero_iff.2 hr⟩, mem_univ _⟩⟩
  set f : W → ℝ := fun x =>
    min |⟪shadow Φ x - w, w' - w⟫| |⟪shadow Φ x - w, w' - w⟫ - ⟪w' - w, w' - w⟫| with hf
  have hfc : ContinuousOn f P := by
    have h1 : ContinuousOn (shadow Φ) P := fun x hx =>
      (hΦ.contMDiffAt_shadow (image_subset_range _ _ hx.2)).continuousAt.continuousWithinAt
    have h2 : ContinuousOn (fun x : W => ⟪shadow Φ x - w, w' - w⟫) P :=
      (h1.sub continuousOn_const).inner continuousOn_const
    exact ContinuousOn.inf h2.abs (h2.sub continuousOn_const).abs
  have hfpos : ∀ x ∈ P, 0 < f x := by
    rintro _ ⟨hx, p, ⟨⟨hz, -⟩, -⟩, rfl⟩
    have hz' : ⟪p.1 - w, turn (w' - w)⟫ = 0 := hz
    simp only [hf, shadow_apply hinj]
    refine lt_min (abs_pos.2 fun h0 => ?_) (abs_pos.2 fun h0 => ?_)
    · have h1 : p.1 - w = 0 := eq_zero_of_inner_eq_zero he h0 hz'
      exact (hw _ hx).1 (mem_image_of_mem Φ ⟨sub_eq_zero.1 h1, mem_univ _⟩)
    · have h1 : p.1 - w' = (p.1 - w) - (w' - w) := by abel
      have h2 : ⟪p.1 - w', w' - w⟫ = 0 := by
        rw [h1, inner_sub_left]
        exact h0
      have h3 : ⟪p.1 - w', turn (w' - w)⟫ = 0 := by
        rw [h1, inner_sub_left, hz', inner_turn, sub_zero]
      have h4 : p.1 - w' = 0 := eq_zero_of_inner_eq_zero he h2 h3
      exact (hw _ hx).2 (mem_image_of_mem Φ ⟨sub_eq_zero.1 h4, mem_univ _⟩)
  rcases P.eq_empty_or_nonempty with hPe | hPne
  · refine ⟨1, one_pos, fun x hx hxr hzr hz => ?_⟩
    have h1 : x ∈ P := hPmem x hx hxr hzr hz
    rw [hPe] at h1
    exact absurd h1 (notMem_empty x)
  · obtain ⟨x₀, hx₀, hmin⟩ := hPc.exists_isMinOn hPne hfc
    refine ⟨f x₀, hfpos x₀ hx₀, fun x hx hxr hzr hz => ?_⟩
    have h1 : f x₀ ≤ f x := hmin (hPmem x hx hxr hzr hz)
    exact ⟨h1.trans (min_le_left _ _), h1.trans (min_le_right _ _)⟩

/-- **General position over a segment.**  A parametrised relative framed link of the region
with a dent whose centre lines do not pass over the ends `w`, `w'` of a segment of the
open unit disc, pass over the segment finitely often, not at the ends of the rectangles, and
with shadows not parallel to the segment, is joined by an isotopy of bands, in the complement of
any closed set which it misses, to one in general position over the segment. -/
theorem exists_isWallGeneric [T2Space W] [IsManifold I ∞ W] (hΦ : IsColumn I Φ)
    {C₀ : Set W} (hC₀ : IsClosed C₀) {k n m : ℕ}
    {ξ : Fin k → ℝ → W}
    (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ lowCircle Φ)
    {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    (h : IsRelLinkParam I (dented Φ \ C₀) ξ b a)
    {w w' : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hw' : w' ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (hne : w ≠ w')
    (hbw : ∀ i s, b i (s, 0) ∉ line Φ w ∧ b i (s, 0) ∉ line Φ w')
    (haw : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, a j (s, 0) ∉ line Φ w ∧ a j (s, 0) ∉ line Φ w')
    (hfb : ∀ i, {s | s ∈ Icc (0 : ℝ) 1 ∧ b i (s, 0) ∈ wall Φ w w'}.Finite)
    (hfa : ∀ j, {s | s ∈ Icc (0 : ℝ) 1 ∧ a j (s, 0) ∈ wall Φ w w'}.Finite)
    (htb : ∀ i s, b i (s, 0) ∈ wall Φ w w' → ∀ x : ℝ,
      deriv (fun s => shadow Φ (b i (s, 0))) s ≠ x • (w' - w))
    (hta : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, a j (s, 0) ∈ wall Φ w w' →
      s ∈ Ioo (0 : ℝ) 1 ∧ ∀ x : ℝ, deriv (fun s => shadow Φ (a j (s, 0))) s ≠ x • (w' - w)) :
    ∃ (b₁ : Fin n → ℝ × ℝ → W) (a₁ : Fin m → ℝ × ℝ → W),
      IsRelLinkParam I (dented Φ \ C₀) ξ b₁ a₁ ∧
      Directed.RelBandIsotopic I (dented Φ \ C₀) ξ (bandSet b ∪ arcSet a)
        (bandSet b₁ ∪ arcSet a₁) ∧
      (∀ i s, b₁ i (s, 0) ∉ line Φ w ∧ b₁ i (s, 0) ∉ line Φ w') ∧
      (∀ j, ∀ s ∈ Icc (0 : ℝ) 1, a₁ j (s, 0) ∉ line Φ w ∧ a₁ j (s, 0) ∉ line Φ w') ∧
      IsWallGeneric Φ b₁ a₁ w w' := by
  have hinj : Injective Φ := hΦ.injective
  obtain ⟨hpar, hdisj⟩ := (isRelLinkParam_diff_iff hC₀).1 h
  have hlow : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, height Φ (ξ i t) < 3 / 4 := fun i t ht => by
    linarith [height_lt_of_mem_lowCircle hinj (hc i t ht)]
  have he : w' - w ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have hee : 0 < ⟪w' - w, w' - w⟫ := real_inner_self_pos.2 he
  have hen : 0 < ‖w' - w‖ := norm_pos_iff.2 he
  -- the radii
  set r₀ : ℝ := max ‖w‖ ‖w'‖ with hr₀
  have hr₀0 : 0 ≤ r₀ := (norm_nonneg w).trans (le_max_left _ _)
  have hr₀1 : r₀ < 1 := max_lt (mem_ball_zero_iff.1 hw) (mem_ball_zero_iff.1 hw')
  have hsegr : ∀ z ∈ segment ℝ w w', ‖z‖ ≤ r₀ := fun z hz =>
    mem_closedBall_zero_iff.1
      ((convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₀).segment_subset
        (mem_closedBall_zero_iff.2 (le_max_left _ _))
        (mem_closedBall_zero_iff.2 (le_max_right _ _)) hz)
  set r₁ : ℝ := (2 * r₀ + 1) / 3 with hr₁
  set r₂ : ℝ := (r₀ + 2) / 3 with hr₂
  have hr₁0 : 0 < r₁ := by rw [hr₁]; linarith
  have hr₀₁ : r₀ < r₁ := by rw [hr₁]; linarith
  have hr₁₂ : r₁ < r₂ := by rw [hr₁, hr₂]; linarith
  have hr₂1 : r₂ < 1 := by rw [hr₂]; linarith
  obtain ⟨δ, hδ0, hδ8, hδ⟩ := hΦ.exists_height_gap hpar hlow hr₂1
  obtain ⟨β, C, hβsm, hβL, hβ1, hβone, hβlow, hβK⟩ :=
    exists_shear_cutoff hr₁0 hr₁₂ (half_pos hδ0) (by linarith : δ / 2 ≤ 1 / 8)
  -- the centre lines
  have hcoreLk : relCoreSet b a ⊆ bandSet b ∪ arcSet a := by
    rintro x (⟨i, s, rfl⟩ | ⟨j, s, hs0, hs1, rfl⟩)
    · exact Or.inl ⟨i, s, 0, by simp, rfl⟩
    · exact Or.inr ⟨j, s, 0, hs0, hs1, by simp, rfl⟩
  have hcw : ∀ x ∈ relCoreSet b a, x ∉ line Φ w ∧ x ∉ line Φ w' := by
    rintro x (⟨i, s, rfl⟩ | ⟨j, s, hs0, hs1, rfl⟩)
    · exact hbw i s
    · exact haw j s ⟨hs0, hs1⟩
  have hbcore : ∀ i s, b i (s, 0) ∈ relCoreSet b a := fun i s => Or.inl ⟨i, s, rfl⟩
  have hacore : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, a j (s, 0) ∈ relCoreSet b a := fun j s hs =>
    Or.inr ⟨j, s, hs.1, hs.2, rfl⟩
  -- a point of a centre line over the segment: its plane coordinate and its height
  have hcross : ∀ x ∈ relCoreSet b a, x ∈ wall Φ w w' →
      x ∈ range Φ ∧ shadow Φ x ∈ segment ℝ w w' ∧ 3 / 4 + δ ≤ height Φ x := by
    intro x hx hxw
    obtain ⟨h1, h2⟩ := (mem_wall_iff hinj).1 hxw
    refine ⟨h1, h2, hδ x (hcoreLk hx) (image_mono (prod_mono (fun z hz => ?_) subset_rfl) hxw)⟩
    exact mem_closedBall_zero_iff.2 ((hsegr z hz).trans (hr₀₁.le.trans hr₁₂.le))
  have hβev : ∀ x ∈ relCoreSet b a, x ∈ wall Φ w w' →
      ∀ᶠ q in 𝓝 (shadow Φ x, height Φ x), q.2 ≤ 1 → β q = q.2 := by
    intro x hx hxs
    obtain ⟨-, h2, h3⟩ := hcross x hx hxs
    have hopen : IsOpen {q : EuclideanSpace ℝ (Fin 2) × ℝ | ‖q.1‖ < r₁ ∧ 3 / 4 + δ / 2 < q.2} :=
      (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
        (isOpen_lt continuous_const continuous_snd)
    filter_upwards [hopen.mem_nhds ⟨(hsegr _ h2).trans_lt hr₀₁, by linarith⟩] with q hq hq1
    exact hβone q.1 q.2 hq.1.le hq.2.le hq1
  -- the rectangles at the interior points of their centre lines
  have harcint : ∀ j, ∀ s ∈ Ioo (0 : ℝ) 1, I.IsInteriorPoint (a j (s, 0)) := by
    intro j s hs
    have hp : ((s, 0) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨⟨hs.1.le, hs.2.le⟩, by norm_num, by norm_num⟩
    obtain ⟨h1, h2⟩ := hpar.2.2.2.2.2.2.1 j _ hp
    by_contra hni
    have h3 : a j (s, 0) ∈ regionBoundary I (dented Φ) :=
      Or.inr ⟨h1, (ModelWithCorners.isInteriorPoint_or_isBoundaryPoint _).resolve_left hni⟩
    rcases h2.1 h3 with h4 | h4
    · exact hs.1.ne' h4
    · exact hs.2.ne h4
  have harcimm : ∀ j, ∀ s ∈ Ioo (0 : ℝ) 1,
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (a j) (s, 0)) := by
    intro j s hs
    have hp : ((s, 0) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨⟨hs.1.le, hs.2.le⟩, by norm_num, by norm_num⟩
    have h1 := hpar.2.2.2.1 j _ hp
    rwa [mfderivWithin_of_mem_nhds (prod_mem_nhds (Icc_mem_nhds hs.1 hs.2)
      (Icc_mem_nhds (by norm_num) (by norm_num)))] at h1
  -- the smallness conditions
  obtain ⟨η₁, hη₁, hη₁C⟩ := hΦ.exists_forall_planeLift_shift_notMem hβsm
    (isCompact_closedBall 0 r₂) hβK (w' - w) hpar.isCompact_union hC₀ hdisj
  obtain ⟨η₂, hη₂, hmargin⟩ := hΦ.exists_segment_margin hpar hne hcw r₂
  -- the points of the centre lines over the segment
  set Cr : Set W := {x | x ∈ relCoreSet b a ∧ x ∈ wall Φ w w'} with hCr
  have hCrfin : Cr.Finite := by
    refine ((finite_iUnion fun i => (hfb i).image fun s : ℝ => b i (s, 0)).union
      (finite_iUnion fun j => (hfa j).image fun s : ℝ => a j (s, 0))).subset ?_
    rintro x ⟨⟨i, s, rfl⟩ | ⟨j, s, hs0, hs1, rfl⟩, hxs⟩
    · have h1 := hpar.1.apply_add_int i (Int.fract s) 0 ⌊s⌋
      rw [Int.fract_add_floor] at h1
      refine Or.inl (mem_iUnion.2 ⟨i, Int.fract s,
        ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_⟩, h1.symm⟩)
      rw [← h1]
      exact hxs
    · exact Or.inr (mem_iUnion.2 ⟨j, s, ⟨⟨hs0, hs1⟩, hxs⟩, rfl⟩)
  -- the exceptional shears: two points over one point of the segment, or a vertical band
  set Bad₁ : Set ℝ := ⋃ x ∈ Cr, ⋃ x' ∈ Cr, {ν : ℝ | x ≠ x' ∧
    shadow Φ x + (height Φ x * ν) • (w' - w) = shadow Φ x' + (height Φ x' * ν) • (w' - w)}
    with hBad₁
  have hBad₁fin : Bad₁.Finite := by
    refine hCrfin.biUnion fun x hx => hCrfin.biUnion fun x' hx' => Set.Subsingleton.finite ?_
    rintro ν ⟨hxx', h1⟩ ν' ⟨-, h2⟩
    by_contra hνν'
    have h3 : ((height Φ x - height Φ x') * (ν - ν')) • (w' - w) = 0 := by
      have h4 : ((height Φ x - height Φ x') * (ν - ν')) • (w' - w) =
          (shadow Φ x + (height Φ x * ν) • (w' - w)) -
            (shadow Φ x' + (height Φ x' * ν) • (w' - w)) -
          ((shadow Φ x + (height Φ x * ν') • (w' - w)) -
            (shadow Φ x' + (height Φ x' * ν') • (w' - w))) := by
        module
      rw [h4, h1, h2, sub_self, sub_self, sub_zero]
    have h5 : height Φ x = height Φ x' := by
      rcases smul_eq_zero.1 h3 with h6 | h6
      · rcases mul_eq_zero.1 h6 with h7 | h7
        · exact sub_eq_zero.1 h7
        · exact absurd (sub_eq_zero.1 h7) hνν'
      · exact absurd h6 he
    rw [h5] at h1
    have h6 : shadow Φ x = shadow Φ x' := add_right_cancel h1
    obtain ⟨q, hq⟩ := (hcross x' hx'.1 hx'.2).1
    rw [← hq, shadow_apply hinj] at h6
    rw [← hq, height_apply hinj] at h5
    exact hxx' ((eq_apply hinj (hcross x hx.1 hx.2).1 h6 h5).trans hq)
  set Bad₂ : Set ℝ :=
    (⋃ i, ⋃ s ∈ {s | s ∈ Icc (0 : ℝ) 1 ∧ b i (s, 0) ∈ wall Φ w w'},
      {ν : ℝ | ¬ Injective (fderiv ℝ
        (fun p => shadow Φ (planeLift Φ (shift β (ν • (w' - w)) 1) (b i p))) (s, 0))}) ∪
    ⋃ j, ⋃ s ∈ {s | s ∈ Icc (0 : ℝ) 1 ∧ a j (s, 0) ∈ wall Φ w w'},
      {ν : ℝ | ¬ Injective (fderiv ℝ
        (fun p => shadow Φ (planeLift Φ (shift β (ν • (w' - w)) 1) (a j p))) (s, 0))}
    with hBad₂
  have hBad₂fin : Bad₂.Finite := by
    refine (finite_iUnion fun i => (hfb i).biUnion fun s hs => Set.Subsingleton.finite ?_).union
      (finite_iUnion fun j => (hfa j).biUnion fun s hs => Set.Subsingleton.finite ?_)
    · exact hΦ.subsingleton_setOf_not_injective_fderiv_shadow he
        (hpar.1.1 i).contMDiffAt (image_subset_range _ _ hs.2) (hβev _ (hbcore i s) hs.2)
        (hpar.1.2.2.2.2 i s 0 (by simp)) (hpar.1.2.2.1 i s 0 (by simp)) (htb i s hs.2)
    · obtain ⟨hsI, ht⟩ := hta j s hs.1 hs.2
      exact hΦ.subsingleton_setOf_not_injective_fderiv_shadow he
        (hpar.contMDiffAt_arc j hsI (t := 0) ⟨by norm_num, by norm_num⟩)
        (image_subset_range _ _ hs.2) (hβev _ (hacore j s hs.1) hs.2) (harcint j s hsI)
        (harcimm j s hsI) ht
  -- the size of the shear
  set η : ℝ := min (min η₁ (η₂ / ⟪w' - w, w' - w⟫))
    (min (1 / (((C : ℝ) + 1) * ‖w' - w‖)) ((r₁ - r₀) / ‖w' - w‖)) with hη
  have hη0 : 0 < η := lt_min (lt_min hη₁ (div_pos hη₂ hee))
    (lt_min (by positivity) (div_pos (by linarith) hen))
  obtain ⟨ν, hν, hνbad⟩ := (Ioo_infinite hη0).exists_notMem_finite (hBad₁fin.union hBad₂fin)
  have hν1 : |ν| < η₁ := by
    rw [abs_of_pos hν.1]
    exact hν.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hν2 : |ν| * ⟪w' - w, w' - w⟫ < η₂ := by
    rw [abs_of_pos hν.1, ← lt_div_iff₀ hee]
    exact hν.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hν3 : |ν| * ‖w' - w‖ < r₁ - r₀ := by
    rw [abs_of_pos hν.1, ← lt_div_iff₀ hen]
    exact hν.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hvC : C * ‖ν • (w' - w)‖₊ < 1 := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hν.1]
    have h1 : ν < 1 / (((C : ℝ) + 1) * ‖w' - w‖) :=
      hν.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    rw [lt_div_iff₀ (by positivity)] at h1
    nlinarith [mul_nonneg hν.1.le hen.le, C.2]
  -- the shear
  set Θ : W → W := planeLift Φ (shift β (ν • (w' - w)) 1) with hΘ
  have hΘapp : ∀ p : EuclideanSpace ℝ (Fin 2) × unitInterval,
      Θ (Φ p) = Φ (p.1 + (β (p.1, (p.2 : ℝ)) * ν) • (w' - w), p.2) := fun p => by
    rw [hΘ, planeLift_apply hinj]
    simp only [shift, one_mul, smul_smul]
  have hΘcore : ∀ x ∈ relCoreSet b a, x ∈ range Φ → ‖shadow Φ x‖ ≤ r₁ →
      Θ x ∈ range Φ ∧ shadow Φ (Θ x) = shadow Φ x + (height Φ x * ν) • (w' - w) := by
    rintro _ hx ⟨p, rfl⟩ hzr
    rw [shadow_apply hinj] at hzr
    have h1 := hδ _ (hcoreLk hx)
      (mem_image_of_mem Φ ⟨mem_closedBall_zero_iff.2 (hzr.trans hr₁₂.le), mem_univ _⟩)
    rw [height_apply hinj] at h1
    rw [hΘapp, hβone p.1 p.2 hzr (by linarith) p.2.2.2, shadow_apply hinj, shadow_apply hinj,
      height_apply hinj]
    exact ⟨mem_range_self _, rfl⟩
  have hΘfar : ∀ p : EuclideanSpace ℝ (Fin 2) × unitInterval, r₁ < ‖p.1‖ →
      Θ (Φ p) ∉ wall Φ w w' := by
    intro p hzr hmem
    rw [hΘapp, mem_wall_iff hinj, shadow_apply hinj] at hmem
    have h2 : ‖(β (p.1, (p.2 : ℝ)) * ν) • (w' - w)‖ ≤ |ν| * ‖w' - w‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (abs_nonneg ν) (hβ1 p.1 p.2 p.2.2)) hen.le
    have h3 := norm_sub_le (p.1 + (β (p.1, (p.2 : ℝ)) * ν) • (w' - w))
      ((β (p.1, (p.2 : ℝ)) * ν) • (w' - w))
    rw [add_sub_cancel_right] at h3
    linarith [hsegr _ hmem.2]
  have hcsmall : ∀ x ∈ range Φ, |height Φ x * ν| * ⟪w' - w, w' - w⟫ < η₂ := by
    rintro _ ⟨p, rfl⟩
    refine lt_of_le_of_lt ?_ hν2
    rw [height_apply hinj, abs_mul, abs_of_nonneg p.2.2.1]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg ν) p.2.2.2) hee.le
  -- the shear keeps the points of the centre lines over the segment
  have hK1 : ∀ x ∈ relCoreSet b a, (Θ x ∈ wall Φ w w' ↔ x ∈ wall Φ w w') := by
    intro x hx
    by_cases hr : x ∈ range Φ
    · by_cases hzr : ‖shadow Φ x‖ ≤ r₁
      · obtain ⟨h1, h2⟩ := hΘcore x hx hr hzr
        rw [mem_wall_iff hinj, mem_wall_iff hinj, and_iff_right h1, and_iff_right hr, h2]
        exact (add_smul_mem_segment_iff hne (hcsmall x hr)
          (hmargin x hx hr (hzr.trans hr₁₂.le))).1
      · refine ⟨fun h => absurd h ?_, fun h => absurd (hsegr _ ((mem_wall_iff hinj).1 h).2)
          fun h1 => hzr (h1.trans hr₀₁.le)⟩
        obtain ⟨p, rfl⟩ := hr
        rw [shadow_apply hinj] at hzr
        exact hΘfar p (not_le.1 hzr)
    · rw [hΘ, planeLift_of_notMem _ hr]
  have hlw : ∀ u ∈ segment ℝ w w', line Φ u ⊆ wall Φ w w' := fun u hu =>
    image_mono (prod_mono (singleton_subset_iff.2 hu) subset_rfl)
  have hΘline : ∀ x ∈ relCoreSet b a, ∀ u ∈ segment ℝ w w', Θ x ∈ line Φ u →
      x ∈ wall Φ w w' ∧ shadow Φ x + (height Φ x * ν) • (w' - w) = u := by
    intro x hx u hu hxu
    have h1 : x ∈ wall Φ w w' := (hK1 x hx).1 (hlw u hu hxu)
    obtain ⟨h2, h3, -⟩ := hcross x hx h1
    refine ⟨h1, ?_⟩
    rw [← (hΘcore x hx h2 ((hsegr _ h3).trans hr₀₁.le)).2]
    exact shadow_of_mem_line hinj hxu
  have hK2 : ∀ x ∈ relCoreSet b a, Θ x ∉ line Φ w ∧ Θ x ∉ line Φ w' := by
    intro x hx
    have key : ∀ u ∈ segment ℝ w w', Θ x ∈ line Φ u → u ≠ w ∧ u ≠ w' := by
      intro u hu hxu
      obtain ⟨h1, h5⟩ := hΘline x hx u hu hxu
      obtain ⟨h2, h3, -⟩ := hcross x hx h1
      rw [← h5]
      exact (add_smul_mem_segment_iff hne (hcsmall x h2)
        (hmargin x hx h2 ((hsegr _ h3).trans (hr₀₁.le.trans hr₁₂.le)))).2 h3
    exact ⟨fun h0 => (key w (left_mem_segment ℝ w w') h0).1 rfl,
      fun h0 => (key w' (right_mem_segment ℝ w w') h0).2 rfl⟩
  have hK3 : ∀ u ∈ segment ℝ w w', ∀ x ∈ relCoreSet b a, ∀ x' ∈ relCoreSet b a,
      Θ x ∈ line Φ u → Θ x' ∈ line Φ u → x = x' := by
    intro u hu x hx x' hx' hxu hxu'
    obtain ⟨h1, h2⟩ := hΘline x hx u hu hxu
    obtain ⟨h1', h2'⟩ := hΘline x' hx' u hu hxu'
    by_contra hne'
    refine hνbad (Or.inl ?_)
    simp only [hBad₁, mem_iUnion, mem_ofPred_eq, exists_prop]
    exact ⟨x, ⟨hx, h1⟩, x', ⟨hx', h1'⟩, hne', h2.trans h2'.symm⟩
  -- the sheared link
  have hset : bandSet (fun i p => Θ (b i p)) ∪ arcSet (fun j p => Θ (a j p)) =
      Θ '' (bandSet b ∪ arcSet a) := by
    rw [image_union, bandSet_comp, arcSet_map]
  have hd : ∀ τ ∈ Icc (0 : ℝ) 1,
      Disjoint (planeLift Φ (shift β (ν • (w' - w)) τ) '' (bandSet b ∪ arcSet a)) C₀ := by
    intro τ hτ
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩
    have h1 : shift β (ν • (w' - w)) τ = shift β (w' - w) (τ * ν) := by
      funext p
      simp only [shift, smul_smul]
      congr 2
      ring
    rw [h1]
    refine hη₁C (τ * ν) ?_ x hx
    rw [abs_mul, abs_of_nonneg hτ.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg ν) hτ.2) hν1
  have hpar₁ : IsRelLinkParam I (dented Φ) ξ (fun i p => Θ (b i p))
      (fun j p => Θ (a j p)) :=
    hΦ.isRelLinkParam_planeLift_shift hβsm hβL (isCompact_closedBall 0 r₂) hβK hβlow hvC
      ⟨zero_le_one, le_rfl⟩ hlow hpar
  have hiso := hΦ.relBandIsotopic_planeLift_shift hβsm hβL (isCompact_closedBall 0 r₂) hβK
    hβlow hvC hlow hpar hC₀ hd
  refine ⟨fun i p => Θ (b i p), fun j p => Θ (a j p),
    (isRelLinkParam_diff_iff hC₀).2 ⟨hpar₁, by rw [hset]; exact hd 1 ⟨zero_le_one, le_rfl⟩⟩,
    by rw [hset]; exact hiso, fun i s => hK2 _ (hbcore i s),
    fun j s hs => hK2 _ (hacore j s hs), ?_⟩
  refine ⟨fun i => ?_, fun j => ?_, fun j s hs hseg => ?_, fun q hq i i' s s' hs hs' => ?_,
    fun q hq i j s s' hs' hbq haq => ?_, fun q hq j j' s hs s' hs' haq haq' => ?_,
    fun i s hseg x => ?_, fun j s hs hseg x => ?_, fun i s hseg => ?_, fun j s hs hseg => ?_⟩
  · exact (hfb i).subset fun s hs => ⟨hs.1, (hK1 _ (hbcore i s)).1 hs.2⟩
  · exact (hfa j).subset fun s hs => ⟨hs.1, (hK1 _ (hacore j s hs.1)).1 hs.2⟩
  · exact (hta j s hs ((hK1 _ (hacore j s hs)).1 hseg)).1
  · have h1 := hK3 q hq _ (hbcore i s) _ (hbcore i' s') hs hs'
    obtain ⟨h2, -, h3⟩ := hpar.1.2.2.2.1 i i' s 0 s' 0 (by simp) (by simp) h1
    exact ⟨h2, h3⟩
  · exact hpar.2.2.2.2.2.1 i j s 0 (by simp) (s', 0) ⟨hs', by norm_num, by norm_num⟩
      (hK3 q hq _ (hbcore i s) _ (hacore j s' hs') hbq haq)
  · have h1 := hK3 q hq _ (hacore j s hs) _ (hacore j' s' hs') haq haq'
    obtain ⟨h2, h3⟩ := hpar.2.2.2.2.1 j j' (s, 0) ⟨hs, by norm_num, by norm_num⟩ (s', 0)
      ⟨hs', by norm_num, by norm_num⟩ h1
    exact ⟨h2, congrArg Prod.fst h3⟩
  · have hs := (hK1 _ (hbcore i s)).1 hseg
    exact hΦ.fderiv_shadow_planeLift_shift_ne_smul (w' - w) ν (hpar.1.1 i).contMDiffAt
      (image_subset_range _ _ hs) (hβev _ (hbcore i s) hs) (htb i s hs) x
  · have hs' := (hK1 _ (hacore j s hs)).1 hseg
    obtain ⟨hsI, ht⟩ := hta j s hs hs'
    exact hΦ.fderiv_shadow_planeLift_shift_ne_smul (w' - w) ν
      (hpar.contMDiffAt_arc j hsI (t := 0) ⟨by norm_num, by norm_num⟩)
      (image_subset_range _ _ hs') (hβev _ (hacore j s hs) hs') ht x
  · have hs := (hK1 _ (hbcore i s)).1 hseg
    have hper : ∀ s t, (fun p : ℝ × ℝ => shadow Φ (Θ (b i p))) (s + 1, t) =
        (fun p : ℝ × ℝ => shadow Φ (Θ (b i p))) (s, t) := fun s t => by
      simp only
      rw [hpar.1.2.1 i s t]
    have h1 := fderiv_add_int_of_periodic (f := fun p : ℝ × ℝ => shadow Φ (Θ (b i p))) hper
      ⌊s⌋ (Int.fract s) 0
    rw [Int.fract_add_floor] at h1
    have h2 := hpar.1.apply_add_int i (Int.fract s) 0 ⌊s⌋
    rw [Int.fract_add_floor] at h2
    change Injective (fderiv ℝ (fun p : ℝ × ℝ => shadow Φ (Θ (b i p))) (s, 0))
    rw [h1]
    by_contra hni
    refine hνbad (Or.inr (Or.inl ?_))
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
    exact ⟨i, Int.fract s, ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, by rw [← h2]; exact hs⟩,
      hni⟩
  · have hs' := (hK1 _ (hacore j s hs)).1 hseg
    by_contra hni
    refine hνbad (Or.inr (Or.inr ?_))
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
    exact ⟨j, s, ⟨hs, hs'⟩, hni⟩

end IsColumn

end FurtherNotions.Column
