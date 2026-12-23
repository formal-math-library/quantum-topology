/-
The inner children of a closure that is cut open along its surface.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Proofs.ParallelSutures
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Proofs.ShellRay
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Round
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.SmoothZero
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The inner children

A closure of a sutured manifold `M` is cut open along its surface and along the annuli around `M`.
The children on the inner side of the annuli are the components of a copy of `M`, which is pushed
along the rays of a collar.  Their sign is that of `M` over `R(γ)` and constant on the circles of
the annuli of `M`.  So they are taut if `M` is.

## Main results

* `MonopoleKnot.Sides.IsOpened.exists_entry`: the rays of the collar enter them once.
* `MonopoleKnot.Sides.IsOpened.exists_innerCopy`: they form a copy of `M`.
* `MonopoleKnot.Sides.IsOpened.passesOver_inner`: a visible fibre passes over them.
-/

noncomputable section

open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff Real
open Sutured (SuturedManifold)
open Canon.Sutured (Piece)
open Canon.Sutured.Piece (cutGauge)
open Complex (exp I)
open Manifold (halfLineCoord halfLineMk)
open GaugeAnalysis.Closure

namespace FurtherProofs.MonopoleKnot.Sides

open PropertyP

attribute [local instance] Sutured.boundaryCharts Sutured.isManifold_boundaryCharts

/-- The map of the sheet is smooth. -/
private theorem contMDiff_sheetMap {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {κ : N → ℝ} (hκ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ κ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (sheetMap κ) :=
  ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
    contDiff_const).cexp.contMDiff.comp hκ

/-- The squared distance of the map of the sheet from one. -/
private theorem cutGauge_sheetMap {N : Type} {κ : N → ℝ} (y : N) :
    cutGauge (sheetMap κ) y = 2 - 2 * Real.cos (π * κ y) := by
  rw [cutGauge, sheetMap, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im]
  linear_combination Real.sin_sq_add_cos_sq (π * κ y)

/-- The level of a side at its edge. -/
private theorem sideLevel_one : sideLevel 1 = 0 := by
  rw [sideLevel_of_mem (by norm_num), sub_self, mul_zero]

/-- The side as a condition on the depth. -/
private theorem sideLevel_nonneg_iff {t : ℝ} : 0 ≤ sideLevel t ↔ 1 ≤ t :=
  ⟨fun h => not_lt.1 fun h1 => ((sideLevel_sign t).1 h1).not_ge h, fun h =>
    sideLevel_one.ge.trans (monotone_sideLevel h)⟩

/-- The interior of the side as a condition on the depth. -/
private theorem sideLevel_pos_iff {t : ℝ} : 0 < sideLevel t ↔ 1 < t :=
  ⟨fun h => not_le.1 fun h1 => h.not_ge ((monotone_sideLevel h1).trans_eq sideLevel_one),
    (sideLevel_sign t).2⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {g : ℕ} {d : Discs g γ.numAnnuli} {K : BoundaryCollar M} {B : Bulk K γ d}
  {E : EndSurface γ 1 γ.rPlus d} {E' : EndSurface γ (-1) γ.rMinus d}
  {h : E.S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ E'.S} {S : Seam B E E' h} {k κ : S.Y → ℝ} {F : S.Y → ℂ} {δ r η C : ℝ}
  {P : Piece S.Y}

/-- The height of the cut in the collar. -/
private theorem IsOpened.cutHeight_lift (hP : IsOpened P F κ r C) (A : IsShell S F δ r η κ) (w : ℝ)
    {t : ℝ} (ht : 0 < t) (m : (𝓡∂ 3).boundary M) :
    P.cutHeight (sheetMap κ) w (S.jW (B.jA (K.lift (t, m)))) =
      (2 - 2 * Real.cos (π * sideLevel (t / η))) *
        (Real.cos r - (F (S.jW (B.jA (K.lift (t, m))))).re) - w := by
  rw [Piece.cutHeight, cutGauge_sheetMap, hP.height_eq, A.apply_lift t ht m]

/-- **The rays of the collar enter the inner children once**, at a depth that is a smooth function
on the boundary. -/
theorem IsOpened.exists_entry (hP : IsOpened P F κ r C) (A : IsShell S F δ r η κ)
    (H : IsSide S k F δ) {w : ℝ} (hw : w ∈ Ioo 0 (4 * Real.cos r)) :
    ∃ τ : (𝓡∂ 3).boundary M → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ τ ∧ (∀ m, τ m ∈ Ioo η δ) ∧
      ∀ t ≥ η, ∀ m, SignType.sign (P.cutHeight (sheetMap κ) w (S.jW (B.jA (K.lift (t, m))))) =
        SignType.sign (t - τ m) := by
  have hη := A.pos
  have hηδ : η ≤ δ := (le_mul_of_one_le_left hη.le one_le_two).trans A.two_mul_le
  have hpos : ∀ t ≥ δ, ∀ m,
      0 < P.cutHeight (sheetMap κ) w (S.jW (B.jA (K.lift (t, m)))) := fun t ht m => by
    have ht0 : 0 < t := H.pos.trans_le ht
    have h1 := H.re_neg _ (not_lt.1 fun h1 => ((H.height_lift t ht0 m).1 h1).not_ge ht)
    rw [hP.cutHeight_lift A w ht0, sideLevel_of_ge, mul_one, Real.cos_pi]
    · linarith [hw.2]
    · rw [le_div_iff₀ hη]
      linarith [A.two_mul_le]
  refine exists_contMDiff_zero hηδ (fun t ht m => ?_) (fun t ht m h0 => ?_) (fun m => ?_)
    fun m => hpos δ le_rfl m
  · have ht0 : 0 < (t, m).1 := hη.trans_le ht
    exact (Piece.contMDiff_cutHeight (contMDiff_sheetMap A.contMDiff) w).contMDiffAt.comp (t, m)
      (((K.isLocalDiffeomorphAt_lift ht0).comp _ _ (B.isLocalDiffeomorphAt_jA _
        (K.lift_mem_interior ht0))).comp _ _ (S.isLocalDiffeomorph_jW _)).contMDiffAt
  · have ht0 : 0 < t := hη.trans_le ht
    have htδ : t < δ := not_le.1 fun h1 => (hpos t h1 m).ne' h0
    obtain ⟨a, ha, hfa, ha'⟩ := H.exists_hasDerivAt_re ⟨ht0, htδ⟩ m
    obtain ⟨D, hD, hL, hD'⟩ := hasDerivAt_sideLevel (t / η)
    have h2 : HasDerivAt (fun t => sideLevel (t / η)) (D * (1 / η)) t :=
      HasDerivAt.comp (h₂ := sideLevel) (h := fun t : ℝ => t / η) t hL
        ((hasDerivAt_id' t).div_const η)
    have h3 := ((((h2.const_mul π).cos.const_mul 2).const_sub 2).fun_mul
      (hfa.const_sub (Real.cos r))).sub_const w
    rw [(h3.congr_of_eventuallyEq ((lt_mem_nhds ht0).mono fun t ht =>
      hP.cutHeight_lift A w ht m)).deriv]
    rw [hP.cutHeight_lift A w ht0, sub_eq_zero] at h0
    have hl0 : 0 ≤ sideLevel (t / η) := sideLevel_nonneg_iff.2 ((one_le_div hη).2 ht)
    have hl1 : sideLevel (t / η) ≤ 1 := A.apply_lift t ht0 m ▸ (A.mem_Icc _).2
    have hF := Complex.sq_norm_sub_sq_re (F (S.jW (B.jA (K.lift (t, m)))))
    rw [H.norm_eq_one] at hF
    set l := sideLevel (t / η)
    set f := F (S.jW (B.jA (K.lift (t, m))))
    have hqf : 0 < (2 - 2 * Real.cos (π * l)) * (Real.cos r - f.re) := h0 ▸ hw.1
    have hf := pos_of_mul_pos_right hqf
        (sub_nonneg.2 (mul_le_of_le_one_right zero_le_two (Real.cos_le_one (π * l))))
    have hq := (pos_iff_pos_of_mul_pos hqf).2 hf
    have h4 : -(2 * (-Real.sin (π * l) * (π * (D * (1 / η))))) * (Real.cos r - f.re) =
        2 * π * (Real.cos r - f.re) / η * (Real.sin (π * l) * D) := by ring
    have h5 : 0 < 2 * π * (Real.cos r - f.re) / η := by positivity
    rw [h4]
    rcases hl1.eq_or_lt with h6 | h6
    · rw [h6, mul_one, Real.sin_pi, zero_mul, mul_zero, zero_add]
      rw [h6, mul_one] at h0 hq
      refine mul_pos hq (neg_pos.2 (ha' fun h7 => ?_))
      rw [h7] at hF
      rw [Real.cos_pi] at h0
      nlinarith [hw.2, Real.cos_le_one r]
    · have h7 : 0 < l := hl0.lt_of_ne fun h7 => by
        rw [← h7, mul_zero, Real.cos_zero] at hq
        norm_num at hq
      refine add_pos_of_pos_of_nonneg (mul_pos h5 (mul_pos ?_ (hD'
          ⟨lt_of_le_of_lt (by norm_num) h7, h6⟩)))
        (mul_nonneg hq.le (neg_nonneg.2 ha))
      exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (mul_lt_of_lt_one_right Real.pi_pos h6)
  · rw [hP.cutHeight_lift A w hη, div_self hη.ne', sideLevel_one, mul_zero, Real.cos_zero]
    linarith [hw.1]

/-- **The inner children form a copy of `M`.** -/
theorem IsOpened.exists_innerCopy [CompactSpace S.Y] (hP : IsOpened P F κ r C)
    (A : IsShell S F δ r η κ) (H : IsSide S k F δ) (hT : γ.tori = ∅) {w : ℝ}
    (hw : w ∈ Ioo 0 (4 * Real.cos r)) :
    ∃ (l s : S.Y → ℝ) (e : M → S.Y) (τ : (𝓡∂ 3).boundary M → ℝ), Canon.Chartwise.IsCompactSide l ∧
      γ.IsSideCopy S.orientation l s e ∧
      (∀ y, 0 ≤ l y ↔ 0 < κ y ∧ 0 ≤ P.cutHeight (sheetMap κ) w y) ∧ (∀ m, τ m ∈ Ioo η δ) ∧
      (∀ m : (𝓡∂ 3).boundary M, e m = S.jW (B.jA (K.lift (τ m, m)))) ∧
      ∀ t ≥ η, ∀ m, SignType.sign (P.cutHeight (sheetMap κ) w (S.jW (B.jA (K.lift (t, m))))) =
        SignType.sign (t - τ m) := by
  obtain ⟨τ, hτ, hτm, hs⟩ := hP.exists_entry A H hw
  have hτ0 : ∀ m, 0 < τ m := fun m => A.pos.trans (hτm m).1
  obtain ⟨K', hK'⟩ := exists_rescaledCollar K hτ hτ0
  obtain ⟨l, s, e, hl, he, h1, h2, h3, h4⟩ := exists_isSideCopy (γ := γ) (oY := S.orientation) K' hT
    (j := fun m => S.jW (B.jA m))
    (fun m hm => (B.isLocalDiffeomorphAt_jA m hm).comp _ _ (S.isLocalDiffeomorph_jW _))
    (fun a ha b hb e => B.injOn_jA ha hb (S.isOpenEmbedding_jW.injective e))
    fun m hm => (S.preserves_jW _).comp (B.preservesAt_jA m hm)
      ((S.isLocalDiffeomorph_jW _).contMDiffAt.mdifferentiableAt (by simp))
      ((B.isLocalDiffeomorphAt_jA m hm).contMDiffAt.mdifferentiableAt (by simp))
  refine ⟨l, s, e, τ, hl, he, fun y => ?_, hτm, fun m => ?_, hs⟩
  swap
  · rw [(h4 m).1, hK' 1 zero_le_one, one_mul]
  by_cases hy : y ∈ (fun m => S.jW (B.jA m)) '' (𝓡∂ 3).interior M
  swap
  · rw [h3 y hy, A.apply_of_notMem y hy]
    norm_num
  obtain ⟨m, hm, rfl⟩ := hy
  by_cases hmr : m ∈ range K.toFun
  swap
  · have hre := H.re_neg (S.jW (B.jA m)) (not_lt.1 fun hk => by
      obtain ⟨x, -, y, rfl, -⟩ := exists_lift_of_mem_outer S hm (H.mem_outer _ hk)
      exact hmr (mem_range_self _))
    have hκ := A.apply_interior m hm hmr
    refine iff_of_true (h2 m hm ?_ ▸ zero_le_one) ⟨hκ ▸ one_pos, ?_⟩
    · rintro ⟨⟨p, m⟩, rfl⟩
      have h5 := hK' _ (Manifold.halfLineCoord_nonneg p) m
      refine hmr ⟨(halfLineMk (halfLineCoord p * τ m), m), h5.symm.trans ?_⟩
      exact congrArg K'.toFun (Prod.ext (Manifold.halfLineMk_coord p) rfl)
    · rw [Piece.cutHeight, cutGauge_sheetMap, hP.height_eq, hκ, mul_one, Real.cos_pi]
      linarith [hw.2]
  obtain ⟨t, ht0, m, rfl⟩ := exists_lift_of_mem_range K hm hmr
  have h5 := h1 (t / τ m) (div_pos ht0 (hτ0 m)) m
  rw [hK' _ (div_pos ht0 (hτ0 m)).le, div_mul_cancel₀ _ (hτ0 m).ne'] at h5
  rw [h5, sideLevel_nonneg_iff, one_le_div (hτ0 m), A.apply_lift t ht0, sideLevel_pos_iff,
    one_lt_div A.pos]
  refine ⟨fun h6 => ?_, fun ⟨h6, h7⟩ => ?_⟩
  · have h7 := (hτm m).1.trans_le h6
    exact ⟨h7, sign_nonneg_iff.1 ((hs t h7.le m).ge.trans' (sign_nonneg_iff.2 (sub_nonneg.2 h6)))⟩
  · exact sub_nonneg.1 (sign_nonneg_iff.1 ((hs t h6.le m).le.trans' (sign_nonneg_iff.2 h7)))

/-- The map to the circle is constant round the annuli. -/
theorem IsSide.map_lift_eq (H : IsSide S k F δ) {x : ℝ} (hx : x ∈ Ioo 0 δ) (i : Fin γ.numAnnuli)
    (t : ℝ) (z w : Circle) : F (S.jW (B.jA (K.lift (x, γ.collarToBoundary i (w, t))))) =
      F (S.jW (B.jA (K.lift (x, γ.collarToBoundary i (z, t))))) := by
  obtain ⟨c, -, hc⟩ := H.exists_cutMap
  have hk : ∀ z, k (S.jW (B.jA (K.lift (x, γ.collarToBoundary i (z, t))))) < 0 := fun z =>
    (H.height_lift x hx.1 _).2 hx.2
  obtain ⟨x', hx', y, e, h1⟩ := exists_lift_of_mem_outer S
    (K.lift_mem_interior (v := (x, γ.collarToBoundary i (z, t))) hx.1) (H.mem_outer _ (hk z))
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (K.injOn_lift (x₁ := (x', y)) hx'.le hx.1.le e)
  rw [hc _ (hk w), hc _ (hk z), h1 i z t rfl w]

/-- The cut is the same round the annuli. -/
private theorem IsOpened.cut_lift_eq (hP : IsOpened P F κ r C) (A : IsShell S F δ r η κ)
    (H : IsSide S k F δ) (w : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 δ) (i : Fin γ.numAnnuli) (t : ℝ)
    (z z' : Circle) :
    P.cutHeight (sheetMap κ) w (S.jW (B.jA (K.lift (x, γ.collarToBoundary i (z', t))))) =
        P.cutHeight (sheetMap κ) w (S.jW (B.jA (K.lift (x, γ.collarToBoundary i (z, t))))) ∧
      P.cutSign (sheetMap κ) (S.jW (B.jA (K.lift (x, γ.collarToBoundary i (z', t))))) =
        P.cutSign (sheetMap κ) (S.jW (B.jA (K.lift (x, γ.collarToBoundary i (z, t))))) := by
  simp only [Piece.cutHeight, Piece.cutSign, cutGauge, sheetMap, hP.height_eq, hP.sign_eq,
    A.apply_lift x hx.1, H.map_lift_eq hx i t z z', and_self]

/-- Over `R(γ)` the sign of the inner children is that of the coordinate across the annuli. -/
private theorem IsOpened.sign_cutSign (hP : IsOpened P F κ r C) (A : IsShell S F δ r η κ)
    (H : IsSide S k F δ) {w : ℝ} (hw : 0 < w) {t : ℝ} (ht : t ∈ Ioo η δ) {m : (𝓡∂ 3).boundary M}
    (h0 : P.cutHeight (sheetMap κ) w (S.jW (B.jA (K.lift (t, m)))) = 0)
    (hm : (m : M) ∈ γ.surfaceR) :
    SignType.sign (P.cutSign (sheetMap κ) (S.jW (B.jA (K.lift (t, m))))) =
      SignType.sign (γ.boundaryCoordinate m) := by
  have ht0 := A.pos.trans ht.1
  have hk := (H.height_lift t ht0 m).2 ht.2
  have h1 : 2 * η < t := not_le.1 fun h1 => by
    have h2 := A.lt_re t ⟨ht0, h1⟩ m hm
    rw [hP.cutHeight_lift A w ht0, sub_eq_zero] at h0
    nlinarith [Real.cos_le_one (π * sideLevel (t / η))]
  have hκ : κ (S.jW (B.jA (K.lift (t, m)))) = 1 := by
    rw [A.apply_lift t ht0, sideLevel_of_ge]
    rw [le_div_iff₀ A.pos]
    linarith [A.pos]
  obtain ⟨ρ, hρ, h2, -⟩ := H.exists_rates _ hk
  obtain ⟨c, W, θ, hL⟩ := exists_isLine S ht0 (H.mem_outer _ hk)
  have hC : 0 < C := pos_of_mul_pos_left (one_pos.trans hP.one_lt_mul_sin)
    (Real.sin_pos_of_pos_of_lt_pi A.mem_Ioo.1 A.mem_Ioo.2).le
  have h3 := Real.sin_pos_of_pos_of_lt_pi hL.mem_Ioo.1 hL.mem_Ioo.2
  have h4 : P.cutSign (sheetMap κ) (S.jW (B.jA (K.lift (t, m)))) =
      8 * C * ρ * Real.sin θ * Real.cos θ := by
    rw [Piece.cutSign, cutGauge_sheetMap, sheetMap, Complex.exp_ofReal_mul_I_im, hP.sign_eq, hκ,
      mul_one, Real.cos_pi, Real.sin_pi, h2, ← hL.apply_zero, hL.im_turn]
    ring
  rw [h4, sign_mul, sign_pos (by positivity), one_mul, hL.sign_cos]

/-- **The inner children are taut**, so a visible fibre passes over them. -/
theorem IsOpened.passesOver_inner [CompactSpace S.Y] {V : ∀ (N : Type) [TopologicalSpace N]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N], (N → ℂ) → (N → ℂ) → (N → ℂ) → Prop}
    (hP : IsOpened P F κ r C) (A : IsShell S F δ r η κ) (H : IsSide S k F δ) (ht : γ.IsTaut)
    (hb : γ.IsBalanced) (hD : ∀ x ∈ γ.rPlus,
      ¬ Nonempty (connectedComponentIn γ.rPlus x ≃ₜ Metric.closedBall (0 : ℂ) 1))
    (hr : r < π / 2) (hV : IsVisibility V) : ∃ ε > 0, ∀ w ∈ Ioo 0 ε, ∀ Q,
      P.IsChildOfWidth (sheetMap κ) w Q → (∀ y ∈ Q.side, 0 < κ y) → PassesOver V ⟨S.Y, Q⟩ := by
  have hcos : 0 < Real.cos r := Real.cos_pos_of_mem_Ioo
      ⟨neg_lt.2 ((neg_le_self A.mem_Ioo.1.le).trans_lt hr), hr⟩
  refine ⟨4 * Real.cos r, by positivity, fun w hw Q hQ hκ => ?_⟩
  obtain ⟨l, s, e, τ, hl, he, hlQ, hτ, heτ, hs⟩ := hP.exists_innerCopy A H hb.tori_eq_empty hw
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) M
  -- the side is the image of a component
  obtain ⟨⟨y, hy, hside⟩, -⟩ := hQ.2
  have hyQ : y ∈ Q.side := hside ▸ mem_connectedComponentIn hy
  have hQe : Q.side ⊆ range e := fun z hz =>
    he.range_eq.ge ((hlQ z).2 ⟨hκ z hz, hQ.cutHeight_nonneg hz⟩)
  obtain ⟨x, rfl⟩ := hQe hyQ
  let U : Opens M := ⟨connectedComponent x, isOpen_connectedComponent⟩
  have : ConnectedSpace U := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have hU : Q.side = e '' U := by
    refine Subset.antisymm (fun z hz => ?_) ?_
    · obtain ⟨z, rfl⟩ := hQe hz
      refine mem_image_of_mem e (IsPreconnected.subset_connectedComponent (s := e ⁻¹' Q.side) ?_
        hyQ hz)
      rw [← he.isEmbedding.isInducing.isPreconnected_image, image_preimage_eq_of_subset hQe]
      exact Q.isConnected.isPreconnected
    · rw [hside]
      refine (isPreconnected_connectedComponent.image e
        he.contMDiff.continuous.continuousOn).subset_connectedComponentIn
          (mem_image_of_mem e mem_connectedComponent) (image_subset_iff.2 fun z _ => ?_)
      exact ((hlQ (e z)).1 (he.range_eq.le (mem_range_self z))).2
  -- the signs on the edge
  have h0 : ∀ m : (𝓡∂ 3).boundary M,
      P.cutHeight (sheetMap κ) w (S.jW (B.jA (K.lift (τ m, m)))) = 0 := fun m =>
    sign_eq_zero_iff.1 ((hs _ (hτ m).1.le m).trans (by rw [sub_self, sign_zero]))
  have hsign : ∀ m : (𝓡∂ 3).boundary M, (m : M) ∈ U → SignType.sign (Q.sign (e m)) =
      SignType.sign (P.cutSign (sheetMap κ) (S.jW (B.jA (K.lift (τ m, m))))) := fun m hm => by
    have h1 : e m ∈ Q.edge := by
      rw [hQ.edge_eq]
      exact ⟨hU.ge (mem_image_of_mem e hm), (congrArg _ (heτ m)).trans (h0 m)⟩
    have h2 := hQ.2.2.2.1 _ h1
    rw [heτ] at h2 ⊢
    rcases lt_trichotomy 0 (P.cutSign (sheetMap κ) (S.jW (B.jA (K.lift (τ m, m)))))
      with h3 | h3 | h3
    · rw [sign_pos h3, sign_pos (h2.1.2 h3)]
    · rw [← h3, h2.2.2 h3.symm]
    · rw [sign_neg h3, sign_neg (lt_of_le_of_ne (not_lt.1 fun h4 => h3.not_gt (h2.1.1 h4))
        fun h4 => h3.ne (h2.2.1 h4))]
  have hR : ∀ m : (𝓡∂ 3).boundary M, (m : M) ∈ U → (m : M) ∈ γ.surfaceR →
      SignType.sign (Q.sign (e m)) = SignType.sign (γ.boundaryCoordinate m) := fun m hm hmR =>
    (hsign m hm).trans (hP.sign_cutSign A H hw.1 (hτ m) (h0 m) hmR)
  have hmain : Q.IsTaut ∧ Q.HasEdgeSutures ∧ Q.edge.Nonempty := by
    refine isTaut_of_parallel ht hb hD hl he isClosed_connectedComponent hU
      (fun m hm hmR => ?_) (fun m hm hmR => ?_) fun i t _ z z' hm => ?_
    · have h1 := hR ⟨m, γ.isSide_rPlus.subset_boundary hmR⟩ hm (.inl hmR)
      rwa [sign_pos (one_pos.trans_le ((boundaryCoordinate_bounds _).1 hmR)), sign_eq_one_iff] at h1
    · have h1 := hR ⟨m, γ.isSide_rMinus.subset_boundary hmR⟩ hm (.inr hmR)
      rwa [sign_neg (((boundaryCoordinate_bounds _).2 hmR).trans_lt (by norm_num)),
        sign_eq_neg_one_iff] at h1
    · have hm' : γ.collar i (z', t) ∈ U := by
        refine (isPreconnected_range (f := fun z => γ.collar i (z, t)) ?_).subset_isClopen
          ⟨isClosed_connectedComponent, U.2⟩ ⟨_, mem_range_self z, hm⟩ (mem_range_self z')
        exact (γ.collar i).contMDiff.continuous.comp (.prodMk_left t)
      refine (hsign (γ.collarToBoundary i (z, t)) hm).trans
        (.trans ?_ (hsign (γ.collarToBoundary i (z', t)) hm').symm)
      have h1 := hτ (γ.collarToBoundary i (z, t))
      have h2 := hP.cut_lift_eq A H w ⟨A.pos.trans h1.1, h1.2⟩ i t z z'
      have h3 := hs _ h1.1.le (γ.collarToBoundary i (z', t))
      rw [h2.1, h0, sign_zero, eq_comm, sign_eq_zero_iff, sub_eq_zero] at h3
      rw [← h3, h2.2]
  exact hV.passesOver S.orientation hmain.1 hmain.2.1 hmain.2.2

end FurtherProofs.MonopoleKnot.Sides
