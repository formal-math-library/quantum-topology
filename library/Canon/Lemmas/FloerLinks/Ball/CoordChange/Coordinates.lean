/-
Cobordisms read in the same coordinates are isotopic.
-/
import Canon.FoamCategories.Ball.Coordinates
import Canon.Lemmas.Knot.Beside.Cobordism

/-!
# Cobordisms in one system of coordinates

A cobordism read in product coordinates is determined, up to isotopy, by the map that the
coordinates and the chart of the sphere give on the slab: its points are those sent into the
surface and its orientation is that of the surface.

## Main results

* `FloerLinks.Ball.det_pos_of_mem_frames`: the positive bases at a point differ by positive
  determinants.
* `FloerLinks.Ball.isotopicB_of_eqOn_slab`: coordinates that agree on the slab give isotopic
  cobordisms.
-/

open FoamCat Knot Set Filter Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerLinks.Ball

/-- Two positive bases of a surface at one point differ by a positive determinant. -/
theorem det_pos_of_mem_frames {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
    [ChartedSpace H W] [IsManifold I ∞ W] (A : OrientedSurface I W) {y : W}
    {u v u' v' : TangentSpace I y}
    (h : ((⟨y, u⟩, ⟨y, v⟩) : TangentBundle I W × TangentBundle I W) ∈ A.frames)
    (h' : ((⟨y, u'⟩, ⟨y, v'⟩) : TangentBundle I W × TangentBundle I W) ∈ A.frames)
    {a b c d : ℝ} (hu : u' = a • u + c • v) (hv : v' = b • u + d • v) : 0 < a * d - b * c := by
  obtain ⟨S, _, _, _, _, _, oS, ι, -, hι, hd, -, -, hf⟩ := A.exists_parametrization'
  rw [hf] at h h'
  obtain ⟨s, B, hB, he⟩ := h
  obtain ⟨s', B', hB', he'⟩ := h'
  obtain rfl : y = ι s := congrArg (fun p : TangentBundle I W × TangentBundle I W => p.1.proj) he
  obtain rfl : s = s' :=
    hι (congrArg (fun p : TangentBundle I W × TangentBundle I W => p.1.proj) he')
  simp only [Prod.mk.injEq, Bundle.TotalSpace.mk_inj] at he he'
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨rfl, rfl⟩ := he'
  have h0 : B' 0 = a • B 0 + c • B 1 := hd s (by simpa [map_add, map_smul] using hu)
  have h1 : B' 1 = b • B 0 + d • B 1 := hd s (by simpa [map_add, map_smul] using hv)
  have := (Basis.orientation_eq_iff_det_pos B B').1 (hB.trans hB'.symm)
  simpa [Basis.det_apply, Basis.toMatrix_apply, Matrix.det_fin_two, h0, h1] using this

variable {X Y : BallLink} {f : BallCobordism X Y}
  {Θ Θ' : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ → Y.space}
  {τ τ' : EuclideanSpace ℝ (Fin 3) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) X.numComponents}
  {K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) Y.numComponents} {S T : LinkCobordism K K'}

/-- The coordinates of a cobordism are differentiable between the ends. -/
theorem mdifferentiableAt_coordinates (hS : f.IsCobordismInCoordinates Θ τ S)
    {w : EuclideanSpace ℝ (Fin 3) × ℝ} (hw : w.2 ∈ Ioo (0 : ℝ) 1) :
    MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) (𝓡∂ 4)
      (fun w : EuclideanSpace ℝ (Fin 3) × ℝ => Θ (τ w.1, w.2)) w := by
  obtain ⟨hΘ, ⟨q, hq, -⟩, -⟩ := hS
  refine ((hΘ.1.contMDiffAt ?_).comp w ((hq.1.comp contDiff_fst.contMDiff).prodMk
    contDiff_snd.contMDiff w)).mdifferentiableAt (by simp)
  exact prod_mem_nhds univ_mem (Icc_mem_nhds hw.1 hw.2)

/-- **Coordinates that agree on the slab give isotopic cobordisms.** -/
theorem isotopicB_of_eqOn_slab (hS : f.IsCobordismInCoordinates Θ τ S)
    (hT : f.IsCobordismInCoordinates Θ' τ' T)
    (h : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, Θ (τ x, t) = Θ' (τ' x, t)) : S.IsotopicB T := by
  obtain ⟨ε₀, hε₀, hS₀⟩ := S.bottom'
  obtain ⟨ε₁, hε₁, hS₁⟩ := S.top'
  obtain ⟨δ₀, hδ₀, hT₀⟩ := T.bottom'
  obtain ⟨δ₁, hδ₁, hT₁⟩ := T.top'
  have hcar : S.carrier = T.carrier := by
    ext ⟨x, t⟩
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · rw [hS.2.2.2.2.1 x t ht, hT.2.2.2.2.1 x t ht, h x t ht]
    · rw [mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with ht | ht
      · rw [(hS₀ t (ht.trans hε₀)).1 x, (hT₀ t (ht.trans hδ₀)).1 x]
      · rw [(hS₁ t (by linarith)).1 x, (hT₁ t (by linarith)).1 x]
  refine LinkCobordism.IsotopicB.of_forall_exists_chart hcar fun p hp => ?_
  obtain ⟨V, φ, hφ, q₀, hq₀, hq₀p⟩ := S.exists_chart' p hp
  -- it is enough to compare the forms on a piece of the chart
  suffices key : ∃ O : Set ℝ, IsOpen O ∧ p.2 ∈ O ∧ ∀ q ∈ V, (φ q).2 ∈ O →
      0 < wedge (T.coframe (φ q)) (fderiv ℝ φ q (1, 0)) (fderiv ℝ φ q (0, 1)) by
    obtain ⟨O, hO, hpO, hpos⟩ := key
    have hVo : IsOpen (V ∩ (fun q => (φ q).2) ⁻¹' O) :=
      (continuous_snd.comp_continuousOn hφ.2.1.continuousOn).isOpen_inter_preimage hφ.1 hO
    have hW : IsPositiveChart S.carrier S.coframe (V ∩ (fun q => (φ q).2) ⁻¹' O) φ :=
      ⟨hVo, hφ.2.1.mono inter_subset_left, hφ.2.2.1.mono inter_subset_left,
        fun V' hV' => hφ.2.2.2.1 V' (hV'.trans inter_subset_left), fun q hq => hφ.2.2.2.2 q hq.1⟩
    exact ⟨_, φ, hW, ⟨hW.1, hW.2.1, hW.2.2.1, hcar ▸ hW.2.2.2.1, fun q hq => hpos q hq.1 hq.2⟩,
      q₀, ⟨hq₀, show (φ q₀).2 ∈ O from hq₀p ▸ hpO⟩, hq₀p⟩
  by_cases hp2 : p.2 ∈ Ioo (0 : ℝ) 1
  · refine ⟨Ioo 0 1, isOpen_Ioo, hp2, fun q hq ht => ?_⟩
    obtain ⟨W, ξ, hξ, r, hr, hrq⟩ := T.exists_chart' (φ q) (hcar ▸ hφ.mapsTo hq)
    have hev : ∀ᶠ z in 𝓝 q, φ z ∈ T.carrier := by
      filter_upwards [hφ.1.mem_nhds hq] with z hz
      exact hcar ▸ hφ.mapsTo hz
    have hdiff := hφ.differentiableAt hq
    obtain ⟨⟨a, c⟩, h1⟩ := hξ.fderiv_mem_range_of_eventually_mem hdiff hev hr hrq.symm (1, 0)
    obtain ⟨⟨b, d⟩, h2⟩ := hξ.fderiv_mem_range_of_eventually_mem hdiff hev hr hrq.symm (0, 1)
    replace h1 : fderiv ℝ φ q (1, 0) = a • fderiv ℝ ξ r (1, 0) + c • fderiv ℝ ξ r (0, 1) := by
      rw [← continuousLinearMap_apply_prodMk]; exact h1.symm
    replace h2 : fderiv ℝ φ q (0, 1) = b • fderiv ℝ ξ r (1, 0) + d • fderiv ℝ ξ r (0, 1) := by
      rw [← continuousLinearMap_apply_prodMk]; exact h2.symm
    set P : EuclideanSpace ℝ (Fin 3) × ℝ → Y.space := fun w => Θ (τ w.1, w.2)
    have heq : (fun w : EuclideanSpace ℝ (Fin 3) × ℝ => Θ' (τ' w.1, w.2)) =ᶠ[𝓝 (φ q)] P := by
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (Ioo_mem_nhds ht.1 ht.2)]
        with w hw
      exact (h w.1 w.2 (Ioo_subset_Icc_self hw)).symm
    have hP := mdifferentiableAt_coordinates hS ht
    have hF := hS.2.2.2.2.2 V φ hφ q hq ht
    have hG := hT.2.2.2.2.2 W ξ hξ r hr (hrq ▸ ht)
    set L := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) (𝓡∂ 4) P (φ q)
    have eF : ∀ v, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) (fun w => Θ (τ (φ w).1, (φ w).2)) q v =
        L (fderiv ℝ φ q v) := fun v =>
      DFunLike.congr_fun (hP.hasMFDerivAt.comp q hdiff.hasFDerivAt.hasMFDerivAt).mfderiv v
    have hP' : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) (𝓡∂ 4)
        (fun w : EuclideanSpace ℝ (Fin 3) × ℝ => Θ' (τ' w.1, w.2)) (ξ r) L := by
      rw [hrq]; exact hP.hasMFDerivAt.congr_of_eventuallyEq heq
    have eG : ∀ v, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) (fun w => Θ' (τ' (ξ w).1, (ξ w).2)) r v =
        L (fderiv ℝ ξ r v) := fun v =>
      DFunLike.congr_fun (hP'.comp r (hξ.differentiableAt hr).hasFDerivAt.hasMFDerivAt).mfderiv v
    have key : 0 < a * d - b * c := by
      have toP : ∀ v, (⟨Θ' (τ' (ξ r).1, (ξ r).2),
          mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) (fun w => Θ' (τ' (ξ w).1, (ξ w).2)) r v⟩ :
          TangentBundle (𝓡∂ 4) Y.space) = ⟨P (φ q), L (fderiv ℝ ξ r v)⟩ := fun v =>
        Bundle.TotalSpace.ext (by rw [hrq]; exact heq.eq_of_nhds) (heq_of_eq (eG v))
      have toQ : ∀ v, (⟨Θ (τ (φ q).1, (φ q).2),
          mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) (fun w => Θ (τ (φ w).1, (φ w).2)) q v⟩ :
          TangentBundle (𝓡∂ 4) Y.space) = ⟨P (φ q), L (fderiv ℝ φ q v)⟩ := fun v =>
        Bundle.TotalSpace.ext rfl (heq_of_eq (eF v))
      have hG' := mem_of_eq_of_mem (congrArg₂ Prod.mk (toP (0, 1)) (toP (1, 0))).symm hG
      have hF' := mem_of_eq_of_mem (congrArg₂ Prod.mk (toQ (0, 1)) (toQ (1, 0))).symm hF
      have := det_pos_of_mem_frames f.surface hG' hF' (a := d) (b := c) (c := b) (d := a)
        (by rw [h2]; exact ((L.map_add _ _).trans (congrArg₂ (· + ·) (L.map_smul _ _)
          (L.map_smul _ _))).trans (add_comm _ _))
        (by rw [h1]; exact ((L.map_add _ _).trans (congrArg₂ (· + ·) (L.map_smul _ _)
          (L.map_smul _ _))).trans (add_comm _ _))
      linarith
    have hw := hξ.2.2.2.2 r hr
    rw [h1, h2, ← hrq]
    simp only [wedge, map_add, map_smul, smul_eq_mul] at hw ⊢
    nlinarith [mul_pos key hw]
  · -- near the ends the two forms are those of the cylinders
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hp2
    rcases hp2 with h0 | h1
    · refine ⟨Iio (min ε₀ δ₀), isOpen_Iio, h0.trans_lt (lt_min hε₀ hδ₀), fun q hq ht => ?_⟩
      obtain ⟨hx, hc⟩ := hS₀ _ (lt_min_iff.1 ht).1
      obtain ⟨i, s, hs⟩ := mem_iUnion.1 ((hx _).1 (hφ.mapsTo hq))
      have e : φ q = (K i s, (φ q).2) := Prod.ext hs.symm rfl
      rw [e, (hT₀ _ (lt_min_iff.1 ht).2).2 i s, ← hc i s, ← e]
      exact hφ.2.2.2.2 q hq
    · refine ⟨Ioi (1 - min ε₁ δ₁), isOpen_Ioi,
        lt_of_lt_of_le (sub_lt_self _ (lt_min hε₁ hδ₁)) h1, fun q hq ht => ?_⟩
      obtain ⟨hx, hc⟩ := hS₁ _ (lt_of_le_of_lt (by linarith [min_le_left ε₁ δ₁]) ht)
      obtain ⟨i, s, hs⟩ := mem_iUnion.1 ((hx _).1 (hφ.mapsTo hq))
      have e : φ q = (K' i s, (φ q).2) := Prod.ext hs.symm rfl
      rw [e, (hT₁ _ (lt_of_le_of_lt (by linarith [min_le_right ε₁ δ₁]) ht)).2 i s, ← hc i s, ← e]
      exact hφ.2.2.2.2 q hq

end FloerLinks.Ball

end
