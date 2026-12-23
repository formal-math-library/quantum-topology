/-
Layer sheets are sheets of necks in thin children.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.InnerPart
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.LayerCrossings

/-!
# The necks in thin children

A sheet of necks in a layer between two levels of a function is a sheet in each thin child in the
layer, with the same necks: what the child leaves of a component is homotopy equivalent to it and
crosses the sutures of the child as often as the component meets the layer sutures.

## Main results

* `FurtherTheorems.ZeroSurgery.isNeck_of_hasEulerChar`
* `FurtherTheorems.ZeroSurgery.IsLayerSheet.eventually_isNeck`
-/

noncomputable section

open Set Filter Topology Function Canon Canon.Sutured
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {P P' : Piece N} {W : N → ℝ} {i : ℤ} {σ : N → ℂ} {ε : ℝ}

omit [IsManifold (𝓡 3) ∞ N] in
private theorem mdifferentiableAt {f : N → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (x : N) :
    MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x :=
  hf.mdifferentiableAt (by simp)

/-- Thin cuts are transversal to the sheet in the layer. -/
private theorem IsLayerSheet.eventually_transverse (h : IsLayerSheet P W i σ)
    (hW : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ W) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ layerPart P W i σ,
      Piece.cutGauge (levelMap W) x * P.height x = ε → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => (Piece.cutGauge (levelMap W) y * P.height y, (σ y).im)) x) := by
  have hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (σ y).im :=
    Complex.imCLM.contDiff.contMDiff.comp h.contMDiff
  have hφ := contMDiff_levelMap hW
  refine eventually_surjective_cutGauge_mul hφ
    (fun x _ => norm_levelMap W x) hF (isCompact_layerPart hW.continuous h.contMDiff.continuous)
    (fun x hx => hx.1.1) (fun x hx hx0 _ => h.transverse x hx.1 hx.2 hx0) ?_ fun x hx hx0 hx1 =>
      surjective_mfderiv_im_levelMap hW hF hx1 (h.transverse_corner x hx.1 hx.2
        ((levelMap_eq_one_iff_of_mem_layer hx.1.2).1 hx1) hx0)
  intro x hx _ hx1
  refine (surjective_mfderiv_pair_iff (mdifferentiableAt
    (Complex.imCLM.contDiff.contMDiff.comp hφ) x) (mdifferentiableAt hF x)).2 fun α β => ?_
  obtain ⟨X, h1, h2⟩ := (surjective_mfderiv_pair_iff (mdifferentiableAt hW x)
    (mdifferentiableAt hF x)).1 (h.transverse_level x hx.1 hx.2
      ((levelMap_eq_one_iff_of_mem_layer hx.1.2).1 hx1)) (α / (2 * π)) β
  exact ⟨X, (mvfderiv_im_levelMap hW hx1 X).trans
    (by rw [h1, mul_div_cancel₀ _ Real.two_pi_pos.ne']), h2⟩

variable [T2Space N]

/-- Thin cuts leave of each component of the sheet in the layer a homotopy equivalent part. -/
private theorem IsLayerSheet.eventually_component (h : IsLayerSheet P W i σ)
    (hW : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ W) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ layerPart P W i σ, 0 ≤ P.cutHeight (levelMap W) ε x →
      connectedComponentIn (layerPart P W i σ ∩ {y | 0 ≤ P.cutHeight (levelMap W) ε y}) x =
        connectedComponentIn (layerPart P W i σ) x ∩ {y | 0 ≤ P.cutHeight (levelMap W) ε y} ∧
      Nonempty (ContinuousMap.HomotopyEquiv
        ↥(connectedComponentIn (layerPart P W i σ) x ∩ {y | 0 ≤ P.cutHeight (levelMap W) ε y})
        ↥(connectedComponentIn (layerPart P W i σ) x)) := by
  have hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (σ y).im :=
    Complex.imCLM.contDiff.contMDiff.comp h.contMDiff
  have hh := P.isCompactSide.contMDiff
  let q : N → ℝ := fun y => 1 / 4 - (W y - i) * (W y - i)
  have hU := hW.sub (contMDiff_const (c := (i : ℝ)))
  have hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q := contMDiff_const.sub (hU.mul hU)
  have hq0 (y : N) : 0 ≤ q y ↔ |W y - i| ≤ 1 / 2 := by
    refine Iff.trans ?_ (sq_le_sq₀ (abs_nonneg (W y - i)) (by norm_num : (0 : ℝ) ≤ 1 / 2))
    rw [sq_abs]
    simp only [q]
    constructor <;> intro h <;> linarith
  have hq1 (y : N) : q y = 0 ↔ |W y - i| = 1 / 2 := by
    refine Iff.trans ?_ (sq_eq_sq₀ (abs_nonneg (W y - i)) (by norm_num : (0 : ℝ) ≤ 1 / 2))
    rw [sq_abs]
    simp only [q]
    constructor <;> intro h <;> linarith
  have hqd (x : N) (X : TangentSpace (𝓡 3) x) :
      mvfderiv (𝓡 3) q x X = -(2 * (W x - i)) * mvfderiv (𝓡 3) W x X := by
    have hd := mdifferentiableAt hU x
    rw [show q = (fun _ => 1 / 4) - (fun y => W y - i) * fun y => W y - i from rfl,
      mvfderiv_sub (mdifferentiableAt contMDiff_const x) (hd.mul hd), mvfderiv_mul hd hd,
      mvfderiv_fun_sub (mdifferentiableAt hW x) (mdifferentiableAt contMDiff_const x),
      mvfderiv_const, mvfderiv_const]
    simp
    ring
  have hne {x : N} (hx : q x = 0) : -(2 * (W x - i)) ≠ 0 := fun h0 => by
    have h1 : W x - i = 0 := by linarith
    have h2 := (hq1 x).1 hx
    rw [h1] at h2
    norm_num at h2
  have hset (ε : ℝ) : {y | 0 ≤ P.cutHeight (levelMap W) ε y} =
      {y | ε ≤ (Piece.cutGauge (levelMap W) * P.height) y} := 
    ext fun y => (sub_nonneg : 0 ≤ Piece.cutGauge (levelMap W) y * P.height y - ε ↔ _)
  have key := eventually_component_innerPart (O := {y | 0 < (σ y).re}) (q := q)
    (isCompact_layerPart hW.continuous h.contMDiff.continuous) hh hq hF
    ((Piece.contMDiff_cutGauge (contMDiff_levelMap hW)).mul hh)
    (isOpen_lt continuous_const (Complex.continuous_re.comp h.contMDiff.continuous))
    (fun y hy => by simp [hy.2]) ?_ (fun x hx => h.transverse x hx.1 hx.2) ?_ ?_ ?_
    (h.eventually_transverse hW)
  · filter_upwards [key] with ε hε x hx hx0
    rw [hset]
    exact hε x hx (sub_nonneg.1 hx0)
  · intro y hy
    rw [hq0]
    exact ⟨fun h1 => ⟨h1.1.1, h1.1.2, by simp [h1.2]⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩,
      eq_one_of_im_eq_zero (h.norm_eq_one y h1) hy h3⟩⟩
  · intro x hx hx0
    refine (surjective_mfderiv_pair_iff (mdifferentiableAt hq x) (mdifferentiableAt hF x)).2
      fun α β => ?_
    obtain ⟨X, h1, h2⟩ := (surjective_mfderiv_pair_iff (mdifferentiableAt hW x)
      (mdifferentiableAt hF x)).1 (h.transverse_level x hx.1 hx.2 ((hq1 x).1 hx0))
      (α / -(2 * (W x - i))) β
    exact ⟨X, by rw [hqd, h1, mul_div_cancel₀ _ (hne hx0)], h2⟩
  · intro x hx hx0 hxq
    rintro ⟨⟨α, γ⟩, β⟩
    obtain ⟨X, h1, h2, h3⟩ := (surjective_mfderiv_triple_iff (mdifferentiableAt hh x)
      (mdifferentiableAt hW x) (mdifferentiableAt hF x)).1 (h.transverse_corner x hx.1 hx.2
        ((hq1 x).1 hxq) hx0) α (β / -(2 * (W x - i))) γ
    refine ⟨X, (mfderiv_pair_apply ((mdifferentiableAt hh x).prodMk_space (mdifferentiableAt hF x))
      (mdifferentiableAt hq x) X).trans (Prod.ext ((mfderiv_pair_apply (mdifferentiableAt hh x)
        (mdifferentiableAt hF x) X).trans (Prod.ext h1 h3)) ((hqd x X).trans ?_))⟩
    rw [h2, mul_div_cancel₀ _ (hne hxq)]
  · intro x hx
    refine ⟨mul_nonneg (Complex.normSq_nonneg _) hx.1.1, ?_⟩
    show Complex.normSq (levelMap W x - 1) * P.height x = 0 ↔ _
    rw [mul_eq_zero, Complex.normSq_eq_zero, sub_eq_zero, levelMap_eq_one_iff_of_mem_layer hx.1.2,
      hq1, or_comm]

variable [SigmaCompactSpace N]

/-- The Euler characteristic tells annuli and discs among the components of a sheet. -/
theorem isNeck_of_hasEulerChar (hN : IsOrientableManifold 3 N) (hσ : P'.IsSheet σ) {x : N}
    (hm : (connectedComponentIn (P'.sheet σ) x ∩ P'.edge).Nonempty)
    (h : HasEulerChar (connectedComponentIn (P'.sheet σ) x) 0 ∧
        Disjoint (connectedComponentIn (P'.sheet σ) x) P'.sutures ∨
      HasEulerChar (connectedComponentIn (P'.sheet σ) x) 1 ∧
        (connectedComponentIn (P'.sheet σ) x ∩ P'.sutures).ncard = 2) :
    IsNeck P' (connectedComponentIn (P'.sheet σ) x) := by
  obtain ⟨g, b, hb, hT, -⟩ := hσ.exists_isSurfaceOfType hN hm
  have hχ := hT.hasEulerChar hb
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := h1.unique hχ
    rw [surfaceEulerChar] at this
    obtain ⟨rfl, rfl⟩ : g = 0 ∧ b = 2 := by omega
    exact .inl ⟨hT.nonempty_homeomorph_annulus.map Homeomorph.symm, h2⟩
  · have := h1.unique hχ
    rw [surfaceEulerChar] at this
    obtain ⟨rfl, rfl⟩ : g = 0 ∧ b = 1 := by omega
    exact .inr ⟨hT.nonempty_homeomorph_disc, h2⟩

/-- **Necks in thin children.**  A layer sheet is a sheet of necks in the thin children in the
layer. -/
theorem IsLayerSheet.eventually_isNeck (hN : IsOrientableManifold 3 N) (h : IsLayerSheet P W i σ)
    (hW : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ W) (ht : P.AreLevelsTransversal W)
    (h0 : ∀ x ∈ P.sutures, levelMap W x ≠ 1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ P', P.IsChildOfWidth (levelMap W) ε P' →
      P'.side ⊆ {x | |W x - i| ≤ 1 / 2} → P'.IsSheet σ ∧
        ∀ x ∈ P'.sheet σ, IsNeck P' (connectedComponentIn (P'.sheet σ) x) := by
  have hφ := isSheet_levelMap hW ht h0
  have hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (σ y).im :=
    Complex.imCLM.contDiff.contMDiff.comp h.contMDiff
  have hh := P.isCompactSide.contMDiff
  have hg := Piece.contMDiff_cutGauge hφ.contMDiff
  have hS := Piece.contMDiff_cutSign (P := P) hφ.contMDiff
  obtain ⟨ε₀, hε₀, hfill⟩ := hφ.eventually_filled_subset
    (isCompact_layerPart hW.continuous h.contMDiff.continuous).isClosed.isOpen_compl
    (fun x hx hx' => (h.notMem_filled x hx'.1 hx'.2).1 hx)
    (fun x hx hx' => (h.notMem_filled x hx'.1 hx'.2).2 hx)
  filter_upwards [Ioc_mem_nhdsGT hε₀, h.eventually_transverse hW, h.eventually_component hW,
    h.eventually_encard_crossings hW hφ h0] with ε hε htr hcomp ⟨hsut, hcard⟩ P' hc hside
  have hpos {x : N} (hx : 0 ≤ P'.height x) : 0 ≤ P.height x := le_of_lt (hc.side_subset hx).1
  have hmem {x : N} (hx : 0 ≤ P'.height x) (h1 : σ x = 1) : x ∈ layerPart P W i σ :=
    ⟨⟨hpos hx, hside hx⟩, h1⟩
  have hσ : P'.IsSheet σ := by
    refine ⟨h.contMDiff, fun x hx => h.norm_eq_one x (hpos hx),
      fun x hx h1 => h.regular x (hmem hx h1).1 h1, fun x hx h1 => ?_, fun x hx hs h1 => ?_,
      fun x hx h1 => hfill ε hε P' hc hx (hmem (P'.filled_subset hx).1.ge h1)⟩
    · obtain ⟨U, hU, hsU, hEq⟩ := hc.2.2.1
      refine surjective_mfderiv_shift (hEq.eventuallyEq_of_mem (hU.mem_nhds (hsU hx.ge)))
        (mdifferentiableAt (hg.mul hh) x) (mdifferentiableAt hF x)
        (htr x (hmem hx.ge h1) (sub_eq_zero.1 ((hc.height_eq hx.ge).symm.trans hx)))
    · obtain ⟨Q, U, C, -, hsets, hC, hU, hEU, hQh, hQs⟩ := hc.exists_sameSets hφ
      have hxQ : x ∈ Q.sutures := hsets.sutures_eq.ge ⟨hx, hs⟩
      have hxU := hU.mem_nhds (hEU hxQ.1)
      refine hsets.symm.surjective_sutures hxQ hF ((surjective_mfderiv_triple_iff
        (mdifferentiableAt Q.isCompactSide.contMDiff x) (mdifferentiableAt Q.contMDiff_sign x)
        (mdifferentiableAt hF x)).2 fun α β γ => ?_)
      have hxs : x ∈ P'.edge ∩ {x | P.cutSign (levelMap W) x = 0} := hc.sutures_eq.le ⟨hx, hs⟩
      obtain ⟨X, h2, h3, h4⟩ := (surjective_mfderiv_triple_iff (mdifferentiableAt (hg.mul hh) x)
        (mdifferentiableAt hS x) (mdifferentiableAt hF x)).1
          (hsut x ⟨hmem hx.ge h1, (hc.height_eq hx.ge).symm.trans hx, hxs.2⟩) α (β / C) γ
      refine ⟨X, ?_, ?_, h4⟩
      · rw [mvfderiv_congr (hQh.eventuallyEq_of_mem hxU), show P.cutHeight (levelMap W) ε =
          Piece.cutGauge (levelMap W) * P.height - fun _ => ε from rfl,
          mvfderiv_sub (mdifferentiableAt (hg.mul hh) x) (mdifferentiableAt contMDiff_const x),
          mvfderiv_const, sub_zero]
        exact h2
      · rw [mvfderiv_congr (hQs.eventuallyEq_of_mem hxU),
          mvfderiv_fun_mul (mdifferentiableAt contMDiff_const x) (mdifferentiableAt hS x),
          mvfderiv_const]
        simp [h3, mul_div_cancel₀ _ hC.ne']
  refine ⟨hσ, fun x hx => ?_⟩
  -- the component is the inner part of one of the sheet in the layer
  have hxZ := hmem hx.1 hx.2
  have hx0 : 0 ≤ P.cutHeight (levelMap W) ε x := hc.cutHeight_nonneg hx.1
  have hsheet : P'.sheet σ =
      P'.side ∩ (layerPart P W i σ ∩ {y | 0 ≤ P.cutHeight (levelMap W) ε y}) :=
    ext fun y => ⟨fun hy => ⟨hy.1, hmem hy.1 hy.2, hc.cutHeight_nonneg hy.1⟩,
      fun hy => ⟨hy.1, hy.2.1.2⟩⟩
  obtain ⟨hcx, ⟨e⟩⟩ := hcomp x hxZ hx0
  have hC : connectedComponentIn (P'.sheet σ) x = connectedComponentIn (layerPart P W i σ) x ∩
      {y | 0 ≤ P.cutHeight (levelMap W) ε y} := by
    rw [hsheet, hc.connectedComponentIn_inter_side inter_subset_right ⟨hxZ, hx0⟩ hx.1, hcx]
  have hCside : connectedComponentIn (P'.sheet σ) x ⊆ P'.side := fun y hy =>
    (connectedComponentIn_subset _ _ hy).1
  have hcross : connectedComponentIn (P'.sheet σ) x ∩ P'.sutures =
      connectedComponentIn (layerPart P W i σ) x ∩
        cutCrossings P (levelMap W) (layerPart P W i σ) ε := by
    refine Subset.antisymm (fun y hy => ?_) fun y hy => ?_
    · obtain ⟨hye, hys⟩ := hc.sutures_eq.le hy.2
      have hyC := (hC.le hy.1).1
      exact ⟨hyC, connectedComponentIn_subset _ _ hyC, (hc.edge_eq.le hye).2, hys⟩
    · have hyC := hC.ge ⟨hy.1, hy.2.2.1.ge⟩
      exact ⟨hyC, hc.sutures_eq.ge ⟨hc.edge_eq.ge ⟨hCside hyC, hy.2.2.1⟩, hy.2.2.2⟩⟩
  obtain ⟨⟨y, hy, hy0⟩, hneck⟩ := h.isNeck x hxZ.1 hxZ.2
  refine isNeck_of_hasEulerChar hN hσ ?_ ?_
  · have hyZ : y ∈ layerPart P W i σ := connectedComponentIn_subset _ _ hy
    have hyε : P.cutHeight (levelMap W) ε y ≤ 0 := by
      have : Piece.cutGauge (levelMap W) y * P.height y = 0 := by
        rcases hy0 with h1 | h1
        · rw [h1, mul_zero]
        · rw [Piece.cutGauge, (levelMap_eq_one_iff_of_mem_layer hyZ.1.2).2 h1, sub_self, map_zero,
            zero_mul]
      rw [Piece.cutHeight, this, zero_sub]
      exact neg_nonpos.2 hε.1.le
    obtain ⟨z, hz, hz0⟩ := isPreconnected_connectedComponentIn.intermediate_value hy
      (mem_connectedComponentIn hxZ) (((hg.mul hh).continuous.sub continuous_const).continuousOn)
      ⟨hyε, hx0⟩
    have hzC := hC.ge ⟨hz, hz0.ge⟩
    exact ⟨z, hzC, hc.edge_eq.ge ⟨hCside hzC, hz0⟩⟩
  · rw [disjoint_iff_inter_eq_empty, hcross, ncard_def, ← encard_eq_zero, hcard, hC]
    rcases hneck with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨h1.of_homotopyEquiv e.symm, encard_eq_zero.2 h2.inter_eq⟩
    · exact .inr ⟨h1.of_homotopyEquiv e.symm, h2⟩

end FurtherTheorems.ZeroSurgery

end
