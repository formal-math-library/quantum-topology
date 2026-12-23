/-
A global function and a field cutting out a locally flat side of the interior.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.FlatSide
import Canon.Bridge.Proofs.Sutured.EndFlow.InteriorModel
import Canon.Lemmas.Manifold.BoundaryTangentFlow
import Canon.Lemmas.Manifold.ChartMixDeriv
import Canon.Lemmas.Manifold.LevelBicollar.Fields

/-!
# Functions of locally flat sides

A locally flat side in a model of the interior of a compact manifold with boundary, with compact
frontier, is where a smooth function on the manifold is negative.  The function vanishes in the
interior on the frontier only and increases there along a smooth field, so the frontier is a
regular level.

## Main results

* `FloerTheory.BorderedSides.exists_sideFunction`: the function and the field.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Canon Bridge.Stable Sutured.EndFlow

noncomputable section

namespace FloerTheory.BorderedSides

universe u

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 3) Y]
  [IsManifold (𝓡∂ 3) ∞ Y] {P : Type u} [TopologicalSpace P]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] {ι : P → Y} {V : Set P}

/-- About a point off the image of a compact frontier the image of the side is either dense near
the boundary or absent: the closure of the image is open there. -/
theorem eventually_mem_closure_iff (hι : IsInteriorModel (n := 3) ι) {q : Y}
    (hK : (ι '' frontier V)ᶜ ∈ 𝓝 q) :
    ∀ᶠ p in 𝓝 q, (p ∈ closure (ι '' V) ↔ q ∈ closure (ι '' V)) := by
  have hι' := hι.isOpenEmbedding
  set I := ι '' interior V
  set O := ι '' interior Vᶜ
  have hI : IsOpen I := hι'.isOpenMap _ isOpen_interior
  have hO : IsOpen O := hι'.isOpenMap _ isOpen_interior
  have hIO : Disjoint I O := disjoint_image_of_injective hι'.injective
    (disjoint_compl_right.mono interior_subset interior_subset)
  have hVO : Disjoint (ι '' V) O := disjoint_image_of_injective hι'.injective
    (disjoint_compl_right.mono_right interior_subset)
  set ψ := extChartAt (𝓡∂ 3) q
  -- a half ball about the point, off the frontier
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, Metric.ball (ψ q) ε ∩ range (𝓡∂ 3) ⊆
      ψ.target ∩ ψ.symm ⁻¹' (ι '' frontier V)ᶜ :=
    Metric.mem_nhdsWithin_iff.1 (inter_mem (extChartAt_target_mem_nhdsWithin q) (by
      have h := (continuousAt_extChartAt_symm (I := 𝓡∂ 3) q).preimage_mem_nhds
        (t := (ι '' frontier V)ᶜ) (by rw [extChartAt_to_inv]; exact hK)
      exact mem_nhdsWithin_of_mem_nhds h))
  set C := ψ.symm '' (Metric.ball (ψ q) ε ∩ {x | 0 < x 0})
  have hrange : ∀ {x : EuclideanSpace ℝ (Fin 3)}, 0 ≤ x 0 → x ∈ range (𝓡∂ 3) := fun {x} hx => by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact hx
  have hCc : IsPreconnected C :=
    (((convex_ball _ _).inter (convex_halfSpace_gt (f := fun x : EuclideanSpace ℝ (Fin 3) => x 0)
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0)).isPreconnected).image _
      ((continuousOn_extChartAt_symm (I := 𝓡∂ 3) q).mono fun x hx =>
        (hball ⟨hx.1, hrange (le_of_lt hx.2)⟩).1)
  have hCsub : C ⊆ I ∪ O := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hxt, hxK⟩ := hball ⟨hx.1, hrange (le_of_lt hx.2)⟩
    obtain ⟨y, hy⟩ : ψ.symm x ∈ range ι := by
      rw [hι.range_eq]
      refine ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb => ?_
      have h0 := (Manifold.isBoundaryPoint_iff_extChartAt_apply_zero (ψ.map_target hxt)).1 hb
      rw [ψ.right_inv hxt] at h0
      exact hx.2.ne' h0
    rw [← hy]
    have hyf : y ∉ frontier V := fun h => hxK ⟨y, h, hy⟩
    by_cases hyV : y ∈ closure V
    · exact Or.inl (mem_image_of_mem _ (not_not.1 fun h => hyf ⟨hyV, h⟩))
    · exact Or.inr (mem_image_of_mem _ (by rwa [interior_compl]))
  set N := ψ.source ∩ ψ ⁻¹' Metric.ball (ψ q) ε
  have hN : IsOpen N := by
    simpa [N, ψ, extChartAt_source] using
      isOpen_extChartAt_preimage' (I := 𝓡∂ 3) q Metric.isOpen_ball
  have hqN : q ∈ N := ⟨mem_extChartAt_source q, Metric.mem_ball_self hε⟩
  -- the interior points of the half ball are its image
  have hNC : ∀ y, ι y ∈ N → ι y ∈ C := fun y hy => by
    refine ⟨ψ (ι y), ⟨hy.2, show 0 < (ψ (ι y)) 0 from ?_⟩, ψ.left_inv hy.1⟩
    refine lt_of_le_of_ne ?_ fun h0 => ?_
    · have h := (extChartAt_target_subset_range q) (ψ.map_source hy.1)
      rw [range_modelWithCornersEuclideanHalfSpace] at h
      exact h
    · exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint (ι y)).1 (hι.mem_interior y)
        ((Manifold.isBoundaryPoint_iff_extChartAt_apply_zero hy.1).2 h0.symm)
  refine eventually_of_mem (hN.mem_nhds hqN) fun p hp => ?_
  by_cases hCI : C ⊆ I
  · -- the side is dense in the half ball
    suffices ∀ p ∈ N, p ∈ closure (ι '' V) from iff_of_true (this p hp) (this q hqN)
    intro p hp
    refine closure_mono (hCI.trans (image_mono interior_subset)) ?_
    by_cases hpr : p ∈ range ι
    · obtain ⟨y, rfl⟩ := hpr
      exact subset_closure (hNC y hp)
    · set z := ψ p
      have hz0 : 0 ≤ z 0 := by
        have h := (extChartAt_target_subset_range q) (ψ.map_source hp.1)
        rw [range_modelWithCornersEuclideanHalfSpace] at h
        exact h
      have hline : Tendsto (fun t : ℝ => z + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
          (𝓝[>] 0) (𝓝[range (𝓡∂ 3)] z) := by
        refine tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto' (by fun_prop) 0 z (by simp)).mono_left
          nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        exact hrange (by simp; linarith)
      have hlim := ((continuousOn_extChartAt_symm (I := 𝓡∂ 3) q _
        (ψ.map_source hp.1)).mono_of_mem_nhdsWithin
        (extChartAt_target_mem_nhdsWithin' hp.1)).tendsto.comp hline
      rw [ψ.left_inv hp.1] at hlim
      refine mem_closure_of_tendsto hlim ?_
      filter_upwards [(hline.mono_right nhdsWithin_le_nhds).eventually
        (Metric.isOpen_ball.eventually_mem hp.2), self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
      exact mem_image_of_mem _ ⟨ht, by simp only [mem_ofPred_eq]; simp; linarith⟩
  · -- the half ball misses the side
    have hCO : C ⊆ O := (hCc.subset_or_subset hI hO hIO hCsub).resolve_left hCI
    suffices ∀ p ∈ N, p ∉ closure (ι '' V) from iff_of_false (this p hp) (this q hqN)
    intro p hp hcl
    obtain ⟨_, hbN, y, hy, rfl⟩ := mem_closure_iff.1 hcl N hN hp
    exact disjoint_left.1 hVO (mem_image_of_mem ι hy) (hCO (hNC y hbN))

variable [T2Space Y] [CompactSpace Y]

/-- **A locally flat side with compact frontier is the negative set of a smooth function** on the
whole manifold, which increases along a smooth field at its zeros in the interior. -/
theorem exists_sideFunction (hι : IsInteriorModel (n := 3) ι) (hV : IsLocallyFlat V)
    (hK : IsCompact (frontier V)) :
    ∃ (f : Y → ℝ) (w : ∀ q : Y, TangentSpace (𝓡∂ 3) q), ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f ∧
      ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun q => (⟨q, w q⟩ : TangentBundle (𝓡∂ 3) Y)) ∧
      (∀ y, (y ∈ V ↔ f (ι y) < 0) ∧ (y ∈ frontier V ↔ f (ι y) = 0)) ∧
      ∀ q ∈ (𝓡∂ 3).interior Y, f q = 0 →
        0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q (w q)) := by
  classical
  have hι' := hι.isOpenEmbedding
  rcases isEmpty_or_nonempty P with hP | hP
  · refine ⟨fun _ => 1, fun _ => 0, contMDiff_const,
      Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡∂ 3)), fun y => isEmptyElim y,
      fun q _ h => absurd h one_ne_zero⟩
  set σ := hι'.toOpenPartialHomeomorph ι
  have hσs : ContMDiffOn (𝓡∂ 3) (𝓡 3) ∞ σ.symm (range ι) := by
    rintro _ ⟨z, rfl⟩
    have hl := hι.isLocalDiffeomorph z
    refine (hl.localInverse_contMDiffAt.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source] with r hr
    conv_lhs => rw [← hl.localInverse_right_inv hr]
    exact hι'.toOpenPartialHomeomorph_left_inv ι
  have hσι : ∀ y, σ.symm (ι y) = y := fun y => hι'.toOpenPartialHomeomorph_left_inv ι
  set K := ι '' frontier V
  have hKc : IsClosed K := (hK.image hι'.continuous).isClosed
  choose c hc hmem hc0 hside using hV
  let U : Option ↥(frontier V) → Set Y := fun i => i.elim Kᶜ fun x => ι '' (c x.1 x.2).source
  let g : Option ↥(frontier V) → Y → ℝ := fun i => i.elim
    (fun q => if q ∈ closure (ι '' V) then -1 else 1) fun x q => c x.1 x.2 (σ.symm q) 0
  have hU : ∀ i, IsOpen (U i) := fun i => by
    rcases i with _ | x
    exacts [hKc.isOpen_compl, hι'.isOpenMap _ (c x.1 x.2).open_source]
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡∂ 3) isClosed_univ U hU
    fun q _ => by
      by_cases hq : q ∈ K
      · obtain ⟨y, hy, rfl⟩ := hq
        exact mem_iUnion.2 ⟨some ⟨y, hy⟩, mem_image_of_mem _ (hmem y hy)⟩
      · exact mem_iUnion.2 ⟨none, hq⟩
  have hsupp : ∀ i q, ρ i q ≠ 0 → q ∈ U i := fun i q hq => hρ i (subset_tsupport _ hq)
  have hg : ∀ i, ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (g i) (U i) := fun i => by
    rcases i with _ | x
    · intro q hq
      refine ((contMDiffAt_const (c := if q ∈ closure (ι '' V) then (-1 : ℝ) else 1)
        ).congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [eventually_mem_closure_iff hι (hKc.isOpen_compl.mem_nhds hq)] with p hp
      simp only [g, Option.elim, hp]
    · refine (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contMDiff.comp_contMDiffOn
        ((contMDiffOn_of_mem_maximalAtlas (hc x.1 x.2)).comp
          (hσs.mono (image_subset_range _ _)) ?_)
      rintro _ ⟨y, hy, rfl⟩
      rw [mem_preimage, hσι]
      exact hy
  set f : Y → ℝ := fun q => ∑ᶠ i, ρ i q * g i q
  have hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f := ρ.contMDiff_finsum_smul fun i q hq =>
    (hg i).contMDiffAt ((hU i).mem_nhds (hρ i hq))
  have hfin : ∀ q, (support fun i => ρ i q * g i q).Finite := fun q =>
    (ρ.locallyFinite.point_finite q).subset fun i hi => left_ne_zero_of_mul hi
  have hex : ∀ q, ∃ i, 0 < ρ i q := fun q => ρ.exists_pos_of_mem (mem_univ q)
  -- each term has the sign of the side
  have hterm : ∀ i y, ρ i (ι y) ≠ 0 → (y ∈ V → g i (ι y) < 0) ∧
      (y ∈ frontier V → g i (ι y) = 0) ∧ (y ∉ V → 0 ≤ g i (ι y)) ∧
      (y ∉ V → y ∉ frontier V → 0 < g i (ι y)) := by
    rintro (_ | x) y hy
    · have hyK : ι y ∉ K := hsupp none _ hy
      have hnf : y ∉ frontier V := fun h => hyK (mem_image_of_mem _ h)
      have hcl : ι y ∈ closure (ι '' V) ↔ y ∈ V := by
        rw [← mem_preimage, ← hι'.isInducing.closure_eq_preimage_closure_image]
        exact ⟨fun h => interior_subset (not_not.1 fun hi => hnf ⟨h, hi⟩),
          fun h => subset_closure h⟩
      refine ⟨fun h => ?_, fun h => absurd h hnf, fun h => ?_, fun h _ => ?_⟩ <;>
        simp only [g, Option.elim, hcl] <;> simp [h]
    · obtain ⟨y', hy', hyy⟩ := hsupp (some x) _ hy
      obtain rfl := hι'.injective hyy
      have hs := hside x.1 x.2 y' hy'
      have he : g (some x) (ι y') = c x.1 x.2 y' 0 := by
        show c x.1 x.2 (σ.symm (ι y')) 0 = _
        rw [hσι]
      rw [he]
      refine ⟨hs.1, fun h => apply_eq_zero_of_mem_frontier
        (L := fun p : EuclideanSpace ℝ (Fin 3) => p 0)
        (by fun_prop) (hside x.1 x.2) hy' h, fun h => not_lt.1 (mt hs.2 h), fun h h' => ?_⟩
      exact lt_of_le_of_ne (not_lt.1 (mt hs.2 h)) fun h0 =>
        h' (mem_frontier_of_apply_eq_zero (hside x.1 x.2) hy' h0.symm)
  have hsum : ∀ q, f q = ∑ i ∈ (hfin q).toFinset, ρ i q * g i q := fun q =>
    finsum_eq_sum _ (hfin q)
  have hzero : ∀ y ∈ frontier V, f (ι y) = 0 := fun y hy =>
    finsum_eq_zero_of_forall_eq_zero fun i => by
      by_cases h : ρ i (ι y) = 0
      · rw [h, zero_mul]
      · rw [(hterm i y h).2.1 hy, mul_zero]
  have hneg : ∀ y ∈ V, f (ι y) < 0 := fun y hy => by
    obtain ⟨i, hi⟩ := hex (ι y)
    rw [hsum]
    refine Finset.sum_neg' (fun j _ => ?_) ⟨i, ?_, ?_⟩
    · rcases eq_or_ne (ρ j (ι y)) 0 with h | h
      · rw [h, zero_mul]
      · exact mul_nonpos_of_nonneg_of_nonpos (ρ.nonneg j _) ((hterm j y h).1 hy).le
    · simpa using ⟨hi.ne', ((hterm i y hi.ne').1 hy).ne⟩
    · exact mul_neg_of_pos_of_neg hi ((hterm i y hi.ne').1 hy)
  have hnn : ∀ y ∉ V, ∀ j, 0 ≤ ρ j (ι y) * g j (ι y) := fun y hy j => by
    rcases eq_or_ne (ρ j (ι y)) 0 with h | h
    · rw [h, zero_mul]
    · exact mul_nonneg (ρ.nonneg j _) ((hterm j y h).2.2.1 hy)
  have hnonneg : ∀ y ∉ V, 0 ≤ f (ι y) := fun y hy => finsum_nonneg (hnn y hy)
  have hpos : ∀ y ∉ V, y ∉ frontier V → 0 < f (ι y) := fun y hy hy' => by
    obtain ⟨i, hi⟩ := hex (ι y)
    exact (mul_pos hi ((hterm i y hi.ne').2.2.2 hy hy')).trans_le
      (single_le_finsum i (hfin _) (hnn y hy))
  have hsides : ∀ y, (y ∈ V ↔ f (ι y) < 0) ∧ (y ∈ frontier V ↔ f (ι y) = 0) := fun y =>
    ⟨⟨hneg y, fun h => not_not.1 fun hy => (hnonneg y hy).not_gt h⟩, hzero y, fun h => not_not.1
      fun hy => by
        by_cases hyV : y ∈ V
        exacts [(hneg y hyV).ne h, (hpos y hyV hy).ne' h]⟩
  -- the zeros are regular
  have hreg : ∀ q ∈ K, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q ≠ 0 := by
    rintro _ ⟨y, hy, rfl⟩ h0
    obtain ⟨i, hi⟩ := hex (ι y)
    rcases i with _ | x
    · exact hsupp none _ hi.ne' (mem_image_of_mem ι hy)
    obtain ⟨y', hy', hyy⟩ := hsupp (some x) _ hi.ne'
    obtain rfl := hι'.injective hyy
    set κ := c x.1 x.2
    have hy0 : κ y' 0 = 0 := apply_eq_zero_of_mem_frontier
      (L := fun p : EuclideanSpace ℝ (Fin 3) => p 0)
      (by fun_prop) (hside x.1 x.2) hy' hy
    set γ : ℝ → P := fun t => κ.symm (κ y' + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    have hline : Continuous fun t : ℝ => κ y' + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
      fun_prop
    have hγ0 : γ 0 = y' := by simp [γ, κ.left_inv hy']
    have hγt : ∀ᶠ t in 𝓝 (0 : ℝ),
        κ y' + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ κ.target :=
      (hline.tendsto' 0 (κ y') (by simp)).eventually_mem
        (κ.open_target.mem_nhds (κ.map_source hy'))
    have hγs : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ 0 :=
      ((contMDiffOn_symm_of_mem_maximalAtlas (hc x.1 x.2)).contMDiffAt
        (κ.open_target.mem_nhds (by simpa using κ.map_source hy'))).comp (0 : ℝ)
        (ContDiff.contMDiff (by fun_prop)).contMDiffAt
    have hιγ : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ (ι ∘ γ) 0 := hι.contMDiff.contMDiffAt.comp 0 hγs
    have hd : HasDerivAt (f ∘ (ι ∘ γ)) 0 0 := by
      have h1 : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) f ((ι ∘ γ) 0) :=
        hf.mdifferentiableAt (by simp)
      have h2 := mfderiv_comp (0 : ℝ) h1 (hιγ.mdifferentiableAt (by simp))
      rw [show (ι ∘ γ) 0 = ι y' from congrArg ι hγ0, h0, mfderiv_eq_fderiv] at h2
      have h3 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (f ∘ (ι ∘ γ)) 0 := hf.contMDiffAt.comp 0 hιγ
      have h4 := (h3.contDiffAt.differentiableAt (by simp)).hasDerivAt
      rwa [show deriv (f ∘ (ι ∘ γ)) 0 = 0 by rw [← fderiv_apply_one_eq_deriv, h2]; rfl] at h4
    -- the function grows linearly along the line
    have hlow : ∀ᶠ t in 𝓝[>] (0 : ℝ), ρ (some x) (ι y') / 2 * t ≤ f (ι (γ t)) := by
      have hcont : ContinuousAt (fun t => ρ (some x) (ι (γ t))) 0 :=
        (ρ (some x)).contMDiff.continuous.continuousAt.comp hιγ.continuousAt
      filter_upwards [mem_nhdsWithin_of_mem_nhds hγt, mem_nhdsWithin_of_mem_nhds
        (hcont.eventually (eventually_gt_nhds (show ρ (some x) (ι y') / 2 < ρ (some x) (ι (γ 0)) by
          rw [hγ0]; linarith))), self_mem_nhdsWithin] with t ht hρt (ht0 : 0 < t)
      have hval : κ (γ t) 0 = t := by
        simp only [γ, κ.right_inv ht]
        simp [hy0]
      have hnV : γ t ∉ V := fun h => by
        have := (hside x.1 x.2 _ (κ.map_target ht)).1 h
        rw [hval] at this
        linarith
      have hge : g (some x) (ι (γ t)) = t := by
        show κ (σ.symm (ι (γ t))) 0 = t
        rw [hσι, hval]
      calc ρ (some x) (ι y') / 2 * t ≤ ρ (some x) (ι (γ t)) * t :=
            mul_le_mul_of_nonneg_right hρt.le ht0.le
        _ ≤ f (ι (γ t)) := (congrArg _ hge.symm).trans_le
            (single_le_finsum (some x) (hfin _) (hnn _ hnV))
    have hf0 : f (ι (γ 0)) = 0 := by rw [hγ0]; exact hzero y' hy
    have hslope := hd.tendsto_slope_zero_right
    have := ge_of_tendsto hslope (hlow.and self_mem_nhdsWithin |>.mono
      fun t ⟨ht, (ht0 : 0 < t)⟩ => by
      show ρ (some x) (ι y') / 2 ≤ t⁻¹ • ((f ∘ (ι ∘ γ)) (0 + t) - (f ∘ (ι ∘ γ)) 0)
      simp only [comp_apply, zero_add, hf0, sub_zero, smul_eq_mul]
      rw [le_inv_mul_iff₀ ht0]
      linarith)
    linarith
  obtain ⟨w, hw, hw1⟩ := Manifold.exists_field_mfderiv_eq_one hf hKc hreg
  refine ⟨f, w, hf, hw, hsides, fun q hq hfq => ?_⟩
  obtain ⟨y, rfl⟩ : q ∈ range ι := hι.range_eq ▸ hq
  exact lt_of_lt_of_eq one_pos (hw1 _ (mem_image_of_mem ι ((hsides y).2.2 hfq))).symm

end FloerTheory.BorderedSides
