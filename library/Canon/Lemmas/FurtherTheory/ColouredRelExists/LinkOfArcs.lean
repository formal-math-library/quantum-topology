/-
A compact set of a manifold which is near each point a regular arc is the image of a link.
-/
import Canon.Lemmas.Skein.StripGraph.SmoothLoops

/-!
# The link on a compact set of local arcs

The curves under the framed link of `Skein.exists_framedLink_of_isLocalArc`, as a link.

## Main results

* `FurtherTheory.ColouredRelExists.exists_link_of_isLocalArc`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Skein

noncomputable section

namespace FurtherTheory.ColouredRelExists

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

/-- **The link on a compact set of local arcs.**  A compact set which near each of its points is a
regular embedded arc is the image of a link. -/
theorem exists_link_of_isLocalArc [FiniteDimensional ℝ E] [IsManifold I ∞ X] [T2Space X]
    {C : Set X} (hC : IsCompact C) (harc : ∀ y ∈ C, IsLocalArc I C y) :
    ∃ (m : ℕ) (K : Knot.Link I X m), K.carrier = C := by
  obtain ⟨W, N, ρ₀, hCW, hρ₀, himm₀⟩ := exists_immersion_nhds_of_isCompact (I := I) hC
  have himm : ∀ z : W, Function.Injective
      (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (ρ₀ ∘ Subtype.val) z) := fun z => by
    rw [mfderiv_comp z (hρ₀.mdifferentiable (by simp) _)
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero),
      Manifold.mfderiv_opens_subtype_val]
    exact himm₀ z z.2
  have hval : (Subtype.val : W → X) '' (Subtype.val ⁻¹' C) = C :=
    Subset.antisymm (image_preimage_subset _ _) fun z hz => ⟨⟨z, hCW hz⟩, hz, rfl⟩
  have hcur : BranchedCover.IsSmoothCurves I (Subtype.val ⁻¹' C : Set W) := by
    refine ⟨?_, fun y hy => ?_⟩
    · rw [Topology.IsInducing.subtypeVal.isCompact_iff]
      exact hval.symm ▸ hC
    obtain ⟨U, γ, hU, hyU, hγ, hreg, hinj, himg⟩ := harc y hy
    -- squeeze the arc into the neighbourhood
    obtain ⟨t, ht, hty⟩ : (y : X) ∈ γ '' Ioo (-1) 1 := himg ▸ ⟨hy, hyU⟩
    obtain ⟨b, hb, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem
      (isOpen_Ioo.mem_nhds ht) (hγ.continuous.continuousAt.preimage_mem_nhds
        (W.2.mem_nhds (show γ t ∈ (W : Set X) from hty ▸ y.2))))
    let ψ : ℝ → ℝ := fun u => t + b / 2 * Real.sin u
    have hψd : ContDiff ℝ ∞ ψ := contDiff_const.add (contDiff_const.mul Real.contDiff_sin)
    have hψm : ∀ u, ψ u ∈ Metric.ball t b := fun u => by
      have h1 := Real.abs_sin_le_one u
      rw [Metric.mem_ball, Real.dist_eq]
      simp only [ψ, add_sub_cancel_left, abs_mul, abs_of_pos (half_pos hb)]
      nlinarith [abs_nonneg (Real.sin u)]
    have hmono : StrictMonoOn ψ (Icc (-1) 1) := fun u hu w hw huw => by
      have hpi : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
      have := Real.strictMonoOn_sin (a := u) ⟨by linarith [hu.1], by linarith [hu.2]⟩ (b := w)
        ⟨by linarith [hw.1], by linarith [hw.2]⟩ huw
      simp only [ψ]
      nlinarith
    have hJimg : ψ '' Ioo (-1) 1 = Ioo (ψ (-1)) (ψ 1) := by
      refine Subset.antisymm ?_
        (intermediate_value_Ioo (by norm_num) hψd.continuous.continuousOn)
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨hmono (left_mem_Icc.2 (by norm_num)) (Ioo_subset_Icc_self hu) hu.1,
        hmono (Ioo_subset_Icc_self hu) (right_mem_Icc.2 (by norm_num)) hu.2⟩
    let δ : ℝ → W := fun u => ⟨γ (ψ u), (hball (hψm u)).2⟩
    classical
    let g : X → W := fun z => if h : z ∈ W then ⟨z, h⟩ else y
    have hg : (fun z : W => g z) = id := funext fun z => dif_pos z.2
    have hδg : δ = g ∘ (γ ∘ ψ) := funext fun u => (congrFun hg (δ u)).symm
    have hδ : ContMDiff 𝓘(ℝ, ℝ) I ∞ δ := fun u => by
      rw [hδg]
      exact ((contMDiffAt_subtype_iff (x := δ u)).1 (hg ▸ contMDiffAt_id)).comp u
        ((hγ.comp hψd.contMDiff) u)
    set T := Icc (-1 : ℝ) 1 \ Ioo (ψ (-1)) (ψ 1)
    have hT : IsClosed (γ '' T) :=
      ((isCompact_Icc.diff isOpen_Ioo).image hγ.continuous).isClosed
    have hsub : Ioo (ψ (-1)) (ψ 1) ⊆ Ioo (-1) 1 := by
      rw [← hJimg]
      rintro _ ⟨u, -, rfl⟩
      exact (hball (hψm u)).1
    refine ⟨Subtype.val ⁻¹' (U \ γ '' T), δ, (hU.sdiff hT).preimage continuous_subtype_val,
      ⟨hyU, ?_⟩, hδ, fun u hu h => ?_, ?_, ?_⟩
    · rintro ⟨w, hw, hwy⟩
      refine hw.2 ?_
      rw [hinj hw.1 (Ioo_subset_Icc_self ht) (hwy.trans hty.symm)]
      have : 0 < Real.sin 1 :=
        Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
      constructor <;> simp only [ψ, Real.sin_neg] <;> nlinarith
    · have h1 := mfderiv_comp_ne_zero_of_hasDerivAt (hγ.mdifferentiable (by simp) (ψ u))
        (((Real.hasDerivAt_sin u).const_mul (b / 2)).const_add t)
        (mul_pos (half_pos hb) (Real.cos_pos_of_mem_Ioo
          ⟨by linarith [hu.1, Real.pi_gt_three], by linarith [hu.2, Real.pi_gt_three]⟩)).ne'
        (hreg _ (hball (hψm u)).1)
      refine h1 ?_
      rw [show γ ∘ ψ = Subtype.val ∘ δ from rfl,
        mfderiv_comp u ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
          (hδ.mdifferentiable (by simp) u), h]
      exact ContinuousLinearMap.comp_zero _
    · intro u hu w hw huw
      exact hmono.injOn hu hw (hinj (Ioo_subset_Icc_self (hball (hψm u)).1)
        (Ioo_subset_Icc_self (hball (hψm w)).1) (congrArg Subtype.val huw))
    · ext z
      constructor
      · rintro ⟨u, hu, rfl⟩
        have h1 : γ (ψ u) ∈ C ∩ U := himg ▸ mem_image_of_mem γ (hball (hψm u)).1
        refine ⟨h1.1, h1.2, ?_⟩
        rintro ⟨w, hw, hwu⟩
        exact hw.2 (hinj hw.1 (Ioo_subset_Icc_self (hball (hψm u)).1) hwu ▸
          hJimg ▸ mem_image_of_mem ψ hu)
      · rintro ⟨hzC, hzU, hzT⟩
        obtain ⟨w, hw, hwz⟩ : (z : X) ∈ γ '' Ioo (-1) 1 := himg ▸ ⟨hzC, hzU⟩
        have hwJ : w ∈ Ioo (ψ (-1)) (ψ 1) := by
          by_contra hn
          exact hzT ⟨w, ⟨Ioo_subset_Icc_self hw, hn⟩, hwz⟩
        obtain ⟨u, hu, rfl⟩ : w ∈ ψ '' Ioo (-1) 1 := hJimg.symm ▸ hwJ
        exact ⟨u, hu, Subtype.ext hwz⟩
  obtain ⟨m, K, hK⟩ := BranchedCover.exists_link_of_immersion hcur
    (hρ₀.comp contMDiff_subtype_val) himm
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t => ((K i t : W) : X) := fun i =>
    contMDiff_subtype_val.comp (K.contMDiff i)
  let K' : Knot.Link I X m :=
    { toFun := fun i t => (K i t : X)
      contMDiff' := hsm
      periodic' := fun i t => congrArg Subtype.val (K.periodic i t)
      mfderiv_ne_zero' := fun i t h => by
        rw [show (fun t => ((K i t : W) : X)) = Subtype.val ∘ K i from rfl,
          mfderiv_comp t (contMDiff_subtype_val.mdifferentiableAt (n := 1) one_ne_zero)
            ((K.contMDiff i).mdifferentiable (by simp) t),
          Manifold.mfderiv_opens_subtype_val] at h
        exact K.mfderiv_ne_zero i t (ContinuousLinearMap.ext fun v => DFunLike.congr_fun h v)
      injective' := fun i j u w h => K.injective (Subtype.ext h) }
  have hK' : K'.carrier = C := by
    have : K'.carrier = Subtype.val '' K.carrier := by
      simp only [Knot.Link.carrier, image_iUnion, ← range_comp]
      rfl
    rw [this, hK]
    exact hval
  exact ⟨m, K', hK'⟩

end FurtherTheory.ColouredRelExists
