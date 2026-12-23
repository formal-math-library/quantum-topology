/-
The diagram of a copy of the cut model on the decomposed surface.
-/
import Canon.Lemmas.FloerTheory.SuturedDecomposition.DecomposedDiagram.Proofs.CopyDiagram.Circles
import Canon.Lemmas.FloerTheory.SuturedDecomposition.DecomposedDiagram.Proofs.CopyDiagram.Field
import Canon.Lemmas.BorderedFloer.DiagramExistence.LevelDisc
import Canon.Lemmas.FloerAnalysis.MOV.Transport
import Canon.Lemmas.Sutured.Decomposition.OuterGenerators

/-!
# The diagram of a copy of the cut model

A sutured manifold identified with the region of a cut model of an adapted diagram has a balanced
diagram on the decomposed surface, with the two lifted families as circles.

## Main results

* `FarFloer.Sutured.CutData.exists_diagram`
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.Sutured.CutData

open _root_.Sutured

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {C : SurfaceCut D.Surface}
  {S : DecomposingSurface γ} {K : CutData D C S}
  {MN : Type} [TopologicalSpace MN] [ChartedSpace (EuclideanHalfSpace 3) MN]
  [IsManifold (𝓡∂ 3) ∞ MN] [CompactSpace MN] [T2Space MN]
  {oN : Manifold.Orientation (𝓡∂ 3) MN} {γN : SuturedManifold oN} {e : MN → M} {a : ℝ}
  (hK : K.IsModelCopy γN e a)

include hK

/-- Vectors that go to a positive frame under the identification are a positive frame. -/
theorem IsModelCopy.isPositiveFrame_of_image {q : MN} (hq : (𝓡∂ 3).IsInteriorPoint q)
    {v : Fin 3 → TangentSpace (𝓡∂ 3) q}
    (h : IsPositiveFrame o (e q) fun i => mfderiv (𝓡∂ 3) (𝓡∂ 3) e q (v i)) :
    IsPositiveFrame oN q v := by
  obtain ⟨A, hA, hor⟩ := hK.preservesAt q hq
  obtain ⟨b, hb, hbo⟩ := h
  refine ⟨b.map A.symm, fun i => ?_, ?_⟩
  · rw [Module.Basis.map_apply, hb]
    exact (congrArg A.symm (hA _).symm).trans (A.symm_apply_apply _)
  · rw [Module.Basis.orientation_map, hbo]
    refine (congrArg (_root_.Orientation.map _ A.symm) hor.symm).trans ?_
    rw [← _root_.Orientation.map_symm]
    exact (congrArg (_root_.Orientation.map _ A).symm
      (DFunLike.congr_fun (_root_.Orientation.reindex_refl ℝ _) _)).trans
      ((_root_.Orientation.map _ A).symm_apply_apply _)

/-- The middle level of the copy is the decomposed surface. -/
theorem IsModelCopy.exists_surface {w : ∀ q : MN, TangentSpace (𝓡∂ 3) q} {f : MN → ℝ}
    (hf : ∀ q, f q = 0 ↔ K.level (e q) = 0)
    (hw : ∀ q, K.level (e q) = 0 → 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) K.level (e q)
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) e q (w q)))) :
    ∃ ι : C.Decomposed → MN, Topology.IsEmbedding ι ∧ ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ ι ∧
      (∀ z, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι z)) ∧
      range ι = {q | q ∈ (𝓡∂ 3).interior MN ∧ f q = 0} ∧
      (∀ z, IsPositiveFrame oN (ι z) ![w (ι z), mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι z (1 : ℂ),
        mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι z Complex.I]) ∧
      ∀ z, K.level (e (ι z)) = 0 ∧ ∃ z' t, D.IsOnPiece C S z' t (e (ι z)) ∧
        (1 / 2 ≤ K.rho z → z' = z) ∧ (1 / 2 ≤ K.rho z' → z' = z) := by
  obtain ⟨j, hjs, hje, hjr, hjpos, hjpc⟩ := K.exists_middle
  have hδ := K.isCutModel.delta_mem
  have hpre : ∀ z, ∃ q, (𝓡∂ 3).IsInteriorPoint q ∧ e q = j z := fun z => by
    obtain ⟨hU, hR, hH⟩ := hjr.subset (mem_range_self z)
    exact hK.exists_preimage hU (by rwa [hH, K.isBandProfile.steepProfile_zero])
  choose ι hιi hιe using hpre
  have hej : e ∘ ι = j := funext hιe
  have hιc : Continuous ι := hK.isEmbedding.isInducing.continuous_iff.2 (hej ▸ hjs.continuous)
  have hιs : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ ι := fun z => by
    obtain ⟨Ψ, hqΨ, hΨ⟩ := hK.isLocalDiffeomorphAt (hιi z)
    have hjz : j z = Ψ (ι z) := (hιe z).symm.trans (hΨ hqΨ)
    refine ((Ψ.symm.contMDiffOn_toFun.contMDiffAt (Ψ.open_target.mem_nhds
      (hjz ▸ Ψ.map_source hqΨ))).comp z (hjs z)).congr_of_eventuallyEq ?_
    filter_upwards [hιc.continuousAt.eventually (Ψ.open_source.mem_nhds hqΨ)] with y hy
    rw [Function.comp_apply, ← hιe y, hΨ hy]
    exact (Ψ.left_inv hy).symm
  have hd : ∀ z (v : ℂ), (show E3 from mfderiv (𝓡∂ 3) (𝓡∂ 3) e (ι z)
      (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) ι z v)) = mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) j z v := fun z v => by
    rw [← hej]
    exact (_root_.mfderiv_comp_apply z ((hK.contMDiff _).mdifferentiableAt (by simp))
      ((hιs z).mdifferentiableAt (by simp)) v).symm
  refine ⟨ι, Topology.IsEmbedding.of_comp hιc hK.contMDiff.continuous (hej ▸ hje), hιs,
    fun z u v huv => ?_, Subset.antisymm ?_ ?_, fun z => ?_, fun z => ⟨?_, ?_⟩⟩
  · refine _root_.Sutured.injective_of_isPositiveFrame (u := D.field (j z))
      (T := (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) j z : ℂ →L[ℝ] E3)) (hjpos z) ?_
    exact (hd z u).symm.trans ((congrArg (mfderiv (𝓡∂ 3) (𝓡∂ 3) e (ι z)) huv).trans (hd z v))
  · rintro _ ⟨z, rfl⟩
    refine ⟨hιi z, (hf _).2 ?_⟩
    rw [hιe]
    exact (hjr.subset (mem_range_self z)).2.2
  · rintro q ⟨hq, hq0⟩
    have hH := (hf q).1 hq0
    have hlt := (hK.isInteriorPoint_iff q).1 hq
    rw [hH, K.isBandProfile.steepProfile_zero] at hlt
    obtain ⟨z, hz⟩ := hjr.superset ⟨(hK.mem_domain q).1, hlt, hH⟩
    exact ⟨z, hK.isEmbedding.injective ((hιe z).trans hz)⟩
  · obtain ⟨hU, hR, hH⟩ := hjr.subset (mem_range_self z)
    have hdom : j z ∈ K.domain := ⟨hU, by linarith [hδ.1]⟩
    refine hK.isPositiveFrame_of_image (hιi z) ?_
    let l : TangentSpace (𝓡∂ 3) (e (ι z)) →L[ℝ] ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) K.level (e (ι z))
    have hl0 : ∀ v : ℂ, l (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) j z v) = 0 := fun v => by
      have h1 := _root_.mfderiv_comp_apply z ((K.isRegular.contMDiffOn_height.contMDiffAt
        (K.isOpen_domain.mem_nhds hdom)).mdifferentiableAt (by simp))
        ((hjs z).mdifferentiableAt (by simp)) v
      rw [show K.level ∘ j = fun _ => (0 : ℝ) from funext fun y =>
        (hjr.subset (mem_range_self y)).2.2, mfderiv_const] at h1
      show (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) K.level (e (ι z))
        (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) j z v)) = 0
      rw [hιe z]
      exact h1.symm
    have hframe : IsPositiveFrame o (e (ι z)) ![(show E3 from D.field (e (ι z))),
        (show E3 from mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) j z (1 : ℂ)),
        (show E3 from mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) j z Complex.I)] := by
      refine (isPositiveFrame_congr (hιe z).symm fun i => ?_).1 (hjpos z)
      fin_cases i
      · exact congrArg (fun y => (show E3 from D.field y)) (hιe z).symm
      all_goals rfl
    have hne : D.field (e (ι z)) ≠ 0 := fun h0 =>
      K.level_ne_zero_of_field_eq_zero h0 ((congrArg K.level (hιe z)).trans hH)
    refine (isPositiveFrame_congr rfl fun i => ?_).1 (isPositiveFrame_congr_kernel l
      (K.isRegular.mfderiv_height_pos _ (hιe z ▸ hU) (by rw [hιe z]; linarith [hδ.1]) hne)
      (hw (ι z) ((congrArg K.level (hιe z)).trans hH)) (hl0 1) (hl0 Complex.I) hframe)
    fin_cases i
    · rfl
    · exact (hd z 1).symm
    · exact (hd z Complex.I).symm
  · rw [hιe]
    exact (hjr.subset (mem_range_self z)).2.2
  · rw [hιe]
    exact hjpc z

/-- **The copy of a cut model has a diagram on the decomposed surface.** -/
theorem exists_diagram :
    ∃ (DN : BalancedDiagram γN) (hd : DN.size = D.size) (E : DN.Surface ≃ₜ C.Decomposed),
      MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (C.proj ∘ E) ∧
      (∀ k, E '' range (DN.lower k) = C.lowerLift (range ∘ D.lower) (Fin.cast hd k)) ∧
      ∀ k, E '' range (DN.upper k) = C.upperLift (range ∘ D.upper) (Fin.cast hd k) := by
  obtain ⟨w, f, aN, bN, hgl, haN, hbN, hf, hweq, hwpos⟩ := hK.exists_copyField
  obtain ⟨ι, hιe, hιs, hιi, hιr, hιpos, hmid⟩ := hK.exists_surface hf hwpos
  have hclosed : closure (range ι) ∩ (𝓡∂ 3).interior MN ⊆ range ι := fun q hq => by
    refine hιr.superset ⟨hq.2, ?_⟩
    exact closure_minimal (fun r hr => (hιr.subset hr).2)
      (isClosed_eq hgl.2.1.continuous continuous_const) hq.1
  obtain ⟨la, hla, hlap, hlar⟩ := exists_liftCircles C.pieceA C.contMDiff_liftA C.proj_liftA
    D.lower_isSmoothEmbedding fun k s =>
      disjoint_left.1 (K.adapted.disjoint_lower k) (mem_range_self s)
  obtain ⟨ub, hub, hubp, hubr⟩ := exists_liftCircles C.pieceB C.contMDiff_liftB C.proj_liftB
    D.upper_isSmoothEmbedding fun k s =>
      disjoint_left.1 (K.adapted.disjoint_upper k) (mem_range_self s)
  let DN : BalancedDiagram γN :=
    { size := D.size
      Surface := C.Decomposed
      inclusion := ι
      lower := la
      upper := ub
      field := w
      height := f
      lowerZero := aN
      upperZero := bN
      tori_eq_empty := hK.tori_eq
      isGradientLike := hgl
      isEmbedding := hιe
      contMDiff := hιs
      injective_mfderiv := hιi
      range_inclusion := hιr
      positive := hιpos
      lower_isSmoothEmbedding := hla
      upper_isSmoothEmbedding := hub
      range_lower := fun i => by
        rw [hlar i]
        exact hK.image_liftCircle hweq hmid (.inl ⟨rfl, rfl, rfl⟩) C.proj_liftA
          (fun z hz => K.isEndFunction.two_lt_lower i z hz)
          ((haN i).symm ▸ (D.isGradientLike.2.2.2.1 _).2 (Or.inl ⟨i, rfl⟩))
          ((haN i).symm ▸ D.range_lower i)
      range_upper := fun j => by
        rw [hubr j]
        exact hK.image_liftCircle hweq hmid (.inr ⟨rfl, rfl, rfl⟩) C.proj_liftB
          (fun z hz => K.isEndFunction.two_lt_upper j z hz)
          ((hbN j).symm ▸ (D.isGradientLike.2.2.2.1 _).2 (Or.inr ⟨j, rfl⟩))
          ((hbN j).symm ▸ D.range_upper j)
      transverse := fun i j s t hst h0 => by
        have hp : D.lower i s = D.upper j t := by rw [← hlap, ← hubp, hst]
        obtain ⟨c, hc, hcv⟩ := C.exists_mfderiv_proj (la i s)
        have hv : HeegaardFloer.velocity (D.lower i) s = c * HeegaardFloer.velocity (la i) s := by
          rw [show D.lower i = C.proj ∘ la i from funext fun r => (hlap i r).symm,
            FloerAnalysis.MOV.velocity_comp (hla i).contMDiff C.contMDiff_proj_real]
          exact hcv _
        have hu : HeegaardFloer.velocity (D.upper j) t = c * HeegaardFloer.velocity (ub j) t := by
          rw [show D.upper j = C.proj ∘ ub j from funext fun r => (hubp j r).symm,
            FloerAnalysis.MOV.velocity_comp (hub j).contMDiff C.contMDiff_proj_real, ← hst]
          exact hcv _
        refine D.transverse i j s t hp ?_
        rw [hv, hu, map_mul, mul_mul_mul_comm, ← Complex.normSq_eq_conj_mul_self,
          Complex.im_ofReal_mul, h0, mul_zero]
      lower_reaches := exists_boundary_mem_closure hιe hclosed D.contMDiff.continuous
        (fun p => (D.inclusion_mem_level p).1) D.isCurveFamily_lower D.lower_reaches
        (fun k => (hla k).contMDiff.continuous) hlap
      upper_reaches := exists_boundary_mem_closure hιe hclosed D.contMDiff.continuous
        (fun p => (D.inclusion_mem_level p).1) D.isCurveFamily_upper D.upper_reaches
        (fun k => (hub k).contMDiff.continuous) hubp }
  refine ⟨DN, rfl, Homeomorph.refl _, C.contMDiff_proj.mdifferentiable (by simp), fun k => ?_,
    fun k => ?_⟩
  · exact (image_id _).trans (hlar k)
  · exact (image_id _).trans (hubr k)

end FarFloer.Sutured.CutData

end
