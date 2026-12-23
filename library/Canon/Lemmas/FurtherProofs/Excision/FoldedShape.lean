/-
Metrics and fields on the new side of an excision that fit those of the old one.
-/
import Canon.Lemmas.FurtherProofs.Excision.FlatShape
import Canon.Lemmas.FurtherProofs.Excision.FoldedField

/-!
# The new side of an excision

Functions that make a metric on the old side of an excision and a field there, standard in the
collars and the same in both, give functions and a field of the new side.  Their metrics and fields
of length one fit.

## Main definitions

* `FarTopology.Excision.FlatShape.push`: the functions and the field of the new side.

## Main results

* `FarTopology.Excision.FlatShape.isMatched`: the metrics and fields fit.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb GaugeAnalysis.TwistedLinkAtlas
open GaugeAnalysis.ExcisionDataExample (exists_torusCoord)

noncomputable section

namespace FarTopology.Excision

variable {X X' : TwistedLink} {D : TorusExcision X X'} {ι : Type}

theorem TorusExcision.fold_cut {y : X.Y} (hy : y ∉ D.tori) : D.fold (D.cut y) = y := by
  rw [D.fold_of_notMem (D.mapsTo_cut hy), D.uncut_cut y hy]

/-- A smooth function of the old side read on the new one, off the tori. -/
theorem TorusExcision.mfderiv_comp_fold {G : X.Y → ℝ} (hG : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ G) {y : X'.Y}
    (hy : y ∉ D.symm.tori) (v : TangentSpace (𝓡 3) y) :
    mfderiv (𝓡 3) 𝓘(ℝ) (G ∘ D.fold) y v =
      mfderiv (𝓡 3) 𝓘(ℝ) G (D.uncut y) (mfderiv (𝓡 3) (𝓡 3) D.uncut y v) := by
  have he : G ∘ D.fold =ᶠ[𝓝 y] G ∘ D.uncut := by
    filter_upwards [(isClosed_tori D.symm).isOpen_compl.mem_nhds hy] with z hz
    exact congrArg G (D.fold_of_notMem hz)
  exact (DFunLike.congr_fun (he.mfderiv_eq (I := 𝓡 3) (I' := 𝓘(ℝ))) v).trans (DFunLike.congr_fun
    (mfderiv_comp (g := G) (f := D.uncut) y (hG.mdifferentiableAt (by simp))
      ((D.symm.isLocalDiffeomorphAt_cut hy).mdifferentiableAt (by simp))) v)

/-- Near the new tori the functions are those near the old ones. -/
theorem IsShared.comp_fold_collar {G : X.Y → ℝ} (hG : IsShared D.collar G) (k : Fin 2)
    {q : Coord 3} (hq : |q 2| ≤ 1) :
    (G ∘ D.fold) ∘ D.collar' k ∘ torusCoord =ᶠ[𝓝 q] G ∘ D.collar k ∘ torusCoord := by
  have hc : ContinuousAt (fun z : Coord 3 => |z 2|) q := by fun_prop
  filter_upwards [hc.eventually (gt_mem_nhds (by linarith : |q 2| < 3 / 2))] with z hz
  exact hG.comp_fold k (p := torusCoord z) hz

variable [Fintype ι] {f g : X.Y → ℝ} (S : FlatShape X D.collar f g ι)

/-- The functions of the new side are an immersion. -/
theorem FlatShape.immersed_fold (hF : ∀ a, IsShared D.collar (S.toFun a)) (y : X'.Y)
    (v : TangentSpace (𝓡 3) y)
    (hv : ∀ a, mfderiv (𝓡 3) 𝓘(ℝ) (S.toFun a ∘ D.fold) y v = 0) : v = 0 := by
  by_cases hy : y ∈ D.symm.tori
  · obtain ⟨k, q, hq, rfl⟩ := exists_coord_of_mem_coreTori hy
    have hq1 : |q 2| ≤ 1 := by rw [hq]; norm_num
    have hl := D.isCollarPair'.isLocalDiffeomorphAt_coord k q
    obtain ⟨w, rfl⟩ := (hl.mfderivToContinuousLinearEquiv (by simp)).surjective v
    have hw : ∀ a, fderiv ℝ (S.toFun a ∘ D.collar k ∘ torusCoord) q w = 0 := fun a => by
      have h1 := mfderiv_comp (g := S.toFun a ∘ D.fold) (f := D.collar' k ∘ torusCoord) q
        (((hF a).contMDiff_comp_fold (S.smooth a)).mdifferentiableAt (by simp))
        (hl.mdifferentiableAt (by simp))
      rw [((hF a).comp_fold_collar k hq1).mfderiv_eq, mfderiv_eq_fderiv] at h1
      exact (DFunLike.congr_fun h1 w).trans (hv a)
    have h2 := S.length_collar k q hq1 w
    simp only [hw] at h2
    have hw0 : (show Coord 3 from w) = 0 := norm_eq_zero.1 (by simpa using h2.symm)
    exact (congrArg _ hw0).trans (map_zero _)
  · have h := S.immersed (D.uncut y) (mfderiv (𝓡 3) (𝓡 3) D.uncut y v) fun a => by
      rw [← D.mfderiv_comp_fold (S.smooth a) hy]
      exact hv a
    exact (D.symm.isInvertible_mfderiv_cut hy).bijective.1 (h.trans (map_zero _).symm)

/-- **The shape and field of the new side** of an excision, from one of the old side with the same
functions on the two collars. -/
def FlatShape.push (hf : IsShared D.collar f) (hg : IsShared D.collar g)
    (hw : IsShared D.collar S.weight) (hF : ∀ a, IsShared D.collar (S.toFun a)) :
    FlatShape X' D.collar' (f ∘ D.fold) (g ∘ D.fold) ι where
  smooth_left := hf.contMDiff_comp_fold S.smooth_left
  smooth_right := hg.contMDiff_comp_fold S.smooth_right
  toFun a := S.toFun a ∘ D.fold
  smooth a := (hF a).contMDiff_comp_fold (S.smooth a)
  immersed := S.immersed_fold hF
  weight := S.weight ∘ D.fold
  smooth_weight := hw.contMDiff_comp_fold S.smooth_weight
  weight_nonneg y := S.weight_nonneg _
  weight_pos y hy := by
    have hT := D.isCollarPair'.notMem_coreTori_of_mem_link hy
    refine S.weight_pos _ ?_
    rw [D.fold_of_notMem hT]
    exact (D.symm.cut_mem_link_iff hT).2 hy
  weight_eq_zero y hy hfy hgy := by
    by_cases hT : y ∈ D.symm.tori
    · obtain ⟨k, θ, rfl⟩ := mem_iUnion.1 hT
      have ho : IsOpen {p : TorusLine | |p.2| < 1} := isOpen_lt (by fun_prop) continuous_const
      filter_upwards [((D.isCollarPair'.1 k).1.isOpenMap _ ho).mem_nhds
        (mem_image_of_mem _ (by simp : ((θ, 0) : TorusLine) ∈ {p : TorusLine | |p.2| < 1}))]
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨q, hq, rfl⟩ := exists_torusCoord p
      have hq1 : |q 2| ≤ 1 := le_of_lt hp
      exact (hw.comp_fold_collar k hq1).self_of_nhds.trans (S.weight_collar k q hq1)
    · have ho := (isClosed_tori D.symm).isOpen_compl.mem_nhds hT
      simp only [Function.comp_apply, D.fold_of_notMem hT] at hfy hgy
      have h := S.weight_eq_zero _ (mt (D.symm.cut_mem_link_iff hT).1 hy) hfy hgy
      filter_upwards [(D.contMDiffOn_uncut.contMDiffAt ho).continuousAt.eventually h, ho]
        with z hz hz'
      rw [Function.comp_apply, D.fold_of_notMem hz']
      exact hz
  covered := D.exists_boxCover S.covered (fun y hy => congrArg f (D.fold_cut hy))
    fun y hy => congrArg g (D.fold_cut hy)
  field := D.pushField S.field
  smooth_field := D.contMDiff_pushField S.smooth_field S.field_collar
  field_ne_zero y h := by
    by_cases hT : y ∈ D.symm.tori
    · obtain ⟨k, q, hq, rfl⟩ := exists_coord_of_mem_coreTori hT
      have hl := D.isCollarPair'.isLocalDiffeomorphAt_coord k q
      have h1 := (D.pushField_collar S.field_collar k (by rw [hq]; norm_num)).symm.trans h
      have h2 : (EuclideanSpace.single 2 (1 : ℝ) : Coord 3) = 0 :=
        (hl.mfderivToContinuousLinearEquiv (by simp)).injective (h1.trans (map_zero _).symm)
      simpa using congrArg (fun v : Coord 3 => v 2) h2
    · refine S.field_ne_zero (D.uncut y) ?_
      rw [← D.mfderiv_uncut_pushField (V := S.field) hT, h]
      exact map_zero _
  tangent p hp := by
    have hT := D.isCollarPair'.notMem_coreTori_of_mem_link hp
    have ho := (isClosed_tori D.symm).isOpen_compl.mem_nhds hT
    filter_upwards [(D.contMDiffOn_uncut.contMDiffAt ho).continuousAt.eventually
      (S.tangent _ ((D.symm.cut_mem_link_iff hT).2 hp)), ho] with z hz hz'
    rw [D.mfderiv_comp_fold S.smooth_left hz', D.mfderiv_comp_fold S.smooth_right hz',
      D.mfderiv_uncut_pushField hz']
    exact hz
  weight_collar k q hq :=
    (hw.comp_fold_collar k hq).self_of_nhds.trans (S.weight_collar k q hq)
  length_collar k q hq w := by
    rw [← S.length_collar k q hq w]
    exact Finset.sum_congr rfl fun a _ => by rw [((hF a).comp_fold_collar k hq).fderiv_eq]
  field_collar k q hq := D.pushField_collar S.field_collar k hq

/-- The metrics and fields of the two sides fit. -/
theorem FlatShape.isMatched (hf : IsShared D.collar f) (hg : IsShared D.collar g)
    (hw : IsShared D.collar S.weight) (hF : ∀ a, IsShared D.collar (S.toFun a)) :
    D.IsMatched S.unitField (S.push hf hg hw hF).unitField where
  isFlatNear := S.isFlatNear D.isCollarPair
  isFlatNear' := (S.push hf hg hw hF).isFlatNear D.isCollarPair'
  isCovered := by
    refine S.isCovered D _ (fun y hy => ⟨fun a => congrArg (S.toFun a) (D.fold_cut hy),
      congrArg S.weight (D.fold_cut hy), congrArg f (D.fold_cut hy), congrArg g (D.fold_cut hy),
      D.cut_mem_link_iff hy⟩) fun y hy => ?_
    have hy' := D.mapsTo_cut hy
    refine (D.symm.isInvertible_mfderiv_cut hy').bijective.1 ?_
    refine Eq.trans ?_ (D.mfderiv_uncut_pushField (V := S.field) hy').symm
    have he : D.uncut ∘ D.cut =ᶠ[𝓝 y] id := by
      filter_upwards [(isClosed_tori D).isOpen_compl.mem_nhds hy] with z hz using D.uncut_cut z hz
    have hc := mfderiv_comp (g := D.uncut) (f := D.cut) y
      ((D.symm.isLocalDiffeomorphAt_cut hy').mdifferentiableAt (by simp))
      ((D.isLocalDiffeomorphAt_cut hy).mdifferentiableAt (by simp))
    rw [he.mfderiv_eq, mfderiv_id] at hc
    exact (DFunLike.congr_fun hc (S.field y)).symm.trans
      (congrArg (fun z => (S.field z : Coord 3)) (D.uncut_cut y hy)).symm
  isCovered' := by
    refine (S.push hf hg hw hF).isCovered D.symm S (fun y hy => ?_) fun y hy =>
      D.mfderiv_uncut_pushField hy
    have e := D.fold_of_notMem hy
    exact ⟨fun a => congrArg (S.toFun a) e.symm, congrArg S.weight e.symm, congrArg f e.symm,
      congrArg g e.symm, D.symm.cut_mem_link_iff hy⟩

end FarTopology.Excision
