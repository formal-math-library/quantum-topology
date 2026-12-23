/-
Outward frames along the boundary of a manifold, and the restriction of spin structures to it.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.Manifold.FrameVectorHomotopy
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Lemmas.Manifold.OutwardTransfer
import Canon.Lemmas.Surface.SpinFrameBundle
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Topology.PartitionOfUnity

/-!
# Outward frames along the boundary

Along a compact boundary there is a continuous field of outward vectors.  Put in front of the frames
of the boundary, it makes a map of oriented frame bundles, and along this map every spin structure
of the manifold restricts to a spin structure of its boundary.

## Main results

* `FurtherNotions.SpinSurface.exists_continuous_outward`: the outward field;
* `FurtherNotions.SpinSurface.exists_outwardFrames`: the map of frame bundles;
* `FurtherNotions.SpinSurface.isBoundaryOf_iff`, `FurtherNotions.SpinSurface.exists_isBoundaryOf`: the
  restriction of a spin structure to the boundary;
* `FurtherNotions.SpinSurface.isBoundary_restrictOpens`: the boundary of a manifold is the boundary of
  every open set around it.
-/

open scoped Manifold Topology
open Module Set Filter Function Manifold

noncomputable section

namespace FurtherNotions.SpinSurface

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H' W]

/-- The outward vectors at a point form a convex set. -/
theorem convex_isOutwardPointing (p : W) :
    Convex ℝ {v : E' | IsOutwardPointing J p (v : TangentSpace J p)} := by
  rintro v ⟨hb, ε, hε, hv⟩ w ⟨-, δ, hδ, hw⟩ a b ha hb' hab
  refine ⟨hb, min ε δ, lt_min hε hδ, fun t h0 h1 => ?_⟩
  have hc := J.convex_range.interior (hv t h0 (h1.trans_le (min_le_left _ _)))
    (hw t h0 (h1.trans_le (min_le_right _ _))) ha hb' hab
  convert hc using 1
  show extChartAt J p p - t • (a • v + b • w) =
    a • (extChartAt J p p - t • v) + b • (extChartAt J p p - t • w)
  have h2 : extChartAt J p p = (a + b) • extChartAt J p p := by rw [hab, one_smul]
  nth_rw 1 [h2]
  module

variable [IsManifold J 1 W]

/-- Near a boundary point there is a continuous field that points outward along the boundary. -/
theorem exists_outward_field [FiniteDimensional ℝ E'] {p₀ : W} (hb : J.IsBoundaryPoint p₀) :
    ∃ U : Set W, IsOpen U ∧ p₀ ∈ U ∧ ∃ ν : (p : W) → TangentSpace J p,
      ContinuousOn (fun p => (⟨p, ν p⟩ : TangentBundle J W)) U ∧
        ∀ p ∈ U, J.IsBoundaryPoint p → IsOutwardPointing J p (ν p) := by
  obtain ⟨v, ε, hε, hv⟩ : ∃ v : E', ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε →
      J (chartAt H' p₀ p₀) - t • v ∈ interior (range J) := by
    obtain ⟨v, -, ε, hε, hv⟩ := exists_isOutwardPointing hb
    exact ⟨v, ε, hε, hv⟩
  set c := chartAt H' p₀ with hc
  have hc' : c.MDifferentiable J J := mdifferentiable_chart p₀
  have hε2 : 0 < ε / 2 := by positivity
  set O : Set E' := (fun y => y - (ε / 2) • v) ⁻¹' interior (range J)
  have hO : IsOpen O := isOpen_interior.preimage (by fun_prop)
  let ν : (p : W) → TangentSpace J p := fun p => (mfderiv J J c.symm (c p) v : E')
  have hJO : IsOpen (J ⁻¹' O) := hO.preimage J.continuous
  refine ⟨c.source ∩ c ⁻¹' (J ⁻¹' O), c.isOpen_inter_preimage hJO,
    ⟨mem_chart_source H' p₀, hv _ hε2 (by linarith)⟩, ν, ?_, ?_⟩
  · let P : TangentBundle J W := ⟨p₀, 0⟩
    have h1 : ContinuousOn (fun p => (chartAt (ModelProd H' E') P).symm
        ((c p, v) : ModelProd H' E')) c.source :=
      (chartAt (ModelProd H' E') P).continuousOn_symm.comp
        (c.continuousOn.prodMk continuousOn_const) fun p hp =>
          (TangentBundle.mem_chart_target_iff _ _).2 (c.map_source hp)
    refine (h1.mono inter_subset_left).congr fun p hp => ?_
    have h2 := tangentMap_chart_symm (I := J) (p := P) (q := ⟨c p, v⟩) (c.map_source hp.1)
    have h3 : (⟨p, ν p⟩ : TangentBundle J W) = tangentMap J J c.symm ⟨c p, v⟩ :=
      Bundle.TotalSpace.ext (c.left_inv hp.1).symm HEq.rfl
    exact h3.trans h2
  · rintro p ⟨hp, hpO⟩ hpb
    have h3 : c.symm (c p) = p := c.left_inv hp
    have ht : c p ∈ c.target := c.map_source hp
    have hdiff : MDifferentiableAt J J c.symm (c p) := hc'.mdifferentiableAt_symm ht
    have hbij : Bijective (mfderiv J J c.symm (c p)) := hc'.symm.mfderiv_bijective ht
    have hpb' : J.IsBoundaryPoint (c.symm (c p)) := by rwa [h3]
    have hbd : J.IsBoundaryPoint (c p) := by
      by_contra hn
      have hi : J.IsInteriorPoint (c p) := (J.isInteriorPoint_or_isBoundaryPoint _).resolve_right hn
      obtain ⟨w, hw⟩ := exists_isOutwardPointing hpb'
      exact hw.notMem_range_mfderiv hi hdiff (hbij.2 w)
    have hout : IsOutwardPointing J (c p) (v : TangentSpace J (c p)) := by
      refine ⟨hbd, ε / 2, hε2, fun t h0 h1 => ?_⟩
      have h := J.convex_range.add_smul_mem_interior (x := J (c p)) (mem_range_self _)
        (y := -((ε / 2) • v)) (by rw [← sub_eq_add_neg]; exact hpO) (t := t / (ε / 2))
        ⟨by positivity, (div_le_one hε2).2 h1.le⟩
      rw [smul_neg, smul_smul, div_mul_cancel₀ _ hε2.ne', ← sub_eq_add_neg] at h
      exact h
    have h := hout.map_mfderiv hdiff hbij hpb'
    have key : ∀ q : W, q = p → IsOutwardPointing J q (ν p : E') → IsOutwardPointing J p (ν p) := by
      rintro q rfl h
      exact h
    exact key _ h3 h

/-- Along a map of a compact space into the boundary there is a continuous outward field. -/
theorem exists_continuous_outward [FiniteDimensional ℝ E'] {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {j : X → W} (hj : Continuous j)
    (hb : ∀ x, J.IsBoundaryPoint (j x)) :
    ∃ ν : (x : X) → TangentSpace J (j x),
      Continuous (fun x => (⟨j x, ν x⟩ : TangentBundle J W)) ∧
        ∀ x, IsOutwardPointing J (j x) (ν x) := by
  choose U hU hxU μ hμ hout using fun x => exists_outward_field (hb x)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => j ⁻¹' U x)
    (fun x => (hU x).preimage hj) fun x _ => mem_iUnion.2 ⟨x, hxU x⟩
  let a : Fin t.card → X := fun i => t.equivFin.symm i
  obtain ⟨f, hf, hsum, hf01, -⟩ := exists_continuous_sum_one_of_isOpen_isCompact
    (s := fun i => j ⁻¹' U (a i)) (fun i => (hU _).preimage hj) (isCompact_univ (X := X))
    fun x hx => by
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
      exact mem_iUnion.2 ⟨t.equivFin ⟨y, hy⟩, by simpa [a] using hxy⟩
  refine ⟨fun x => ∑ i, f i x • μ (a i) (j x),
    Bundle.continuous_totalSpace_sum_smul_of_tsupport (F := E') (E := TangentSpace J) Finset.univ hj
      (fun i _ => (f i).continuous) fun i _ y hy => ?_, fun x => ?_⟩
  · exact ((hμ (a i)).continuousAt ((hU _).mem_nhds (hf i hy))).comp hj.continuousAt
  · classical
    have h1 : ∑ i ∈ Finset.univ.filter fun i => f i x ≠ 0, f i x = 1 := by
      rw [Finset.sum_filter_ne_zero]
      have := hsum (mem_univ x)
      simpa using this
    have h2 := (convex_isOutwardPointing (J := J) (j x)).sum_mem
      (t := Finset.univ.filter fun i => f i x ≠ 0) (w := fun i => f i x)
      (z := fun i => (μ (a i) (j x) : E')) (fun i _ => (hf01 i x).1) h1 fun i hi =>
        hout (a i) (j x) (hf i (subset_tsupport _ (Finset.mem_filter.1 hi).2)) (hb x)
    rw [Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
      rw [show f i x = 0 by simpa using hi, zero_smul]] at h2
    exact h2

section Frames

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Manifold.Orientation I M} {oW : Manifold.Orientation J W} {j : M → W}

/-- An outward vector in front of a positive frame of the boundary makes a positive frame. -/
theorem isOrientedFrame_outward [BoundarylessManifold I M] (h : o.IsBoundary j oW)
    (hd : finrank ℝ E + 1 = finrank ℝ E') (p : OrientedFrameBundle o) {ν : TangentSpace J (j p.1.1)}
    (hν : IsOutwardPointing J (j p.1.1) ν) :
    IsOrientedFrame oW (j p.1.1, fun k =>
      (Fin.cons ⟨j p.1.1, ν⟩ fun i => tangentMap I J j (p.1.2 i) :
        Fin (finrank ℝ E + 1) → TangentBundle J W) (Fin.cast hd.symm k)) := by
  obtain ⟨⟨x, w⟩, hp⟩ := p
  obtain ⟨b, hb, hw⟩ : ∃ b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x),
    b.orientation = o.toFun x ∧ ∀ i, w i = ⟨x, b i⟩ := hp
  obtain rfl : w = fun i => ⟨x, b i⟩ := funext hw
  obtain ⟨hj, -, hrange, hinj, hd', hor⟩ := h
  let L : E →ₗ[ℝ] E' := (mfderiv I J j x : E →L[ℝ] E').toLinearMap
  let b' : Basis (Fin (finrank ℝ E)) ℝ E := b
  have hli : LinearIndependent ℝ (Fin.cons (ν : E') (L ∘ b') : Fin (finrank ℝ E + 1) → E') := by
    refine linearIndependent_finCons.2 ⟨b'.linearIndependent.map' L
      (LinearMap.ker_eq_bot.2 fun v w hvw => hinj x hvw), fun hmem => ?_⟩
    rw [range_comp, Submodule.span_image, b'.span_eq, Submodule.map_top] at hmem
    obtain ⟨u, hu⟩ := hmem
    exact hν.notMem_range_mfderiv BoundarylessManifold.isInteriorPoint
      ((hj x).mdifferentiableAt one_ne_zero) ⟨u, hu⟩
  let c : Basis (Fin (finrank ℝ E')) ℝ E' :=
    (basisOfLinearIndependentOfCardEqFinrank hli (by simpa using hd)).reindex (finCongr hd)
  have hc : ∀ k, c k = (Fin.cons (ν : E') (L ∘ b') : Fin (finrank ℝ E + 1) → E')
      (Fin.cast hd.symm k) := fun k => by
    simp only [c, Basis.reindex_apply, coe_basisOfLinearIndependentOfCardEqFinrank]
    rfl
  refine ⟨c, ?_, fun k => ?_⟩
  · refine (hor x b c ?_ fun i => ?_).1 hb
    · have h0 : c (Fin.cast hd 0) = ν := (hc _).trans rfl
      exact (congrArg (fun v : E' => IsOutwardPointing J (j x) v) h0).mpr hν
    · exact (hc _).trans rfl
  · show (Fin.cons ⟨j x, ν⟩ fun i => tangentMap I J j ⟨x, b i⟩ :
      Fin (finrank ℝ E + 1) → TangentBundle J W) (Fin.cast hd.symm k) = ⟨j x, c k⟩
    rw [hc]
    refine Fin.cases ?_ (fun i => ?_) (Fin.cast hd.symm k) <;> rfl

/-- **Outward frames.**  Along a compact oriented boundary there is a continuous map of frame
bundles that puts an outward vector in front of the frames of the boundary. -/
theorem exists_outwardFrames [FiniteDimensional ℝ E'] [BoundarylessManifold I M] [CompactSpace M]
    [T2Space M] (h : o.IsBoundary j oW) :
    ∃ (hd : finrank ℝ E + 1 = finrank ℝ E') (F : C(OrientedFrameBundle o, OrientedFrameBundle oW)),
      ∀ p, (F p).1.1 = j p.1.1 ∧
        IsOutwardPointing J (F p).1.1 (OrientedFrameBundle.vec (F p) (Fin.cast hd 0)) ∧
        ∀ i, (F p).1.2 (Fin.cast hd i.succ) =
          ⟨j p.1.1, mfderiv I J j p.1.1 (OrientedFrameBundle.vec p i)⟩ := by
  obtain ⟨hj, hemb, hrange, -, hd, -⟩ := id h
  obtain ⟨ν, hν, hout⟩ := exists_continuous_outward (J := J) hj.continuous fun x =>
    show j x ∈ J.boundary W from hrange ▸ mem_range_self x
  let f : OrientedFrameBundle o → Fin (finrank ℝ E + 1) → TangentBundle J W := fun p =>
    Fin.cons ⟨j p.1.1, ν p.1.1⟩ fun i => tangentMap I J j (p.1.2 i)
  have hf : ∀ k, Continuous fun p => f p k := by
    refine Fin.cases ?_ fun i => ?_
    · exact hν.comp (continuous_fst.comp continuous_subtype_val)
    · exact (hj.continuous_tangentMap (by simp)).comp
        ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val))
  refine ⟨hd, ⟨fun p => ⟨(j p.1.1, fun k => f p (Fin.cast hd.symm k)),
    isOrientedFrame_outward h hd p (hout p.1.1)⟩, ?_⟩, fun p => ⟨rfl, hout p.1.1, fun i => ?_⟩⟩
  · exact ((hj.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_pi fun k => hf _)).subtype_mk _
  · show tangentMap I J j (p.1.2 i) = _
    rw [← OrientedFrameBundle.totalSpaceMk_vec p i]
    rfl

/-- A map of frame bundles that puts a vector in front of the frames of the boundary carries the
loops that turn a plane of the frame to such loops, up to homotopy. -/
theorem homotopic_comp_rotationLoop {hd : finrank ℝ E + 1 = finrank ℝ E'}
    {F : C(OrientedFrameBundle o, OrientedFrameBundle oW)}
    (hF : ∀ p, (F p).1.1 = j p.1.1 ∧ ∀ i, (F p).1.2 (Fin.cast hd i.succ) =
      ⟨j p.1.1, mfderiv I J j p.1.1 (OrientedFrameBundle.vec p i)⟩)
    (p : OrientedFrameBundle o) {i k : Fin (finrank ℝ E)} (hik : i ≠ k)
    (hik' : Fin.cast hd i.succ ≠ Fin.cast hd k.succ) :
    (F.comp (OrientedFrameBundle.rotationLoop p i k hik)).Homotopic
      (OrientedFrameBundle.rotationLoop (F p) _ _ hik') := by
  have hvec : ∀ l, (OrientedFrameBundle.vec (F p) (Fin.cast hd l.succ) : E') =
      (mfderiv I J j p.1.1 (OrientedFrameBundle.vec p l) : E') := fun l =>
    congrArg (fun t : TangentBundle J W => (t.2 : E')) ((hF p).2 l)
  refine OrientedFrameBundle.homotopic_of_eq_off _ _ (Fin.cast hd 0) (fun z => ?_) fun z l hl => ?_
  · exact (hF _).1.trans (hF p).1.symm
  · obtain ⟨l, rfl⟩ : ∃ l' : Fin (finrank ℝ E), l = Fin.cast hd l'.succ := by
      have h0 : Fin.cast hd.symm l ≠ 0 := fun h => hl (Fin.ext (by simpa using congrArg Fin.val h))
      obtain ⟨l', hl'⟩ := Fin.exists_succ_eq.2 h0
      exact ⟨l', by rw [hl']; rfl⟩
    refine ((hF _).2 l).trans (Bundle.TotalSpace.ext (hF p).1.symm (heq_of_eq ?_))
    have e : ∀ m : Fin (finrank ℝ E), Fin.cast hd l.succ = Fin.cast hd m.succ ↔ l = m := by simp
    let L : E →L[ℝ] E' := mfderiv I J j p.1.1
    let v : Fin (finrank ℝ E) → E := OrientedFrameBundle.vec p
    let u : Fin (finrank ℝ E') → E' := OrientedFrameBundle.vec (F p)
    have hu : ∀ l, u (Fin.cast hd l.succ) = L (v l) := hvec
    show L (if l = i then (z : ℂ).re • v i + (z : ℂ).im • v k
        else if l = k then -(z : ℂ).im • v i + (z : ℂ).re • v k else v l) =
      if Fin.cast hd l.succ = Fin.cast hd i.succ then
        (z : ℂ).re • u (Fin.cast hd i.succ) + (z : ℂ).im • u (Fin.cast hd k.succ)
      else if Fin.cast hd l.succ = Fin.cast hd k.succ then
        -(z : ℂ).im • u (Fin.cast hd i.succ) + (z : ℂ).re • u (Fin.cast hd k.succ)
      else u (Fin.cast hd l.succ)
    simp only [e, hu]
    split_ifs <;> simp

/-- A spin structure of the manifold restricts to the boundary by pulling back its character along
a map of outward frames. -/
theorem isBoundaryOf_iff [ConnectedSpace M] [ConnectedSpace W] (h : o.IsBoundary j oW)
    (hE : 0 < finrank ℝ E) {hd : finrank ℝ E + 1 = finrank ℝ E'}
    {F : C(OrientedFrameBundle o, OrientedFrameBundle oW)}
    (hF : ∀ p, (F p).1.1 = j p.1.1 ∧
      IsOutwardPointing J (F p).1.1 (OrientedFrameBundle.vec (F p) (Fin.cast hd 0)) ∧
      ∀ i, (F p).1.2 (Fin.cast hd i.succ) =
        ⟨j p.1.1, mfderiv I J j p.1.1 (OrientedFrameBundle.vec p i)⟩)
    {p : OrientedFrameBundle o} (σ : SpinStructureB o p) (τ : SpinStructureB oW (F p)) :
    σ.IsBoundaryOf j F τ ↔ ∀ g, σ.1 g = τ.1 (FundamentalGroup.map F p g) :=
  ⟨fun hσ => hσ.2.2.2.2, fun hσ => ⟨h.1, h.2.1, h.2.2.1, ⟨hd, hF, fun x _ _ _ =>
    OrientedFrameBundle.exists_proj_eq o hE x⟩, hσ⟩⟩

/-- **Restriction to the boundary.**  Every spin structure of a manifold restricts to a spin
structure of its boundary. -/
theorem exists_isBoundaryOf [ConnectedSpace M] [ConnectedSpace W] (h : o.IsBoundary j oW)
    (hE : 0 < finrank ℝ E) {hd : finrank ℝ E + 1 = finrank ℝ E'}
    {F : C(OrientedFrameBundle o, OrientedFrameBundle oW)}
    (hF : ∀ p, (F p).1.1 = j p.1.1 ∧
      IsOutwardPointing J (F p).1.1 (OrientedFrameBundle.vec (F p) (Fin.cast hd 0)) ∧
      ∀ i, (F p).1.2 (Fin.cast hd i.succ) =
        ⟨j p.1.1, mfderiv I J j p.1.1 (OrientedFrameBundle.vec p i)⟩)
    (p : OrientedFrameBundle o) (τ : SpinStructureB oW (F p)) :
    ∃ σ : SpinStructureB o p, σ.IsBoundaryOf j F τ := by
  refine ⟨⟨τ.1.comp (FundamentalGroup.map F p), fun q i k hik g hg => ?_⟩,
    (isBoundaryOf_iff h hE hF _ τ).2 fun g => rfl⟩
  have hik' : Fin.cast hd i.succ ≠ Fin.cast hd k.succ := by simpa using hik
  exact τ.2 (F q) _ _ hik' _ ((hg.map F).of_homotopic
    (homotopic_comp_rotationLoop (fun p => ⟨(hF p).1, (hF p).2.2⟩) q hik hik'))

/-- The boundary of a manifold is the boundary of every open subset that contains it. -/
theorem isBoundary_restrictOpens (h : o.IsBoundary j oW) (U : TopologicalSpace.Opens W)
    (hU : ∀ x, j x ∈ U) : o.IsBoundary (fun x => (⟨j x, hU x⟩ : U)) (oW.restrictOpens U) := by
  obtain ⟨hj, hemb, hrange, hinj, hd, hor⟩ := h
  let i : M → U := fun x => ⟨j x, hU x⟩
  have hi : ContMDiff I J 1 i := contMDiff_opens_iff.2 hj
  have hder : ∀ x, (mfderiv I J i x : E →L[ℝ] E') = mfderiv I J j x := fun x => by
    have h1 := mfderiv_comp x ((contMDiff_subtype_val (n := 1) (I := J) (U := U)).mdifferentiableAt
      (x := i x) one_ne_zero) (hi.mdifferentiableAt (x := x) one_ne_zero)
    rw [mfderiv_opens_subtype_val] at h1
    exact h1.symm
  refine ⟨hi, hemb.codRestrict _ _, ?_, fun x => ?_, hd, fun x b c hc hbc => ?_⟩
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact (hrange ▸ mem_range_self y : j y ∈ J.boundary W)
    · intro hx
      obtain ⟨y, hy⟩ := (hrange ▸ (show (x : W) ∈ J.boundary W from hx) : (x : W) ∈ range j)
      exact ⟨y, Subtype.ext hy⟩
  · have := hinj x
    rw [← hder x] at this
    exact this
  · exact hor x b c hc fun k => (hbc k).trans (congrArg (fun L : E →L[ℝ] E' => L (b k)) (hder x))

end Frames

end FurtherNotions.SpinSurface
