/-
The boundary of a branched double cover of the ball.
-/
import Canon.Lemmas.BranchedCover.Unique
import Canon.Manifold.BranchedDoubleCoverBall
import Canon.Manifold3.BranchedCover
import Mathlib.Analysis.Normed.Module.Convex

/-!
# The boundary of a double cover of the ball

The part over the sphere of a double cover of the four-ball branched along a properly embedded
surface is a double cover of the sphere branched along the boundary of the surface: in the
half-space coordinates at a branch point on the sphere the squaring map keeps the face.  If the
surface is not empty the cover is preconnected, a branch point having only one point over it.

## Main results

* `Manifold.IsBranchedDoubleCoverOfBall.isDoubleBranchedCover_sphere`.
* `Manifold.IsBranchedDoubleCoverOfBall.preconnectedSpace`.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric Filter Topology

noncomputable section

namespace Manifold.IsBranchedDoubleCoverOfBall

/-- Euclidean four-space. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- The coordinates `(y₂ + i y₃, y₁)`. -/
def faceCoord (y : E₄) : ℂ × ℝ := (⟨y 2, y 3⟩, y 1)

/-- The point of the face `y₀ = 0` with given coordinates `(y₂ + i y₃, y₁)`. -/
def facePoint (w : ℂ × ℝ) : E₄ := !₂[0, w.2, w.1.re, w.1.im]

theorem continuous_faceCoord : Continuous faceCoord := by
  have : faceCoord = fun y : E₄ => (Complex.equivRealProdCLM.symm (y 2, y 3), y 1) :=
    funext fun y => Prod.ext (Complex.ext (by simp [faceCoord]) (by simp [faceCoord])) rfl
  rw [this]
  fun_prop

theorem continuous_facePoint : Continuous facePoint := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> (simp; fun_prop)

theorem facePoint_apply_zero (w : ℂ × ℝ) : facePoint w 0 = 0 := by simp [facePoint]

theorem faceCoord_facePoint (w : ℂ × ℝ) : faceCoord (facePoint w) = w := by
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [faceCoord, facePoint]

theorem facePoint_faceCoord {y : E₄} (h : y 0 = 0) : facePoint (faceCoord y) = y := by
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [faceCoord, facePoint, h]

theorem normalSquare_apply_zero (y : E₄) : normalSquare y 0 = y 0 := by simp [normalSquare]

theorem faceCoord_normalSquare (y : E₄) :
    faceCoord (normalSquare y) = ((faceCoord y).1 ^ 2, (faceCoord y).2) := by
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;>
    (simp [faceCoord, normalSquare, pow_two]; try ring)

theorem facePoint_sq (w : ℂ × ℝ) :
    facePoint (w.1 ^ 2, w.2) = normalSquare (facePoint w) := by
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [facePoint, normalSquare, pow_two]
  ring

/-- In a chart in which the ball is the half-space `y₀ ≥ 0` the sphere is the face `y₀ = 0`. -/
theorem mem_sphere_iff_apply_zero {φ : OpenPartialHomeomorph E₄ E₄}
    (hball : φ '' (φ.source ∩ closedBall 0 1) = φ.target ∩ {y | 0 ≤ y 0}) {z : E₄}
    (hz : z ∈ φ.source) (hz1 : z ∈ closedBall (0 : E₄) 1) :
    z ∈ sphere (0 : E₄) 1 ↔ φ z 0 = 0 := by
  have hz0 : 0 ≤ φ z 0 := (hball.le ⟨z, ⟨hz, hz1⟩, rfl⟩).2
  constructor
  · intro hs
    by_contra h0
    have hpos : IsOpen {y : E₄ | 0 < y 0} := isOpen_lt continuous_const (by fun_prop)
    have hO : IsOpen (φ.source ∩ φ ⁻¹' {y | 0 < y 0}) := φ.isOpen_inter_preimage hpos
    have hsub : φ.source ∩ φ ⁻¹' {y | 0 < y 0} ⊆ closedBall (0 : E₄) 1 := fun u hu => by
      obtain ⟨v, hv, hvu⟩ := hball.ge ⟨φ.map_source hu.1,
        (show (0 : ℝ) ≤ φ u 0 from le_of_lt (show 0 < φ u 0 from hu.2))⟩
      exact φ.injOn hv.1 hu.1 hvu ▸ hv.2
    have := interior_maximal hsub hO ⟨hz, lt_of_le_of_ne hz0 (Ne.symm h0)⟩
    rw [interior_closedBall (0 : E₄) one_ne_zero, mem_ball_zero_iff,
      mem_sphere_zero_iff_norm.1 hs] at this
    exact lt_irrefl _ this
  · intro h0
    by_contra hs
    have hlt : ‖z‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.1 hz1)
      fun h => hs (mem_sphere_zero_iff_norm.2 h)
    have hO : IsOpen (φ '' (φ.source ∩ ball 0 1)) :=
      φ.isOpen_image_of_subset_source (φ.open_source.inter isOpen_ball) inter_subset_left
    have hmem : φ z ∈ φ '' (φ.source ∩ ball 0 1) := ⟨z, ⟨hz, mem_ball_zero_iff.2 hlt⟩, rfl⟩
    let c : ℝ → E₄ := fun t => φ z + t • EuclideanSpace.single (0 : Fin 4) (-1 : ℝ)
    have hc : ∀ᶠ t in 𝓝[>] (0 : ℝ), c t ∈ φ '' (φ.source ∩ ball 0 1) :=
      (((show Continuous c by fun_prop).tendsto' 0 (φ z) (by simp [c])).eventually
        (hO.mem_nhds hmem)).filter_mono nhdsWithin_le_nhds
    obtain ⟨t, ⟨u, hu, hut⟩, ht⟩ := (hc.and self_mem_nhdsWithin).exists
    have hnn : 0 ≤ φ u 0 :=
      (hball.le ⟨u, ⟨hu.1, ball_subset_closedBall hu.2⟩, rfl⟩).2
    rw [hut] at hnn
    have ht' : (0 : ℝ) < t := ht
    simp [c, h0] at hnn
    linarith

/-- A point evenly covered by the restriction of a map to the preimage of a set containing the
whole range is evenly covered by the restriction to the preimage of a smaller set. -/
theorem isEvenlyCovered_restrictPreimage_mono {X P I : Type*} [TopologicalSpace X]
    [TopologicalSpace P] [TopologicalSpace I] {f : P → X} (hf : Continuous f) {s t : Set X}
    (hts : t ⊆ s) (hs : ∀ q, f q ∈ s) {x : t}
    (h : IsEvenlyCovered (s.restrictPreimage f) ⟨x, hts x.2⟩ I) :
    IsEvenlyCovered (t.restrictPreimage f) x I := by
  obtain ⟨inst, U, hxU, hU, -, H, hH⟩ := h
  have hι : Continuous (Set.inclusion hts) := continuous_inclusion hts
  have key : ∀ (y : U) (i : I), f (H.symm (y, i)).1.1 = y.1.1 := fun y i => by
    have := congrArg Subtype.val (hH (H.symm (y, i)))
    rw [H.apply_symm_apply] at this
    exact this.symm
  refine ⟨inst, Set.inclusion hts ⁻¹' U, hxU, hU.preimage hι,
    (hU.preimage hι).preimage (hf.continuousOn.mapsToRestrict fun _ hq => hq), ?_, ?_⟩
  · exact
    { toFun := fun q =>
        (⟨t.restrictPreimage f q.1, q.2⟩,
          (H ⟨⟨q.1.1, hs _⟩, (congrArg (· ∈ U) (Subtype.ext rfl)).mp q.2⟩).2)
      invFun := fun z =>
        ⟨⟨(H.symm (⟨Set.inclusion hts z.1.1, z.1.2⟩, z.2)).1.1,
            show f _ ∈ t from mem_of_eq_of_mem (key _ _) z.1.1.2⟩,
          show (⟨f _, _⟩ : t) ∈ Set.inclusion hts ⁻¹' U from
            mem_of_eq_of_mem (Subtype.ext (key _ _)) z.1.2⟩
      left_inv := fun q => by
        obtain ⟨⟨q, hqt⟩, hqU⟩ := q
        refine Subtype.ext (Subtype.ext ?_)
        change (H.symm (⟨⟨f q, hts hqt⟩, hqU⟩, (H ⟨⟨q, hs q⟩, hqU⟩).2)).1.1 = q
        rw [show ((⟨⟨f q, hts hqt⟩, hqU⟩ : U), (H ⟨⟨q, hs q⟩, hqU⟩).2) = H ⟨⟨q, hs q⟩, hqU⟩ from
          Prod.ext (Subtype.ext (hH ⟨⟨q, hs q⟩, hqU⟩).symm) rfl, H.symm_apply_apply]
      right_inv := fun z => by
        refine Prod.ext (Subtype.ext (Subtype.ext (key ⟨Set.inclusion hts z.1.1, z.1.2⟩ z.2))) ?_
        show (H (H.symm (⟨Set.inclusion hts z.1.1, z.1.2⟩, z.2))).2 = z.2
        rw [H.apply_symm_apply]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  · exact fun q => rfl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) 1 M] {o : Orientation (𝓡∂ 4) M} {π : M → E₄} {F : Set E₄}
  (h : IsBranchedDoubleCoverOfBall o π F)

include h

/-- **The part over the sphere is a double branched cover of the sphere.** -/
theorem isDoubleBranchedCover_sphere :
    Manifold3.IsDoubleBranchedCover ((sphere (0 : E₄) 1).restrictPreimage π)
      (Subtype.val ⁻¹' F) := by
  obtain ⟨-, -, hπ', hrange, -, hcov, -, hchart⟩ := h
  have hπ : Continuous π := hπ'.continuous
  have hball : ∀ q, π q ∈ closedBall (0 : E₄) 1 := fun q => hrange ▸ mem_range_self q
  refine ⟨fun x hx => ?_, fun b hb => ?_⟩
  · exact isEvenlyCovered_restrictPreimage_mono hπ sphere_subset_closedBall hball
      (hcov ⟨x, sphere_subset_closedBall x.2⟩ hx)
  obtain ⟨φ, -, hbφ, hballφ, hFφ, e, -, hes, het, heq⟩ := hchart b hb
  classical
  have hface : ∀ z ∈ φ.source, z ∈ sphere (0 : E₄) 1 → φ z 0 = 0 := fun z hz hs =>
    (mem_sphere_iff_apply_zero hballφ hz (sphere_subset_closedBall hs)).1 hs
  have hback : ∀ w, facePoint w ∈ φ.target → φ.symm (facePoint w) ∈ sphere (0 : E₄) 1 := by
    intro w hw
    obtain ⟨u, hu, huw⟩ :=
      hballφ.ge ⟨hw, (show (0 : ℝ) ≤ facePoint w 0 from (facePoint_apply_zero w).ge)⟩
    rw [← huw, φ.left_inv hu.1]
    exact (mem_sphere_iff_apply_zero hballφ hu.1 hu.2).2 (by rw [huw, facePoint_apply_zero])
  let e' : OpenPartialHomeomorph (sphere (0 : E₄) 1) (ℂ × ℝ) :=
    { toFun := fun z => faceCoord (φ z)
      invFun := fun w => if hw : φ.symm (facePoint w) ∈ sphere (0 : E₄) 1 then ⟨_, hw⟩ else b
      source := Subtype.val ⁻¹' φ.source
      target := facePoint ⁻¹' φ.target
      map_source' := fun z hz => by
        rw [mem_preimage, facePoint_faceCoord (hface _ hz z.2)]
        exact φ.map_source hz
      map_target' := fun w hw => by
        rw [mem_preimage, dif_pos (hback w hw)]
        exact φ.map_target hw
      left_inv' := fun z hz => by
        simp [facePoint_faceCoord (hface _ hz z.2), φ.left_inv hz]
      right_inv' := fun w hw => by
        simp only [dif_pos (hback w hw)]
        rw [φ.right_inv hw, faceCoord_facePoint]
      open_source := φ.open_source.preimage continuous_subtype_val
      open_target := φ.open_target.preimage continuous_facePoint
      continuousOn_toFun := continuous_faceCoord.comp_continuousOn
        (φ.continuousOn.comp continuous_subtype_val.continuousOn fun _ hz => hz)
      continuousOn_invFun := IsInducing.subtypeVal.continuousOn_iff.2
        ((φ.continuousOn_symm.comp continuous_facePoint.continuousOn fun _ hw => hw).congr
          fun w hw => by simp only [comp_apply, dif_pos (hback w hw)]) }
  set E := e.extend (𝓡∂ 4)
  have hEs : E.source = e.source := e.extend_source
  have hEsph : ∀ q ∈ e.source, π q ∈ sphere (0 : E₄) 1 ↔ E q 0 = 0 := fun q hq => by
    rw [mem_sphere_iff_apply_zero hballφ (hes.le hq) (hball q), heq q hq, normalSquare_apply_zero]
  have hlift : ∀ w : ℂ × ℝ, facePoint (w.1 ^ 2, w.2) ∈ φ.target → facePoint w ∈ E.target :=
    fun w hw => het.ge ⟨by rw [mem_preimage, ← facePoint_sq]; exact hw,
      (show (0 : ℝ) ≤ facePoint w 0 from (facePoint_apply_zero w).ge)⟩
  have hliftN : ∀ w : ℂ × ℝ, facePoint (w.1 ^ 2, w.2) ∈ φ.target →
      π (E.symm (facePoint w)) ∈ sphere (0 : E₄) 1 := fun w hw => by
    rw [hEsph _ (hEs.le (E.map_target (hlift w hw))), E.right_inv (hlift w hw),
      facePoint_apply_zero]
  obtain ⟨q₀, hq₀⟩ : (b : E₄) ∈ range π := hrange.symm ▸ sphere_subset_closedBall b.2
  let p₀ : π ⁻¹' sphere (0 : E₄) 1 := ⟨q₀, by rw [mem_preimage, hq₀]; exact b.2⟩
  let eN : OpenPartialHomeomorph (π ⁻¹' sphere (0 : E₄) 1) (ℂ × ℝ) :=
    { toFun := fun q => faceCoord (E q)
      invFun := fun w => if hw : E.symm (facePoint w) ∈ π ⁻¹' sphere (0 : E₄) 1
        then ⟨_, hw⟩ else p₀
      source := Subtype.val ⁻¹' e.source
      target := (fun w : ℂ × ℝ => (w.1 ^ 2, w.2)) ⁻¹' (facePoint ⁻¹' φ.target)
      map_source' := fun q hq => by
        rw [mem_preimage, mem_preimage, ← faceCoord_normalSquare, ← heq _ hq,
          facePoint_faceCoord (hface _ (hes.le hq) q.2)]
        exact φ.map_source (hes.le hq)
      map_target' := fun w hw => by
        rw [mem_preimage, dif_pos (show E.symm (facePoint w) ∈ π ⁻¹' sphere (0 : E₄) 1 from
          hliftN w hw)]
        exact hEs.le (E.map_target (hlift w hw))
      left_inv' := fun q hq => by
        have h0 : E q 0 = 0 := (hEsph _ hq).1 q.2
        simp [facePoint_faceCoord h0, E.left_inv (hEs.ge hq)]
      right_inv' := fun w hw => by
        simp only [dif_pos (show E.symm (facePoint w) ∈ π ⁻¹' sphere (0 : E₄) 1 from hliftN w hw)]
        rw [E.right_inv (hlift w hw), faceCoord_facePoint]
      open_source := e.open_source.preimage continuous_subtype_val
      open_target := (φ.open_target.preimage continuous_facePoint).preimage (by fun_prop)
      continuousOn_toFun := continuous_faceCoord.comp_continuousOn
        ((e.continuousOn_extend).comp continuous_subtype_val.continuousOn
          fun _ hq => hEs.ge hq)
      continuousOn_invFun := IsInducing.subtypeVal.continuousOn_iff.2
        (((e.continuousOn_extend_symm).comp continuous_facePoint.continuousOn
          fun w hw => hlift w hw).congr fun w hw => by
          simp only [comp_apply,
            dif_pos (show E.symm (facePoint w) ∈ π ⁻¹' sphere (0 : E₄) 1 from hliftN w hw)]
          rfl) }
  refine (BranchedCover.exists_charts_sq_iff_polarDouble _ _ b).1 ⟨eN, e', hbφ, ?_, rfl,
    fun q hq => ?_, fun z hz => ?_⟩
  · show Subtype.val ⁻¹' e.source = _
    rw [hes]
    rfl
  · show faceCoord (φ (π q)) = _
    rw [heq _ hq]
    exact faceCoord_normalSquare _
  · show (z : E₄) ∈ F ↔ (faceCoord (φ z)).1 = 0
    refine ⟨fun hzF => ?_, fun hw => ?_⟩
    · obtain ⟨-, h2, h3⟩ := (hFφ.le ⟨z, ⟨hz, hzF⟩, rfl⟩).2
      exact Complex.ext h2 h3
    · obtain ⟨u, hu, huz⟩ := hFφ.ge ⟨φ.map_source hz,
        (hface _ hz z.2).ge, congrArg Complex.re hw, congrArg Complex.im hw⟩
      exact φ.injOn hu.1 hz huz ▸ hu.2

/-- Over a branch point there is only one point. -/
theorem eq_of_mem {q q' : M} (hq : π q ∈ F) (he : π q = π q') : q = q' := by
  obtain ⟨-, -, -, -, -, -, -, hchart⟩ := h
  obtain ⟨φ, -, hbφ, -, hFφ, e, -, hes, het, heq⟩ := hchart _ hq
  obtain ⟨-, -, h2, h3⟩ := hFφ.le ⟨π q, ⟨hbφ, hq⟩, rfl⟩
  have hs : q ∈ e.source := hes.ge hbφ
  have hs' : q' ∈ e.source := hes.ge (show π q' ∈ φ.source from he ▸ hbφ)
  have key : ∀ p ∈ e.source, π p = π q → ∀ i, e.extend (𝓡∂ 4) p i =
      if i = 0 ∨ i = 1 then φ (π q) i else 0 := fun p hp hpq i => by
    have hn := (heq p hp).symm.trans (congrArg φ hpq)
    set y := e.extend (𝓡∂ 4) p
    have h20 : y 2 ^ 2 - y 3 ^ 2 = 0 := by
      rw [← h2, ← hn]; simp [normalSquare]
    have h30 : 2 * y 2 * y 3 = 0 := by
      rw [← h3, ← hn]; simp [normalSquare]
    have hy : y 2 = 0 ∧ y 3 = 0 := by
      rcases mul_eq_zero.1 h30 with h' | h'
      · have h'' : y 2 = 0 := by linarith
        refine ⟨h'', pow_eq_zero_iff two_ne_zero |>.1 ?_⟩
        rw [h''] at h20
        linarith
      · refine ⟨pow_eq_zero_iff two_ne_zero |>.1 ?_, h'⟩
        rw [h'] at h20
        linarith
    fin_cases i <;> simp [← hn, normalSquare, hy]
  refine (e.extend (𝓡∂ 4)).injOn (e.extend_source (I := 𝓡∂ 4) ▸ hs)
    (e.extend_source (I := 𝓡∂ 4) ▸ hs') (PiLp.ext fun i => ?_)
  rw [key q hs rfl i, key q' hs' he.symm i]

/-- **A double cover of the ball with a branch point is preconnected.** -/
theorem preconnectedSpace {x₀ : E₄} (hx₀ : x₀ ∈ F) (hx₀B : x₀ ∈ closedBall (0 : E₄) 1) :
    PreconnectedSpace M := by
  have : T2Space M := h.1
  have : CompactSpace M := h.2.1
  have hπ : Continuous π := h.2.2.1.continuous
  have hrange := h.2.2.2.1
  have hcov := h.2.2.2.2.2.1
  have hball : ∀ q, π q ∈ closedBall (0 : E₄) 1 := fun q => hrange ▸ mem_range_self q
  refine preconnectedSpace_iff_clopen.2 fun s hs => ?_
  obtain ⟨q₀, hq₀⟩ : x₀ ∈ range π := hrange.symm ▸ hx₀B
  -- a clopen set avoiding the point over the branch point is empty
  have key : ∀ t : Set M, IsClopen t → q₀ ∉ t → t = ∅ := fun t ht hq₀t => by
    let P : M → closedBall (0 : E₄) 1 := fun q => ⟨π q, hball q⟩
    have hP : Continuous P := hπ.subtype_mk _
    have hT : IsClopen (P '' t) := by
      refine ⟨(ht.1.isCompact.image hP).isClosed, isOpen_iff_mem_nhds.2 ?_⟩
      rintro _ ⟨q, hq, rfl⟩
      by_cases hqF : π q ∈ F
      · have hK : IsClosed (P '' tᶜ) := (ht.2.isClosed_compl.isCompact.image hP).isClosed
        have hout : P q ∉ P '' tᶜ := fun ⟨q', hq', he⟩ =>
          hq' (h.eq_of_mem hqF (congrArg Subtype.val he).symm ▸ hq)
        refine mem_of_superset (hK.isOpen_compl.mem_nhds hout) fun x hx => ?_
        obtain ⟨q', hq'⟩ : (x : E₄) ∈ range π := hrange.symm ▸ x.2
        exact ⟨q', by_contra fun hq't => hx ⟨q', hq't, Subtype.ext hq'⟩, Subtype.ext hq'⟩
      · obtain ⟨-, U, hxU, hU, hfU, H, hH⟩ := hcov (P q) hqF
        let f := (closedBall (0 : E₄) 1).restrictPreimage π
        let q' : π ⁻¹' closedBall (0 : E₄) 1 := ⟨q, hball q⟩
        have hV : IsOpen (Subtype.val ⁻¹' (Subtype.val ⁻¹' t : Set (π ⁻¹' closedBall (0 : E₄) 1)) :
            Set (f ⁻¹' U)) :=
          (ht.2.preimage continuous_subtype_val).preimage continuous_subtype_val
        have hopen := hU.isOpenMap_subtype_val _ (isOpenMap_fst _ (H.isOpenMap _ hV))
        refine mem_of_superset (hopen.mem_nhds
          ⟨(H ⟨q', hxU⟩).1, ⟨H ⟨q', hxU⟩, ⟨⟨q', hxU⟩, hq, rfl⟩, rfl⟩, hH _⟩) ?_
        rintro _ ⟨_, ⟨_, ⟨⟨u, hu⟩, hut, rfl⟩, rfl⟩, rfl⟩
        exact ⟨u.1, hut, (hH ⟨u, hu⟩).symm⟩
    have : PreconnectedSpace (closedBall (0 : E₄) 1) :=
      isPreconnected_iff_preconnectedSpace.1 (convex_closedBall 0 1).isPreconnected
    rcases isClopen_iff.1 hT with he | he
    · exact image_eq_empty.1 he
    · obtain ⟨q, hq, hqx⟩ := he.ge (mem_univ ⟨x₀, hx₀B⟩)
      have hqx' : π q = π q₀ := (congrArg Subtype.val hqx).trans hq₀.symm
      exact absurd (h.eq_of_mem (show π q₀ ∈ F by rw [hq₀]; exact hx₀) hqx'.symm ▸ hq) hq₀t
  by_cases hq : q₀ ∈ s
  · exact Or.inr (compl_empty_iff.1 (key sᶜ hs.compl fun h => h hq))
  · exact Or.inl (key s hs hq)

end Manifold.IsBranchedDoubleCoverOfBall
