/-
The framed points of webs in front of a side of a triangle.
-/
import Canon.Lemmas.FurtherTheory.TriangleFrame.FaceWebs
import Canon.Lemmas.FurtherTheory.TriangleFrame.Turn.HalfDisc
import Canon.Lemmas.QuantumTrace.SLn.Classical.SeparatedArcs
import Canon.Lemmas.Skein.SLnCut.WallPictures

/-!
# Framed points in front of a side of a triangle

An upward framed curve in front of the side `b` of a face is given by its coordinates in the
half-plane and its height.  In the half-ball at this side its oriented framed points are the images
of those of the curve of coordinates.

## Main definitions

* `FurtherTheory.TriangleFrame.sideDisc g b`: the half-disc at the side `b`.
* `FurtherTheory.TriangleFrame.upFrames`: the upward framed points with given position and velocity.

## Main results

* `FurtherTheory.TriangleFrame.IsFaceChart.framedPoints_eq`: the framed points of a curve.
* `FurtherTheory.TriangleFrame.IsFaceChart.biUnion_upFrames_inter`: the part in the half-ball.
-/

open scoped Manifold ContDiff Topology
open Set Module Surface Skein Skein.WebPicture

noncomputable section

namespace FurtherTheory.TriangleFrame

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ V H} {D : Type*} [TopologicalSpace D] [ChartedSpace H D]

/-- The half-disc at the side `b` of the face with the plane coordinates `g`. -/
def sideDisc (g : EuclideanSpace ℝ (Fin 2) → D) (b : Fin 3) (y : EuclideanHalfSpace 2) : D :=
  g (spread b (squeeze y.1))

/-- The half-disc lies in the triangle. -/
theorem spread_squeeze_mem (b : Fin 3) {z : EuclideanSpace ℝ (Fin 2)} (hz : 0 ≤ z 0) :
    spread b (squeeze z) ∈ planeToTriangle ⁻¹' idealTriangle := by
  obtain ⟨⟨h0, h0'⟩, h1, -⟩ := squeeze_mem hz
  exact spread_mem h0 (by linarith) (by linarith) (by linarith)

/-- The tangent vector with the coordinates `v` in front of the side `b`, at the point with the
coordinates `p`. -/
def sideVector (I : ModelWithCorners ℝ V H) (g : EuclideanSpace ℝ (Fin 2) → D) (b : Fin 3)
    (p v : ModelVec) : V × ℝ :=
  (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I g (planeToTriangle ⁻¹' idealTriangle)
    (spread b p.1) (spreadLinear b v.1), v.2)

/-- The oriented framed points of upward framed curves through the point with the coordinates `p` in
front of the side `b`, with the velocity `v` in these coordinates. -/
def upFrames (I : ModelWithCorners ℝ V H) (g : EuclideanSpace ℝ (Fin 2) → D) (b : Fin 3)
    (p v : ModelVec) : Set (TangentPair (I.prod 𝓘(ℝ, ℝ)) (D × ℝ)) :=
  {x | ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ x = ⟨(g (spread b p.1), p.2), α • sideVector I g b p v,
    β • ((0 : V), (1 : ℝ)) + γ • sideVector I g b p v⟩}

/-- The differential of the product of a map with the identity of the line. -/
theorem mfderiv_prodMap_id {W K M : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace K] {J : ModelWithCorners ℝ W K} [TopologicalSpace M] [ChartedSpace K M]
    {f : M → D} {q : M × ℝ} {L : W →L[ℝ] V} (h : HasMFDerivAt J I f q.1 L) (u : W × ℝ) :
    @Eq (V × ℝ) (mfderiv (J.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Prod.map f (id : ℝ → ℝ)) q u)
      (L u.1, u.2) := by
  rw [mfderiv_prodMap h.mdifferentiableAt mdifferentiableAt_id, mfderiv_id, h.mfderiv]
  rfl

variable {g : EuclideanSpace ℝ (Fin 2) → D} {b : Fin 3} {p v : ModelVec}

/-- The vectors depend linearly on their coordinates. -/
theorem sideVector_smul (p v : ModelVec) (r : ℝ) :
    sideVector I g b p (r • v) = r • sideVector I g b p v := by
  refine Prod.ext ?_ rfl
  show mfderivWithin _ I g _ _ (spreadLinear b (r • v.1)) = _
  rw [map_smul]
  exact ContinuousLinearMap.map_smul _ r _

/-- The framing of an upward framed curve in coordinates. -/
theorem sideVector_framing (p v : ModelVec) (β γ : ℝ) :
    sideVector I g b p (β • ((0, 1) : ModelVec) + γ • v) =
      β • ((0 : V), (1 : ℝ)) + γ • sideVector I g b p v := by
  refine Prod.ext ?_ rfl
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] V := mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I g
    (planeToTriangle ⁻¹' idealTriangle) (spread b p.1)
  show L (spreadLinear b (β • 0 + γ • v.1)) = β • (0 : V) + γ • L (spreadLinear b v.1)
  simp

/-- The framed points lie over the point. -/
theorem fst_of_mem_upFrames {x : TangentPair (I.prod 𝓘(ℝ, ℝ)) (D × ℝ)}
    (h : x ∈ upFrames I g b p v) : x.1 = (g (spread b p.1), p.2) := by
  obtain ⟨α, β, γ, -, -, rfl⟩ := h
  rfl

/-- Positive multiples of the velocity give the same points. -/
theorem upFrames_smul (p v : ModelVec) {r : ℝ} (hr : 0 < r) :
    upFrames I g b p (r • v) = upFrames I g b p v := by
  ext x
  simp only [upFrames, sideVector_smul]
  constructor
  · rintro ⟨α, β, γ, hα, hβ, rfl⟩
    exact ⟨α * r, β, γ * r, mul_pos hα hr, hβ, by rw [smul_smul, smul_smul]⟩
  · rintro ⟨α, β, γ, hα, hβ, rfl⟩
    exact ⟨α / r, β, γ / r, div_pos hα hr, hβ,
      by rw [smul_smul, smul_smul, div_mul_cancel₀ α hr.ne', div_mul_cancel₀ γ hr.ne']⟩

namespace IsFaceChart

variable [IsManifold I ∞ D] {o : Manifold.Orientation I D} {F E : Type*}
  {τ : IdealTriangulation D F E} {f : F} {h : D → EuclideanSpace ℝ (Fin 2)}
  (hg : IsFaceChart o τ f g h)
include hg

/-- The framed points of an upward framed curve given in coordinates. -/
theorem framedPoints_eq {c c' : ℝ → ModelVec} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hc : ∀ t ∈ s, HasDerivWithinAt c (c' t) s t)
    (hm : ∀ t ∈ s, spread b (c t).1 ∈ planeToTriangle ⁻¹' idealTriangle) :
    framedPoints (verticalCurve I (fun t => g (spread b (c t).1)) fun t => (c t).2) s =
      ⋃ t ∈ s, upFrames I g b (c t) (c' t) := by
  have hv : ∀ t ∈ s, @Eq (V × ℝ)
      (curveVelocity (verticalCurve I (fun t => g (spread b (c t).1)) fun t => (c t).2) s t)
      (sideVector I g b (c t) (c' t)) := fun t ht => by
    have h0 : HasDerivWithinAt (fun t => (c t).1) (c' t).1 s t :=
      (hasFDerivAt_fst (𝕜 := ℝ) (p := c t)).comp_hasDerivWithinAt t (hc t ht)
    have h0' : HasDerivWithinAt (fun t => (c t).2) (c' t).2 s t :=
      (hasFDerivAt_snd (𝕜 := ℝ) (p := c t)).comp_hasDerivWithinAt t (hc t ht)
    have h0'' : HasDerivWithinAt (fun t => spread b (c t).1) (spreadLinear b (c' t).1) s t :=
      HasFDerivAt.comp_hasDerivWithinAt (l := spread b) t (hasFDerivAt_spread b (c t).1) h0
    have h1 := h0''.prodMk h0'
    have h2 := hg.curveVelocity_frameAt (φ := fun _ => 0) (hs t ht) ht h1.differentiableWithinAt hm
    rw [h1.derivWithin (hs t ht)] at h2
    exact (curveVelocity_congr ht fun _ _ => rfl).trans (h2.trans (hg.frameAt_snd (hm t ht) _))
  ext x
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨t, ht, α, β, γ, hα, hβ, rfl⟩
    refine ⟨t, ht, α, β, γ, hα, hβ, tangentPair_ext rfl ?_ ?_⟩
    · exact congrArg (α • · : V × ℝ → V × ℝ) (hv t ht)
    · exact congrArg (fun v : V × ℝ => β • ((0 : V), (1 : ℝ)) + γ • v) (hv t ht)
  · rintro ⟨t, ht, α, β, γ, hα, hβ, rfl⟩
    refine ⟨t, ht, α, β, γ, hα, hβ, tangentPair_ext rfl ?_ ?_⟩
    · exact congrArg (α • · : V × ℝ → V × ℝ) (hv t ht).symm
    · exact congrArg (fun v : V × ℝ => β • ((0 : V), (1 : ℝ)) + γ • v) (hv t ht).symm

/-- The half-disc at a side preserves the orientation. -/
theorem isOrientedHalfDisc_sideDisc (b : Fin 3) : IsOrientedHalfDisc o (sideDisc g b) :=
  hg.isOrientedHalfDisc b

/-- The differential of the half-disc. -/
theorem hasMFDerivAt_sideDisc {y : EuclideanHalfSpace 2} (h0 : y.1 0 ≤ 3) (h1 : |y.1 1| ≤ 3) :
    HasMFDerivAt (𝓡∂ 2) I (sideDisc g b) y
      (ContinuousLinearMap.comp (M₃ := V) (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I g
        (planeToTriangle ⁻¹' idealTriangle) (spread b y.1)) (spreadLinear b)) := by
  have hm : ∀ y : EuclideanHalfSpace 2,
      spread b (squeeze y.1) ∈ planeToTriangle ⁻¹' idealTriangle := fun y =>
    spread_squeeze_mem b y.2
  have e : squeeze y.1 = y.1 := squeeze_eq (by linarith) (by linarith)
  have hs : (fun z => spread b (squeeze z)) =ᶠ[𝓝 y.1] spread b := by
    have c0 : Continuous fun z : EuclideanSpace ℝ (Fin 2) => z 0 := by fun_prop
    have c1 : Continuous fun z : EuclideanSpace ℝ (Fin 2) => |z 1| := by fun_prop
    filter_upwards [
      (c0.tendsto y.1).eventually (eventually_lt_nhds (show y.1 0 < 13 / 4 by linarith)),
      (c1.tendsto y.1).eventually (eventually_lt_nhds (show |y.1 1| < 13 / 4 by linarith))]
      with z hz hz'
    rw [squeeze_eq hz.le hz'.le]
  have hq : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun y : EuclideanHalfSpace 2 => spread b (squeeze y.1)) y
        ((spreadLinear b).comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) :=
    ((hasFDerivAt_spread b y.1).congr_of_eventuallyEq hs).hasMFDerivAt.comp y
      (ModelWithCorners.hasMFDerivAt (I := 𝓡∂ 2))
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] V := mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I g
    (planeToTriangle ⁻¹' idealTriangle) (spread b y.1)
  have hd : HasMFDerivWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I g
      (planeToTriangle ⁻¹' idealTriangle) (spread b (squeeze y.1)) L := by
    have h2 := hm y
    rw [e] at h2 ⊢
    exact ((hg.contMDiffOn _ h2).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  have hk : HasMFDerivAt (𝓡∂ 2) I (g ∘ fun y : EuclideanHalfSpace 2 => spread b (squeeze y.1)) y
      (L.comp (spreadLinear b)) := hasMFDerivWithinAt_univ.1 (HasMFDerivWithinAt.comp y
    (u := planeToTriangle ⁻¹' idealTriangle) hd hq.hasMFDerivWithinAt fun y _ => hm y)
  exact hk

/-- **The framed points in the half-ball** are the images of those of the half-plane. -/
theorem image_upPairs (hp : 0 ≤ p.1 0) (hB : modelPoint p ∈ standardHalfBall) :
    tangentPairMap (Prod.map (sideDisc g b) (id : ℝ → ℝ)) '' upPairs p v = upFrames I g b p v := by
  have ep : (modelPoint p).1.1 = p.1 := congrArg Prod.fst (coe_modelPoint hp)
  have h0 := hB.1 0
  have h1 := hB.1 1
  rw [ep] at h0 h1
  have e0 : Prod.map (sideDisc g b) (id : ℝ → ℝ) (modelPoint p) = (g (spread b p.1), p.2) := by
    refine Prod.ext ?_ rfl
    show g (spread b (squeeze (modelPoint p).1.1)) = _
    rw [ep, squeeze_eq (by linarith [le_of_abs_le h0]) (by linarith)]
  have hd : ∀ u : ModelVec, @Eq (V × ℝ) (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ))
      (Prod.map (sideDisc g b) (id : ℝ → ℝ)) (modelPoint p) u) (sideVector I g b p u) := fun u => by
    let L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] V := fun z =>
      mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I g (planeToTriangle ⁻¹' idealTriangle)
        (spread b z)
    have h2 : ∀ z, (modelPoint p).1.1 = z → HasMFDerivAt (𝓡∂ 2) I (sideDisc g b) (modelPoint p).1
        ((L z).comp (spreadLinear b)) := by
      rintro _ rfl
      exact hg.hasMFDerivAt_sideDisc (by rw [ep]; exact le_of_abs_le h0) (by rw [ep]; exact h1)
    exact mfderiv_prodMap_id (h2 p.1 ep) u
  have he : ∀ α β γ : ℝ, tangentPairMap (J' := I.prod 𝓘(ℝ, ℝ))
      (Prod.map (sideDisc g b) (id : ℝ → ℝ))
        ⟨modelPoint p, α • v, β • ((0, 1) : ModelVec) + γ • v⟩ = ⟨(g (spread b p.1), p.2),
          α • sideVector I g b p v, β • ((0 : V), (1 : ℝ)) + γ • sideVector I g b p v⟩ :=
    fun α β γ =>
    tangentPair_ext e0 ((hd _).trans (sideVector_smul p v α))
      ((hd _).trans (sideVector_framing p v β γ))
  ext x
  constructor
  · rintro ⟨_, ⟨α, β, γ, hα, hβ, rfl⟩, rfl⟩
    exact ⟨α, β, γ, hα, hβ, he α β γ⟩
  · rintro ⟨α, β, γ, hα, hβ, rfl⟩
    exact ⟨_, ⟨α, β, γ, hα, hβ, rfl⟩, he α β γ⟩

/-- The points in the half-ball, in coordinates. -/
theorem mem_image_halfBall_iff (hp : 0 ≤ p.1 0)
    (hm : spread b p.1 ∈ planeToTriangle ⁻¹' idealTriangle) :
    (g (spread b p.1), p.2) ∈ Prod.map (sideDisc g b) (id : ℝ → ℝ) '' standardHalfBall ↔
      modelPoint p ∈ standardHalfBall := by
  have key : ∀ q ∈ standardHalfBall, squeeze q.1.1 = q.1.1 := fun q hq =>
    squeeze_eq ((le_of_abs_le (hq.1 0)).trans (by norm_num)) ((hq.1 1).trans (by norm_num))
  constructor
  · rintro ⟨q, hq, e⟩
    have e1 : g (spread b (squeeze q.1.1)) = g (spread b p.1) := congrArg Prod.fst e
    have e2 := spread_injective b (hg.injOn (spread_squeeze_mem b q.1.2) hm e1)
    rw [key q hq] at e2
    rwa [show modelPoint p = q by
      rw [← modelPoint_coe q]
      exact congrArg modelPoint (Prod.ext e2.symm (congrArg Prod.snd e).symm)]
  · refine fun hB => ⟨_, hB, Prod.ext ?_ rfl⟩
    show g (spread b (squeeze (modelPoint p).1.1)) = _
    rw [key _ hB, show (modelPoint p).1.1 = p.1 from congrArg Prod.fst (coe_modelPoint hp)]

/-- **The part of a web in the half-ball.**  The framed points of an upward framed curve in the
half-ball are the images of those of its coordinates. -/
theorem biUnion_upFrames_inter {c c' : ℝ → ModelVec} {J J' : Set ℝ} (hJ : J ⊆ J')
    (h0 : ∀ t ∈ J', 0 ≤ (c t).1 0)
    (hm : ∀ t ∈ J, spread b (c t).1 ∈ planeToTriangle ⁻¹' idealTriangle)
    (hB : ∀ t ∈ J', modelPoint (c t) ∈ standardHalfBall → t ∈ J) :
    (⋃ t ∈ J, upFrames I g b (c t) (c' t)) ∩
        pairsOver (Prod.map (sideDisc g b) (id : ℝ → ℝ) '' standardHalfBall) =
      tangentPairMap (Prod.map (sideDisc g b) (id : ℝ → ℝ)) ''
        ((⋃ t ∈ J', upPairs (c t) (c' t)) ∩ pairsOver standardHalfBall) := by
  ext x
  constructor
  · rintro ⟨hx, hxB⟩
    obtain ⟨t, ht, hx⟩ := mem_iUnion₂.1 hx
    have hxB' : x.1 ∈ Prod.map (sideDisc g b) (id : ℝ → ℝ) '' standardHalfBall := hxB
    rw [fst_of_mem_upFrames hx, hg.mem_image_halfBall_iff (h0 t (hJ ht)) (hm t ht)] at hxB'
    rw [← hg.image_upPairs (h0 t (hJ ht)) hxB'] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    refine ⟨y, ⟨mem_iUnion₂.2 ⟨t, hJ ht, hy⟩, ?_⟩, rfl⟩
    show y.1 ∈ standardHalfBall
    rwa [fst_of_mem_upPairs hy]
  · rintro ⟨y, ⟨hy, hyB⟩, rfl⟩
    obtain ⟨t, ht, hy⟩ := mem_iUnion₂.1 hy
    have hyB' : y.1 ∈ standardHalfBall := hyB
    refine ⟨mem_iUnion₂.2 ⟨t, hB t ht (by rwa [← fst_of_mem_upPairs hy]), ?_⟩,
      mem_image_of_mem _ hyB'⟩
    rw [← hg.image_upPairs (h0 t ht) (by rwa [← fst_of_mem_upPairs hy])]
    exact mem_image_of_mem _ hy

end IsFaceChart

end FurtherTheory.TriangleFrame
