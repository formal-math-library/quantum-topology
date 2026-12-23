/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.BoundaryInverse
import Canon.Lemmas.FurtherTheorems.SLnInjective.FaceBox
import Canon.Lemmas.FurtherTheorems.SLnInjective.FilledLift
import Canon.Lemmas.FurtherTheorems.SLnInjective.FilledUnique
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionInterior
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionModel
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionPull

/-!
# Standard position over the faces of an ideal triangulation

A web that crosses the edges of a triangulated surface in straight strands at the ports is, near
the edges, over every open face the picture at the bottom of a half-space without vertices.  It is
brought there into standard position, one face after the other.

## Main results

* `FurtherTheorems.SLnInjective.exists_forall_port`: near the edges the web is at the ports.
* `FurtherTheorems.SLnInjective.exists_hasBottom`: near the edges the web is the picture at the bottom.
* `FurtherTheorems.SLnInjective.exists_isotopic_forall_hasBottom`: standard position over the faces.
-/

open scoped Manifold ContDiff Topology
open Set Skein Skein.WebPicture Skein.FramedWeb Manifold Function

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- The point with given coordinates in the face and given height. -/
theorem thickChart_apply_sub {S : Type*} (c : EuclideanSpace ℝ (Fin 2) → S) (η : Fin 3 → ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    thickChart c η !₂[q 0, q 1, z - heightTilt η (q 1)] = (c q, z) := by
  refine Prod.ext (congrArg c ?_) (by simp [thickChart])
  ext i
  fin_cases i <;> rfl

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {n : ℕ} {o : Manifold.Orientation (𝓡∂ 2) S}
  {lam : Surface.IdealTriangulation S F E} {κ : F → EuclideanSpace ℝ (Fin 2) → S}
  {ε : F → Fin 3 → ℝ} {w : F → Fin 3 → List Bool} {δ : ℝ} {W : FramedWeb (𝓡∂ 2) S n}

namespace IsFaceCharts

/-- The thickened coordinates of a face are an oriented chart over the open face. -/
theorem isOrientedChart (hk : IsFaceCharts o lam κ) (f : F) (η : Fin 3 → ℝ) :
    IsOrientedChart o (thickChart (κ f) η) {p | 0 < p 0} where
  isOpen := isOpen_lt continuous_const (by fun_prop)
  contMDiffOn p hp := (contMDiffAt_thickChart (hk.contMDiffAt f _ hp)).contMDiffWithinAt
  preservesAt p hp := preservesAt_thickChart (hk.contMDiffAt f _ hp) (hk.preservesAt f _ hp)
  injOn := hk.injOn_thickChart f η

/-- The thickened coordinates of a face are an oriented chart across the port of an interior
edge. -/
theorem isOrientedChart_port (hk : IsFaceCharts o lam κ) {f : F} {k : Fin 3}
    (hb : ¬ lam.IsBoundaryEdge (lam.side f k)) (η : Fin 3 → ℝ) :
    IsOrientedChart o (thickChart (κ f) η) {p | |p 0| < 1 / 2 ∧ |p 1 - portPlace k| < 1 / 2} where
  isOpen := (isOpen_lt (by fun_prop : Continuous fun p : Space => |p 0|) continuous_const).inter
    (isOpen_lt (by fun_prop : Continuous fun p : Space => |p 1 - portPlace k|) continuous_const)
  contMDiffOn p hp := (contMDiffAt_thickChart
    (hk.preservesAt_window hb (abs_lt.1 hp.1) (abs_lt.1 hp.2)).1).contMDiffWithinAt
  preservesAt p hp := preservesAt_thickChart
    (hk.preservesAt_window hb (abs_lt.1 hp.1) (abs_lt.1 hp.2)).1
    (hk.preservesAt_window hb (abs_lt.1 hp.1) (abs_lt.1 hp.2)).2
  injOn := FurtherTheorems.SLnInjective.injOn_thickChart (hk.injOn_window hb) η

/-- The points at a distance from the edges form a closed set. -/
theorem isClosed_image_thickChart (hk : IsFaceCharts o lam κ) (f : F) (η : Fin 3 → ℝ) {c : ℝ}
    (hc : 0 < c) : IsClosed (thickChart (κ f) η '' {p | c ≤ p 0}) := by
  have h := image_thickChart (κ f) η (Ici c)
  exact h ▸ (hk.isClosed_image f c hc).preimage continuous_fst

/-- The part of the faces in the ports of the boundary edge `(g, k)` is a neighbourhood of the
inner points of the port. -/
theorem image_mem_nhds_of_boundary (hk : IsFaceCharts o lam κ) {g : F} {k : Fin 3}
    (hb : lam.IsBoundaryEdge (lam.side g k)) {s r : ℝ} (hr : r ≤ 1 / 2) (hs : |s| < r) :
    κ g '' {q | 0 ≤ q 0 ∧ |q 1 - portPlace k| < r} ∈ 𝓝 (κ g !₂[0, portPlace k + s]) := by
  let x : EuclideanHalfSpace 2 := ⟨!₂[0, portPlace k + s], le_rfl⟩
  have hx : x.1 1 - portPlace k = s := add_sub_cancel_left _ _
  have hwin : ∀ᶠ y in 𝓝 x, |y.1 1 - portPlace k| < r := by
    have hc : Continuous fun y : EuclideanHalfSpace 2 => |y.1 1 - portPlace k| := by fun_prop
    exact hc.continuousAt.eventually_lt continuousAt_const (by rwa [hx])
  obtain ⟨h1, h2⟩ := hk.boundary_port g k hb x rfl
    (by rw [hx]; exact abs_lt.1 (hs.trans_le hr))
  have h3 := HalfSpace.nhds_le_map_of_isBoundaryPoint (h1.of_le (by simp)) ?_ ?_ ?_
  · refine h3 ?_
    rw [Filter.mem_map]
    filter_upwards [hwin] with y hy
    exact ⟨y.1, ⟨y.2, hy⟩, rfl⟩
  · obtain ⟨A, hA, -⟩ := h2
    have : (mfderiv (𝓡∂ 2) (𝓡∂ 2) (fun y : EuclideanHalfSpace 2 => κ g y.1) x : _ → _) = A :=
      funext fun v => (hA v).symm
    rw [this]
    exact A.bijective
  · exact (mem_boundary_euclideanHalfSpace_iff x).2 rfl
  · filter_upwards [hwin] with y hy hyb
    rw [lam.boundary_eq_iUnion_edgeSet]
    refine mem_iUnion₂.2 ⟨_, hb, hk.apply_mem_edgeSet_of_eq_zero g ?_ (hy.trans_le hr)⟩
    rwa [mem_boundary_euclideanHalfSpace_iff] at hyb

/-- A point of an open face in the window of a port of some face is in the window of a port. -/
theorem exists_port_of_apply_eq (hk : IsFaceCharts o lam κ) {f g : F} {k : Fin 3}
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : 0 < p 0) {r : ℝ} (hr : r ≤ 1 / 2)
    (hq : |q 1 - portPlace k| < r)
    (hq0 : 0 ≤ q 0 ∨ |q 0| < 1 / 2 ∧ ¬ lam.IsBoundaryEdge (lam.side g k)) (h : κ f p = κ g q) :
    ∃ l, |p 1 - portPlace l| < r := by
  rcases lt_trichotomy 0 (q 0) with h0 | h0 | h0
  · obtain ⟨-, rfl⟩ := hk.eq_of_pos hp h0 h
    exact ⟨k, hq⟩
  · exact absurd (h ▸ hk.apply_mem_edgeSet_of_eq_zero g h0.symm (hq.trans_le hr))
      (hk.apply_notMem_edgeSet f _ hp)
  · obtain ⟨h1, h2⟩ := hq0.resolve_left (not_le.2 h0)
    obtain ⟨g', l, hne, hs⟩ := exists_second_side h2
    have h3 := hk.glued g k g' l hne hs _ (abs_lt.1 h1) _ (abs_lt.1 (hq.trans_le hr))
    have h4 : (!₂[q 0, portPlace k + (q 1 - portPlace k)] : EuclideanSpace ℝ (Fin 2)) = q := by
      ext i
      fin_cases i <;> simp
    rw [h4] at h3
    obtain ⟨-, rfl⟩ := hk.eq_of_pos hp (neg_pos.2 h0) (h.trans h3)
    exact ⟨l, by simpa [abs_sub_comm] using hq⟩

end IsFaceCharts

/-- **Near the edges the web is at the ports.** -/
theorem exists_forall_port (hk : IsFaceCharts o lam κ) (hB : HasBoundaryPorts lam κ ε w δ W)
    (hI : HasInteriorPorts lam κ ε w δ W) :
    ∃ c > 0, ∀ f (p : EuclideanSpace ℝ (Fin 2)) z, 0 < p 0 → p 0 < c → (κ f p, z) ∈ W.carrier →
      ∃ k, |p 1 - portPlace k| < 3 / 8 := by
  refine (isCompact_carrier W).induction_on
    (p := fun s => ∃ c > 0, ∀ f (p : EuclideanSpace ℝ (Fin 2)) z, 0 < p 0 → p 0 < c →
      (κ f p, z) ∈ s → ∃ k, |p 1 - portPlace k| < 3 / 8) ⟨1, one_pos, fun _ _ _ _ _ h => h.elim⟩
    (fun s t hst ⟨c, hc, h⟩ => ⟨c, hc, fun f p z h1 h2 h3 => h f p z h1 h2 (hst h3)⟩)
    (fun s t ⟨c, hc, h⟩ ⟨c', hc', h'⟩ => ⟨min c c', lt_min hc hc', fun f p z h1 h2 h3 => h3.elim
      (h f p z h1 (h2.trans_le (min_le_left _ _))) (h' f p z h1 (h2.trans_le (min_le_right _ _)))⟩)
    fun x hx => ?_
  have key : ∀ s : Set S, s ∈ 𝓝 x.1 → Prod.fst ⁻¹' s ∈ 𝓝[W.carrier] x := fun s hs =>
    mem_nhdsWithin_of_mem_nhds (continuous_fst.continuousAt hs)
  rcases hk.mem_face_or_mem_edge x.1 with ⟨g, q, hq, hqx⟩ | hb | hi
  · have hO := (hk.isOrientedChart g 0).isOpen_image (B := {p | q 0 / 2 < p 0})
      (isOpen_lt continuous_const (by fun_prop)) fun p hp => (half_pos hq).trans hp
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (hO.mem_nhds ⟨_, half_lt_self hq,
      (thickChart_apply_sub (κ g) 0 q x.2).trans (Prod.ext hqx rfl)⟩), q 0 / 2, half_pos hq,
      fun f p z h1 h2 h3 => ?_⟩
    obtain ⟨p', hp', hpp'⟩ := h3
    have h5 : q 0 / 2 < (!₂[p' 0, p' 1] : EuclideanSpace ℝ (Fin 2)) 0 := hp'
    obtain ⟨-, h4⟩ := hk.eq_of_pos ((half_pos hq).trans h5) h1 (congrArg Prod.fst hpp')
    exact absurd (h4 ▸ h5) h2.not_gt
  · obtain ⟨g, k, hgk, s, hs, hsx⟩ := hB.ends x hx hb
    refine ⟨_, key _ (hsx ▸ hk.image_mem_nhds_of_boundary hgk (r := 3 / 8) (by norm_num)
      (abs_lt.2 hs)), 1, one_pos, fun f p z h1 _ h3 => ?_⟩
    obtain ⟨q, hq, hqp⟩ := h3
    exact hk.exists_port_of_apply_eq h1 (by norm_num) hq.2 (Or.inl hq.1) hqp.symm
  · obtain ⟨g, k, hgk, s, hs, hsx⟩ := hI.crossings x hx hi
    have hO := (hk.isOrientedChart_port hgk 0).isOpen_image
      (B := {p | |p 0| < 1 / 2 ∧ |p 1 - portPlace k| < 3 / 8})
      ((isOpen_lt (by fun_prop : Continuous fun p : Space => |p 0|) continuous_const).inter
        (isOpen_lt (by fun_prop : Continuous fun p : Space => |p 1 - portPlace k|)
          continuous_const)) fun p hp => ⟨hp.1, hp.2.trans (by norm_num)⟩
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (hO.mem_nhds ⟨_, ⟨?_, ?_⟩,
      (thickChart_apply_sub (κ g) 0 !₂[0, portPlace k + s] x.2).trans (Prod.ext hsx.symm rfl)⟩),
      1, one_pos, fun f p z h1 _ h3 => ?_⟩
    · simp
    · simpa using abs_lt.2 hs
    · obtain ⟨q, hq, hqp⟩ := h3
      exact hk.exists_port_of_apply_eq h1 (by norm_num) hq.2 (Or.inr ⟨hq.1, hgk⟩)
        (congrArg Prod.fst hqp).symm

/-- A picture restricts to smaller regions. -/
theorem inter_pairsOver_mono {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₁ H₂ : Type*} [TopologicalSpace H₁]
    [TopologicalSpace H₂] {J₁ : ModelWithCorners ℝ E₁ H₁} {J₂ : ModelWithCorners ℝ E₂ H₂}
    {P N : Type*} [TopologicalSpace P] [ChartedSpace H₁ P] [TopologicalSpace N]
    [ChartedSpace H₂ N] {φ : P → N} {B B' : Set P} {A : Set (TangentPair J₁ P)}
    {X : Set (TangentPair J₂ N)} (hinj : InjOn φ B) (hB : B' ⊆ B)
    (h : X ∩ pairsOver (φ '' B) = tangentPairMap φ '' (A ∩ pairsOver B)) :
    X ∩ pairsOver (φ '' B') = tangentPairMap φ '' (A ∩ pairsOver B') := by
  refine Subset.antisymm ?_ ?_
  · rintro x ⟨hx, q, hq, hqx⟩
    obtain ⟨z, ⟨hz, hzB⟩, rfl⟩ := h.subset ⟨hx, q, hB hq, hqx⟩
    obtain rfl := hinj hzB (hB hq) hqx.symm
    exact ⟨z, ⟨hz, hq⟩, rfl⟩
  · rintro _ ⟨z, ⟨hz, hzB⟩, rfl⟩
    exact ⟨(h.symm.subset ⟨z, ⟨hz, hB hzB⟩, rfl⟩).1, z.1, hzB, rfl⟩

/-- The coordinates at the ports of boundary edges are those of the thickened face. -/
theorem halfThickChart_eq {S : Type*} (c : EuclideanSpace ℝ (Fin 2) → S) (η : Fin 3 → ℝ) :
    halfThickChart c η = thickChart c η ∘ toSpace :=
  funext fun p => Prod.ext (congrArg c (by ext i; fin_cases i <;> rfl)) rfl

/-- **The picture of a web at a port**, over the open face. -/
theorem inter_pairsOver_port (hk : IsFaceCharts o lam κ) (hB : HasBoundaryPorts lam κ ε w δ W)
    (hI : HasInteriorPorts lam κ ε w δ W) (hδ : δ ≤ 1 / 2) (f : F) (k : Fin 3) :
    W.frames ∩ pairsOver (thickChart (κ f) (ε f) '' {p | 0 < p 0 ∧ !₂[p 0, p 1] ∈ portWindow k δ}) =
      tangentPairMap (thickChart (κ f) (ε f)) ''
        (portPicture k (w f k) ∩ pairsOver {p | 0 < p 0 ∧ !₂[p 0, p 1] ∈ portWindow k δ}) := by
  by_cases hb : lam.IsBoundaryEdge (lam.side f k)
  · let B : Set (EuclideanHalfSpace 2 × ℝ) := {p | 0 < p.1.1 0 ∧ p.1.1 ∈ portWindow k δ}
    have hBs : toSpace '' B = {p | 0 < p 0 ∧ !₂[p 0, p 1] ∈ portWindow k δ} := by
      refine Subset.antisymm ?_ fun p hp => ⟨(⟨!₂[p 0, p 1], hp.1.le⟩, p 2), hp, ?_⟩
      · rintro _ ⟨p, hp, rfl⟩
        exact ⟨hp.1, hp.2⟩
      · ext i
        fin_cases i <;> rfl
    have h1 := inter_pairsOver_mono (B' := B) ?_ (fun p hp => hp.2) (hB.picture f k hb)
    · rw [← hBs, ← image_halfPortPicture, ← image_comp, ← image_comp, ← halfThickChart_eq, h1]
      refine image_congr fun x hx => ?_
      rw [halfThickChart_eq]
      have h0 : 0 < toSpace x.1 0 := hx.2.1
      exact tangentPairMap_comp_apply
        ((contMDiffAt_thickChart (p := toSpace x.1) (hk.contMDiffAt f _ h0)).mdifferentiableAt
          (by simp))
        (hasMFDerivAt_toSpace x.1).mdifferentiableAt
    · rw [halfThickChart_eq]
      exact (injOn_thickChart (hk.injOn_port f k) (ε f)).comp injective_toSpace.injOn
        fun p hp => ⟨p.1.2, hp.2.trans (by norm_num)⟩
  · have hsub : portWindow k δ ⊆ {p | |p 0| < 1 / 2 ∧ |p 1 - portPlace k| < 1 / 2} := fun p hp =>
      ⟨hp.1.trans_le hδ, hp.2.trans (by norm_num)⟩
    exact inter_pairsOver_mono (injOn_thickChart ((hk.injOn_window hb).mono hsub) (ε f))
      (fun p hp => hp.2) (hI.picture f k hb).1

/-- The strands through a port are in its window. -/
theorem abs_sub_portPlace_of_mem {k : Fin 3} {l : List Bool} {x : TangentPair (𝓡 3) Space}
    (hx : x ∈ portPicture k l) : |x.1 1 - portPlace k| ≤ 1 / 4 := by
  obtain ⟨j, t, ht⟩ := mem_portPicture_iff.1 hx
  rw [fst_of_mem_upRay ht]
  have h1 := abs_le.1 (abs_strandPos_le j)
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, strandPlace, add_sub_cancel_left]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The points of the picture at the bottom without vertices are at the ports. -/
theorem mem_bottomPicture_nil {l : Fin 3 → List Bool} {x : TangentPair (𝓡 3) Space} :
    x ∈ bottomPicture n l [] ↔ ∃ k, x ∈ portPicture k (l k) := by
  simp [bottomPicture]

/-- **Near the edges a web over an open face is the picture at the bottom** without vertices. -/
theorem exists_hasBottom (hk : IsFaceCharts o lam κ) (hB : HasBoundaryPorts lam κ ε w δ W)
    (hI : HasInteriorPorts lam κ ε w δ W) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (f : F) :
    ∃ c, HasBottom n (w f) [] c (pullFrames (thickChart (κ f) (ε f)) {p | 0 < p 0} W)
      {p | 0 < p 0 ∧ thickChart (κ f) (ε f) p ∈ W.vertices} := by
  have hch := hk.isOrientedChart f (ε f)
  obtain ⟨c₀, hc₀, hport⟩ := exists_forall_port hk hB hI
  have hfin : {p : Space | 0 < p 0 ∧ thickChart (κ f) (ε f) p ∈ W.vertices}.Finite := by
    refine Finite.of_finite_image (f := thickChart (κ f) (ε f)) (W.finite_vertices.subset ?_)
      (hch.injOn.mono fun p hp => hp.1)
    rintro _ ⟨p, hp, rfl⟩
    exact hp.2
  have hev : ∀ᶠ c in 𝓝[>] (0 : ℝ), c ∈ Ioo 0 (min c₀ δ) := Ioo_mem_nhdsGT (lt_min hc₀ hδ0)
  obtain ⟨c, ⟨hc0, hc⟩, hcv⟩ := (hev.and ((Filter.eventually_all_finite hfin).2 fun p hp =>
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (eventually_lt_nhds hp.1))).exists
  have hcc := hc.trans_le (min_le_left _ _)
  have hcδ := hc.trans_le (min_le_right _ _)
  have key : ∀ (x : TangentPair (𝓡 3) Space) k, 0 < x.1 0 → x.1 0 < c →
      |x.1 1 - portPlace k| < 3 / 8 →
        (x ∈ pullFrames (thickChart (κ f) (ε f)) {p | 0 < p 0} W ↔ x ∈ portPicture k (w f k)) :=
      fun x k h0 h1 h2 => by
    have h3 := pullFrames_inter_pairsOver hch (fun p hp => hp.1)
      (inter_pairsOver_port hk hB hI hδ f k)
    have h4 : x ∈ pairsOver {p : Space | 0 < p 0 ∧ !₂[p 0, p 1] ∈ portWindow k δ} :=
      ⟨h0, (abs_of_pos h0).trans_lt (h1.trans hcδ), h2⟩
    exact ⟨fun h => (h3.subset ⟨h, h4⟩).1, fun h => (h3.symm.subset ⟨h, h4⟩).1⟩
  refine ⟨c, ?_, ?_, hc0, Or.inl rfl⟩
  · ext x
    constructor
    · rintro ⟨hx, hxc⟩
      obtain ⟨hx0, hxW⟩ := (fst_image_pullFrames (W := W) hch).subset (mem_image_of_mem _ hx)
      obtain ⟨k, hk'⟩ := hport f !₂[x.1 0, x.1 1] _ hx0 (LT.lt.trans hxc hcc) hxW
      exact ⟨mem_bottomPicture_nil.2 ⟨k, (key x k hx0 hxc hk').1 hx⟩, hx0, hxc⟩
    · rintro ⟨hx, hx0, hxc⟩
      obtain ⟨k, hk'⟩ := mem_bottomPicture_nil.1 hx
      exact ⟨(key x k hx0 hxc ((abs_sub_portPlace_of_mem hk').trans_lt (by norm_num))).2 hk', hxc⟩
  · have h1 : bottomVertices [] = ∅ := by simp [bottomVertices]
    rw [h1, eq_empty_iff_forall_notMem]
    exact fun p hp => (hcv p hp.1).not_gt hp.2

/-- Sets which agree off a set have the same part in every set disjoint from it. -/
theorem inter_eq_of_sdiff_eq {α : Type*} {X X' B Y : Set α} (h : X \ B = X' \ B)
    (hY : Disjoint Y B) : X ∩ Y = X' ∩ Y := by
  ext x
  constructor
  · exact fun hx => ⟨(h.subset ⟨hx.1, disjoint_left.1 hY hx.2⟩).1, hx.2⟩
  · exact fun hx => ⟨(h.symm.subset ⟨hx.1, disjoint_left.1 hY hx.2⟩).1, hx.2⟩

/-- The open faces are disjoint. -/
theorem IsFaceCharts.disjoint_image (hk : IsFaceCharts o lam κ) {f g : F} (hfg : f ≠ g)
    (η η' : Fin 3 → ℝ) :
    Disjoint (thickChart (κ f) η '' {p | 0 < p 0}) (thickChart (κ g) η' '' {p | 0 < p 0}) := by
  rw [disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
  exact hfg (hk.eq_of_apply_eq (p := !₂[p 0, p 1]) (q := !₂[q 0, q 1]) hp hq
    (congrArg Prod.fst h).symm)

/-- **Over the faces a web has a standard position.** -/
theorem exists_isotopic_forall_hasBottom [T2Space S] (hk : IsFaceCharts o lam κ)
    (hB : HasBoundaryPorts lam κ ε w δ W) (hI : HasInteriorPorts lam κ ε w δ W) (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / 2) (hlin : HasLinearVertices o W) (T : Finset F) :
    ∃ W' : FramedWeb (𝓡∂ 2) S n, W.Isotopic W' ∧
      AgreeOutside (⋃ f ∈ T, thickChart (κ f) (ε f) '' {p | 0 < p 0}) W W' ∧
      ∀ f ∈ T, ∃ v A, W'.HasPicture (thickChart (κ f) (ε f)) {p | 0 < p 0} A (bottomVertices v)
        (fun _ => ∅) ∧ HasBottom n (w f) v (1 / 4) A (bottomVertices v) ∧
        ∀ p ∈ Sigma.fst '' A, |p 2| < 1 ∧ p 1 < 3 := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨W, .refl _, ⟨rfl, rfl, fun _ => rfl⟩, by simp⟩
  | insert g T hg ih =>
    obtain ⟨W₁, hW₁, hag, hT⟩ := ih
    have hdis : ∀ f ∈ T, Disjoint (thickChart (κ f) (ε f) '' {p | 0 < p 0})
        (thickChart (κ g) (ε g) '' {p | 0 < p 0}) := fun f hf =>
      hk.disjoint_image (ne_of_mem_of_not_mem hf hg) _ _
    have hdis' : Disjoint (thickChart (κ g) (ε g) '' {p | 0 < p 0})
        (⋃ f ∈ T, thickChart (κ f) (ε f) '' {p | 0 < p 0}) := by
      simp only [disjoint_iUnion_right]
      exact fun f hf => (hdis f hf).symm
    have hch := hk.isOrientedChart g (ε g)
    have h1 : pullFrames (thickChart (κ g) (ε g)) {p | 0 < p 0} W =
        pullFrames (thickChart (κ g) (ε g)) {p | 0 < p 0} W₁ := by
      have h := inter_eq_of_sdiff_eq hag.1 (hdis'.preimage Sigma.fst)
      ext x
      exact and_congr_right fun hx => ⟨fun hxW => (h.subset ⟨hxW, mem_image_of_mem _ hx⟩).1,
        fun hxW => (h.symm.subset ⟨hxW, mem_image_of_mem _ hx⟩).1⟩
    have h2 : {p : Space | 0 < p 0 ∧ thickChart (κ g) (ε g) p ∈ W.vertices} =
        {p | 0 < p 0 ∧ thickChart (κ g) (ε g) p ∈ W₁.vertices} := by
      have h := inter_eq_of_sdiff_eq hag.2.1 hdis'
      ext p
      exact and_congr_right fun hp => ⟨fun hpW => (h.subset ⟨hpW, mem_image_of_mem _ hp⟩).1,
        fun hpW => (h.symm.subset ⟨hpW, mem_image_of_mem _ hp⟩).1⟩
    obtain ⟨c, hc⟩ := exists_hasBottom hk hB hI hδ0 hδ g
    obtain ⟨v, A, V, hm, hA, rfl, hreg⟩ := hc.exists_standard (isHalfWeb_pullFrames hch
      (fun η hη => hk.isClosed_image_thickChart g (ε g) hη) hlin)
    rw [h1, h2] at hm
    obtain ⟨W₂, hW₂, hag₂, hpic⟩ := exists_isotopic_moved hch hm
    refine ⟨W₂, .trans _ _ _ hW₁ hW₂, ?_, fun f hf => ?_⟩
    · rw [Finset.set_biUnion_insert, union_comm]
      exact hag.trans hag₂
    · rcases Finset.mem_insert.1 hf with rfl | hf
      · exact ⟨v, A, hpic, hA, hreg⟩
      · obtain ⟨v, A, h3, h4⟩ := hT f hf
        exact ⟨v, A, hasPicture_of_agreeOutside h3 hag₂ (hdis f hf), h4⟩

end FurtherTheorems.SLnInjective
