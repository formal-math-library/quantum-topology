/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.EdgeFan
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionPlaced
import Canon.Lemmas.FurtherTheorems.SLnInjective.WallEnds

/-!
# The picture of a web in the half-ball of a strip

Near a port of a boundary edge a web is given by the picture over the face: the vertices and the
tangle above them.  In the coordinates of a strip at the port the web shows the part of this picture
in the strip.

## Main definitions

* `FurtherTheorems.SLnInjective.Strip.toFace`: the coordinates at a strip in those of the face.

## Main results

* `FurtherTheorems.SLnInjective.IsRefilled.mem_frames_iff`: the web in the coordinates of a strip.
* `FurtherTheorems.SLnInjective.IsRefilled.hasPicture_strip`: its picture in the half-ball.
-/

open scoped Manifold ContDiff
open Set Skein Skein.FramedWeb Skein.WebPicture Surface

noncomputable section

namespace FurtherTheorems.SLnInjective

section Coordinates

variable {G : ModelVec → Space}

/-- The derivative of a smooth function of the coordinates of the thickened half-plane. -/
theorem hasMFDerivAt_comp_coe (hG : ContDiff ℝ ∞ G) (p : EuclideanHalfSpace 2 × ℝ) :
    HasMFDerivAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (fun p => G (p.1.1, p.2)) p
      (fderiv ℝ G (p.1.1, p.2)) := by
  have h1 : HasMFDerivAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun p : EuclideanHalfSpace 2 × ℝ => (𝓡∂ 2) p.1) p
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) :=
    (𝓡∂ 2).hasMFDerivAt.comp p (hasMFDerivAt_fst p)
  have h2 : HasMFDerivAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
      (Prod.snd : EuclideanHalfSpace 2 × ℝ → ℝ) p
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) := hasMFDerivAt_snd p
  have h3 : HasMFDerivAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ModelVec)
      (fun p : EuclideanHalfSpace 2 × ℝ => (((𝓡∂ 2) p.1, p.2) : ModelVec)) p
      (ContinuousLinearMap.id ℝ ModelVec) :=
    ⟨h1.1.prodMk h2.1, h1.2.prodMk h2.2⟩
  exact (hG.differentiable (by simp) _).hasFDerivAt.hasMFDerivAt.comp p h3

/-- The image of the oriented framed points of a curve with upward framing. -/
theorem image_upPairs_comp_coe (hG : ContDiff ℝ ∞ G) {q v : ModelVec} (hq : 0 ≤ q.1 0) {b : ℝ}
    (hb : 0 < b) (h : fderiv ℝ G q (0, 1) = b • upVector) :
    tangentPairMap (J := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (J' := 𝓡 3) (fun p => G (p.1.1, p.2)) ''
      upPairs q v = upRay (G q) (fderiv ℝ G q v) := by
  have hq' := coe_modelPoint hq
  have hF : ∀ u : ModelVec, @Eq Space (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
      (fun p : EuclideanHalfSpace 2 × ℝ => G (p.1.1, p.2)) (modelPoint q) u)
      (fderiv ℝ G q u) := fun u => by
    rw [(hasMFDerivAt_comp_coe hG _).mfderiv, hq']
    rfl
  ext x
  constructor
  · rintro ⟨_, ⟨a, b', c', ha, hb', rfl⟩, rfl⟩
    refine ⟨a, b' * b, c', ha, mul_pos hb' hb, tangentPair_ext (congrArg G hq') ?_ ?_⟩
    · exact (hF _).trans (map_smul _ _ _)
    · refine (hF _).trans ?_
      rw [map_add, map_smul, map_smul, h, smul_smul]
  · rintro ⟨a, b', c', ha, hb', rfl⟩
    refine ⟨⟨modelPoint q, a • v, (b' / b) • ((0, 1) : ModelVec) + c' • v⟩,
      ⟨a, b' / b, _, ha, div_pos hb' hb, rfl⟩, tangentPair_ext (congrArg G hq') ?_ ?_⟩
    · exact (hF _).trans (map_smul _ _ _)
    · refine (hF _).trans ?_
      rw [map_add, map_smul, map_smul, h, smul_smul, div_mul_cancel₀ _ hb.ne']

end Coordinates

section Pairs

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] {H₁ H₂ : Type*} [TopologicalSpace H₁] [TopologicalSpace H₂]
  {J₁ : ModelWithCorners ℝ E₁ H₁} {J₂ : ModelWithCorners ℝ E₂ H₂} {P N : Type*}
  [TopologicalSpace P] [ChartedSpace H₁ P] [TopologicalSpace N] [ChartedSpace H₂ N]

/-- A picture in coordinates with surjective differentials is given by its members. -/
theorem inter_pairsOver_of_mem_iff {φ : P → N} {B : Set P} {A : Set (TangentPair J₁ P)}
    {X : Set (TangentPair J₂ N)} (hd : ∀ b ∈ B, Function.Surjective (mfderiv J₁ J₂ φ b))
    (h : ∀ z : TangentPair J₁ P, z.1 ∈ B → (tangentPairMap φ z ∈ X ↔ z ∈ A)) :
    X ∩ pairsOver (φ '' B) = tangentPairMap φ '' (A ∩ pairsOver B) := by
  refine Subset.antisymm ?_ ?_
  · rintro ⟨_, u, v⟩ ⟨hx, b, hb, rfl⟩
    obtain ⟨u, rfl⟩ := hd b hb u
    obtain ⟨v, rfl⟩ := hd b hb v
    exact ⟨⟨b, u, v⟩, ⟨(h ⟨b, u, v⟩ hb).1 hx, hb⟩, rfl⟩
  · rintro _ ⟨z, ⟨hz, hzB⟩, rfl⟩
    exact ⟨(h z hzB).2 hz, z.1, hzB, rfl⟩

end Pairs

namespace Strip

variable {N j m : ℕ} (T : Strip N j m) (k : Fin 3) (r : ℝ) (ε : Fin 3 → ℝ)

/-- The coordinates at a strip in those of the thickened face. -/
def toFace (p : ModelVec) : Space :=
  !₂[r * p.1 0, T.place k (p.1 1), T.height (ε k) p.2 - heightTilt ε (T.place k (p.1 1))]

/-- The coordinates at a strip in those of the thickened face with its boundary. -/
def toPort (p : EuclideanHalfSpace 2 × ℝ) : EuclideanHalfSpace 2 × ℝ :=
  (halfPoint (r * p.1.1 0) (T.place k (p.1.1 1)),
    T.height (ε k) p.2 - heightTilt ε (T.place k (p.1.1 1)))

/-- The coordinates are smooth. -/
theorem contDiff_toFace : ContDiff ℝ ∞ (T.toFace k r ε) := by
  have h0 : ∀ i : Fin 2, ContDiff ℝ ∞ fun p : ModelVec => p.1 i := fun i =>
    (contDiff_euclidean.1 contDiff_id i).comp contDiff_fst
  have h1 : ContDiff ℝ ∞ fun p : ModelVec => T.place k (p.1 1) := (T.contDiff_place k).1.comp (h0 1)
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_const.mul (h0 0)
  · exact h1
  · exact ((T.isHeightChange_height (ε k)).1.comp contDiff_snd).sub
      ((contDiff_heightTilt ε).comp h1)

/-- The upward direction stays. -/
theorem fderiv_toFace_up (q : ModelVec) : ∃ b : ℝ, 0 < b ∧
    fderiv ℝ (T.toFace k r ε) q (0, 1) = b • upVector := by
  have hφ := T.isHeightChange_height (ε k)
  refine ⟨_, hφ.2 q.2, ?_⟩
  have h1 : HasDerivAt (fun s : ℝ => q + s • ((0, 1) : ModelVec)) (0, 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0, 1) : ModelVec)).const_add q
  have h2 : HasFDerivAt (T.toFace k r ε) (fderiv ℝ (T.toFace k r ε) q)
      (q + (0 : ℝ) • ((0, 1) : ModelVec)) := by
    simpa using ((T.contDiff_toFace k r ε).differentiable (by simp) q).hasFDerivAt
  have h3 : HasDerivAt (fun s : ℝ => T.height (ε k) (q.2 + s)) (deriv (T.height (ε k)) q.2) 0 :=
    HasDerivAt.comp_const_add q.2 0 (by simpa using (hφ.1.differentiable (by simp) q.2).hasDerivAt)
  refine (h2.comp_hasDerivAt 0 h1).unique ?_
  have h4 := EuclideanSurface.hasDerivAt_vec3 (hasDerivAt_const (0 : ℝ) (r * q.1 0))
    (hasDerivAt_const (0 : ℝ) (T.place k (q.1 1)))
    (h3.sub_const (heightTilt ε (T.place k (q.1 1))))
  refine (h4.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  · ext i
    fin_cases i <;> simp
  · simp [toFace]

variable {r}

/-- The coordinates with the boundary are smooth. -/
theorem contMDiff_toPort (hr : 0 ≤ r) : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
    (T.toPort k r ε) := by
  have hg : ContDiff ℝ ∞ (gridMap (fun x => r * x) (T.place k)) :=
    contDiff_gridMap (contDiff_const.mul contDiff_id) (T.contDiff_place k).1
  have h1 : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ fun x : EuclideanHalfSpace 2 =>
      halfPoint (r * x.1 0) (T.place k (x.1 1)) := by
    refine (𝓡∂ 2).contMDiffOn_symm.comp_contMDiff
      (hg.contMDiff.comp (HalfPlanes.contMDiff_incl 2)) fun x => ?_
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact mul_nonneg hr x.2
  have h2 : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ fun x : EuclideanHalfSpace 2 =>
      heightTilt ε (T.place k (x.1 1)) :=
    (((contDiff_heightTilt ε).comp (T.contDiff_place k).1).comp
      (contDiff_euclidean.1 contDiff_id 1)).contMDiff.comp (HalfPlanes.contMDiff_incl 2)
  exact (h1.comp contMDiff_fst).prodMk
    (((T.isHeightChange_height (ε k)).1.contMDiff.comp contMDiff_snd).sub (h2.comp contMDiff_fst))

/-- The two coordinates agree. -/
theorem toSpace_comp_toPort (hr : 0 ≤ r) :
    toSpace ∘ T.toPort k r ε = fun p => T.toFace k r ε (p.1.1, p.2) := by
  funext p
  have h := coe_halfPoint (mul_nonneg hr p.1.2) (T.place k (p.1.1 1))
  show !₂[(halfPoint _ _).1 0, (halfPoint _ _).1 1, _] = _
  rw [h]
  rfl

/-- The coordinates at a strip are those of the surface. -/
theorem halfThickChart_comp_toPort {S : Type*} (c : EuclideanSpace ℝ (Fin 2) → S) (hr : 0 ≤ r) :
    halfThickChart c ε ∘ T.toPort k r ε = Prod.map (T.disc k r c) (T.height (ε k)) := by
  funext p
  have h := coe_halfPoint (mul_nonneg hr p.1.2) (T.place k (p.1.1 1))
  refine Prod.ext (congrArg c h) ?_
  show T.height (ε k) p.2 - heightTilt ε _ + heightTilt ε ((halfPoint _ _).1 1) = _
  rw [h]
  exact sub_add_cancel _ _

end Strip

section Picture

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {n : ℕ} {o : Manifold.Orientation (𝓡∂ 2) S}
  {lam : IdealTriangulation S F E} {κ : F → EuclideanSpace ℝ (Fin 2) → S} {ε : F → Fin 3 → ℝ}
  {w : F → Fin 3 → List Bool} {W W' : FramedWeb (𝓡∂ 2) S n} {f : F} {k : Fin 3}

/-- A change of the web over an open face away from the edges keeps the position at the boundary
edges. -/
theorem HasBoundaryPorts.of_agreeOutside (hk : IsFaceCharts o lam κ) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : HasBoundaryPorts lam κ ε w δ W)
    (hW : AgreeOutside (thickChart (κ f) (ε f) '' {p | δ < p 0}) W W') :
    HasBoundaryPorts lam κ ε w δ W' where
  picture g l hb := by
    rw [← h.picture g l hb]
    refine (inter_eq_of_sdiff_eq hW.1 (Disjoint.preimage Sigma.fst ?_)).symm
    rw [disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
    have hq0 : δ < q 0 := hq
    have hp0 : |p.1.1 0| < δ := hp.1
    have hp1 : |p.1.1 1 - portPlace l| < 1 / 2 := hp.2.trans (by norm_num)
    have hqp : κ f !₂[q 0, q 1] = κ g p.1.1 := congrArg Prod.fst h
    rcases (p.1.2 : 0 ≤ p.1.1 0).eq_or_lt with h0 | h0
    · exact hk.notMem_boundary (f := f) (p := !₂[q 0, q 1]) (hδ.trans_lt hq0)
        (hqp ▸ (hk.mem_boundary_iff hb p.1.2 hp1).2 h0.symm)
    · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0)
        (hk.eq_of_pos (p := !₂[q 0, q 1]) (hδ.trans_lt hq0) h0 hqp).2
      exact ((le_abs_self _).trans_lt hp0).not_gt (hq0.trans_eq h1)
  ends p hp hpb := by
    refine h.ends p (hW.symm.mem_carrier hp ?_) hpb
    rintro ⟨q, hq, rfl⟩
    exact hk.notMem_boundary (f := f) (p := !₂[q 0, q 1]) (hδ.trans_lt hq) hpb

variable {x : ∀ f, FaceTangle n (portWord (w f))} {P : List (ℝ × Bool)} {a c : ℕ}
  {A : FramedTangleB a c} [DecidableEq F]

/-- A refilled web is in standard position at the boundary edges. -/
theorem IsRefilled.hasBoundaryPorts (hk : IsFaceCharts o lam κ)
    (h : IsRefilled lam κ ε w x f P A W) : HasBoundaryPorts lam κ ε w (1 / 32) W := by
  obtain ⟨y, W₀, hy, hW₀⟩ := h.outside
  exact (hy.placed.boundary.mono hk (by norm_num)).of_agreeOutside hk (by norm_num) hW₀

/-- The picture of a face on its line. -/
theorem mem_facePicture_iff_of_eq_zero {v : Fin 3 → List Bool} {y : TangentPair (𝓡 3) Space}
    (hy : y.1 0 = 0) (hyk : |y.1 1 - portPlace k| < 3 / 8) :
    y ∈ facePicture n v P A ↔ y ∈ portPicture k (v k) := by
  have h1 : y ∈ facePicture n v P A ↔ y ∈ rowPicture n v P :=
    ⟨fun h => h.elim And.left fun h => absurd (le_of_mem_shiftPair_image h) (by rw [hy]; norm_num),
      fun h => Or.inl ⟨h, by rw [hy]; norm_num⟩⟩
  rw [h1]
  constructor
  · rintro (h | h)
    · obtain ⟨l, h⟩ := mem_iUnion.1 h
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      rw [oriented_upLine] at hj
      obtain ⟨t, ht⟩ := mem_iUnion.1 hj
      have h2 : |y.1 1 - portPlace l| < 3 / 8 := by
        rw [fst_of_mem_upRay ht]
        exact abs_strandPlace_sub_lt l j
      obtain rfl : l = k := by
        have h3 := abs_lt.1 h2
        have h4 := abs_lt.1 hyk
        fin_cases l <;> fin_cases k <;> first | rfl | (norm_num [portPlace] at h3 h4; linarith)
      exact h
    · obtain ⟨b, -, h⟩ := mem_iUnion₂.1 h
      rw [oriented_upFan] at h
      obtain ⟨j, h⟩ := mem_iUnion.1 h
      obtain ⟨t, h⟩ := mem_iUnion.1 h
      have h2 : y.1 0 = t := by
        rw [fst_of_mem_upRay h]
        rfl
      have h3 : (1 / 16 : ℝ) ≤ t := t.2
      linarith
  · exact fun h => Or.inl (mem_iUnion.2 ⟨k, h⟩)

/-- **The picture of a refilled web at a strip** is that of the face, read in the coordinates of the
strip. -/
theorem IsRefilled.mem_frames_iff (hk : IsFaceCharts o lam κ) (h : IsRefilled lam κ ε w x f P A W)
    (hb : lam.IsBoundaryEdge (lam.side f k)) {N j m : ℕ} (T : Strip N j m) {r : ℝ} (hr : 0 < r)
    (z : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)) :
    tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map (T.disc k r (κ f)) (T.height (ε f k))) z ∈
        W.frames ↔
      tangentPairMap (J' := 𝓡 3) (fun p => T.toFace k r (ε f) (p.1.1, p.2)) z ∈
        facePicture n (w f) P A := by
  set ψ := T.disc k r (κ f) with hψ
  set φ := T.height (ε f k) with hφ
  have hcomp : halfThickChart (κ f) (ε f) ∘ T.toPort k r (ε f) = Prod.map ψ φ :=
    T.halfThickChart_comp_toPort k (ε f) (κ f) hr.le
  have hσ := (T.contMDiff_toPort k (ε f) hr.le).mdifferentiable (by simp)
  have hσ1 : ∀ p, |(T.toPort k r (ε f) p).1.1 1 - portPlace k| < 3 / 8 := fun p => by
    have h1 := coe_halfPoint (mul_nonneg hr.le p.1.2) (T.place k (p.1.1 1))
    show |(halfPoint _ _).1 1 - _| < _
    rw [h1]
    exact T.abs_place_sub_lt k _
  have hH : ∀ p, MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (halfThickChart (κ f) (ε f)) (T.toPort k r (ε f) p) := fun p =>
    (contMDiffAt_halfThickChart hk hb ((hσ1 p).trans (by norm_num))).mdifferentiableAt (by simp)
  have h1 : tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map ψ φ) z =
      tangentPairMap (halfThickChart (κ f) (ε f))
        (tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (T.toPort k r (ε f)) z) := by
    rw [← hcomp]
    exact tangentPairMap_comp_apply (hH _) (hσ _)
  have h2 : tangentPairMap (J' := 𝓡 3) (fun p => T.toFace k r (ε f) (p.1.1, p.2)) z =
      tangentPairMap toSpace
        (tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (T.toPort k r (ε f)) z) := by
    rw [← T.toSpace_comp_toPort k (ε f) hr.le]
    exact tangentPairMap_comp_apply (hasMFDerivAt_toSpace _).mdifferentiableAt (hσ _)
  -- the differentials are injective
  have hd : Function.Injective (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (halfThickChart (κ f) (ε f)) (T.toPort k r (ε f) z.1)) := by
    have h3 := mfderiv_comp z.1 (hH z.1) (hσ z.1)
    rw [hcomp] at h3
    have h4 := injective_mfderiv_wallChart (T.isOrientedHalfDisc_disc hk hb hr).1
      (T.isHeightChange_height (ε f k)) z.1
    rw [h3] at h4
    let L : ModelVec →ₗ[ℝ] ModelVec := (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (T.toPort k r (ε f)) z.1 : ModelVec →L[ℝ] ModelVec).toLinearMap
    have h5 : Function.Injective L := Function.Injective.of_comp h4
    have h6 : Function.Surjective L := LinearMap.injective_iff_surjective.1 h5
    exact Function.Injective.of_comp_right h4 h6
  have hs : Function.Injective (tangentPairMap (J := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (J' := 𝓡 3) toSpace) := by
    rintro ⟨p, u, v⟩ ⟨q, u', v'⟩ h
    obtain rfl := injective_toSpace (congrArg Sigma.fst h)
    refine tangentPairMap_injective ?_ h
    rw [(hasMFDerivAt_toSpace p).mfderiv]
    intro a b hab
    have h3 : ∀ i, toSpaceL a i = toSpaceL b i := fun i => congrArg (fun v : Space => v i) hab
    refine Prod.ext ?_ (h3 2)
    ext i
    fin_cases i
    exacts [h3 0, h3 1]
  rw [h1, h2]
  set y := tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (T.toPort k r (ε f)) z with hy
  have hyk : |y.1.1.1 1 - portPlace k| < 3 / 8 := hσ1 z.1
  rcases (y.1.1.2 : 0 ≤ y.1.1.1 0).eq_or_lt with h0 | h0
  · rw [mem_facePicture_iff_of_eq_zero (k := k) h0.symm hyk]
    have hpic := (h.hasBoundaryPorts hk).picture f k hb
    have hyw : y.1.1.1 ∈ portWindow k (1 / 32) := ⟨by rw [← h0]; norm_num, hyk⟩
    constructor
    · intro hyW
      obtain ⟨y', ⟨hy', hy'w⟩, hyy⟩ := hpic.subset ⟨hyW, y.1, hyw, rfl⟩
      have h3 : y'.1 = y.1 := eq_of_halfThickChart_eq hk hb (hy'w.2.trans (by norm_num))
        (hyk.trans (by norm_num)) (congrArg Sigma.fst hyy)
      have h4 : y' = y := by
        obtain ⟨p, u⟩ := y'
        obtain rfl : p = T.toPort k r (ε f) z.1 := h3
        exact tangentPairMap_injective hd hyy
      rw [← h4]
      exact ((image_halfPortPicture k (w f k) univ).subset ⟨y', ⟨hy', mem_univ _⟩, rfl⟩).1
    · intro hyP
      obtain ⟨y', ⟨hy', -⟩, hyy⟩ := (image_halfPortPicture k (w f k) univ).superset
        ⟨hyP, y.1, mem_univ _, rfl⟩
      obtain rfl := hs hyy
      exact (hpic.superset ⟨_, ⟨hy', hyw⟩, rfl⟩).1
  · have h3 : tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (halfThickChart (κ f) (ε f)) y =
        tangentPairMap (thickChart (κ f) (ε f)) (tangentPairMap (J' := 𝓡 3) toSpace y) := by
      rw [halfThickChart_eq]
      exact tangentPairMap_comp_apply ((contMDiffAt_thickChart (p := toSpace y.1)
        (hk.contMDiffAt f _ h0)).mdifferentiableAt (by simp))
        (hasMFDerivAt_toSpace _).mdifferentiableAt
    have hpic := (h.hasPicture hk).1
    rw [h3]
    constructor
    · intro hyW
      obtain ⟨y', ⟨hy', hy'0⟩, hyy⟩ := hpic.subset ⟨hyW, toSpace y.1, h0, rfl⟩
      rw [← hk.eq_of_tangentPairMap_eq hy'0 h0 hyy]
      exact hy'
    · exact fun hy => (hpic.superset ⟨_, ⟨hy, h0⟩, rfl⟩).1

omit [DecidableEq F] in
/-- The vertices of a web are not over the boundary. -/
theorem notMem_vertices_of_mem_boundary {p : S × ℝ} (hp : p.1 ∈ (𝓡∂ 2).boundary S) :
    p ∉ W.vertices := by
  obtain ⟨_, _, _, _, _, -, -, hv, -⟩ := W.exists_param
  rw [hv]
  exact fun h => disjoint_left.1 ((𝓡∂ 2).disjoint_interior_boundary (M := S)) h.1 hp

/-- **The picture of a refilled web in the half-ball of a strip.** -/
theorem IsRefilled.hasPicture_strip (hk : IsFaceCharts o lam κ)
    (h : IsRefilled lam κ ε w x f P A W) (hP : ∀ a ∈ P, a.1 ≤ -4)
    (hb : lam.IsBoundaryEdge (lam.side f k)) {j m : ℕ} (hj : j + m ≤ (w f k).length)
    (T : Strip (w f k).length j m) {r : ℝ} (hr : 0 < r) (he : |ε f k| = 1)
    {Q : Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ))}
    (hQ : ∀ z : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ),
      z.1 ∈ standardHalfBall → (tangentPairMap (J' := 𝓡 3)
        (fun p => T.toFace k r (ε f) (p.1.1, p.2)) z ∈ facePicture n (w f) P A ↔ z ∈ Q)) :
    W.HasPicture (Prod.map (T.disc k r (κ f)) (T.height (ε f k))) standardHalfBall Q ∅ fun l =>
      {p | (l : ℕ) + 1 = n ∧ ∃ i : Fin m,
        p = (halfPoint 0 (strandPos m i), ε f k * strandPos m i)} := by
  have hψ := (T.isOrientedHalfDisc_disc hk hb hr).1
  have hφ := T.isHeightChange_height (ε f k)
  refine ⟨inter_pairsOver_of_mem_iff (fun b _ => ?_) fun z hz =>
    (h.mem_frames_iff hk hb T hr z).trans (hQ z hz), ?_, fun l => ?_⟩
  · let L : ModelVec →ₗ[ℝ] ModelVec := (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (Prod.map (T.disc k r (κ f)) (T.height (ε f k))) b : ModelVec →L[ℝ] ModelVec).toLinearMap
    have h5 : Function.Injective L := injective_mfderiv_wallChart hψ hφ b
    have h6 : Function.Surjective L := LinearMap.injective_iff_surjective.1 h5
    exact h6
  · rw [empty_inter, image_empty, eq_empty_iff_forall_notMem]
    rintro _ ⟨hv, b, -, rfl⟩
    rcases (b.1.2 : 0 ≤ b.1.1 0).eq_or_lt with h0 | h0
    · have h1 : T.disc k r (κ f) b.1 ∈ (𝓡∂ 2).boundary S := (hψ.2.2.2 b.1).2 h0.symm
      exact notMem_vertices_of_mem_boundary (W := W)
        (p := (T.disc k r (κ f) b.1, T.height (ε f k) b.2)) h1 hv
    · have h1 : thickChart (κ f) (ε f) (T.toFace k r (ε f) (b.1.1, b.2)) =
          Prod.map (T.disc k r (κ f)) (T.height (ε f k)) b := by
        rw [← T.halfThickChart_comp_toPort k (ε f) (κ f) hr.le, halfThickChart_eq,
          Function.comp_assoc, T.toSpace_comp_toPort k (ε f) hr.le]
        rfl
      have h2 : 0 < T.toFace k r (ε f) (b.1.1, b.2) 0 := mul_pos hr h0
      obtain ⟨q, ⟨⟨a, ha, rfl⟩, hq⟩, hqb⟩ := (h.hasPicture hk).2.1.subset ⟨hv, _, h2, h1⟩
      have h3 := hk.injOn_thickChart f (ε f) hq h2 (hqb.trans h1.symm)
      have h4 : a.1 = T.place k (b.1.1 1) := congrArg (fun v : Space => v 1) h3
      have h5 := abs_lt.1 (T.abs_place_sub_lt k (b.1.1 1))
      have h6 : -2 ≤ portPlace k := by fin_cases k <;> norm_num [portPlace]
      linarith [hP a ha]
  · exact (h.hasBoundaryPorts hk).states_inter hk (by norm_num) (h.hasHighestStates hk) hb hr hj T
      he l

end Picture

end FurtherTheorems.SLnInjective
