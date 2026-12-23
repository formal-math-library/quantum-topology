/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.CapFace
import Canon.Lemmas.FurtherTheorems.SLnInjective.CapRow
import Canon.Lemmas.FurtherTheorems.SLnInjective.StripFace
import Canon.Lemmas.FurtherTheorems.SLnInjective.WallTurn

/-!
# Caps at a boundary edge

If the tangle over a face begins with a cap over two neighbouring strands through the port of a
boundary edge, then the web shows an arc in a half-ball at the wall.  The arc can be removed, with a
factor which is zero as the states at its ends are highest and so are not conjugate.

## Main results

* `FurtherTheorems.SLnInjective.IsRefilled.mk_eq_zero_of_cap`: the class of such a web is zero.
-/

open scoped Manifold ContDiff
open Set Skein Skein.FramedWeb Skein.WebPicture Surface TangleB TangleB.Curve CategoryTheory
  MonoidalCategory

noncomputable section

namespace FurtherTheorems.SLnInjective

namespace Strip

variable {N j : ℕ} (T : Strip N j 2) {k : Fin 3} {r : ℝ} {ε : Fin 3 → ℝ}

/-- The width of a strip for two strands. -/
theorem scale_eq (hj : j + 2 ≤ N) : T.scale = 1 / (2 * N) := by
  have h0 := T.strand 0 ⟨j, by omega⟩ rfl
  have h1 := T.strand 1 ⟨j + 1, by omega⟩ rfl
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [strandPos] at h0 h1
  push_cast at h0 h1
  field_simp at h0 h1 ⊢
  norm_num at h0 h1
  linarith

/-- The arch in the coordinates of the strip. -/
def archPoint (r e t : ℝ) : ModelVec :=
  (!₂[(smoothHump t + 1 / 8) / r, 1 / 2 - smoothStep t], e * (1 / 2 - smoothStep t))

variable (k) in
/-- The places in a strip for two strands. -/
theorem place_eq (hj : j + 2 ≤ N) {y : ℝ} (hy : |y| ≤ 1 / 2) :
    T.place k y = strandPlace k N ⟨j + 1, by omega⟩ - 1 / (2 * N) * (1 / 2 - y) ∧
      |T.mid + T.scale * y| ≤ 1 / 4 := by
  have h0 := T.strand 0 ⟨j, by omega⟩ rfl
  have h1 := T.strand 1 ⟨j + 1, by omega⟩ rfl
  have hy' := abs_le.1 hy
  have e0 : strandPos 2 0 = -1 / 2 := by norm_num [strandPos]
  have e1 : strandPos 2 1 = 1 / 2 := by norm_num [strandPos]
  rw [e0] at h0
  rw [e1] at h1
  have hs := T.scale_pos
  have b0 := _root_.abs_lt.1 (abs_strandPos_lt_one (⟨j, by omega⟩ : Fin N))
  have b1 := _root_.abs_lt.1 (abs_strandPos_lt_one (⟨j + 1, by omega⟩ : Fin N))
  refine ⟨?_, abs_le.2 ⟨by nlinarith, by nlinarith⟩⟩
  rw [place, strandPlace, h1, T.squeeze_eq y ⟨by linarith, by linarith⟩, ← T.scale_eq hj]
  ring

/-- The arch in the coordinates of the strip is one in those of the thickened face. -/
theorem toFace_archPoint (hj : j + 2 ≤ N) (hr : 0 < r) (he : |ε k| = 1) (t : ℝ) :
    T.toFace k r ε (archPoint r (ε k) t) = !₂[smoothHump t + 1 / 8,
      strandPlace k N ⟨j + 1, by omega⟩ - 1 / (2 * N) * smoothStep t, 0] := by
  have hy : |1 / 2 - smoothStep t| ≤ 1 / 2 :=
    abs_le.2 ⟨by linarith [smoothStep_le_one t], by linarith [smoothStep_nonneg t]⟩
  have hey : |ε k * (1 / 2 - smoothStep t)| ≤ 1 / 2 := by rwa [abs_mul, he, one_mul]
  have hy' := abs_le.1 hy
  have hey' := abs_le.1 hey
  obtain ⟨h1, h2⟩ := T.place_eq k hj hy
  have h3 : T.place k (1 / 2 - smoothStep t) =
      portPlace k + (T.mid + T.scale * (1 / 2 - smoothStep t)) := by
    rw [place, T.squeeze_eq _ ⟨by linarith, by linarith⟩]
  ext i
  fin_cases i
  · exact mul_div_cancel₀ _ hr.ne'
  · refine h1.trans ?_
    rw [sub_sub_cancel]
    rfl
  · show T.height (ε k) (ε k * (1 / 2 - smoothStep t)) -
      heightTilt ε (T.place k (1 / 2 - smoothStep t)) = 0
    rw [h3, heightTilt_port_of_le ε k h2, height, T.squeeze_eq _ ⟨by linarith, by linarith⟩]
    ring

/-- The velocity of the arch. -/
def archVelocity (r e t : ℝ) : ModelVec :=
  (!₂[deriv smoothHump t / r, -deriv smoothStep t], e * -deriv smoothStep t)

/-- The arch has this velocity. -/
theorem hasDerivAt_archPoint (r e t : ℝ) :
    HasDerivAt (archPoint r e) (archVelocity r e t) t := by
  have h1 : HasDerivAt (fun t => (smoothHump t + 1 / 8) / r) (deriv smoothHump t / r) t :=
    ((smoothHump_contDiff.differentiable (by simp) t).hasDerivAt.add_const _).div_const r
  have h2 : HasDerivAt (fun t => 1 / 2 - smoothStep t) (-deriv smoothStep t) t :=
    (smoothStep_differentiableAt t).hasDerivAt.const_sub _
  refine HasDerivAt.prodMk ?_ (h2.const_mul e)
  have h : HasDerivAt (fun u => ![(smoothHump u + 1 / 8) / r, 1 / 2 - smoothStep u])
      ![deriv smoothHump t / r, -deriv smoothStep t] t :=
    hasDerivAt_pi.2 (Fin.forall_fin_two.2 ⟨h1, h2⟩)
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t h

/-- The velocity of the arch in the coordinates of the thickened face. -/
theorem fderiv_toFace_archVelocity (hj : j + 2 ≤ N) (hr : 0 < r) (he : |ε k| = 1) (t : ℝ) :
    fderiv ℝ (T.toFace k r ε) (archPoint r (ε k) t) (archVelocity r (ε k) t) =
      !₂[deriv smoothHump t, -(1 / (2 * N) * deriv smoothStep t), 0] := by
  have h1 := ((T.contDiff_toFace k r ε).differentiable (by simp)
    (archPoint r (ε k) t)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_archPoint r (ε k) t)
  rw [show T.toFace k r ε ∘ archPoint r (ε k) = _ from
    funext fun t => T.toFace_archPoint hj hr he t] at h1
  exact h1.unique (EuclideanSurface.hasDerivAt_vec3
    ((smoothHump_contDiff.differentiable (by simp) t).hasDerivAt.add_const _)
    (((smoothStep_differentiableAt t).hasDerivAt.const_mul _).const_sub _) (hasDerivAt_const t 0))

/-- Different framed points of the strip are different ones of the thickened face. -/
theorem injective_tangentPairMap_toFace {m : ℕ} (T : Strip N j m) (hr : 0 < r) :
    Function.Injective (tangentPairMap (J := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (J' := 𝓡 3)
      fun p : EuclideanHalfSpace 2 × ℝ => T.toFace k r ε (p.1.1, p.2)) := by
  have hφ := T.isHeightChange_height (ε k)
  obtain ⟨h1, h2⟩ := T.contDiff_place k
  rintro ⟨p, u, v⟩ ⟨q, u', v'⟩ h
  obtain rfl : p = q := by
    have h3 : ∀ i, T.toFace k r ε (p.1.1, p.2) i = T.toFace k r ε (q.1.1, q.2) i := fun i =>
      congrArg (fun x : TangentPair (𝓡 3) Space => x.1 i) h
    have h4 : p.1.1 0 = q.1.1 0 := mul_left_cancel₀ hr.ne' (h3 0)
    have h5 : p.1.1 1 = q.1.1 1 := (strictMono_of_deriv_pos h2).injective (h3 1)
    have h6 : T.height (ε k) p.2 - heightTilt ε (T.place k (p.1.1 1)) =
      T.height (ε k) q.2 - heightTilt ε (T.place k (q.1.1 1)) := h3 2
    rw [h5] at h6
    refine Prod.ext (Subtype.ext ?_) ((strictMono_of_deriv_pos hφ.2).injective (sub_left_inj.1 h6))
    ext i
    fin_cases i
    exacts [h4, h5]
  refine tangentPairMap_injective ?_ h
  rw [(hasMFDerivAt_comp_coe (T.contDiff_toFace k r ε) p).mfderiv]
  refine (injective_iff_map_eq_zero (fderiv ℝ (T.toFace k r ε) (p.1.1, p.2))).2 fun a ha => ?_
  have hF := ((T.contDiff_toFace k r ε).differentiable (by simp) (p.1.1, p.2)).hasFDerivAt
  have hi : ∀ i : Fin 3, HasFDerivAt (fun z => T.toFace k r ε z i)
      ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp (fderiv ℝ (T.toFace k r ε) (p.1.1, p.2)))
      (p.1.1, p.2) := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp _ hF
  have hc : ∀ i : Fin 2, HasFDerivAt (fun z : ModelVec => z.1 i)
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)) (p.1.1, p.2) := fun i =>
    ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)).hasFDerivAt
  have e0 : fderiv ℝ (T.toFace k r ε) (p.1.1, p.2) a 0 = r * a.1 0 :=
    congrArg (fun L : ModelVec →L[ℝ] ℝ => L a) ((hi 0).unique ((hc 0).const_mul r))
  have e1 : fderiv ℝ (T.toFace k r ε) (p.1.1, p.2) a 1 = deriv (T.place k) (p.1.1 1) * a.1 1 :=
    congrArg (fun L : ModelVec →L[ℝ] ℝ => L a)
      ((hi 1).unique ((h1.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt _ (hc 1)))
  rw [ha] at e0 e1
  have e2 : a.1 = 0 := by
    ext i
    fin_cases i
    · exact (mul_eq_zero.1 e0.symm).resolve_left hr.ne'
    · exact (mul_eq_zero.1 e1.symm).resolve_left (h2 _).ne'
  obtain ⟨b, hb, hb'⟩ := T.fderiv_toFace_up k r ε (p.1.1, p.2)
  have e3 : a = a.2 • ((0, 1) : ModelVec) := Prod.ext (by simp [e2]) (by simp)
  rw [e3, map_smul, hb', smul_smul] at ha
  have e4 : a.2 * b = 0 := by simpa using congrArg (fun v : Space => v 2) ha
  rw [e3, (mul_eq_zero.1 e4).resolve_right hb.ne', zero_smul]

/-- The arch begins and ends at the wall. -/
theorem smoothHump_add_nonneg {t : ℝ} (ht : t ∈ Icc (-(1 / 8) : ℝ) (9 / 8)) :
    0 ≤ smoothHump t + 1 / 8 := by
  rw [smoothHump_eq]
  nlinarith [smoothStep_nonneg t, smoothStep_le_one t, ht.1, ht.2]

/-- **The arch in the coordinates of a strip.** -/
theorem exists_mem_upRay_iff_mem_arch (hj : j + 2 ≤ N) (hr : 0 < r) (he : |ε k| = 1) {b : Bool}
    {z : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)} :
    (∃ t ∈ Icc (-(1 / 8) : ℝ) (9 / 8), tangentPairMap (J' := 𝓡 3)
        (fun p : EuclideanHalfSpace 2 × ℝ => T.toFace k r ε (p.1.1, p.2)) z ∈ upRay
      !₂[smoothHump t + 1 / 8, strandPlace k N ⟨j + 1, by omega⟩ - 1 / (2 * N) * smoothStep t, 0]
      (dirSign b • !₂[deriv smoothHump t, -(1 / (2 * N) * deriv smoothStep t), 0])) ↔
    z ∈ oriented b (framedPoints (halfCurve (fun t => (smoothHump t + 1 / 8) / r)
      (fun t => 1 / 2 - smoothStep t) fun t => ε k * (1 / 2 - smoothStep t))
        (Icc (-(1 / 8)) (9 / 8))) := by
  have h0 : ∀ t ∈ Icc (-(1 / 8) : ℝ) (9 / 8), 0 ≤ (archPoint r (ε k) t).1 0 := fun t ht =>
    div_nonneg (smoothHump_add_nonneg ht) hr.le
  have h1 : framedPoints (halfCurve (fun t => (smoothHump t + 1 / 8) / r)
      (fun t => 1 / 2 - smoothStep t) fun t => ε k * (1 / 2 - smoothStep t))
        (Icc (-(1 / 8)) (9 / 8)) = ⋃ t ∈ Icc (-(1 / 8) : ℝ) (9 / 8),
          upPairs (archPoint r (ε k) t) (archVelocity r (ε k) t) :=
    framedPoints_modelCurve_up (g := archPoint r (ε k))
      (fun t _ => (hasDerivAt_archPoint r (ε k) t).hasDerivWithinAt) h0
      (uniqueDiffOn_Icc (by norm_num))
  rw [h1, mem_oriented_iff]
  simp only [mem_iUnion, ← mem_oriented_iff, oriented_upPairs, exists_prop]
  refine exists_congr fun t => and_congr_right fun ht => ?_
  obtain ⟨c, hc, hc'⟩ := T.fderiv_toFace_up k r ε (archPoint r (ε k) t)
  have h2 := image_upPairs_comp_coe (T.contDiff_toFace k r ε)
    (v := (bif b then (1 : ℝ) else -1) • archVelocity r (ε k) t) (h0 t ht) hc hc'
  rw [map_smul, T.fderiv_toFace_archVelocity hj hr he, T.toFace_archPoint hj hr he] at h2
  rw [← (T.injective_tangentPairMap_toFace hr).mem_set_image, h2]
  rfl

end Strip

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {n : ℕ} {o : Manifold.Orientation (𝓡∂ 2) S}
  {lam : IdealTriangulation S F E} {κ : F → EuclideanSpace ℝ (Fin 2) → S} {ε : F → Fin 3 → ℝ}
  {w : F → Fin 3 → List Bool} {W : FramedWeb (𝓡∂ 2) S n} {f : F} {k : Fin 3} [DecidableEq F]
  {x : ∀ f, FaceTangle n (portWord (w f))} {m c : ℕ} {A : FramedTangleB m c} {R : Type*}
  [CommRing R] {q : Rˣ}

/-- **A cap at a boundary edge.**  If the tangle over a face begins with a cap over two neighbouring
strands through the port of a boundary edge, then the class of the web is zero, as the states at
the two ends are not conjugate. -/
theorem IsRefilled.mk_eq_zero_of_cap [T2Space S] (hk : IsFaceCharts o lam κ) (hn : 2 ≤ n)
    (hfk : lam.IsBoundaryEdge (lam.side f k)) (he : |ε f k| = 1) {v : List Bool}
    (hT : IsRefilled lam κ ε w x f (standardRow v) A W) {a b : List Bool} {s : Bool}
    (h : portWord (w f) ++ fans n v = a ++ [s, !s] ++ b)
    (h1 : ∑ l ∈ Finset.Iio k, (w f l).length ≤ a.length)
    (h2 : a.length + 2 ≤ ∑ l ∈ Finset.Iic k, (w f l).length)
    (g : FT.of ((a ++ []) ++ b) ⟶ FT.of [])
    (hm : FT.IsMember (((FT.of a ◁ (FramedHom.cap' s : FT.of [s, !s] ⟶ FT.of [])) ▷ FT.of b) ≫ g)
      A) : StatedSLnSkein.mk o R q W = 0 := by
  obtain ⟨j, hj, L, L', hrow, rfl, rfl⟩ := exists_rowPlaces_eq_pair h h1 h2
  have hP : ∀ p ∈ standardRow v, p.1 ≤ -4 := fun p hp => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
    have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    simp only [vertexPlace]
    linarith
  -- the tangle
  obtain ⟨m', c', A', hA', hgA', hover, hpic⟩ :=
    exists_isOver_cap (isVertexRow_standardRow v) hP hj hrow g
  obtain ⟨W', hWW', hW'⟩ := hT.exists_isotopic_of_class hk hm hA' hgA' hover
  rw [StatedSLnSkein.mk_eq_of_isotopic hWW']
  -- its picture in the half-ball
  obtain ⟨T⟩ := nonempty_strip two_pos hj
  have hr : (0 : ℝ) < 1 / 4 := by norm_num
  have hp := hW'.hasPicture_strip hk hP hfk hj T hr he
    (Q := oriented (!s) (framedPoints (halfCurve (fun t => (smoothHump t + 1 / 8) / (1 / 4))
      (fun t => 1 / 2 - smoothStep t) fun t => ε f k * (1 / 2 - smoothStep t))
        (Icc (-(1 / 8)) (9 / 8)))) fun z hz => ?_
  swap
  · refine (hpic _ (mul_nonneg hr.le z.1.1.2) ?_ (T.abs_place_sub_lt k _)
      fun l hl hl' hp => ?_).trans (T.exists_mem_upRay_iff_mem_arch hj hr he)
    · have h3 : 1 / 4 * z.1.1.1 0 ≤ 1 / 4 * 3 :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hz.1 0)) hr.le
      exact h3.trans_lt (by norm_num)
    · refine (T.other l (fun i => ?_) (z.1.1.1 1)).1 (add_left_cancel hp).symm
      fin_cases i
      exacts [hl, hl']
  -- the removal of the arc
  have hd1 : ∀ t, HasDerivAt (fun t => (smoothHump t + 1 / 8) / (1 / 4))
      (deriv smoothHump t / (1 / 4)) t := fun t =>
    ((smoothHump_contDiff.differentiable (by simp) t).hasDerivAt.add_const _).div_const _
  have hd2 : ∀ t, HasDerivAt (fun t => 1 / 2 - smoothStep t) (-deriv smoothStep t) t := fun t =>
    (smoothStep_differentiableAt t).hasDerivAt.const_sub _
  have hY : ∀ t, |1 / 2 - smoothStep t| ≤ 1 / 2 := fun t =>
    abs_le.2 ⟨by linarith [smoothStep_le_one t], by linarith [smoothStep_nonneg t]⟩
  have h0 : smoothStep (-(1 / 8)) = 0 := smoothStep_of_le (by norm_num)
  have h9 : smoothStep (9 / 8) = 1 := smoothStep_of_ge (by norm_num)
  have hlt : ∀ t ∈ Icc (-(1 / 8) : ℝ) (9 / 8), (smoothHump t + 1 / 8) / (1 / 4) < 3 ∧
      |1 / 2 - smoothStep t| < 3 ∧ |ε f k * (1 / 2 - smoothStep t)| < 3 := fun t _ => by
    have h3 : smoothHump t ≤ 1 / 2 := by
      rcases eq_or_ne t (1 / 2) with rfl | h
      exacts [smoothHump_half.le, (smoothHump_lt_half h).le]
    refine ⟨by linarith, (hY t).trans_lt (by norm_num), ?_⟩
    rw [abs_mul, he, one_mul]
    exact (hY t).trans_lt (by norm_num)
  have hpos : ∀ t ∈ Ioo (-(1 / 8) : ℝ) (9 / 8), 0 < (smoothHump t + 1 / 8) / (1 / 4) :=
    fun t ht => by
      refine div_pos ?_ hr
      rw [smoothHump_eq]
      rcases le_total t (1 / 2) with h | h <;>
        nlinarith [smoothStep_nonneg t, smoothStep_le_one t, ht.1, ht.2]
  have hturn : ∀ t ∈ Icc (-(1 / 8) : ℝ) (9 / 8), IsTurning (-1) (t - (-(1 / 8) + 9 / 8) / 2)
      (deriv (fun t => (smoothHump t + 1 / 8) / (1 / 4)) t)
        (deriv (fun t => 1 / 2 - smoothStep t) t) := fun t _ => by
    rw [(hd1 t).deriv, (hd2 t).deriv]
    have h3 := isTurning_smoothHump (show (0 : ℝ) < 4 by norm_num) t
    refine ⟨by linarith [h3.1], fun h => ?_⟩
    have h4 := h3.2 (neg_eq_zero.1 h)
    linarith
  have hne : ε f k * (1 / 2 - smoothStep (-(1 / 8))) ≠ ε f k * (1 / 2 - smoothStep (9 / 8)) := by
    have h3 : ε f k ≠ 0 := fun h => by simp [h] at he
    rw [h0, h9]
    exact fun h => absurd (mul_left_cancel₀ h3 h) (by norm_num)
  let i₀ : Fin n := ⟨n - 1, by omega⟩
  have hst : (fun l : Fin n => {p : EuclideanHalfSpace 2 × ℝ | (l : ℕ) + 1 = n ∧ ∃ i : Fin 2,
      p = (halfPoint 0 (strandPos 2 i), ε f k * strandPos 2 i)}) = fun l => {p |
        i₀ = l ∧ p = (halfPoint 0 (1 / 2 - smoothStep (-(1 / 8))),
          ε f k * (1 / 2 - smoothStep (-(1 / 8)))) ∨
        i₀ = l ∧ p = (halfPoint 0 (1 / 2 - smoothStep (9 / 8)),
          ε f k * (1 / 2 - smoothStep (9 / 8)))} := by
    funext l
    have e0 : strandPos 2 0 = 1 / 2 - 1 := by norm_num [strandPos]
    have e1 : strandPos 2 1 = 1 / 2 - 0 := by norm_num [strandPos]
    have hl : (l : ℕ) + 1 = n ↔ i₀ = l := by
      rw [Fin.ext_iff]
      show _ ↔ n - 1 = (l : ℕ)
      omega
    ext p
    simp only [mem_ofPred_eq, Fin.exists_fin_two, e0, e1, h0, h9, hl]
    tauto
  rw [hst] at hp
  obtain ⟨W₀, -, -, -, r, hr0, hmk⟩ := exists_smul_of_hasPicture_arc (R := R) (v := q)
    (T.isOrientedHalfDisc_disc hk hfk hr).1 (T.isHeightChange_height (ε f k))
    ((smoothHump_contDiff.add contDiff_const).div_const _)
    (contDiff_const.sub smoothStep_contDiff)
    (contDiff_const.mul (contDiff_const.sub smoothStep_contDiff)) (by norm_num) hlt hpos
    (by rw [smoothHump_of_le (by norm_num)]; norm_num)
    (by rw [smoothHump_of_ge (by norm_num)]; norm_num) (by norm_num) hturn hne hp
    fun p hp hpb hpc hph => (hW'.hasBoundaryPorts hk).height_notMem hk (by norm_num) hfk T he hp.1
      hp.2 hpb hpc (image_subset_range _ _ hph)
  rw [hmk, hr0 fun h => ?_, zero_smul]
  have h3 := congrArg Fin.val h
  simp only [Fin.val_rev, i₀] at h3
  omega

end FurtherTheorems.SLnInjective
