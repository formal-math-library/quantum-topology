/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.CupTangle
import Canon.Lemmas.FurtherTheorems.SLnInjective.VerticesPair

/-!
# Two neighbouring vertices at the bottom of a face

A standard vertex whose edges leave it next to one whose edges enter it is a sink next to a source
in the coordinates of a U-shaped tube.  So the two vertices are a sum of nested cups under braids.

## Main results

* `FurtherTheorems.SLnInjective.injOn_tubeMap`, `FurtherTheorems.SLnInjective.preservesAt_tubeMap`: the
  tube is a change of coordinates.
* `FurtherTheorems.SLnInjective.tangentPairMap_tube_sinkSource`: the two vertices in the tube.
* `FurtherTheorems.SLnInjective.mk_eq_sum_of_column`: the relation.
-/

open scoped Manifold ContDiff
open Set Function Skein FramedWeb WebPicture

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- Near the middle of the tube the distance of a line from the centre of the turn is positive. -/
theorem tubeRadius_pos (b : Bool) {s : ℝ} (hs : |s| < 4) : 0 < 1 + dirSign b * s / 4 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hs
  cases b <;> simp only [dirSign, cond_true, cond_false] <;> linarith

/-- The coordinates of the tube are injective near its middle. -/
theorem injOn_tubeMap (b : Bool) : InjOn (tubeMap b) {q | |q 1| < 4} := by
  intro p hp q hq h
  have e : ∀ i, tubeMap b p i = tubeMap b q i := fun i => congrArg (fun v : Space => v i) h
  have h0 : p 2 = q 2 := by
    have := e 2
    simp only [tubeMap, PiLp.toLp_apply, Matrix.cons_val] at this
    linarith
  have h1 : tubeMap b !₂[p 0, p 1, 0] = tubeMap b !₂[q 0, q 1, 0] := by
    ext i
    fin_cases i
    exacts [e 0, e 1, rfl]
  rw [tubeMap_line, tubeMap_line] at h1
  have h2 := boxCoord.injective (add_right_cancel h1)
  have h3 : p 1 = q 1 := by
    rcases lt_trichotomy (1 + dirSign b * p 1 / 4) (1 + dirSign b * q 1 / 4) with h3 | h3 | h3
    · exact (cupCurve_ne (dirSign_ne_zero b) (tubeRadius_pos b hp) h3 _ _ h2).elim
    · exact mul_left_cancel₀ (dirSign_ne_zero b) (by linarith)
    · exact (cupCurve_ne (dirSign_ne_zero b) (tubeRadius_pos b hq) h3 _ _ h2.symm).elim
  rw [h3] at h2
  have h4 := injective_cupCurve (dirSign_ne_zero b) (tubeRadius_pos b hq) h2
  ext i
  fin_cases i
  exacts [h4, h3, h0]

/-- The differential of the coordinates of the tube. -/
theorem fderiv_tubeMap (b : Bool) (p v : Space) : fderiv ℝ (tubeMap b) p v =
    !₂[((tubeSide (p 0) + p 0 * deriv tubeSide (p 0) +
        2 * (1 + dirSign b * p 1 / 4) * tubeSide (p 0) * deriv tubeSide (p 0)) * v 0 -
          dirSign b / 4 * (1 - tubeSide (p 0) ^ 2) * v 1) / 16,
      (dirSign b + p 1 / 4) * deriv tubeSide (p 0) * v 0 + tubeSide (p 0) / 4 * v 1, v 2 / 4] := by
  have hl : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have hc : ∀ i : Fin 3, HasDerivAt (fun t : ℝ => p i + t * v i) (v i) 0 := fun i => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (p i)
  have h1 : HasDerivAt (fun t : ℝ => tubeMap b (p + t • v)) (fderiv ℝ (tubeMap b) p v) 0 := by
    have hd : HasFDerivAt (tubeMap b) (fderiv ℝ (tubeMap b) p) (p + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]
      exact ((contDiff_tubeMap b).differentiable (by simp) p).hasFDerivAt
    exact hd.comp_hasDerivAt 0 hl
  have hs : HasDerivAt (fun t : ℝ => tubeSide (p 0 + t * v 0)) (deriv tubeSide (p 0) * v 0) 0 := by
    have : HasDerivAt tubeSide (deriv tubeSide (p 0)) (p 0 + 0 * v 0) := by
      rw [zero_mul, add_zero]
      exact hasDerivAt_tubeSide _
    exact this.comp 0 (hc 0)
  refine h1.unique (EuclideanSurface.hasDerivAt_vec3 ?_ ?_ ((hc 2).div_const 4))
  · refine (((((hc 0).mul hs).sub (((((hc 1).const_mul (dirSign b)).div_const 4).const_add 1).mul
      ((hs.pow 2).const_sub 1))).div_const 16).const_add (1 / 2)).congr_deriv ?_
    simp
    ring
  · refine ((((hc 1).div_const 4).const_add (dirSign b)).mul hs).congr_deriv ?_
    simp
    ring

/-- The coordinates of the tube preserve the orientation near its middle. -/
theorem preservesAt_tubeMap (b : Bool) {p : Space} (hp : |p 1| < 4) :
    (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3) (tubeMap b)
      p := by
  have he : dirSign b * dirSign b = 1 := by cases b <;> norm_num [dirSign]
  have hr := tubeRadius_pos b hp
  have h1 := deriv_tubeSide_nonneg (p 0)
  have h2 := mul_nonneg (mul_tubeSide_nonneg (p 0)) h1
  have h3 := mul_nonneg (mul_nonneg hr.le h1) (add_nonneg one_pos.le (sq_nonneg (tubeSide (p 0))))
  have key : 0 < tubeSide (p 0) ^ 2 + p 0 * tubeSide (p 0) * deriv tubeSide (p 0) +
      (1 + dirSign b * p 1 / 4) * deriv tubeSide (p 0) * (1 + tubeSide (p 0) ^ 2) := by
    rcases eq_or_ne (p 0) 0 with h | h
    · rw [h, tubeSide_sign.1]
      have h4 : 0 < deriv tubeSide 0 := SLnCounit.deriv_bendSide_pos (by norm_num)
      nlinarith [mul_pos hr h4]
    · have h4 : tubeSide (p 0) ≠ 0 := by
        rcases lt_or_gt_of_ne h with h | h
        · exact (tubeSide_sign.2.2 _ h).ne
        · exact (tubeSide_sign.2.1 _ h).ne'
      linarith [pow_pos (abs_pos.2 h4) 2, sq_abs (tubeSide (p 0))]
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, Module.Basis.det_apply,
    Matrix.det_fin_three]
  simp only [Module.Basis.toMatrix_apply, fderiv_tubeMap, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, Matrix.cons_val, PiLp.single_apply]
  refine (div_pos key (show (0 : ℝ) < 256 by norm_num)).trans_eq ?_
  simp
  linear_combination (-(1 - tubeSide (p 0) ^ 2) * deriv tubeSide (p 0) / 256) * he


variable {n : ℕ}

/-- The profile of an edge of a standard vertex that is moved up to the height `21/32`. -/
def raisedGraph (n : ℕ) (a : ℝ) (j : Fin n) (t : ℝ) : ℝ :=
  a + strandPos n j / 4 * fan (16 * t - 21 / 2)

/-- The profile of a raised edge is differentiable. -/
theorem differentiable_raisedGraph (a : ℝ) (j : Fin n) : Differentiable ℝ (raisedGraph n a j) :=
  (differentiable_mul_fan _ (by fun_prop)).const_add a

/-- The picture of a standard vertex that is moved up. -/
theorem tangentPairMap_stretch_upFan {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hg' : ∀ t, 0 < deriv g t)
    {r : ℝ} (hr : ∀ t, r ≤ t → g t = t) (h : ∀ t ∈ Icc (1 / 16 : ℝ) (1 / 8), g t = t + 19 / 32)
    (b : Bool) (a : ℝ) :
    tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) (stretch g) '' oriented b (upFan n a) =
      ⋃ j, graphRays (raisedGraph n a j) (Ici (21 / 32)) (dirSign b) := by
  have hm : StrictMono g := strictMono_of_deriv_pos hg'
  have himg : g '' Ici (1 / 16) = Ici (21 / 32) := by
    have h0 : g (1 / 16) = 21 / 32 := by
      rw [h _ ⟨le_rfl, by norm_num⟩]
      norm_num
    refine Subset.antisymm ?_ fun u hu => ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact h0 ▸ hm.monotone ht
    · have h1 : u ≤ g (max r u) := (le_max_right r u).trans_eq (hr _ (le_max_left _ _)).symm
      have h2 : (1 / 16 : ℝ) ≤ max r u := le_trans (by norm_num)
        ((show (21 / 32 : ℝ) ≤ u from hu).trans (le_max_right r u))
      obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc h2 hg.continuous.continuousOn
        ⟨h0.trans_le hu, h1⟩
      exact ⟨t, ht.1, rfl⟩
  rw [oriented_upFan, image_iUnion]
  refine iUnion_congr fun j => ?_
  rw [← himg]
  refine tangentPairMap_stretch_graphRays hg hg' (uniqueDiffOn_Ici _)
    ((contDiff_fanGraph n a j).differentiable (by simp)) (differentiable_raisedGraph a j)
    (fun t ht => ?_) _
  rcases le_total t (1 / 8) with h1 | h1
  · rw [raisedGraph, fanGraph, h t ⟨ht, h1⟩]
    ring_nf
  · have h2 := hm.monotone h1
    rw [h (1 / 8) ⟨by norm_num, le_rfl⟩] at h2
    rw [raisedGraph, fanGraph_of_le h1, fan_of_one_le (by linarith), mul_one]

/-- **The vertices in the tube**: two neighbouring standard vertices that are moved up are a sink
next to a source in the tube. -/
theorem tangentPairMap_tube_sinkSource {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hg' : ∀ t, 0 < deriv g t)
    {r : ℝ} (hr : ∀ t, r ≤ t → g t = t) (h : ∀ t ∈ Icc (1 / 16 : ℝ) (1 / 8), g t = t + 19 / 32)
    (b : Bool) (c : ℝ) :
    tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) (fun q => tubeMap b q + !₂[1 / 8, c, 0]) '' sinkSource n =
      tangentPairMap (J' := 𝓡 3) (stretch g) ''
        (oriented b (upFan n (c + 1)) ∪ oriented (!b) (upFan n (c - 1))) := by
  have hF : Differentiable ℝ fun q => tubeMap b q + !₂[1 / 8, c, 0] :=
    ((contDiff_tubeMap b).differentiable (by simp)).add_const _
  have hup : ∀ p, fderiv ℝ (fun q => tubeMap b q + !₂[1 / 8, c, 0]) p upVector =
      (1 / 4 : ℝ) • upVector := fun p => by
    rw [fderiv_add_const, fderiv_tubeMap_upVector]
  have h1 : ∀ i : Fin n, tangentPairMap (J := 𝓡 3) (J' := 𝓡 3)
      (fun q => tubeMap b q + !₂[1 / 8, c, 0]) ''
        graphRays (fun t => strandPos n i * fan (-1 / 2 - t)) (Iic (-1 / 2)) 1 =
      graphRays (raisedGraph n (c - dirSign b) i.rev) (Ici (21 / 32)) (-1) := fun i => by
    have himg : (fun t : ℝ => 5 / 8 - t / 16) '' Iic (-1 / 2) = Ici (21 / 32) := by
      ext u
      refine ⟨?_, fun hu => ⟨10 - 16 * u, ?_, by ring⟩⟩
      · rintro ⟨t, ht, rfl⟩
        show (21 / 32 : ℝ) ≤ 5 / 8 - t / 16
        linarith [mem_Iic.1 ht]
      · show 10 - 16 * u ≤ -1 / 2
        linarith [mem_Ici.1 hu]
    have hk : ∀ t, HasDerivAt (fun t : ℝ => 5 / 8 - t / 16) (-(1 / 16)) t := fun t =>
      ((hasDerivAt_id t).div_const 16).const_sub _
    rw [← himg, ← one_mul (-1 : ℝ)]
    refine tangentPairMap_image_graphRays hF (show (0 : ℝ) < 1 / 4 by norm_num) hup
      (uniqueDiffOn_Iic _) (differentiable_mul_fan _ (by fun_prop)) (differentiable_raisedGraph _ _)
      (fun t => (hk t).differentiableAt) (by norm_num) (fun t _ => by
        rw [(hk t).deriv]
        norm_num) (fun t ht => ?_) 1
    have ht' : t ≤ -(1 / 2) := le_of_le_of_eq ht (by norm_num)
    have hu : 16 * (5 / 8 - t / 16) - 21 / 2 = -1 / 2 - t := by ring
    ext k
    fin_cases k
    · simp [tubeMap, tubeSide_of_le_neg ht']
      ring
    · simp only [raisedGraph, hu, strandPos_rev]
      simp [tubeMap, tubeSide_of_le_neg ht']
      ring
    · simp [tubeMap]
  have h2 : ∀ i : Fin n, tangentPairMap (J := 𝓡 3) (J' := 𝓡 3)
      (fun q => tubeMap b q + !₂[1 / 8, c, 0]) ''
        graphRays (fun t => strandPos n i * fan (t - 1 / 2)) (Ici (1 / 2)) 1 =
      graphRays (raisedGraph n (c + dirSign b) i) (Ici (21 / 32)) 1 := fun i => by
    have himg : (fun t : ℝ => 5 / 8 + t / 16) '' Ici (1 / 2) = Ici (21 / 32) := by
      ext u
      refine ⟨?_, fun hu => ⟨16 * u - 10, ?_, by ring⟩⟩
      · rintro ⟨t, ht, rfl⟩
        show (21 / 32 : ℝ) ≤ 5 / 8 + t / 16
        linarith [mem_Ici.1 ht]
      · show 1 / 2 ≤ 16 * u - 10
        linarith [mem_Ici.1 hu]
    have hk : ∀ t, HasDerivAt (fun t : ℝ => 5 / 8 + t / 16) (1 / 16) t := fun t =>
      ((hasDerivAt_id t).div_const 16).const_add _
    have := tangentPairMap_image_graphRays (k := fun t => 5 / 8 + t / 16)
      (z := raisedGraph n (c + dirSign b) i) hF (show (0 : ℝ) < 1 / 4 by norm_num) hup
      (uniqueDiffOn_Ici (1 / 2)) (differentiable_mul_fan (strandPos n i) (u := fun t => t - 1 / 2)
        (by fun_prop)) (differentiable_raisedGraph _ _) (fun t => (hk t).differentiableAt)
      (mul_one 1) (fun t _ => by
        rw [(hk t).deriv]
        norm_num) (fun t ht => ?_) 1
    · rwa [himg, mul_one] at this
    have ht' : 1 / 2 ≤ t := ht
    have hu : 16 * (5 / 8 + t / 16) - 21 / 2 = t - 1 / 2 := by ring
    ext k
    fin_cases k
    · simp [tubeMap, tubeSide_of_le ht']
      ring
    · simp only [raisedGraph, hu]
      simp [tubeMap, tubeSide_of_le ht']
      ring
    · simp [tubeMap]
  have h3 : ⋃ i : Fin n, graphRays (raisedGraph n (c - dirSign b) i.rev) (Ici (21 / 32)) (-1) =
      ⋃ i : Fin n, graphRays (raisedGraph n (c - dirSign b) i) (Ici (21 / 32)) (-1) :=
    Fin.rev_surjective.iUnion_comp fun i =>
      graphRays (raisedGraph n (c - dirSign b) i) (Ici (21 / 32)) (-1)
  rw [sinkSource_eq, image_union, image_union, image_iUnion, image_iUnion,
    tangentPairMap_stretch_upFan hg hg' hr h, tangentPairMap_stretch_upFan hg hg' hr h,
    iUnion_congr h1, iUnion_congr h2, h3]
  cases b
  · simp [dirSign, sub_eq_add_neg]
  · rw [union_comm]
    simp [dirSign]

/-- The standard vertices stay near their places. -/
theorem mem_oriented_upFan {b : Bool} {a : ℝ} {x : TangentPair (𝓡 3) Space}
    (hx : x ∈ oriented b (upFan n a)) : |x.1 1 - a| ≤ 1 / 4 ∧ x.1 2 = 0 := by
  rw [oriented_upFan] at hx
  obtain ⟨j, hx⟩ := mem_iUnion.1 hx
  obtain ⟨⟨t, ht⟩, hx⟩ := mem_iUnion.1 hx
  rw [fst_of_mem_upRay hx]
  refine ⟨?_, rfl⟩
  show |a + strandPos n j / 4 * fan (16 * t - 1) - a| ≤ 1 / 4
  have := SLnCut.abs_strandPos_mul_fan_le_one j (u := 16 * t - 1) (by linarith [mem_Ici.1 ht])
  rw [show a + strandPos n j / 4 * fan (16 * t - 1) - a = strandPos n j * fan (16 * t - 1) / 4 by
    ring, abs_div, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
  linarith

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {φ : Space → S × ℝ}
  {Q : Set Space} {R : Type*} [CommRing R] {v : Rˣ}

/-- **Two neighbouring vertices.**  A sink next to a source at the bottom of a face is a sum of
nested cups under braids. -/
theorem mk_eq_sum_of_column [T2Space S] (hφ : IsOrientedChart o φ Q) (b : Bool) (c : ℝ)
    (hQ : column (1 / 32) (9 / 8) c 2 1 ⊆ Q) {W : FramedWeb (𝓡∂ 2) S n}
    {V : Equiv.Perm (Fin n) → FramedWeb (𝓡∂ 2) S n}
    (hW : W.HasPicture φ (column (1 / 32) (9 / 8) c 2 1)
      (oriented b (upFan n (c + 1)) ∪ oriented (!b) (upFan n (c - 1)))
      {!₂[1 / 16, c + 1, 0], !₂[1 / 16, c - 1, 0]} fun _ => ∅)
    (hV : ∀ σ, (V σ).HasPicture φ (column (1 / 32) (9 / 8) c 2 1)
      (tangentPairMap (J' := 𝓡 3) (fun q => q + !₂[1 / 8, c, 0]) '' cupPicture n b σ) ∅ fun _ => ∅)
    (hWV : ∀ σ, AgreeOutside (φ '' column (1 / 32) (9 / 8) c 2 1) W (V σ)) :
    StatedSLnSkein.mk o R v W = ∑ σ : Equiv.Perm (Fin n),
      ((-(((v ^ 2) ^ n : Rˣ) : R)) ^ n.choose 2 *
        (-(((v ^ 2) ^ (1 - (n : ℤ)) : Rˣ) : R)) ^ Garside.Perm.invCount σ) •
          StatedSLnSkein.mk o R v (V σ) := by
  set K := column (1 / 32) (9 / 8) c 2 1 with hK
  set T : Space → Space := fun q => tubeMap b q + !₂[1 / 8, c, 0] with hT
  have hTc : ContDiff ℝ ∞ T := (contDiff_tubeMap b).add contDiff_const
  -- the vertices move up into the tube
  obtain ⟨g, hg, hg', hga, hgb, hgτ⟩ := exists_translation (a := 3 / 64) (b := 1) (t₀ := 1 / 16)
    (t₁ := 1 / 8) (τ := 19 / 32) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨W', hWW', hWo, hWp⟩ := exists_isotopic_slid hφ (lo := 3 / 64) (hi := 1) (R' := 3 / 2)
    (H' := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hQ W (fun p hp hpW => by
      obtain ⟨x, hx, rfl⟩ := exists_mem_of_mem_carrier (hφ.injOn.mono hQ) hW hp hpW
      rcases hx with hx | hx
      · obtain ⟨h1, h2⟩ := mem_oriented_upFan hx
        rw [h2, abs_zero]
        refine ⟨?_, by norm_num⟩
        have := abs_add_le (x.1 1 - (c + 1)) 1
        rw [abs_one] at this
        rw [show x.1 1 - c = x.1 1 - (c + 1) + 1 by ring]
        linarith
      · obtain ⟨h1, h2⟩ := mem_oriented_upFan hx
        rw [h2, abs_zero]
        refine ⟨?_, by norm_num⟩
        have := abs_sub (x.1 1 - (c - 1)) 1
        rw [abs_one] at this
        rw [show x.1 1 - c = x.1 1 - (c - 1) - 1 by ring]
        linarith) hg hg' hga hgb
  have hvert : stretch g '' {!₂[1 / 16, c + 1, 0], !₂[1 / 16, c - 1, 0]} =
      T '' sinkSourceVertices := by
    have h1 : ∀ a, stretch g !₂[1 / 16, a, 0] = !₂[21 / 32, a, 0] := fun a => by
      have := hgτ (1 / 16) ⟨le_rfl, by norm_num⟩
      simp only [stretch, Matrix.cons_val, this]
      norm_num
    have h2 : T !₂[-1 / 2, 0, 0] = !₂[21 / 32, c - dirSign b, 0] := by
      ext k
      fin_cases k
      · simp [hT, tubeMap, tubeSide_of_le_neg (show (-1 / 2 : ℝ) ≤ -(1 / 2) by norm_num)]
        norm_num
      · simp [hT, tubeMap, tubeSide_of_le_neg (show (-1 / 2 : ℝ) ≤ -(1 / 2) by norm_num)]
        ring
      · simp [hT, tubeMap]
    have h3 : T !₂[1 / 2, 0, 0] = !₂[21 / 32, c + dirSign b, 0] := by
      have h4 : tubeSide 2⁻¹ = 1 := tubeSide_of_le (by norm_num)
      ext k
      fin_cases k
      · simp [hT, tubeMap, h4]
        norm_num
      · simp [hT, tubeMap, h4, add_comm]
      · simp [hT, tubeMap]
    rw [sinkSourceVertices, image_pair, image_pair, h1, h1, h2, h3]
    cases b
    · simp [dirSign, sub_eq_add_neg]
    · rw [pair_comm]
      simp [dirSign]
  have hW' : W'.HasPicture φ K (tangentPairMap (J' := 𝓡 3) T '' sinkSource n)
      (T '' sinkSourceVertices) fun _ => ∅ := by
    rw [tangentPairMap_tube_sinkSource hg hg' hgb hgτ, ← hvert]
    exact hWp _ _ hW
  -- the coordinates of the tube
  set B := column (-8) 8 0 (7 / 2) (7 / 2) with hB
  have hBO : B ⊆ {q : Space | |q 1| < 4} := fun q hq => by
    have := hq.2.1
    rw [sub_zero] at this
    exact this.trans (by norm_num)
  have hBK : MapsTo T B K := fun q hq => by
    have h0 := mul_tubeSide_nonneg (q 0)
    have h1 : q 0 * tubeSide (q 0) < 8 := by
      rw [← abs_of_nonneg h0, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_tubeSide_le_one _)).trans_lt
        (abs_lt.2 hq.1)
    have h2 : tubeSide (q 0) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (abs_tubeSide_le_one _)
    have h3 := tubeRadius_pos b (hBO hq)
    obtain ⟨h4, h5⟩ := abs_lt.1 (show |q 1| < 4 from hBO hq)
    have h6 : 1 + dirSign b * q 1 / 4 < 2 := by
      cases b <;> simp only [dirSign, cond_true, cond_false] <;> linarith
    have h7 : |dirSign b + q 1 / 4| < 2 := by
      cases b <;> simp only [dirSign, cond_true, cond_false] <;> rw [abs_lt] <;>
        constructor <;> linarith
    have h8 := mul_nonneg h3.le (sub_nonneg.2 h2)
    have h9 := mul_nonneg h3.le (sq_nonneg (tubeSide (q 0)))
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · show 1 / 32 < 1 / 2 + (q 0 * tubeSide (q 0) - (1 + dirSign b * q 1 / 4) *
        (1 - tubeSide (q 0) ^ 2)) / 16 + 1 / 8
      linarith
    · show 1 / 2 + (q 0 * tubeSide (q 0) - (1 + dirSign b * q 1 / 4) *
        (1 - tubeSide (q 0) ^ 2)) / 16 + 1 / 8 < 9 / 8
      linarith
    · show |(dirSign b + q 1 / 4) * tubeSide (q 0) + c - c| < 2
      rw [add_sub_cancel_right, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_tubeSide_le_one _)).trans_lt h7
    · show |q 2 / 4 + 0| < 1
      rw [add_zero, abs_div, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
      linarith [hq.2.2]
  have hKB : ∀ q : Space, |q 1| ≤ 1 ∧ |q 2| ≤ 1 → T q ∈ K → q ∈ B := fun q hq hqK => by
    refine ⟨abs_lt.1 (lt_of_not_ge fun h => ?_), by rw [sub_zero]; linarith [hq.1],
      by linarith [hq.2]⟩
    have h0 : 1 / 2 + (q 0 * tubeSide (q 0) - (1 + dirSign b * q 1 / 4) *
        (1 - tubeSide (q 0) ^ 2)) / 16 + 1 / 8 < 9 / 8 := hqK.1.2
    rcases le_abs.1 h with h | h
    · rw [tubeSide_of_le (by linarith)] at h0
      linarith
    · rw [tubeSide_of_le_neg (by linarith)] at h0
      linarith
  have hTi : InjOn T {q | |q 1| < 4} := fun p hp q hq h =>
    injOn_tubeMap b hp hq (add_right_cancel h)
  have hφT : IsOrientedChart o (φ ∘ T) ({q | |q 1| < 4} ∩ T ⁻¹' K) := by
    have hp : Continuous fun q : Space => q 1 :=
      (EuclideanSpace.proj 1 : Space →L[ℝ] ℝ).continuous
    refine hφ.comp hTc ((isOpen_lt hp.abs continuous_const).inter
      ((isOpen_isBounded_column _ _ _ _ _).1.preimage hTc.continuous)) (hTi.mono inter_subset_left)
      (fun q hq => hQ hq.2) fun q hq => ?_
    have h : T = (fun x => !₂[1 / 8, c, 0] + x) ∘ tubeMap b := funext fun x => add_comm _ _
    rw [h]
    exact (Manifold.Orientation.euclidean_preserves_add_left _ _).comp (preservesAt_tubeMap b hq.1)
      ((contDiff_const.add contDiff_id).contMDiff.mdifferentiable one_ne_zero _)
      ((contDiff_tubeMap b).contMDiff.mdifferentiable (by simp) _)
  have hcup : ∀ σ, tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) (fun q => q + !₂[1 / 8, c, 0]) ''
      cupPicture n b σ = tangentPairMap (J' := 𝓡 3) T ''
        (tangentPairMap (J' := 𝓡 3) (stretch fun t => t + 4 * dirSign b) '' braid σ) := fun σ => by
    rw [cupPicture, ← image_comp]
    exact image_congr fun x _ => (tangentPairMap_comp_apply
      ((contDiff_id.add contDiff_const).contMDiff.mdifferentiable one_ne_zero _)
      ((contDiff_tubeMap b).contMDiff.mdifferentiable (by simp) _)).symm
  simp only [hcup] at hV
  have hshift : ∀ σ : Equiv.Perm (Fin n), ∀ x ∈ tangentPairMap (J := 𝓡 3) (J' := 𝓡 3)
      (stretch fun t => t + 4 * dirSign b) '' braid σ, |x.1 1| ≤ 1 ∧ |x.1 2| ≤ 1 := by
    rintro σ _ ⟨y, hy, rfl⟩
    have := abs_le_one_of_mem_braid hy
    exact this
  have hv : ∀ q ∈ sinkSourceVertices, |q 1| ≤ 1 ∧ |q 2| ≤ 1 := by
    rintro q (rfl | rfl) <;> simp
  rw [StatedSLnSkein.mk_eq_of_isotopic hWW']
  refine mk_eq_sum_of_straight hφT (τ := 4 * dirSign b) (by
    rw [abs_mul, abs_dirSign]
    norm_num) (fun q hq => ⟨hBO hq, hBK hq⟩) ?_ (fun σ => ?_) fun σ => ?_
  · exact hφ.hasPicture_comp hTc hTi hQ hBO hBK (fun x hx =>
      (abs_le_one_of_mem_sinkSource hx).1.trans_lt (by norm_num))
      (fun q hq => (hv q hq).1.trans_lt (by norm_num)) hW'
  · exact hφ.hasPicture_comp hTc hTi hQ hBO hBK (fun x hx =>
      (hshift σ x hx).1.trans_lt (by norm_num)) (empty_subset _) (by
        rw [image_empty]
        exact hV σ)
  · rw [image_comp]
    refine agreeOutside_of_hasPicture hW' (hV σ) ⟨hWo.1.symm.trans (hWV σ).1,
      hWo.2.1.symm.trans (hWV σ).2.1, fun k => (hWo.2.2 k).symm.trans ((hWV σ).2.2 k)⟩
      (fun x hxK hx => ⟨?_, ?_⟩) fun p hpK hp => ⟨?_, fun h => h.elim⟩
    · rintro ⟨y, hy, rfl⟩
      exact (hx ⟨y.1, hKB _ (abs_le_one_of_mem_sinkSource hy) hxK, rfl⟩).elim
    · rintro ⟨y, hy, rfl⟩
      exact (hx ⟨y.1, hKB _ (hshift σ y hy) hxK, rfl⟩).elim
    · rintro ⟨q, hq, rfl⟩
      exact (hp ⟨q, hKB _ (hv q hq) hpK, rfl⟩).elim

end FurtherTheorems.SLnInjective
