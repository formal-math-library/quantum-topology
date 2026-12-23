/-
The trivial arc at the boundary as a framed curve and as a band.
-/
import Canon.Lemmas.Links2.Proofs.StatedTangle.Spectator
import Canon.Lemmas.Links2.Proofs.StatedTangle.VerticalArc
import Canon.Lemmas.Skein.Wall.ArcSqueeze
import Canon.Other.Proofs.Lemmas.Skein.StatedSpanning.TrivialArcIsotopy

/-!
# The trivial arc at the boundary

The trivial arc at the boundary is a half circle with vertical framing for framed curves, and a
vertical band over an arc of parabola for bands.  The framed core line of the band is isotopic to
the half circle.  Both are moved into the thickened surface by a chart at a boundary point.

## Main definitions and results

* `Published2.Links.StatedTangle.returnStated`: the framed arc of parabola in the half plane.
* `Published2.Links.StatedTangle.represents_insert_capStated`: a stated tangle with the half circle
  in a free column is represented by bands along the tangle and the band over the arc of parabola.
-/

noncomputable section

open Set Function Canon Canon.Skein Skein Skein.MarkedBridge
open scoped Manifold ContDiff

namespace Published2.Links.StatedTangle

section HalfPlane

variable {k : ℝ → ℝ}

/-- The arc of parabola over the half plane with vertical framing, whose heights are the values of
`k`, from the last to the first. -/
def returnCurve (k : ℝ → ℝ) (t : ℝ) : FramedPoint (EuclideanHalfSpace 2) :=
  verticalPoint (t * (1 - t)) (2 * t - 1) (k (1 - t)) 1

/-- The arc of parabola is a tangle when its heights increase and lie between `0` and `1`. -/
theorem isTangleBand_returnCurve (hk : IsHeightChange k) (h0 : 0 < k 0) (h1 : k 1 < 1) :
    IsTangleBand (fun i : Fin 0 => i.elim0) fun _ : Fin 1 => returnCurve k := by
  have hmono := strictMono_of_deriv_pos hk.2
  have hx (t : ℝ) : HasDerivAt (fun t : ℝ => t * (1 - t)) (1 - 2 * t) t :=
    ((hasDerivAt_id' t).mul ((hasDerivAt_id' t).const_sub 1)).congr_deriv (by ring)
  have hy (t : ℝ) : HasDerivAt (fun t : ℝ => 2 * t - 1) 2 t :=
    (((hasDerivAt_id' t).const_mul 2).sub_const 1).congr_deriv (by ring)
  refine isTangleBand_single one_pos (by fun_prop) (by fun_prop)
    (hk.1.comp (contDiff_const.sub contDiff_id)) (by norm_num) (by norm_num)
    (fun t ht => mul_pos ht.1 (sub_pos.2 ht.2)) (fun t ht => ⟨?_, ?_⟩) ?_ ?_ ?_ (fun t _ => .inr ?_)
    fun s _ t _ _ h _ => by linarith
  · exact h0.trans_le (hmono.monotone (sub_nonneg.2 ht.2))
  · exact (hmono.monotone (by linarith [ht.1])).trans_lt h1
  · exact (hmono (by norm_num)).ne'
  · rw [(hx 0).deriv]
    norm_num
  · rw [(hx 1).deriv]
    norm_num
  · rw [(hy t).deriv]
    norm_num

/-- The arc of parabola as a stated tangle: the state `ε` at the higher end, `ε'` at the lower. -/
abbrev returnStated (hk : IsHeightChange k) (h0 : 0 < k 0) (h1 : k 1 < 1) (ε ε' : ℤˣ) :
    Canon.Skein.StatedTangle (EuclideanHalfSpace 2) :=
  edgeArc _ (isTangleBand_returnCurve hk h0 h1) ε ε'

/-- **The arc of parabola is isotopic to the half circle.** -/
theorem isIsotopic_returnStated (hk : IsHeightChange k) (h0 : 0 < k 0) (h1 : k 1 < 1) (ε ε' : ℤˣ) :
    (returnStated hk h0 h1 ε ε').IsIsotopic (capStated ε ε') := by
  have : T2Space (EuclideanHalfSpace 2) := Topology.IsEmbedding.subtypeVal.t2Space
  have hx {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.2 ht.2)
  have hu : (returnStated hk h0 h1 ε ε').toTangle.IsUprightArc := by
    refine ⟨rfl, rfl, fun _ t _ => ⟨1, one_pos, rfl⟩, fun _ s hs t ht e => ?_⟩
    obtain ⟨-, e1⟩ := halfPlanePoint_inj (by simpa using hx hs) (by simpa using hx ht) e
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at e1
    linarith
  have hc : (capStated ε ε').toTangle.IsUprightArc := by
    refine ⟨rfl, rfl, fun _ t _ => ⟨1 / 2, by norm_num, rfl⟩, fun _ s hs t ht e => ?_⟩
    have hπ := Real.pi_pos
    have hy {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : Real.pi * t ∈ Icc 0 Real.pi :=
      ⟨mul_nonneg hπ.le ht.1, mul_le_of_le_one_right hπ.le ht.2⟩
    have hx {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ Real.sin (Real.pi * t) / 2 :=
      div_nonneg (Real.sin_nonneg_of_mem_Icc (hy ht)) two_pos.le
    obtain ⟨-, e1⟩ := halfPlanePoint_inj (by simpa using hx hs) (by simpa using hx ht) e
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at e1
    exact mul_left_cancel₀ hπ.ne' (Real.injOn_cos (hy hs) (hy ht) (by linarith))
  refine StatedTangle.isIsotopic_of_isUprightArc isPositiveHalfPlaneChart_id hu hc
    (fun _ t _ => mem_range_self _) (fun _ t _ => mem_range_self _) (p := ((0 : Fin 1), false))
    (q := ((0 : Fin 1), true)) (p' := ((0 : Fin 1), false)) (q' := ((0 : Fin 1), true)) ?_ ?_
    rfl rfl rfl rfl (iff_of_true ?_ ?_) rfl rfl
  · exact strictMono_of_deriv_pos hk.2 (by norm_num [endTime])
  · simp [Tangle.endPoint, capStated, capTangle, capBand, endTime, FramedPoint.height,
      Canon.Skein.verticalPoint]
    norm_num
  · norm_num [Tangle.endPoint, returnCurve, endTime, Canon.Skein.verticalPoint, halfPlanePoint]
  · simp [Tangle.endPoint, capStated, capTangle, capBand, endTime, Canon.Skein.verticalPoint,
      halfPlanePoint]
    norm_num

end HalfPlane

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : ManifoldOrientation (𝓡∂ 2) F} {φ : EuclideanHalfSpace 2 → F}
  {c r : ℝ} {β : Canon.Skein.StatedTangle F} {h : ℝ → ℝ}

/-- The band of a trivial arc with states is a stated tangle. -/
abbrev returnBands (hφ : IsOrientedHalfDisc (Manifold.Orientation.ofOther o) φ)
    (hh : IsHeightChange h) (μ ν : ℤˣ) : StatedSurfaceTangle (𝓡∂ 2) F :=
  StatedTangle.ofParam (isTangleParam_returnBand hφ hh) fun _ b => bif b then ν else μ

/-- The framed arc of parabola in the column between the heights `c - r` and `c + r`. -/
theorem isBandsOf_returnBands (hf : IsFreeColumn o φ c r β)
    (hφ : IsOrientedHalfDisc (Manifold.Orientation.ofOther o) φ) (hh : IsHeightChange h)
    {k : ℝ → ℝ} (hk : IsHeightChange k) (h0 : 0 < k 0) (h1 : k 1 < 1)
    (hkh : ∀ t, 2 * r * k t + (c - r) = h t) (μ ν : ℤˣ) :
    IsBandsOf ⟨⟨_, _, _, _, hf.isTangleBand_insertPoint (isTangleBand_returnCurve hk h0 h1)⟩,
      fun p => cond p.2 ν μ⟩ (returnBands hφ hh μ ν) := by
  refine ⟨_, _, isTangleParam_returnBand hφ hh, rfl, fun i => i.elim0, fun j t ht => ?_⟩
  have hr := hf.pos
  have hpos := hh.2 (1 - t)
  have hp := isTangleParam_returnBand hφ hh
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (returnBand φ h) (Icc 0 1 ×ˢ univ) :=
    contMDiffOn_curve_height (D := Icc 0 1) (fun p hp => hp.1)
      ((hφ.1.comp contMDiff_halfDiscCompress).comp_contMDiffOn (contMDiffOn_arch (by fun_prop)))
      (hh.1.comp (by fun_prop)).contDiffOn
  have hd : HasDerivAt (fun s : ℝ => (returnBand φ h (t, s)).2) (deriv h (1 - t) * (1 / 4 * 1)) 0 :=
    (hh.1.differentiable (by simp) _).hasDerivAt.comp_of_eq 0
      (((hasDerivAt_id' (0 : ℝ)).const_mul (1 / 4)).const_add (1 + (0 - 1) * t)) (by ring)
  refine follows_of_smul (k := 8 * r / deriv h (1 - t)) (by positivity) ?_ ?_
    (linearIndependent_pair_of_injective (v := (1, 0)) (w := (0, 1))
      (hp.1.2.2.1 j (t, 0) ⟨ht, by norm_num⟩) (by simp))
  · refine Prod.ext (congrArg φ (halfDiscCompress_of_abs_le fun i => ?_).symm)
      ((hkh (1 - t)).trans (congrArg h (by ring)))
    have hx : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.2 ht.2)
    fin_cases i
    · show |max (t * (1 - t)) 0| ≤ 2
      rw [max_eq_left hx, abs_of_nonneg hx]
      nlinarith [ht.1, ht.2]
    · show |2 * t - 1| ≤ 2
      exact abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · rw [hf.vector_insertPoint, bandAcross_of_vertical hsm ht fun _ => rfl, hd.deriv]
    refine Prod.ext ((map_zero _).trans (smul_zero _).symm) ?_
    show 2 * r * 1 = 8 * r / deriv h (1 - t) * (deriv h (1 - t) * (1 / 4 * 1))
    field_simp
    ring

/-- **The half circle in a free column is represented by a trivial arc.**  Let the bands of `T` run
along the framed curves of `β`, which leave the column over the half-plane at the heights between
`c - r` and `c + r` free.  Then `β` with a half circle in this column is represented by `T` with the
trivial arc at these heights. -/
theorem represents_insert_capStated {T W : StatedSurfaceTangle (𝓡∂ 2) F}
    (hf : IsFreeColumn o φ c r β) (hφ : IsOrientedHalfDisc (Manifold.Orientation.ofOther o) φ)
    (hh : IsHeightChange h) (h0 : c - r < h 0) (h1 : h 1 < c + r) (hT : IsBandsOf β T)
    (hd : Disjoint T.1.1 (Prod.map φ h '' returnArc)) {μ ν : ℤˣ}
    (hW : W.1 = (T.1.1 ∪ Prod.map φ h '' returnArc,
      addEnds T.1.2 (Prod.map φ h '' upperEnd) (Prod.map φ h '' lowerEnd) μ ν)) :
    Represents (hf.insert (capStated μ ν)) W := by
  have hr := hf.pos
  set k : ℝ → ℝ := fun t => (h t - (c - r)) / (2 * r) with hk
  have hk' : IsHeightChange k := ⟨(hh.1.sub contDiff_const).div_const _, fun t => by
    rw [hk, deriv_div_const, deriv_sub_const]
    exact div_pos (hh.2 t) (by positivity)⟩
  have hk0 : 0 < k 0 := div_pos (sub_pos.2 h0) (by positivity)
  have hk1 : k 1 < 1 := (div_lt_one (by positivity)).2 (by linarith)
  refine ⟨_, W, hf.insert_isIsotopic (isIsotopic_returnStated hk' hk0 hk1 μ ν).symm, ?_, .refl _⟩
  have hU : (returnBands hφ hh μ ν).1 = (Prod.map φ h '' returnArc,
      addEnds (fun _ => ∅) (Prod.map φ h '' upperEnd) (Prod.map φ h '' lowerEnd) μ ν) :=
    Prod.ext (bandSystemSet_returnBand φ h) (bandEnds_returnBand φ h μ ν)
  refine hT.append (isBandsOf_returnBands hf hφ hh hk' hk0 hk1 (fun t => ?_) μ ν)
    (hf.isTangleBand_append (isTangleBand_returnCurve hk' hk0 hk1)) (by rwa [hU]) ?_
  · rw [hk]
    field_simp
    ring
  · rw [hW, hU]
    exact Prod.ext rfl (funext fun l => by simp only [addEnds, empty_union, union_assoc])

end Published2.Links.StatedTangle
