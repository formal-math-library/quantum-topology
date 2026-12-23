/-
Ambient isotopic simple arcs with both ends at one inner marked point have the same class.
-/
import Canon.Lemmas.Links2.Proofs.ArcIsotopy.Distinct
import Canon.Lemmas.Links2.Proofs.ArcIsotopy.Winding
import Canon.Lemmas.Links2.Proofs.MarkedSurface.DiagramFamily
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.PunctureStraight

/-!
# Simple arcs with both ends at one inner marked point

Two simple arcs with both ends at one inner marked point whose points are ambient isotopic have the
same class in the skein algebra: they may be taken to start and end along opposite rays, and a turn
around the marked point makes the paths of the points near both ends null-homotopic.

## Main results

* `Published2.Links.ArcIsotopy.IsEndChart.exists_straight_inner`: straight ends.
* `Published2.Links.ArcIsotopy.mk_eq_of_inner`: the classes agree.
-/

noncomputable section

open Set Function Filter Topology Real
open scoped Manifold ContDiff

namespace Published2.Links.ArcIsotopy

open Canon Canon.MarkedSurface
open _root_.MarkedSurface (AmbientIsotopic exists_isotopy_symm exists_isotopy_trans)
open Published2.Links.MarkedSurface (isIsotopic_iff_isJoined)

variable {S : Canon.MarkedSurface} {U : Set S.carrier} {A B : SimpleArc S}

/-- An end chart at an inner marked point in real coordinates. -/
private theorem exists_punctureChart {q : ℂ → S.carrier} (hq : IsEndChart S 𝓘(ℝ, ℂ) q 0 U) :
    ∃ Q : PunctureChart S, ∀ z, Q.toFun z = q (Complex.orthonormalBasisOneI.repr.symm z) := by
  let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
  have hL : ∀ z, IsLocalDiffeomorphAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ L z := L.toDiffeomorph.isLocalDiffeomorph
  have h0 : q (L 0) ∈ S.marked := by rw [map_zero]; exact (hq.mem_marked_iff 0).2 rfl
  refine ⟨⟨fun z => q (L z), hq.isLocalDiffeomorph.contMDiff.comp L.contDiff.contMDiff,
    hq.injective.comp L.injective, fun z => (((hL z).comp _ _
      (hq.isLocalDiffeomorph _)).mfderivToContinuousLinearEquiv (by simp)).injective, h0, ?_⟩,
    fun _ => rfl⟩
  ext x
  constructor
  · rintro ⟨⟨z, rfl⟩, hx⟩
    exact congrArg q (((hq.mem_marked_iff _).1 hx).trans (map_zero L).symm)
  · rintro rfl
    exact ⟨mem_range_self _, h0⟩

/-- Polar coordinates of the plane and of the complex numbers. -/
private theorem repr_symm_polarPlane (r θ : ℝ) :
    Complex.orthonormalBasisOneI.repr.symm (polarPlane r θ) = r * Complex.exp (θ * Complex.I) := by
  rw [Complex.orthonormalBasisOneI_repr_symm_apply, Complex.exp_mul_I]
  simp [polarPlane, planePoint]
  ring

/-- Diagrams that are isotopic to a simple arc come from a simple arc. -/
private theorem exists_eq_diagram {D : CurveDiagram S} (h : A.diagram.IsIsotopic D)
    (hD : D.IsCrossingless) : ∃ B : SimpleArc S, D = B.diagram := by
  obtain ⟨e, r, Φ, hΦ, H⟩ := isIsotopic_iff_isJoined.1 h
  obtain ⟨n, a, c, hc⟩ := D
  have hn : 1 = n := Fin.equiv_iff_eq.1 ⟨e⟩
  subst hn
  have ha : a = fun _ => true := funext fun i => by
    rw [Subsingleton.elim i (e (0 : Fin 1))]
    exact (H (0 : Fin 1)).1
  subst ha
  let D : CurveDiagram S := ⟨1, fun _ => true, c, hc⟩
  have hs : D.single (0 : Fin 1) = D := by
    have hc' : (fun _ : Fin 1 => c 0) = c := funext fun i => by rw [Subsingleton.elim i 0]
    simp only [CurveDiagram.single, D, hc']
  exact ⟨.ofSingle D (0 : Fin 1) rfl (by rw [hs]; exact hD), hs.symm⟩

/-- **Straight ends**: a simple arc with both ends at an inner marked point is isotopic to one that
starts and ends along opposite rays. -/
theorem IsEndChart.exists_straight_inner {q : ℂ → S.carrier} (hq : IsEndChart S 𝓘(ℝ, ℂ) q 0 U)
    (h0 : A.curve 0 = q 0) (h1 : A.curve 1 = q 0) :
    ∃ (B : SimpleArc S) (v : ℂ), A.diagram.IsIsotopic B.diagram ∧ ‖v‖ = 1 ∧ B.curve 0 = q 0 ∧
      B.curve 1 = q 0 ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, B.curve t = q (t * v) ∧ B.curve (1 - t) = q (-(t * v)) := by
  obtain ⟨Q, hQ⟩ := exists_punctureChart hq
  obtain ⟨D, hD, hD', -, m, eq, R, hR, ℓ, σ, hst⟩ :=
    A.isCrossingless_diagram.exists_isStraight_equiv Q
  obtain ⟨B, rfl⟩ := exists_eq_diagram hD hD'
  obtain ⟨hB0, hB1⟩ := ends_of_ambientIsotopic (h1.trans h0.symm) (SimpleArc.ambientIsotopic hD)
  rw [h0] at hB0 hB1
  have hQ0 : Q.toFun 0 = q 0 := by rw [hQ, map_zero]
  -- the two ends
  let E : Bool → B.diagram.EndsAt (Q.toFun 0) := fun b =>
    ⟨⟨((0 : Fin 1), b), Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩, by
      rw [hQ0]
      cases b
      exacts [hB0, hB1]⟩
  have hE : Bijective E := ⟨fun b c h => congrArg (fun e => e.1.1.2) h, fun e =>
    ⟨e.1.1.2, CurveDiagram.endsAt_ext (Prod.ext (Subsingleton.elim (α := Fin 1) _ _) rfl)⟩⟩
  obtain rfl : m = 2 := Fin.equiv_iff_eq.1
    ⟨eq.trans ((Equiv.ofBijective E hE).symm.trans finTwoEquiv.symm)⟩
  let v : Bool → ℂ := fun b =>
    Complex.exp ((2 * π * (eq.symm (E b) : ℕ) / (2 : ℕ) : ℝ) * Complex.I)
  have hv : v true = -v false := by
    have hne : eq.symm (E false) ≠ eq.symm (E true) := fun h => by
      simpa using hE.1 (eq.symm.injective h)
    simp only [v]
    generalize eq.symm (E false) = i at hne ⊢
    generalize eq.symm (E true) = j at hne ⊢
    fin_cases i <;> fin_cases j <;> simp at hne ⊢
  have hcurve : ∀ b, ∀ u ∈ Icc 0 (ℓ (E b)),
      B.curve (orient (!b) u) = q ((σ (E b) * u : ℝ) * v b) := fun b u hu => by
    obtain ⟨z, hz⟩ := hst.mem_range (E b) u hu
    have h2 := hst.endPath_eq (E b) u hu
    rw [CurveDiagram.endPath, ← hz, PunctureChart.coords_toFun] at h2
    rw [← repr_symm_polarPlane, ← hQ, ← h2, hz]
    rfl
  have hlin : ∀ b, ContDiff ℝ ∞ (fun t => σ (E b) * t) ∧ deriv (fun t => σ (E b) * t) 0 ≠ 0 :=
    fun b => ⟨contDiff_const.mul contDiff_id, by
      rw [deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]
      exact (hst.speed_pos _).ne'⟩
  have hnn : ∀ b, ∀ t ∈ Icc 0 (min (ℓ (E false)) (ℓ (E true))), 0 ≤ σ (E b) * t := fun b t ht =>
    mul_nonneg (hst.speed_pos _).le ht.1
  obtain ⟨θ, η, hη, hθ, hθd, hθ0, hθ1, hinv⟩ :=
    MonotoneInterpolation.exists_contDiff_deriv_pos_rightInverse_ends
      (lt_min (hst.pos (E false)) (hst.pos (E true))) (hlin false).1 (hlin true).1 (mul_zero _)
      (mul_zero _) (hnn false) (hnn true) (hlin false).2 (hlin true).2
  have hw := isParamChange_of_deriv_pos hθ hθd hθ0 hθ1
  refine ⟨B.comp hw, v false, hD.trans _ _ _ (CurveDiagram.IsIsotopic.of_image_eq
      (SimpleArc.image_diagram_comp hw).symm),
    Complex.norm_exp_ofReal_mul_I _, (congrArg B.curve hθ0).trans hB0,
    (congrArg B.curve hθ1).trans hB1, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hη] with t ht
  obtain ⟨h2, h3, h4, h5⟩ := hinv t ⟨ht.1.le, ht.2⟩
  have h6 := hcurve false _ ⟨h2.1, h2.2.trans (min_le_left _ _)⟩
  have h7 := hcurve true _ ⟨h4.1, h4.2.trans (min_le_right _ _)⟩
  rw [h3] at h6
  rw [h5, hv, mul_neg] at h7
  have h8 : B.curve (θ (1 - t)) = q (-(t * v false)) := by simpa using h7
  exact ⟨h6, h8⟩

/-- **Ambient isotopic simple arcs with both ends at one inner marked point have the same
class.** -/
theorem mk_eq_of_inner (hi : (𝓡∂ 2).IsInteriorPoint (A.curve 0)) (h01 : A.curve 1 = A.curve 0)
    (h : AmbientIsotopic (S.marked : Set S.carrier) (A.curve '' Icc 0 1) (B.curve '' Icc 0 1)) :
    ClassicalSkeinAlgebra.mk A.diagram = ClassicalSkeinAlgebra.mk B.diagram := by
  obtain ⟨q, hq, hq0⟩ := exists_isEndChart_plane A.curve_zero_mem hi isOpen_univ (mem_univ _)
  have hB := ends_of_ambientIsotopic h01 h
  rw [← hq0] at h01 hB
  obtain ⟨A', v, hA, hv, hA0, hA1, hAr⟩ := hq.exists_straight_inner hq0.symm h01
  obtain ⟨B', w, hB', hw, hB0, hB1, hBr⟩ := hq.exists_straight_inner hB.1 hB.2
  have hAB := exists_isotopy_trans (exists_isotopy_symm (SimpleArc.ambientIsotopic hA))
    (exists_isotopy_trans h (SimpleArc.ambientIsotopic hB'))
  -- the second arc, run in the direction of the isotopy
  obtain ⟨C, w', hC, hw', hCr, ⟨K⟩⟩ : ∃ (C : SimpleArc S) (w' : ℂ),
      B'.diagram.IsIsotopic C.diagram ∧ ‖w'‖ = 1 ∧
      (∀ᶠ t : ℝ in 𝓝[>] 0, C.curve t = q (t * w') ∧ C.curve (1 - t) = q (-(t * w'))) ∧
        Nonempty (ArcHomotopy A' C) := by
    rcases exists_arcHomotopy hAB with hK | hK
    · exact ⟨B', w, .refl _, hw, hBr, hK⟩
    · refine ⟨B'.reverse, -w, B'.isIsotopic_reverse, by rwa [norm_neg], hBr.mono fun t ht => ?_, hK⟩
      simpa using ht.symm
  -- the points near the ends
  have hball : q '' Metric.ball 0 1 ∈ 𝓝 (q 0) :=
    hq.isOpenEmbedding.isOpenMap.image_mem_nhds (Metric.ball_mem_nhds 0 one_pos)
  have hIcc : ∀ {C : SimpleArc S} {w : ℂ}, C.curve 0 = q 0 → C.curve 1 = q 0 →
      (∀ᶠ t : ℝ in 𝓝[>] 0, C.curve t = q (t * w) ∧ C.curve (1 - t) = q (-(t * w))) →
      ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ t ∈ Icc 0 d, C.curve t = q (t * w) ∧ C.curve (1 - t) = q (-(t * w)) :=
    fun h0 h1 h => eventually_forall_Icc (by simp [h0, h1]) h
  have hhalf : ∀ᶠ d : ℝ in 𝓝[>] 0, d ∈ Ioo (0 : ℝ) (1 / 2) := Ioo_mem_nhdsGT (by norm_num)
  have hC' := hIcc (K.ends.1.trans hA0) (K.ends.2.trans hA1) hCr
  obtain ⟨d, ⟨hd0, hd1⟩, hdA, hdC, ⟨hK, hK'⟩, α, hα, hturn⟩ := (hhalf.and
    ((hIcc hA0 hA1 hAr).and (hC'.and (((K.eventually_mem (hA0 ▸ hball)).and
      (K.reverse.eventually_mem (by simpa [hA1] using hball))).and (K.eventually_exists_turn hq hv
        hw' hA0 (hAr.mono fun t ht => ht.1) (hCr.mono fun t ht => ht.1)))))).exists
  obtain ⟨Ξ, hΞ, hΞq, -⟩ := hq.exists_turn α
  have hlog := hturn (fun s => Ξ s) hΞq
  have hΞw : ∀ c : ℂ, ‖c‖ ≤ 1 → Ξ 1 (q (c * w')) = q (c * v) := fun c hc => by
    rw [hΞq 1 _ (by rwa [norm_mul, hw', mul_one]), ← hα, mul_left_comm c, ← mul_assoc,
      ← Complex.exp_add, Complex.ofReal_one, one_mul, neg_add_cancel, Complex.exp_zero, one_mul]
  have hnorm : ∀ t ∈ Icc 0 d, ‖(t : ℂ)‖ ≤ 1 := fun t ht => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    linarith [ht.2]
  have hflip : ∀ t ∈ Icc (1 - d) 1, 1 - t ∈ Icc 0 d := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hend : EqOn (C.move hΞ).curve A'.curve (Icc 0 d ∪ Icc (1 - d) 1) := by
    rintro t (ht | ht)
    · show Ξ 1 (C.curve t) = _
      rw [(hdC t ht).1, hΞw _ (hnorm t ht), (hdA t ht).1]
    · have h1 := (hdC _ (hflip t ht)).2
      have h2 := (hdA _ (hflip t ht)).2
      rw [sub_sub_cancel] at h1 h2
      show Ξ 1 (C.curve t) = _
      rw [h1, h2, ← neg_mul, ← neg_mul, hΞw _ (by rw [norm_neg]; exact hnorm _ (hflip t ht))]
  have hrange : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 d ∪ Icc (1 - d) 1,
      (K.move hΞ).toFun u t ∈ range q := fun u hu t ht => by
    obtain ⟨z, hz, hzK⟩ : K.toFun u t ∈ q '' Metric.ball 0 1 := by
      rcases ht with ht | ht
      · exact hK u hu t ht
      · exact congrArg (K.toFun u) (sub_sub_cancel 1 t) ▸ hK' u hu _ (hflip t ht)
    exact ⟨_, ((congrArg (Ξ u) hzK.symm).trans (hΞq u z (mem_ball_zero_iff.1 hz).le)).symm⟩
  rw [SimpleArc.mk_eq_of_isIsotopic hA, SimpleArc.mk_eq_of_isIsotopic ((hB'.trans _ _ _ hC).trans
    _ _ _ (SimpleArc.isIsotopic_move hΞ))]
  exact (K.move hΞ).mk_eq hd0 hd1 hend (hlog.isNullSegment hq)
    (((K.move hΞ).hasClosedLog_end hq hA0 hA1 hd0 hd1 hrange hend hlog).isNullSegment hq)

end Published2.Links.ArcIsotopy

end
