/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.BadArcs.StripPush
import Canon.Lemmas.FurtherTheorems.SLnInjective.TrivialArc
import Canon.Lemmas.QuantumTrace.SLn.Classical.TurnArcValue
import Canon.Lemmas.Skein.SLnCut.ArcRemoval
import Canon.Lemmas.Skein.BigonPunctured
import Canon.Lemmas.Skein.ReturnArcValue

/-!
# The other arc turning back at a wall

The relations of the stated `SLₙ` skein algebra give the value of an arc of the half-plane whose
head is the higher end.  The mirror image of the half-plane, at unchanged heights, carries the other
arcs to each other, so that one of them is enough.

## Main results

* `FurtherTheorems.SLnInjective.mk_riseWeb_turned`: the value of an arc of the half-plane whose head is
  its lower end.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace FurtherTheorems.SLnInjective

open Skein SLnTriangle RiseArcs WebPicture WallTangle

/-- The reflection of the half-plane in its axis. -/
def reflect (x : EuclideanHalfSpace 2) : EuclideanHalfSpace 2 :=
  ⟨!₂[x.1 0, -x.1 1], x.2⟩

theorem reflect_reflect (x : EuclideanHalfSpace 2) : reflect (reflect x) = x := by
  refine Subtype.ext ?_
  ext i
  fin_cases i
  · rfl
  · exact neg_neg (x.1 1)

theorem contMDiff_reflect : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ reflect := by
  refine contMDiff_halfPlane_of_val ?_
  have h : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) =>
      (!₂[x 0, -x 1] : EuclideanSpace ℝ (Fin 2)) := by
    rw [contDiff_euclidean, Fin.forall_fin_two]
    exact ⟨by simp; fun_prop, by simp; fun_prop⟩
  exact h.contMDiff.comp (ModelWithCorners.contMDiff (𝓡∂ 2))

/-- The reflection keeps webs apart. -/
theorem isRise_reflect : IsRise reflect fun _ => 0 where
  isLocalDiffeomorph := Diffeomorph.isLocalDiffeomorph
    ⟨⟨reflect, reflect, reflect_reflect, reflect_reflect⟩, contMDiff_reflect, contMDiff_reflect⟩
  injective := LeftInverse.injective reflect_reflect
  mem_boundary_iff z := by
    rw [mem_boundary_halfPlane, mem_boundary_halfPlane]
    rfl
  contMDiff := contMDiff_const
  separated x hx y hy _ _ := ⟨by
    rw [SLnTriangle.isPreconnected_boundary_halfPlane.connectedComponentIn hx,
      SLnTriangle.isPreconnected_boundary_halfPlane.connectedComponentIn hy], rfl⟩

/-- The arc turning back upwards whose head is the lower end. -/
def turnArc (t : ℝ) : ModelVec :=
  turnPoint (-1 / 2) (1 / 2) (1 / 2) (-1 / 2) (3 * t - 3 / 2)

theorem time_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 3 * t - 3 / 2 ∈ Icc (-3 / 2 : ℝ) (3 / 2) :=
  ⟨by linarith [ht.1], by linarith [ht.2]⟩

theorem coe_turnArc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((modelPoint (turnArc t)).1.1, (modelPoint (turnArc t)).2) = turnArc t :=
  coe_modelPoint (turnX_nonneg (time_mem ht)).1

theorem contDiff_turnArc : ContDiff ℝ ∞ turnArc :=
  (contDiff_turnPoint _ _ _ _).comp (by fun_prop)

theorem isArcs_turnArc : IsArcs (𝓡∂ 2) fun _ : Fin 1 => fun t => (modelPoint (turnArc t)).1 where
  contMDiffOn _ := contMDiff_fst.comp_contMDiffOn <|
    contMDiffOn_modelPoint_comp contDiff_turnArc.contDiffOn fun t ht =>
      (turnX_nonneg (time_mem ht)).1
  velocity_ne_zero _ t ht h0 := by
    have hc := contMDiffOn_modelPoint_comp contDiff_turnArc.contDiffOn fun t ht =>
      (turnX_nonneg (time_mem ht)).1
    have h1 := curveVelocity_modelCurve (φ := fun _ => upVec) (g := turnArc) (s := Icc 0 1)
      (contDiff_turnArc.differentiable (by simp) t).differentiableWithinAt
      (fun t ht => (turnX_nonneg (time_mem ht)).1) ht
    have h2 : HasDerivAt turnArc _ t :=
      hasDerivAt_arc (hasDerivAt_turnPoint (-1 / 2) (1 / 2) (1 / 2) (-1 / 2)) t
    rw [h2.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one t ht)] at h1
    have h3 := mfderivWithin_comp (I'' := 𝓡∂ 2) t (g := Prod.fst)
      (f := fun t => modelPoint (turnArc t)) (u := univ) mdifferentiableWithinAt_fst
      ((hc t ht).mdifferentiableWithinAt (by simp)) (subset_univ _)
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc_zero_one t ht))
    rw [mfderivWithin_univ, mfderiv_fst] at h3
    have h4 : @Eq (EuclideanSpace ℝ (Fin 2)) (((3 : ℝ) •
        turnVelocity (-1 / 2) (1 / 2) (1 / 2) (-1 / 2) (3 * t - 3 / 2)).1) 0 :=
      (congrArg (fun v : ModelVec => v.1) h1).symm.trans
        ((congrArg (fun L => L (1 : ℝ)) h3).symm.trans (congrArg (fun L => L (1 : ℝ)) h0))
    exact turnVelocity_fst_ne (by norm_num) ((smul_eq_zero_iff_right (by norm_num)).1 h4)
  injOn _ t ht t' ht' h := by
    have h1 : (turnArc t).1 = (turnArc t').1 := by
      rw [← coe_turnArc ht, ← coe_turnArc ht']
      exact congrArg Subtype.val h
    have h2 : turnPoint (-1 / 2) (1 / 2) 0 0 (3 * t - 3 / 2) =
        turnPoint (-1 / 2) (1 / 2) 0 0 (3 * t' - 3 / 2) :=
      Prod.ext h1 (by simp [turnPoint, turnH])
    linarith [turnPoint_injOn (by norm_num) (time_mem ht) (time_mem ht') h2]
  mem_boundary_iff _ t ht := by
    rw [mem_boundary_halfPlane]
    have h1 : (modelPoint (turnArc t)).1.1 0 = turnX (3 * t - 3 / 2) :=
      congrArg (fun x : ModelVec => x.1 0) (coe_turnArc ht)
    rw [h1]
    constructor
    · intro h0
      by_contra! hne
      refine (turnX_pos (t := 3 * t - 3 / 2) ⟨?_, ?_⟩).ne' h0
      · linarith [lt_of_le_of_ne ht.1 hne.1.symm]
      · linarith [lt_of_le_of_ne ht.2 hne.2]
    · rintro (rfl | rfl)
      · rw [show (3 * 0 - 3 / 2 : ℝ) = -3 / 2 by norm_num]
        exact congrArg (fun x : ModelVec => x.1 0) (turnPoint_start 0 0 0 0)
      · rw [show (3 * 1 - 3 / 2 : ℝ) = 3 / 2 by norm_num]
        exact congrArg (fun x : ModelVec => x.1 0) (turnPoint_end 0 0 0 0)

theorem turnArc_zero : turnArc 0 = (!₂[0, -1 / 2], 1 / 2) := by
  rw [turnArc, show (3 * 0 - 3 / 2 : ℝ) = -3 / 2 by norm_num, turnPoint_start]

theorem turnArc_one : turnArc 1 = (!₂[0, 1 / 2], -1 / 2) := by
  rw [turnArc, show (3 * 1 - 3 / 2 : ℝ) = 3 / 2 by norm_num, turnPoint_end]

/-- The heights of the arc turning back are different at its ends. -/
theorem isSeparated_turnArc : IsSeparated (𝓡∂ 2)
    (fun _ : Fin 1 => fun t => (modelPoint (turnArc t)).1) (fun _ t => (turnArc t).2)
    fun _ _ => False := by
  refine isSeparated_single (contDiff_snd.comp contDiff_turnArc).contDiffOn fun _ => ?_
  rw [turnArc_zero, turnArc_one]
  norm_num

section Turned

variable {n : ℕ} {c c' : ℝ → EuclideanHalfSpace 2} {η η' : ℝ → ℝ}

/-- The mirror image of an arc of the half-plane. -/
theorem isSeparated_reflect (hc : IsArcs (𝓡∂ 2) fun _ : Fin 1 => c)
    (hs : IsSeparated (𝓡∂ 2) (fun _ : Fin 1 => c) (fun _ => η) fun _ _ => False) :
    IsSeparated (𝓡∂ 2) (fun _ : Fin 1 => fun t => reflect (c t))
      (fun _ t => Real.arctan (η t) + 0) fun _ _ => False := by
  refine isSeparated_single ((Real.contDiff_arctan.comp_contDiffOn (hs.contDiffOn 0)).add
    contDiffOn_const) fun _ h => ?_
  have hb : ∀ b, c (endTime b) ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := fun b =>
    (hc.mem_boundary_iff 0 _ (endTime_mem_Icc b)).2 (by cases b <;> simp [endTime])
  refine hs.end_ne (0, false) (0, true) (by simp) ?_
    (Real.arctan_injective (add_right_cancel h))
  exact (SLnTriangle.isPreconnected_boundary_halfPlane.connectedComponentIn (hb false)).trans
    (SLnTriangle.isPreconnected_boundary_halfPlane.connectedComponentIn (hb true)).symm

/-- The mirror image of the mirror image. -/
theorem isotopic_reflect_reflect (hc : IsArcs (𝓡∂ 2) fun _ : Fin 1 => c)
    (hs : IsSeparated (𝓡∂ 2) (fun _ : Fin 1 => c) (fun _ => η) fun _ _ => False)
    (s : Fin 1 → Bool → Fin n) :
    (isRise_reflect.isPushMap.pushWeb (isRise_reflect.isPushMap.pushWeb (riseWeb hc hs s))).Isotopic
      (riseWeb hc hs s) := by
  have hc₁ := isRise_reflect.isArcs hc
  have hs₁ := isSeparated_reflect hc hs
  have hs₂ : IsSeparated (𝓡∂ 2) (fun _ : Fin 1 => c)
      (fun _ t => Real.arctan (Real.arctan (η t) + 0) + 0) fun _ _ => False := by
    have := isSeparated_reflect hc₁ hs₁
    simpa only [reflect_reflect] using this
  rw [isRise_reflect.pushWeb_riseWeb hc hc₁ (fun _ _ _ => rfl) hs hs₁,
    isRise_reflect.pushWeb_riseWeb hc₁ hc (fun _ t _ => reflect_reflect (c t)) hs₁ hs₂]
  exact isotopic_riseWeb hc hs₂ hs (fun p q _ => by
    simp only [add_zero, Real.arctan_strictMono.lt_iff_lt]) s

/-- Two upward arcs in one direction whose heads are their lower ends are isotopic. -/
theorem isotopic_turned (hc : IsArcs (𝓡∂ 2) fun _ : Fin 1 => c)
    (hs : IsSeparated (𝓡∂ 2) (fun _ : Fin 1 => c) (fun _ => η) fun _ _ => False)
    (hy : (c 0).1 1 < (c 1).1 1) (hη : η 1 < η 0) (hc' : IsArcs (𝓡∂ 2) fun _ : Fin 1 => c')
    (hs' : IsSeparated (𝓡∂ 2) (fun _ : Fin 1 => c') (fun _ => η') fun _ _ => False)
    (hy' : (c' 0).1 1 < (c' 1).1 1) (hη' : η' 1 < η' 0) (s : Fin 1 → Bool → Fin n) :
    (riseWeb hc hs s).Isotopic (riseWeb hc' hs' s) := by
  have key : ∀ {c : ℝ → EuclideanHalfSpace 2} {η : ℝ → ℝ} (hc : IsArcs (𝓡∂ 2) fun _ : Fin 1 => c)
      (hs : IsSeparated (𝓡∂ 2) (fun _ : Fin 1 => c) (fun _ => η) fun _ _ => False),
      (c 0).1 1 < (c 1).1 1 → η 1 < η 0 → ∃ W' : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n,
        (isRise_reflect.isPushMap.pushWeb (riseWeb hc hs s)).Isotopic W' ∧
        W'.frames = capAtWall false ∧ W'.vertices = ∅ ∧
        W'.states = wallStates ![s 0 true, s 0 false] := by
    intro c η hc hs hy hη
    have hc₁ := isRise_reflect.isArcs hc
    have hs₁ := isSeparated_reflect hc hs
    have hA : ∀ b, ({reflect (c (endTime b))} : Set (EuclideanHalfSpace 2)) ⊆
        (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := fun b => singleton_subset_iff.2
      ((hc₁.mem_boundary_iff 0 _ (endTime_mem_Icc b)).2 (by cases b <;> simp [endTime]))
    rw [isRise_reflect.pushWeb_riseWeb hc hc₁ (fun _ _ _ => rfl) hs hs₁]
    refine StatedSLnSkein.exists_isotopic_capAtWall_of_gt (hA false) (hA true)
      (isSimpleArc_riseWeb hc₁ hs₁ s rfl rfl) ?_ fun z hz z' hz' e e' => ?_
    · rintro _ rfl _ rfl
      exact neg_lt_neg hy
    · rw [height_eq_of_mem_carrier hc₁ hs₁ s hz (b := false) e,
        height_eq_of_mem_carrier hc₁ hs₁ s hz' (b := true) e']
      simpa [endTime] using hη
  obtain ⟨W, h1, h2, h3, h4⟩ := key hc hs hy hη
  obtain ⟨W', h1', h2', h3', h4'⟩ := key hc' hs' hy' hη'
  obtain rfl : W = W' := FramedWeb.ext (h2.trans h2'.symm) (h3.trans h3'.symm) (h4.trans h4'.symm)
  exact .trans _ _ _ (.symm _ _ (isotopic_reflect_reflect hc hs s)) <| .trans _ _ _
    (isRise_reflect.isPushMap.pushWeb_isotopic (.trans _ _ _ h1 (.symm _ _ h1')))
      (isotopic_reflect_reflect hc' hs' s)

/-- The value of an arc turning back whose head is higher on the wall and lower in height. -/
theorem mk_riseWeb_turned {R : Type*} [CommRing R] {v : Rˣ} (hc : IsArcs (𝓡∂ 2) fun _ : Fin 1 => c)
    (hs : IsSeparated (𝓡∂ 2) (fun _ : Fin 1 => c) (fun _ => η) fun _ _ => False)
    (hy : (c 0).1 1 < (c 1).1 1) (hη : η 1 < η 0) (s : Fin 1 → Bool → Fin n) :
    StatedSLnSkein.mk halfPlaneOrientation R v (riseWeb hc hs s) =
      (if s 0 true = (s 0 false).rev then (((SLnSkein.wallConst v (s 0 false))⁻¹ : Rˣ) : R)
        else 0) • 1 := by
  have hB := isBase_empty halfPlaneOrientation n isOrientedHalfDisc_id
  have hT : IsTangle (fun i => ((Fin.elim0 : Fin 0 → Fin 0 × Bool) i).2) Fin.elim0
      (turnTangle (fun i => ((Fin.elim0 : Fin 0 → Fin 0 × Bool) i).2) Fin.elim0 Fin.elim0 (-1 / 2)
        (1 / 2) (1 / 2) (-1 / 2) Fin.elim0 (s 0 false) (s 0 true)) := by
    convert StatedSLnSkein.isTangle_positiveTurn true (s 0 false) (s 0 true) <;> rfl
  have h3 := isTangle_level (side := fun i => ((Fin.elim0 : Fin 0 → Fin 0 × Bool) i).2)
    (line := Fin.elim0) (a := Fin.elim0) (h := Fin.elim0) (st := (Fin.elim0 : Fin 0 → Fin n))
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
  have h4 := hB.mk_plug_turn_pos (R := R) (v := v) (d := true) Fin.elim0 hT h3
  have h5 : hB.plug Fin.elim0 h3 = ∅ := by
    refine FramedWeb.ext ?_ ?_ ?_
    · refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
      rcases hx with hx | hx <;> obtain ⟨i, -⟩ := mem_iUnion.1 hx <;> exact i.elim0
    · exact eq_empty_iff_forall_notMem.2 fun x ⟨_, y, _⟩ => y.1.elim0
    · exact funext fun k => eq_empty_iff_forall_notMem.2 fun x ⟨_, y, _⟩ => y.1.elim0
  have h6 : StatedSLnSkein.mk halfPlaneOrientation R v
      (∅ : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n) = 1 :=
    (RingQuot.mkAlgHom_rel R (.inr (.inr (.inl ⟨rfl, rfl⟩)))).trans (map_one _)
  have h7 : hB.plug Fin.elim0 hT = riseWeb isArcs_turnArc isSeparated_turnArc s := by
    have he : plugEdge (I := 𝓡∂ 2) id id (Fin.elim0 : Fin 0 → ℝ →
          TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ))
        (Fin.elim0 : Fin 0 → Fin 0 × Bool) Fin.elim0
        (turnTangle (fun i => ((Fin.elim0 : Fin 0 → Fin 0 × Bool) i).2) Fin.elim0 Fin.elim0 (-1 / 2)
        (1 / 2) (1 / 2) (-1 / 2) Fin.elim0 (s 0 false) (s 0 true)) =
      fun _ : Fin 1 => verticalCurve (𝓡∂ 2) (fun t => (modelPoint (turnArc t)).1)
        fun t => (turnArc t).2 := by
      refine funext fun j => funext fun t => ?_
      obtain rfl : 0 = j := Subsingleton.elim (α := Fin 1) 0 j
      show tangentMap _ _ (Prod.map id id) _ = _
      rw [Prod.map_id, tangentMap_id]
      rfl
    have hst : plugState (Fin.elim0 : Fin 0 → Bool → Fin n) (Fin.elim0 : Fin 0 → Fin 0 × Bool)
        (turnTangle (fun i => ((Fin.elim0 : Fin 0 → Fin 0 × Bool) i).2) Fin.elim0 Fin.elim0 (-1 / 2)
        (1 / 2) (1 / 2) (-1 / 2) Fin.elim0 (s 0 false) (s 0 true)) = s := by
      refine funext fun j => funext fun b => ?_
      obtain rfl : 0 = j := Subsingleton.elim (α := Fin 1) 0 j
      cases b <;> rfl
    exact FramedWeb.ext (congrArg (webFrames Fin.elim0) he) (congrArg webVertices he)
      (congrArg₂ webStates he hst)
  rw [h5, h6, h7] at h4
  refine (StatedSLnSkein.mk_eq_of_isotopic (isotopic_turned hc hs hy hη isArcs_turnArc
    isSeparated_turnArc ?_ ?_ s)).trans h4
  · have h8 : (modelPoint (turnArc 0)).1.1 = (turnArc 0).1 :=
      congrArg Prod.fst (coe_turnArc (by simp))
    have h9 : (modelPoint (turnArc 1)).1.1 = (turnArc 1).1 :=
      congrArg Prod.fst (coe_turnArc (by simp))
    rw [h8, h9, turnArc_zero, turnArc_one]
    norm_num
  · rw [turnArc_zero, turnArc_one]
    norm_num

end Turned

end FurtherTheorems.SLnInjective
