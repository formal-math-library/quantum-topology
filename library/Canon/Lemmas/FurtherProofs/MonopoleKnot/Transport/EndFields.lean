/-
Fields on the ends of four-manifolds with isomorphic spin-c structures.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.EndTerm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.Paths
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.Limits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Transport.Ends
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Fields on ends of four-manifolds with isomorphic spin-c structures

An isomorphism of spin-c structures is a gauge transformation on the ends which does not depend on
the time.  The pairs which correspond to each other are gauge equivalent there, and so are the
perturbations of the equations.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Transport.IsFlat.carry_map`: pairs on the ends.
* `FurtherProofs.MonopoleKnot.SpincBundle.Transport.IsFlat.time_slice_carry`: their slices.
* `FurtherProofs.MonopoleKnot.SpincBundle.Transport.IsFlat.term_carry`: the perturbations.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold WithLp MonopoleFloer MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- Frames which are not turned. -/
theorem SpinTurn.pair_eq_self {M : Type*} [TopologicalSpace M] (A : SpinTurn M) {x : M}
    (h : A.matrix x = 1) (h' : A.left x = 1) (p : PairSpace) : A.pair x p = p := by
  refine ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) ?_)
  · show ∑ j, A.matrix x i j • p.fst j = _
    simp [h, Matrix.one_apply]
  · show (A.left x : ℍ[ℝ]) * p.snd = _
    rw [h', OneMemClass.coe_one, one_mul]
    rfl

theorem SpinTurn.target_eq_self {M : Type*} [TopologicalSpace M] (A : SpinTurn M) {x : M}
    (h : A.matrix x = 1) (h' : A.right x = 1) (p : PairSpace) : A.target x p = p := by
  refine ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) ?_)
  · have h1 : PropertyP.valueTurn (1 : Matrix (Fin 4) (Fin 4) ℝ) = 1 := by
      rw [valueTurn_eq_sum (one_mem _)]
      simp [Matrix.one_apply, symbolMatrix]
    show ∑ j, PropertyP.valueTurn (A.matrix x) i j • p.fst j = _
    simp [h, h1, Matrix.one_apply]
  · show (A.right x : ℍ[ℝ]) * p.snd = _
    rw [h', OneMemClass.coe_one, one_mul]
    rfl

namespace SpincBundle.Transport.IsFlat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace H' M'] [IsManifold I' ∞ M'] {T' : MetricFrame I' M' 4}
  {S' : SpincBundle T'} {S : SpincBundle T} {F : S'.Transport S} {κ : Type*} {N : κ → SliceDatum}
  {ε : κ → ℝ} {W' : S'.Ends N ε} {W : S.Ends N ε} {η : ∀ k, (N k).Slice → Circle}
  (h : F.IsFlat W' W η) {k : κ} {t : ℝ}
include h

/-- The diffeomorphism maps the ends to each other. -/
private theorem time_map (ht : 0 < ε k * t) (y : (N k).Slice) :
    0 < W.time (F.map (W'.map k (t, y))) := by
  rw [h.map_eq k _ ht]
  exact ht.trans_eq (W.isEndSystem.apply_map k (t, y) ((W.mem_source_map k _).2 ht)).symm

/-- **Variations on the ends.** -/
theorem linear_map (ht : 1 < ε k * t) (y : (N k).Slice) (p : PairSpace) :
    F.linear (W'.map k (t, y)) p = turnPair (η k y) p := by
  obtain ⟨h1, h2, h3, -⟩ := h.eq_one _ (h.time_map (one_pos.trans ht) y)
  have h4 : stretchPair F.metric (fun _ => p) (F.map (W'.map k (t, y))) = p := by
    rw [← matrixMap_apply, h1, matrixMap_one]
    rfl
  refine (F.linear_apply (fun _ => p) _).trans ?_
  rw [h4, F.rotation.pair_eq_self h2 h3, h.phase_eq k t y ht]

/-- **Values of the equations on the ends.** -/
theorem value_map (ht : 1 < ε k * t) (y : (N k).Slice) (p : PairSpace) :
    F.value (W'.map k (t, y)) p = turnPair (η k y) p := by
  obtain ⟨-, h2, -, h3⟩ := h.eq_one _ (h.time_map (one_pos.trans ht) y)
  refine (congrArg (turnPair (F.phase (W'.map k (t, y))))
    (F.rotation.target_eq_self h2 h3 p)).trans ?_
  rw [h.phase_eq k t y ht]

/-- **Pairs on the ends** are gauge transforms. -/
theorem carry_map (ht : 1 < ε k * t) (y : (N k).Slice) (u : M → PairSpace) :
    F.carry u (W'.map k (t, y)) = gauge (N k).metric.cylinder (fun q => η k q.2)
      (fun q => u (W.map k q)) (t, y) := by
  have h1 := (F.linear_apply u (W'.map k (t, y))).symm.trans (h.linear_map ht y _)
  rw [F.carry_apply, h1, h.form_eq k t y ht, h.map_eq k _ (one_pos.trans ht)]
  exact ofLp_injective 2 (Prod.ext rfl (sub_zero _))

theorem mem_gaugeGroup (k : κ) : (fun y => (η k y : ℂ)) ∈ gaugeGroup (N k).Slice :=
  ⟨h.contMDiff k, fun y => (η k y).norm_coe⟩

/-- **The slices of corresponding pairs.** -/
theorem time_slice_carry (ht : 1 < ε k * t) (u : M → PairSpace) :
    (W'.toEnd k).time (F.carry u) t = (W.toEnd k).time u t ∧
      (W'.toEnd k).slice (F.carry u) t = gaugeField (N k).isLocalFrameOn (N k).field
        (fun y => (η k y : ℂ)) ((W.toEnd k).slice u t) := by
  have h1 := (N k).gauge_pathEquiv (g := fun q => η k q.2) ((h.contMDiff k).comp contMDiff_snd)
    ((W.toEnd k).time u) ((W.toEnd k).slice u)
  have h2 : (N k).pathEquiv ((W.toEnd k).time u, (W.toEnd k).slice u) = fun q => u (W.map k q) :=
    funext fun q => (W.toEnd k).toPath_time_slice u q
  rw [h2] at h1
  have h3 := (W'.toEnd k).time_slice_eq (t := t) fun y =>
    (h.carry_map ht y u).trans (congrFun h1 (t, y))
  exact ⟨h3.1.trans (funext fun y => by simp), h3.2⟩

omit h in
/-- The perturbation of an end at the time `t`. -/
private theorem endTerm_map {S : SpincBundle T} (W : S.Ends N ε) (u : M → PairSpace)
    (ht : 0 < ε k * t) (y : (N k).Slice) :
    (W.endTerm k).term (W.endTerm k).weight u (W.map k (t, y)) =
      Real.smoothTransition (ε k * t - 1) • toPath (N k).isLocalFrameOn (N k).contMDiff_field
        (N k).field_ne_zero 0 (fun t => (N k).perturbation ((W.toEnd k).slice u t)) (t, y) := by
  have hp : (t, y) ∈ (W.map k).source := (W.mem_source_map k _).2 ht
  refine (if_pos ((W.map k).map_source hp)).trans ?_
  exact congrArg (fun p : ℝ × (N k).Slice => Real.smoothTransition (ε k * p.1 - 1) •
    (N k).pathEquiv (0, fun t => (N k).perturbation ((W.toEnd k).slice u t)) p)
      ((W.map k).left_inv hp)

/-- **The perturbations of the ends** at corresponding pairs. -/
theorem term_carry {u : M → PairSpace} (hu : S.pairs.IsSmooth u) (k : κ) (x : M') :
    (W'.endTerm k).term (W'.endTerm k).weight (F.carry u) x =
      F.value x ((W.endTerm k).term (W.endTerm k).weight u (F.map x)) := by
  by_cases hx : x ∈ (W'.map k).target
  · obtain ⟨⟨t, y⟩, hp, rfl⟩ : ∃ p ∈ (W'.map k).source, W'.map k p = x :=
      ⟨_, (W'.map k).map_target hx, (W'.map k).right_inv hx⟩
    have h0 : 0 < ε k * t := (W'.mem_source_map k _).1 hp
    rw [endTerm_map W' _ h0, h.map_eq k _ h0, endTerm_map W _ h0, map_smul]
    rcases le_or_gt (ε k * t) 1 with ht | ht
    · rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ht), zero_smul, zero_smul]
    let z (t : ℝ) : MonopoleFloer.Field (N k).Slice :=
      (N k).perturbation ((W'.toEnd k).slice (F.carry u) t)
    let w (t : ℝ) : MonopoleFloer.Field (N k).Slice := (N k).perturbation ((W.toEnd k).slice u t)
    have h1 : z t = turnField (N k).isLocalFrameOn (N k).field (fun y => (η k y : ℂ)) (w t) :=
      (congrArg (N k).perturbation (h.time_slice_carry ht u).2).trans
        (apply_gaugeField_of_isTame (N k).isTame (N k).field_ne_zero
          (SeibergWitten.contMDiff_direction _ _ (N k).contMDiff_field (N k).field_ne_zero)
            (h.mem_gaugeGroup k) (Neck.isSmoothField_slice (N := (W.toEnd k).toNeck) hu h0))
    have h2 := toPath_turnField (N k).isLocalFrameOn (N k).contMDiff_field (N k).field_ne_zero h1 y
    rw [h.value_map ht]
    exact congrArg (Real.smoothTransition (ε k * t - 1) • ·) h2
  · have hx' : F.map x ∉ (W.map k).target := fun hx' => hx (by
      obtain ⟨p, hp, h1⟩ : ∃ p ∈ (W.map k).source, W.map k p = F.map x :=
        ⟨_, (W.map k).map_target hx', (W.map k).right_inv hx'⟩
      have h2 := (W.mem_source_map k p).1 hp
      rw [← h.map_eq k p h2] at h1
      rw [← F.equiv.injective h1]
      exact (W'.map k).map_source ((W'.mem_source_map k p).2 h2))
    exact (if_neg hx).trans ((map_zero _).symm.trans (congrArg (F.value x) (if_neg hx').symm))

end SpincBundle.Transport.IsFlat

end FurtherProofs.MonopoleKnot
