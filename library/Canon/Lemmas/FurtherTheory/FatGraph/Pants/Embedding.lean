import Canon.Lemmas.FurtherTheory.FatGraph.AnnulusEnds
import Canon.Lemmas.FurtherTheory.FatGraph.Pants.Height

/-!
# The surface of two annuli in the plane without the origin

The surface of two annuli, one after the other, lies in the plane as a strip with two broad legs,
each with a hole.  Straightened and inverted, it goes into the plane without the origin, the one
hole round the origin and the other round infinity.

## Main definitions

* `FurtherTheory.FatGraph.Pants.pants`: the map.
-/

open Set Function Metric Topology FactorizationHomology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FatGraph.Pants

open DefectTQFT.AGS Annulus

section Plane

variable {n : ℕ} (P : Surface.GluingPattern n)

/-- The point of the plane under a point of the surface of a gluing pattern. -/
def planePart (m : GluingPattern.Carrier.{0} P) : EuclideanSpace ℝ (Fin 2) := m.down.1.1

theorem hasMFDerivAt_planePart (m : GluingPattern.Carrier.{0} P) :
    HasMFDerivAt (orthantCorners ∅) (𝓡 2) (planePart P) m
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) := by
  have : IsManifold (orthantCorners ∅) 1 (GluingPattern.Carrier.{0} P) :=
    IsManifold.of_le (n := ∞) (by simp)
  have h := hasMFDerivAt_extChartAt (I := orthantCorners ∅) (mem_chart_source (Orthant ∅) m)
  have e := GluingPattern.atlas_eq_proj.{0} P _ (chart_mem_atlas (Orthant ∅) m)
  have e' : ⇑(extChartAt (orthantCorners ∅) m) = planePart P := by
    rw [extChartAt_coe, e]
    rfl
  rw [e', e, Manifold.mfderiv_of_atlas_eq (GluingPattern.atlas_eq_proj.{0} P)] at h
  exact h

theorem contMDiff_planePart : ContMDiff (orthantCorners ∅) (𝓡 2) ∞ (planePart P) :=
  (orthantCorners ∅).contMDiff.comp
    (Manifold.contMDiff_of_atlas_eq (GluingPattern.atlas_eq_proj P) _)

theorem isLocalDiffeomorph_planePart :
    IsLocalDiffeomorph (orthantCorners ∅) (𝓡 2) ∞ (planePart P) := fun m => by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (.of_forall fun y => contMDiff_planePart P y) ?_
  rw [(hasMFDerivAt_planePart P m).mfderiv]
  exact Function.bijective_id

theorem preserves_planePart [IsManifold (orthantCorners ∅) 1 (GluingPattern.Carrier.{0} P)] :
    (Manifold.orientationOfAtlasEq (I := orthantCorners ∅) (GluingPattern.atlas_eq_proj.{0} P)
      ((Manifold.Orientation.euclidean 2).toFun 0)).Preserves (Manifold.Orientation.euclidean 2)
        (planePart P) := fun m =>
  Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl (hasMFDerivAt_planePart P m).mfderiv
    (by
      rw [ContinuousLinearMap.coe_id, LinearMap.det_id]
      exact one_pos)

end Plane

/-- The inversion in coordinates. -/
theorem exchange_apply (v : EuclideanSpace ℝ (Fin 2)) :
    exchange v = !₂[-3 * v 0 / ‖v‖ ^ 2, 3 * v 1 / ‖v‖ ^ 2] := by
  show (3 : ℝ) • (Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)})ᗮ.reflection
    (EuclideanGeometry.inversion 0 1 v) = _
  rw [EuclideanGeometry.inversion, dist_zero_right, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero,
    Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [EuclideanSpace.inner_single_left] <;> ring

theorem foot_pants :
    (((standardPattern 0 2).toEquiv (.inl (0 : Fin (2 * 0 + 2))) : ℕ) = 0 ∧
      ((standardPattern 0 2).toEquiv (.inr (0 : Fin (2 * 0 + 2))) : ℕ) = 1) ∧
      ((standardPattern 0 2).toEquiv (.inl (1 : Fin (2 * 0 + 2))) : ℕ) = 2 ∧
      ((standardPattern 0 2).toEquiv (.inr (1 : Fin (2 * 0 + 2))) : ℕ) = 3 := by decide

theorem mem_band_zero {q : EuclideanSpace ℝ (Fin 2)} :
    q ∈ GluingPattern.markedInterval.band (standardPattern 0 2) (0 : Fin (2 * 0 + 2)) ↔
      -2 < q 1 ∧ q 1 < 1 ∧ q 0 ∈ Ioo (1 / 4 : ℝ) (7 / 4) ∧
        (q 0 ∉ Icc (3 / 4 : ℝ) (5 / 4) ∨ q 1 < -1) := by
  obtain ⟨⟨a0, a1⟩, -⟩ := foot_pants
  show _ ∧ ((_ ∧ (q 0 ∈ Ioo _ _ ∨ q 0 ∈ Ioo _ _)) ∨ (_ ∧ q 0 ∈ Ioo _ _)) ↔ _
  rw [a0, a1]
  simp only [mem_Ioo, mem_Icc, not_and_or, not_le, Nat.cast_zero, Nat.cast_one]
  constructor
  · rintro ⟨h2, ⟨h1, h | h⟩ | ⟨h1, h⟩⟩
    · exact ⟨h2, h1, ⟨by linarith, by linarith⟩, Or.inl (Or.inl (by linarith))⟩
    · exact ⟨h2, h1, ⟨by linarith, by linarith⟩, Or.inl (Or.inr (by linarith))⟩
    · exact ⟨h2, by linarith, ⟨by linarith, by linarith⟩, Or.inr h1⟩
  · rintro ⟨h2, h1, h, (h' | h') | h'⟩
    · exact ⟨h2, Or.inl ⟨h1, Or.inl ⟨by linarith, by linarith⟩⟩⟩
    · exact ⟨h2, Or.inl ⟨h1, Or.inr ⟨by linarith, by linarith⟩⟩⟩
    · exact ⟨h2, Or.inr ⟨h', by linarith, by linarith⟩⟩

theorem mem_band_one {q : EuclideanSpace ℝ (Fin 2)} :
    q ∈ GluingPattern.markedInterval.band (standardPattern 0 2) (1 : Fin (2 * 0 + 2)) ↔
      -2 < q 1 ∧ q 1 < 1 ∧ q 0 ∈ Ioo (9 / 4 : ℝ) (15 / 4) ∧
        (q 0 ∉ Icc (11 / 4 : ℝ) (13 / 4) ∨ q 1 < -1) := by
  obtain ⟨-, b0, b1⟩ := foot_pants
  show _ ∧ ((_ ∧ (q 0 ∈ Ioo _ _ ∨ q 0 ∈ Ioo _ _)) ∨ (_ ∧ q 0 ∈ Ioo _ _)) ↔ _
  rw [b0, b1]
  simp only [mem_Ioo, mem_Icc, not_and_or, not_le, Nat.cast_ofNat]
  constructor
  · rintro ⟨h2, ⟨h1, h | h⟩ | ⟨h1, h⟩⟩
    · exact ⟨h2, h1, ⟨by linarith, by linarith⟩, Or.inl (Or.inl (by linarith))⟩
    · exact ⟨h2, h1, ⟨by linarith, by linarith⟩, Or.inl (Or.inr (by linarith))⟩
    · exact ⟨h2, by linarith, ⟨by linarith, by linarith⟩, Or.inr h1⟩
  · rintro ⟨h2, h1, h, (h' | h') | h'⟩
    · exact ⟨h2, Or.inl ⟨h1, Or.inl ⟨by linarith, by linarith⟩⟩⟩
    · exact ⟨h2, Or.inl ⟨h1, Or.inr ⟨by linarith, by linarith⟩⟩⟩
    · exact ⟨h2, Or.inr ⟨h', by linarith, by linarith⟩⟩

theorem mem_points_iff {q : EuclideanSpace ℝ (Fin 2)} {t : ℝ} :
    (q, t) ∈ GluingPattern.points (standardPattern 0 2) ↔ (0 < q 1 ∧ q 1 < 1 ∧ t = 0) ∨
      (q ∈ GluingPattern.markedInterval.band (standardPattern 0 2) (0 : Fin (2 * 0 + 2)) ∧
        t = min (q 1) 0) ∨
      (q ∈ GluingPattern.markedInterval.band (standardPattern 0 2) (1 : Fin (2 * 0 + 2)) ∧
        t = 2 * min (q 1) 0) := by
  refine or_congr_right ((Fin.exists_fin_two (p := fun i : Fin 2 =>
    q ∈ GluingPattern.markedInterval.band (standardPattern 0 2) i ∧
      t = ((i : ℕ) + 1 : ℝ) * min (q 1) 0)).trans ?_)
  norm_num

theorem range_planePart : range (planePart (standardPattern 0 2)) = legs \ holes := by
  ext q
  have h : q ∈ range (planePart (standardPattern 0 2)) ↔
      ∃ t, (q, t) ∈ GluingPattern.points (standardPattern 0 2) :=
    ⟨fun ⟨m, hm⟩ => ⟨m.down.1.2, hm ▸ m.down.2⟩, fun ⟨t, ht⟩ => ⟨ULift.up ⟨(q, t), ht⟩, rfl⟩⟩
  refine (h.trans (exists_congr fun t => mem_points_iff)).trans ?_
  rw [mem_band_zero, mem_band_one]
  simp only [exists_or, exists_and_left, exists_eq, and_true, legs, holes, Set.mem_sdiff,
    mem_ofPred_eq, leg_pos_iff, not_and_or, not_or]
  constructor
  · rintro (⟨h0, h1⟩ | ⟨h2, h1, h0, h⟩ | ⟨h2, h1, h0, h⟩)
    · exact ⟨⟨by linarith, h1, Or.inl h0⟩, Or.inr fun h => by linarith [h.2]⟩
    · exact ⟨⟨h2, h1, Or.inr (Or.inl h0)⟩, h.imp
        (fun h => ⟨h, fun h' => by linarith [h'.1, h0.2]⟩) fun h h' => by linarith [h'.1]⟩
    · exact ⟨⟨h2, h1, Or.inr (Or.inr h0)⟩, h.imp
        (fun h => ⟨fun h' => by linarith [h'.2, h0.1], h⟩) fun h h' => by linarith [h'.1]⟩
  · rintro ⟨⟨h2, h1, h0⟩, h⟩
    rcases lt_or_ge 0 (q 1) with h3 | h3
    · exact Or.inl ⟨h3, h1⟩
    have h' := h.imp id fun h => show q 1 < -1 from lt_of_not_ge fun h4 => h ⟨h4, h3⟩
    rcases h0 with h0 | h0 | h0
    · exact absurd h0 h3.not_gt
    · exact Or.inr (Or.inl ⟨h2, h1, h0, h'.imp And.left id⟩)
    · exact Or.inr (Or.inr ⟨h2, h1, h0, h'.imp And.right id⟩)

theorem injective_planePart : Injective (planePart (standardPattern 0 2)) := by
  rintro ⟨⟨⟨q, t⟩, h⟩⟩ ⟨⟨⟨q', t'⟩, h'⟩⟩ (rfl : q = q')
  suffices t = t' by subst this; rfl
  rw [mem_points_iff, mem_band_zero, mem_band_one] at h h'
  rcases h with ⟨h0, -, rfl⟩ | ⟨⟨-, -, h0, -⟩, rfl⟩ | ⟨⟨-, -, h0, -⟩, rfl⟩ <;>
    rcases h' with ⟨h0', -, rfl⟩ | ⟨⟨-, -, h0', -⟩, rfl⟩ | ⟨⟨-, -, h0', -⟩, rfl⟩
  all_goals first
    | rfl
    | exact absurd h0'.1 (by linarith [h0.2])
    | exact absurd h0.1 (by linarith [h0'.2])
    | simp [h0.le]
    | simp [h0'.le]

/-- The point to which the inversion carries infinity. -/
def far : EuclideanSpace ℝ (Fin 2) := !₂[3 / 2, 0]

/-- The rectangles to which the holes go. -/
def boxes : Set (EuclideanSpace ℝ (Fin 2)) :=
  {w | (w 0 ∈ Icc (7 / 4 : ℝ) (9 / 4) ∨ w 0 ∈ Icc (-1 / 4 : ℝ) (1 / 4)) ∧
    w 1 ∈ Icc (-1 / 4 : ℝ) (1 / 2)}

/-- The surface in the half plane. -/
def flat (m : GluingPattern.Carrier.{0} (standardPattern 0 2)) : EuclideanSpace ℝ (Fin 2) :=
  straighten (planePart _ m)

theorem planePart_mem (m : GluingPattern.Carrier.{0} (standardPattern 0 2)) :
    planePart _ m ∈ legs \ holes := range_planePart ▸ mem_range_self m

theorem injective_flat : Injective flat := fun m m' h =>
  injective_planePart (injOn_straighten (planePart_mem m).1 (planePart_mem m').1 h)

theorem range_flat : range flat = {w | -1 / 2 < w 1} \ boxes := by
  ext w
  constructor
  · rintro ⟨m, rfl⟩
    obtain ⟨hm, hm'⟩ := planePart_mem m
    exact ⟨((straighten_eq_iff hm).1 rfl).2.1, fun h => hm' ((mem_holes_iff hm).2 h)⟩
  · rintro ⟨hw, hw'⟩
    obtain ⟨q, hq, rfl⟩ := exists_straighten_eq hw
    obtain ⟨m, rfl⟩ := range_planePart.symm.subset ⟨hq, fun h => hw' ((mem_holes_iff hq).1 h)⟩
    exact ⟨m, rfl⟩

theorem flat_ne_zero (m : GluingPattern.Carrier.{0} (standardPattern 0 2)) : flat m ≠ 0 := fun h =>
  (range_flat.subset (mem_range_self m)).2 (by rw [h]; simp [boxes]; norm_num)

/-- The map of the surface to the plane without the origin. -/
def pants (m : GluingPattern.Carrier.{0} (standardPattern 0 2)) : EuclideanSpace ℝ (Fin 2) :=
  far + exchange (flat m)

theorem isLocalDiffeomorph_pants :
    IsLocalDiffeomorph (orthantCorners ∅) (𝓡 2) ∞ pants := fun m => by
  let T : EuclideanSpace ℝ (Fin 2) ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ EuclideanSpace ℝ (Fin 2) :=
    { toEquiv := Equiv.addLeft far
      contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
      contMDiff_invFun := (contDiff_const.add contDiff_id).contMDiff }
  exact IsLocalDiffeomorphAt.comp (𝓡 2) _ (IsLocalDiffeomorphAt.comp (𝓡 2) _
    (IsLocalDiffeomorphAt.comp (𝓡 2) _ (isLocalDiffeomorph_planePart _ m)
      (isLocalDiffeomorphAt_straighten (planePart_mem m).1))
        (isLocalDiffeomorphAt_exchange (flat_ne_zero m))) (T.isLocalDiffeomorph _)

theorem reverses_pants [IsManifold (orthantCorners ∅) 1 (GluingPattern.Carrier.{0}
    (standardPattern 0 2))] : (Manifold.orientationOfAtlasEq (I := orthantCorners ∅)
      (GluingPattern.atlas_eq_proj.{0} (standardPattern 0 2))
      ((Manifold.Orientation.euclidean 2).toFun 0)).Reverses (Manifold.Orientation.euclidean 2)
        pants := fun m => by
  have h1 := isLocalDiffeomorph_planePart (standardPattern 0 2) m
  have h2 := isLocalDiffeomorphAt_straighten (planePart_mem m).1
  have h3 := isLocalDiffeomorphAt_exchange (flat_ne_zero m)
  have e1 := Manifold.Orientation.PreservesAt.comp (f := planePart (standardPattern 0 2))
    (g := straighten) (preservesAt_straighten (planePart_mem m).1) (preserves_planePart _ m)
    (h2.mdifferentiableAt (by simp)) (h1.mdifferentiableAt (by simp))
  have h12 := IsLocalDiffeomorphAt.comp (𝓡 2) _ h1 h2
  have e2 := Manifold.Orientation.PreservesAt.comp (f := flat) (g := exchange)
    (preservesAt_exchange (flat_ne_zero m)).neg e1 (h3.mdifferentiableAt (by simp))
    (h12.mdifferentiableAt (by simp))
  exact Manifold.Orientation.PreservesAt.comp (f := exchange ∘ flat) (g := (far + ·))
    (Manifold.Orientation.euclidean_preserves_add_left far _).neg e2 (by
      exact (differentiableAt_id.const_add far).mdifferentiableAt)
    ((IsLocalDiffeomorphAt.comp (𝓡 2) _ h12 h3).mdifferentiableAt (by simp))

theorem injective_pants : Injective pants := fun _ _ h =>
  injective_flat (exchange_injective (add_left_cancel h))

/-- The surface is where the inverse map says. -/
theorem mem_range_pants {v : EuclideanSpace ℝ (Fin 2)} : v ∈ range pants ↔
    v ≠ far ∧ -1 / 2 < exchange (v - far) 1 ∧ exchange (v - far) ∉ boxes := by
  constructor
  · rintro ⟨m, rfl⟩
    have h := range_flat.subset (mem_range_self m)
    rw [pants, add_sub_cancel_left, exchange_exchange (flat_ne_zero m)]
    refine ⟨fun e => ?_, h⟩
    have e' := congrArg norm (add_eq_left.1 e)
    rw [norm_exchange, norm_zero, div_eq_zero_iff] at e'
    exact flat_ne_zero m (norm_eq_zero.1 (e'.resolve_left (by norm_num)))
  · rintro ⟨hv, h⟩
    obtain ⟨m, hm⟩ := range_flat.symm.subset h
    exact ⟨m, by rw [pants, hm, exchange_exchange (sub_ne_zero.2 hv), add_sub_cancel]⟩

end FurtherTheory.FatGraph.Pants
