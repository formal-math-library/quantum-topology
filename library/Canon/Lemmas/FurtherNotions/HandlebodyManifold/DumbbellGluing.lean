/-
The standard half tube after the gluing of the feet of the standard 1-handle.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.Attachment
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.Body
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.DumbbellTube
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.ModelFoot
import Canon.Lemmas.Skein.DiscBoundary

/-!
# The half tube through the standard 1-handle

The gluing of the feet of the standard 1-handle translates the standard half tube by `1`.  So a map
of the half-space into a 4-manifold that identifies exactly the points that are glued carries this
tube to a half tube which runs once through the handle.

## Main definitions

* `FurtherNotions.RelativeHandlebody.modelFeet r`: the half-balls of radius `r` in the feet.
* `FurtherNotions.RelativeHandlebody.IsGlued`: the gluing of the feet.

## Main results

* `FurtherNotions.RelativeHandlebody.modelTube_add_one_eq_iff`,
  `FurtherNotions.RelativeHandlebody.IsGlued.eq_modelTube`: the gluing translates the tube.
* `FurtherNotions.RelativeHandlebody.exists_halfTube_of_isGlued`: the half tube through the handle.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-! ### The feet -/

/-- The half-balls of radius `2` in the two feet are disjoint. -/
theorem modelFoot_injective_of_norm_le {b c : Bool} {v w : EuclideanHalfSpace 4} (hv : ‖v.1‖ ≤ 2)
    (hw : ‖w.1‖ ≤ 2) (h : modelFoot b v = modelFoot c w) : b = c ∧ v = w := by
  have h1 := (abs_le.1 ((PiLp.norm_apply_le v.1 1).trans hv)).2
  have h2 := (abs_le.1 ((PiLp.norm_apply_le w.1 1).trans hw)).2
  have h3 : (modelFoot b v).1 1 = (modelFoot c w).1 1 := by rw [h]
  obtain rfl : b = c := by
    cases b <;> cases c <;> simp [modelFoot] at h3 ⊢ <;> linarith
  exact ⟨rfl, (modelFootDiffeomorph b).injective h⟩

/-- The half-balls of radius `r` in the feet of the standard 1-handle. -/
def modelFeet (r : ℝ) : Set (EuclideanHalfSpace 4) :=
  {z | ∃ b v, ‖v.1‖ ≤ r ∧ modelFoot b v = z}

/-- The half-balls in the feet of the standard 1-handle are compact. -/
theorem isCompact_modelFeet (r : ℝ) : IsCompact (modelFeet r) := by
  have h : modelFeet r = ⋃ b, modelFoot b '' {v | ‖v.1‖ ≤ r} := by
    ext z
    simp only [modelFeet, mem_iUnion, mem_image, mem_ofPred_eq]
  rw [h]
  exact isCompact_iUnion fun b => (isCompact_halfBall r).image (modelFootDiffeomorph b).continuous

/-- The half-balls in the feet of the standard 1-handle and the segment between them form a compact
set. -/
theorem isCompact_dumbbell (r : ℝ) : IsCompact (dumbbell r) := by
  have h : Continuous fun t : ℝ => beside t ⟨0, le_rfl⟩ := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i
    exacts [continuous_const, continuous_id, continuous_const, continuous_const]
  exact (isCompact_modelFeet r).union (isCompact_Icc.image h)

/-! ### The gluing translates the tube -/

/-- The standard half tube avoids the centres of the feet. -/
theorem modelTube_ne_modelFoot_zero (s : ℝ) (w : EuclideanHalfSpace 3) (b : Bool) :
    modelTube s w ≠ modelFoot b ⟨0, le_rfl⟩ := by
  intro h
  refine mem_range_modelTube.1 ⟨(s, w), h⟩ ?_ ?_
  · cases b <;> norm_num [modelFoot_apply_one, abs_of_neg]
  · rw [axisSplit_apply]
    ext i
    fin_cases i <;> simp [modelFoot]

/-- The gluing of the feet is the translation by `1` in the tube. -/
theorem modelTube_add_one_eq_iff {s : ℝ} {w : EuclideanHalfSpace 3} {v : EuclideanHalfSpace 4} :
    modelTube (s + 1) w = modelFoot true (halfInvert v) ↔ modelTube s w = modelFoot false v := by
  have key : ∀ v, modelTube s w = modelFoot false v →
      modelTube (s + 1) w = modelFoot true (halfInvert v) := fun v h =>
    modelTube_add_one h fun h0 => modelTube_ne_modelFoot_zero s w false
      (h.trans (congrArg _ (Subtype.ext h0)))
  refine ⟨fun h => ?_, key v⟩
  obtain ⟨v', h'⟩ := (modelFootDiffeomorph false).surjective (modelTube s w)
  have h2 := (modelFootDiffeomorph true).injective ((key v' h'.symm).symm.trans h)
  rw [← h', ← halfInvert_halfInvert v', h2, halfInvert_halfInvert]
  rfl

/-- The gluing of the feet of the standard 1-handle. -/
def IsGlued (z z' : EuclideanHalfSpace 4) : Prop :=
  ∃ b, ∃ v ∈ halfShell, z = modelFoot b v ∧ z' = modelFoot (!b) (halfInvert v)

/-- The gluing of the feet is symmetric. -/
theorem IsGlued.symm {z z' : EuclideanHalfSpace 4} (h : IsGlued z z') : IsGlued z' z := by
  obtain ⟨b, v, hv, rfl, rfl⟩ := h
  exact ⟨!b, halfInvert v, halfInvert_mem_halfShell hv, rfl, by simp⟩

/-- Points of the tube are glued to their translates. -/
theorem IsGlued.eq_modelTube {s : ℝ} {w : EuclideanHalfSpace 3} {z : EuclideanHalfSpace 4}
    (h : IsGlued (modelTube s w) z) : z = modelTube (s + 1) w ∨ z = modelTube (s - 1) w := by
  obtain ⟨b, v, -, h1, h2⟩ := h
  cases b
  · exact Or.inl (h2.trans (modelTube_add_one_eq_iff.2 h1).symm)
  · refine Or.inr (h2.trans (modelTube_add_one_eq_iff.1 ?_).symm)
    rw [sub_add_cancel, h1, halfInvert_halfInvert]

/-- A point between the half-balls of radius `1 / 2` and `r` is glued to one farther out. -/
theorem exists_isGlued_notMem {r : ℝ} (hr : r < 1) {z : EuclideanHalfSpace 4}
    (h : z ∈ modelFeet r) (h' : z ∉ modelFeet (1 / 2)) : ∃ z' ∉ modelFeet r, IsGlued z z' := by
  obtain ⟨b, v, hv, rfl⟩ := h
  have hv' : v ∈ halfShell := ⟨not_le.1 fun h2 => h' ⟨b, v, h2, rfl⟩, by linarith⟩
  refine ⟨_, ?_, b, v, hv', rfl, rfl⟩
  rintro ⟨c, w, hw, e⟩
  obtain ⟨-, rfl⟩ := modelFoot_injective_of_norm_le (by linarith)
    (halfInvert_mem_halfShell hv').2.le e
  rw [norm_halfInvert] at hw
  linarith [(one_lt_inv₀ (by linarith [hv'.1])).2 (hv.trans_lt hr)]

/-! ### The part of the tube off the half-balls -/

/-- For parameters between `0` and `1` the standard half tube avoids the half-balls of radius
`r < 1` in the feet. -/
theorem modelTube_notMem_modelFeet {r : ℝ} (hr : r < 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (w : EuclideanHalfSpace 3) : modelTube s w ∉ modelFeet r := by
  rintro ⟨b, v, hv, e⟩
  cases b
  · exact hs.1.not_gt (exists_modelFoot_false_iff.1 ⟨v, hv.trans_lt hr, e⟩)
  · exact hs.2.not_gt (exists_modelFoot_true_iff.1 ⟨v, hv.trans_lt hr, e⟩)

/-- Off the half-balls in the feet, points of the standard half tube whose parameters differ by `1`
are glued. -/
theorem isGlued_modelTube_add_one {r : ℝ} (hr : 1 / 2 ≤ r) {s : ℝ} {w : EuclideanHalfSpace 3}
    (h : modelTube s w ∉ modelFeet r) (h' : modelTube (s + 1) w ∉ modelFeet r) :
    IsGlued (modelTube s w) (modelTube (s + 1) w) := by
  obtain ⟨v, hv⟩ := (modelFootDiffeomorph false).surjective (modelTube s w)
  have hv' := modelTube_add_one_eq_iff.2 hv.symm
  have h1 : r < ‖v.1‖ := not_le.1 fun h1 => h ⟨_, v, h1, hv⟩
  have h2 : r < ‖(halfInvert v).1‖ := not_le.1 fun h1 => h' ⟨_, _, h1, hv'.symm⟩
  refine ⟨false, v, ⟨hr.trans_lt h1, ?_⟩, hv.symm, hv'⟩
  rw [norm_halfInvert, lt_inv_comm₀ (by linarith) (by linarith)] at h2
  exact h2.trans_le (inv_le_of_inv_le₀ two_pos (by linarith))

/-- Off the half-balls the tube is at most one turn longer than the segment, at both ends. -/
theorem mem_Icc_of_modelTube_notMem {r : ℝ} (hr : 1 / 2 ≤ r) {s : ℝ} {w : EuclideanHalfSpace 3}
    (h : modelTube s w ∉ modelFeet r) : s ∈ Icc (-1 : ℝ) 2 := by
  have key : ∀ b v, ‖v.1‖ < 1 → modelFoot b v = modelTube s w → ‖(halfInvert v).1‖ ≤ 2 := by
    intro b v hv e
    have h1 : r < ‖v.1‖ := not_le.1 fun h1 => h ⟨_, v, h1, e⟩
    rw [norm_halfInvert]
    exact inv_le_of_inv_le₀ two_pos (by linarith)
  by_contra hs
  rw [mem_Icc, not_and_or, not_le, not_le] at hs
  obtain hs | hs := hs
  · obtain ⟨v, hv, e⟩ := exists_modelFoot_false_iff.2 (show s < 0 by linarith)
    obtain ⟨v', hv', e'⟩ := exists_modelFoot_false_iff.2 (show s + 1 < 0 by linarith)
    have h1 := e'.trans (modelTube_add_one_eq_iff.2 e.symm)
    exact Bool.false_ne_true (modelFoot_injective_of_norm_le (by linarith) (key _ v hv e) h1).1
  · obtain ⟨v, hv, e⟩ := exists_modelFoot_true_iff.2 (show 1 < s by linarith)
    obtain ⟨v', hv', e'⟩ := exists_modelFoot_true_iff.2 (show 1 < s - 1 by linarith)
    have h1 : modelTube (s - 1) w = modelFoot false (halfInvert v) := by
      refine modelTube_add_one_eq_iff.1 ?_
      rw [sub_add_cancel, halfInvert_halfInvert, e]
    exact Bool.false_ne_true (modelFoot_injective_of_norm_le (by linarith) (key _ v hv e)
      (e'.trans h1)).1.symm

/-! ### The core of the tube -/

/-- The core of the standard half tube lies in the dumbbell. -/
theorem modelTube_zero_mem_dumbbell (r s : ℝ) : modelTube s ⟨0, le_rfl⟩ ∈ dumbbell r := by
  obtain ⟨t, ht, e⟩ := modelTube_zero_mem s
  exact Or.inr ⟨t, Ioo_subset_Icc_self ht, e.symm⟩

/-- A point of the dumbbell off the half-balls lies on the core of the tube. -/
theorem exists_modelTube_zero_eq {z : EuclideanHalfSpace 4} (h : z ∉ modelFeet (1 / 2))
    (hz : z ∈ dumbbell (1 / 2)) : ∃ s, modelTube s ⟨0, le_rfl⟩ = z := by
  obtain hz | ⟨t, ht, rfl⟩ := hz
  · exact absurd hz h
  have key : ∀ b : Bool, t ≠ if b then 1 else -1 := by
    rintro b rfl
    refine h ⟨b, ⟨!₂[0, 1 / 4, 0, 0], le_rfl⟩, ?_, ext_axisSplit ?_ ?_⟩
    · rw [EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_four]
      norm_num
    · cases b <;> simp [modelFoot, beside] <;> norm_num
    · rw [axisSplit_modelFoot_snd, axisSplit_beside_snd, axisSplit_apply]
      ext i
      fin_cases i <;> simp
  have h1 : |t| < 1 := abs_lt.2 ⟨ht.1.lt_of_ne (key false).symm, ht.2.lt_of_ne (key true)⟩
  obtain ⟨⟨s, w⟩, e⟩ := mem_range_modelTube.2 fun h2 : 1 ≤ |(beside t ⟨0, le_rfl⟩).1 1| =>
    absurd h1 h2.not_gt
  refine ⟨s, ?_⟩
  rw [← e]
  refine congrArg (modelTube s) (Subtype.ext ?_)
  rw [← tubeOff_modelTube s w, show modelTube s w = _ from e, tubeOff, axisSplit_beside_snd,
    smul_zero]

/-- A point that is glued to a point of the dumbbell lies in the dumbbell. -/
theorem IsGlued.mem_dumbbell {z z' : EuclideanHalfSpace 4} (h : IsGlued z z')
    (hz : z ∈ dumbbell (1 / 2)) : z' ∈ dumbbell (1 / 2) := by
  obtain ⟨s, rfl⟩ := exists_modelTube_zero_eq (fun h1 => by
    obtain ⟨b, v, hv, rfl, -⟩ := h
    obtain ⟨c, w, hw, e⟩ := h1
    obtain ⟨-, rfl⟩ := modelFoot_injective_of_norm_le (by linarith) hv.2.le e
    exact hw.not_gt hv.1) hz
  obtain rfl | rfl := h.eq_modelTube <;> exact modelTube_zero_mem_dumbbell _ _

/-! ### The half tube through the handle -/

/-- **The half tube through a 1-handle.**  A map of the half-space that identifies exactly the glued
points, off the half-balls of radius `r` in the feet, carries the standard half tube to a half tube,
which runs once through the handle. -/
theorem exists_halfTube_of_isGlued {B' : Type*} [TopologicalSpace B']
    [ChartedSpace (EuclideanHalfSpace 4) B'] {G : EuclideanHalfSpace 4 → B'} {r : ℝ}
    (hr : 1 / 2 ≤ r) (hr' : r < 1)
    (hG : ∀ z ∉ modelFeet r, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ G z)
    (heq : ∀ z ∉ modelFeet r, ∀ z' ∉ modelFeet r, G z = G z' ↔ z = z' ∨ IsGlued z z') :
    ∃ T : Circle × EuclideanHalfSpace 3 → B', IsHalfTubeFamily (fun _ : Fin 1 => T) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ w, T (Circle.exp (2 * Real.pi * s), w) = G (modelTube s w)) ∧
      ∀ z ∉ modelFeet r, G z ∈ attachingCircles (fun _ : Fin 1 => T) ↔ z ∈ dumbbell (1 / 2) := by
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ w, modelTube s w ∉ modelFeet r := fun s hs w =>
    modelTube_notMem_modelFeet hr' hs w
  have hper : ∀ (m : ℕ) s w, modelTube s w ∉ modelFeet r → modelTube (s + m) w ∉ modelFeet r →
      G (modelTube s w) = G (modelTube (s + m) w) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      intro s w h h'
      rw [Nat.cast_succ, ← add_assoc] at h' ⊢
      have h1 : modelTube (s + k) w ∉ modelFeet r := by
        obtain rfl | hk := k.eq_zero_or_pos
        · simpa using h
        · have h2 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
          exact hmem _ ⟨by linarith [(mem_Icc_of_modelTube_notMem hr h).1],
            by linarith [(mem_Icc_of_modelTube_notMem hr h').2]⟩ w
      exact (ih s w h h1).trans ((heq _ h1 _ h').2 (Or.inr (isGlued_modelTube_add_one hr h1 h')))
  choose σ hσ hexp using DiscBoundary.exists_mem_Icc_exp_eq
  let T : Circle × EuclideanHalfSpace 3 → B' := fun q => G (modelTube (σ q.1) q.2)
  have hT : ∀ s w, modelTube s w ∉ modelFeet r →
      T (Circle.exp (2 * Real.pi * s), w) = G (modelTube s w) := by
    intro s w h
    change G (modelTube (σ (Circle.exp (2 * Real.pi * s))) w) = _
    have h0 := hmem _ (hσ (Circle.exp (2 * Real.pi * s))) w
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hexp (Circle.exp (2 * Real.pi * s)))
    have h1 : σ (Circle.exp (2 * Real.pi * s)) = s + m :=
      mul_left_cancel₀ Real.two_pi_pos.ne' (by rw [hm]; ring)
    obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
    · rw [Int.cast_natCast] at h1
      rw [h1] at h0 ⊢
      exact (hper n s w h h0).symm
    · have h2 : s = σ (Circle.exp (2 * Real.pi * s)) + n := by
        rw [h1]
        push_cast
        ring
      have h3 := hper n _ w h0
      rw [← h2] at h3
      exact h3 h
  refine ⟨T, ⟨fun _ q => ?_, fun i j p q e => ⟨Subsingleton.elim _ _, ?_⟩⟩,
    fun s hs w => hT s w (hmem s hs w), fun z hz => ?_⟩
  · obtain ⟨u, w⟩ := q
    have hid : IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ (id : EuclideanHalfSpace 3 → _) :=
      (Diffeomorph.refl (𝓡∂ 3) _ ∞).isLocalDiffeomorph
    rw [← hexp u]
    refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (w := (σ u, w))
      (j := Prod.map (fun t => Circle.exp (2 * Real.pi * t)) id)
      ((Manifold.isLocalDiffeomorph_circleExp_mul Real.two_pi_pos.ne').prodMap hid _)
      ((isLocalDiffeomorph_modelTube (σ u, w)).comp _ _ (hG _ (hmem _ (hσ u) w))) ?_
    have : T2Space (EuclideanHalfSpace 4) := IsEmbedding.subtypeVal.t2Space
    filter_upwards [isLocalDiffeomorph_modelTube.contMDiff.continuous.continuousAt
      ((isCompact_modelFeet r).isClosed.isOpen_compl.mem_nhds (hmem _ (hσ u) w))] with q hq
    exact hT _ _ hq
  · obtain h1 | h1 := (heq _ (hmem _ (hσ _) _) _ (hmem _ (hσ _) _)).1 e
    · obtain ⟨h2, h3⟩ := modelTube_injective h1
      exact Prod.ext (by rw [← hexp p.1, h2, hexp]) h3
    · obtain h2 | h2 := h1.eq_modelTube <;> obtain ⟨h3, h4⟩ := modelTube_injective h2 <;>
      refine Prod.ext ?_ h4.symm <;> rw [← hexp p.1, ← hexp q.1, h3]
      · rw [mul_add, mul_one, Circle.exp_add_two_pi]
      · rw [mul_sub, mul_one, Circle.exp_sub_two_pi]
  · constructor
    · rintro ⟨i, u, e⟩
      obtain rfl | h1 := (heq _ (hmem _ (hσ _) _) _ hz).1 e
      · exact modelTube_zero_mem_dumbbell _ _
      · obtain rfl | rfl := h1.eq_modelTube <;> exact modelTube_zero_mem_dumbbell _ _
    · intro h1
      obtain ⟨s, rfl⟩ := exists_modelTube_zero_eq
        (fun ⟨b, v, hv, e⟩ => hz ⟨b, v, hv.trans hr, e⟩) h1
      exact ⟨0, _, hT s _ hz⟩

end FurtherNotions.RelativeHandlebody

end
