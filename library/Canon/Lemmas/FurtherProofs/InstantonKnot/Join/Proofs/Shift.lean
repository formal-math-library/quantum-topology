/-
The negative half of the join of a cylinder is the positive half of the join of the new cylinder.
-/
import Canon.Lemmas.Manifold.Orientation.Circle
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.HalfPlanes
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.TimeZero
import Mathlib.Analysis.Complex.Convex

/-!
# The shift of joins

The cylinder over `Y` is joined along two tubes, and so is the cylinder over the new manifold, which
is `Y` cut and glued again crosswise.  The part of the first join with negative times is the part of
the second one with positive times.

## Main results

* `FurtherProofs.InstantonKnot.Join.IsCylinderJoin.exists_shift`: the diffeomorphism.
-/

open scoped Manifold ContDiff Topology
open Set Topology Function Manifold
open Manifold3 (realLine)

noncomputable section

namespace FurtherProofs.InstantonKnot.Join

variable {S Y Y' Z : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  [TopologicalSpace Z] [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) Z]
  [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Z]
  {oS : Manifold.Orientation (𝓡 2) S} {o : Manifold.Orientation (𝓡 3) Y}
  {o' : Manifold.Orientation (𝓡 3) Y'} {oZ : Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 3)) Z}
  {u : (S ⊕ S) × ℝ → Y} {v : (S ⊕ S) × ℝ → Y'} {Ψ : Y ≃ Y'}
  {i : OpenPartialHomeomorph (ℝ × Y) Z} {r : OpenPartialHomeomorph (S × ℂ) Z} {t : Z → ℝ}

omit [IsManifold (𝓡 2) ∞ S] [TopologicalSpace S] [TopologicalSpace Y] in
/-- The crosswise map of the tubes that collars give. -/
theorem cross_collarTube (s : S) (w : ℂ) : cross (collarTube u) (s, w) =
    ((fold w).im, u (if 1 < ‖w‖ then .inl s else .inr s, (fold w).re)) := by
  rw [cross]
  split_ifs <;> rfl

omit [IsManifold (𝓡 2) ∞ S] in
/-- A point of the join lies in the cylinder, off the middles of the collars, or over the imaginary
axis. -/
theorem IsCylinderJoin.exists_eq (h : IsCylinderJoin o oZ u i r t) (hu : Injective u) (z : Z) :
    (∃ a y, y ∉ range (fun p => u (p, 0)) ∧ i (a, y) = z) ∨
      ∃ s w, w ≠ 0 ∧ (fold w).re = 0 ∧ r (s, w) = z := by
  rcases h.isJoin.cover z with ⟨⟨a, y⟩, hq, rfl⟩ | ⟨s, w, hw, rfl⟩
  · by_cases hy : y ∈ range fun p => u (p, 0)
    · obtain ⟨p, rfl⟩ := hy
      obtain ⟨⟨s, w⟩, hw, hw1, h1⟩ := exists_cross_eq (Φ := collarTube u) (p, ⟨0, a⟩) hq
      refine .inr ⟨s, w, hw, ?_, (h.isJoin.apply_eq hw hw1).trans (congrArg i h1)⟩
      rw [cross_collarTube] at h1
      exact congrArg Prod.snd (hu (congrArg Prod.snd h1))
    · exact .inl ⟨a, y, hy, rfl⟩
  · have hw0 : w ≠ 0 := norm_pos_iff.1 (hw ▸ one_pos)
    exact .inr ⟨s, w, hw0, ((fold_mem_slit_iff hw0).2 hw).1, rfl⟩

omit [IsManifold (𝓡 2) ∞ S] in
/-- Points over the imaginary axis do not lie in the cylinder, off the middles of the collars. -/
theorem IsCylinderJoin.re_fold_ne_zero (h : IsCylinderJoin o oZ u i r t)
    (hΦ : IsTubePair (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 2) (collarTube u)) {a : ℝ} {y : Y}
    (hy : y ∉ range fun p => u (p, 0)) {s : S} {w : ℂ} (hw : w ≠ 0) (e : i (a, y) = r (s, w)) :
    (fold w).re ≠ 0 := by
  have h1 : (a, y) ∉ slits (collarTube u) := fun h1 => hy (mem_slits_collarTube_iff.1 h1).2
  have hw1 : ‖w‖ ≠ 1 := fun hw1 => h.isJoin.notMem s w hw1 ⟨_, h1, e⟩
  have h2 := h.isJoin.injOn_left h1 (cross_notMem hΦ (p := (s, w)) hw hw1)
    (e.trans (h.isJoin.apply_eq (p := (s, w)) hw hw1))
  rw [cross_collarTube] at h2
  intro h3
  rw [h3] at h2
  exact hy ⟨_, (congrArg Prod.snd h2).symm⟩

/-- **The shift.** The part of the join with negative times is the part with positive times of the
join of the cylinder over the new manifold. -/
theorem IsCylinderJoin.exists_shift {Z' : Type} [TopologicalSpace Z']
    [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) Z']
    [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Z']
    {oZ' : Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 3)) Z'}
    {i' : OpenPartialHomeomorph (ℝ × Y') Z'} {r' : OpenPartialHomeomorph (S × ℂ) Z'} {t' : Z' → ℝ}
    [CompactSpace S] [T2Space Y]
    (hΨ : IsCrossing oS o o' u v Ψ) (h : IsCylinderJoin o oZ u i r t)
    (h' : IsCylinderJoin o' oZ' v i' r' t') {τ : ℝ → ℝ}
    (hτd : ∀ a < 0, ContDiffAt ℝ ∞ τ a ∧ 0 < deriv τ a) (him : τ '' Iio 0 = Ioi 0)
    (hτ1 : ∀ᶠ a in 𝓝 (-1), τ a = a + 2) :
    ∃ D : OpenPartialHomeomorph Z Z', D.source = {z | t z < 0} ∧ D.target = {z | 0 < t' z} ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D D.source ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D.symm D.target ∧
      (∀ z ∈ D.source, oZ.PreservesAt oZ' D z ∧ t' (D z) = τ (t z)) ∧
      ∀ a y, a < 0 → y ∉ range (fun p => u (p, 0)) → D (i (a, y)) = i' (τ a, Ψ y) := by
  classical
  obtain ⟨L, hτ, hL, hLw⟩ := exists_halfLift hτd him hτ1
  have hu := hΨ.isReglued.isOpenEmbedding_source
  have hv := hΨ.isReglued.isOpenEmbedding_target
  have hΦ := isTubePair_collarTube hu hΨ.source_inl hΨ.source_inr
  have hΦ' := isTubePair_collarTube hv hΨ.target_inl hΨ.target_inr
  have hne {w : ℂ} (hw : w.im < 0) : w ≠ 0 := fun h => by simp [h] at hw
  have hL0 {w : ℂ} (hw : w.im < 0) : L w ≠ 0 := fun h => by
    have h1 : 0 < (L w).im := hL.mapsTo hw
    simp [h] at h1
  have hi {a : ℝ} {y : Y} (hy : y ∉ range fun p => u (p, 0)) : (a, y) ∉ slits (collarTube u) :=
    fun h1 => hy (mem_slits_collarTube_iff.1 h1).2
  have hi' {a : ℝ} {y : Y} (hy : y ∉ range fun p => u (p, 0)) :
      (a, Ψ y) ∉ slits (collarTube v) := fun h1 =>
    hy ((hΨ.isReglued.apply_mem_iff y).1 (mem_slits_collarTube_iff.1 h1).2)
  -- the map
  let D : Z → Z' := fun z => if ∃ a y, y ∉ range (fun p => u (p, 0)) ∧ i (a, y) = z
    then i' (τ (i.symm z).1, Ψ (i.symm z).2) else r' ((r.symm z).1, L (r.symm z).2)
  have hDi (a : ℝ) {y : Y} (hy : y ∉ range fun p => u (p, 0)) : D (i (a, y)) = i' (τ a, Ψ y) := by
    simp only [D, if_pos (show ∃ b x, x ∉ range (fun p => u (p, 0)) ∧ i (b, x) = i (a, y) from
      ⟨a, y, hy, rfl⟩), i.left_inv (h.source_left.superset (hi hy))]
  have hDr (s : S) {w : ℂ} (hw : w.im < 0) : D (r (s, w)) = r' (s, L w) := by
    have hw0 := hne hw
    by_cases h0 : (fold w).re = 0
    · have h1 : ¬∃ a y, y ∉ range (fun p => u (p, 0)) ∧ i (a, y) = r (s, w) :=
        fun ⟨a, y, hy, e⟩ => h.re_fold_ne_zero hΦ hy hw0 e h0
      simp only [D, if_neg h1, r.left_inv (h.source_right.superset (show (s, w).2 ≠ 0 from hw0))]
    · have hw1 : ‖w‖ ≠ 1 := fun hw1 => h0 ((fold_mem_slit_iff hw0).2 hw1).1
      have hwr : w.re ≠ 0 := fun h1 => h0 (by rw [re_fold, h1, zero_mul, zero_div])
      have hL1 : ‖L w‖ ≠ 1 := by
        rcases hwr.lt_or_gt with h1 | h1
        exacts [((hLw w hw).2.2.2 h1).ne', ((hLw w hw).2.2.1 h1).ne]
      rw [h.isJoin.apply_eq (p := (s, w)) hw0 hw1, cross_collarTube, hDi _ fun ⟨p, hp⟩ => h0
        (congrArg Prod.snd (hu.injective hp)).symm, h'.isJoin.apply_eq (p := (s, L w)) (hL0 hw) hL1,
        cross_collarTube, (hLw w hw).1]
      refine congrArg (fun y => i' (_, y)) ?_
      have h1 := re_fold w
      rcases hw1.lt_or_gt with hw1 | hw1
      · have h2 : 1 - (Complex.normSq w)⁻¹ < 0 := by
          rw [sub_neg, one_lt_inv₀ (Complex.normSq_pos.2 hw0), Complex.normSq_eq_norm_sq]
          exact (sq_lt_one_iff₀ (norm_nonneg w)).2 hw1
        rw [if_neg hw1.not_gt]
        rcases hwr.lt_or_gt with h3 | h3
        · rw [if_pos ((hLw w hw).2.2.2 h3)]
          exact hΨ.isReglued.apply_of_pos (.inr s) _
            (h1 ▸ div_pos (mul_pos_of_neg_of_neg h3 h2) two_pos)
        · rw [if_neg ((hLw w hw).2.2.1 h3).not_gt]
          exact hΨ.isReglued.apply_of_nonpos (.inr s) _
            (h1 ▸ (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h3 h2) two_pos).le)
      · have h2 : 0 < 1 - (Complex.normSq w)⁻¹ := by
          rw [sub_pos, inv_lt_one₀ (Complex.normSq_pos.2 hw0), Complex.normSq_eq_norm_sq]
          exact (one_lt_sq_iff₀ (norm_nonneg w)).2 hw1
        rw [if_pos hw1]
        rcases hwr.lt_or_gt with h3 | h3
        · rw [if_pos ((hLw w hw).2.2.2 h3)]
          exact hΨ.isReglued.apply_of_nonpos (.inl s) _
            (h1 ▸ (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h3 h2) two_pos).le)
        · rw [if_neg ((hLw w hw).2.2.1 h3).not_gt]
          exact hΨ.isReglued.apply_of_pos (.inl s) _ (h1 ▸ div_pos (mul_pos h3 h2) two_pos)
  have hcases (z : Z) (hz : t z < 0) :
      (∃ a y, a < 0 ∧ y ∉ range (fun p => u (p, 0)) ∧ i (a, y) = z) ∨
        ∃ s w, w.im < 0 ∧ (fold w).re = 0 ∧ r (s, w) = z := by
    refine (h.exists_eq hu.injective z).imp ?_ ?_
    · rintro ⟨a, y, hy, rfl⟩
      exact ⟨a, y, (h.time_left _ (h.source_left.superset (hi hy))).symm.trans_lt hz, hy, rfl⟩
    · rintro ⟨s, w, hw, h1, rfl⟩
      exact ⟨s, w, im_neg_of_im_fold_neg (h.time_right hu.injective s hw ▸ hz), h1, rfl⟩
  have htime (z : Z) (hz : t z < 0) : t' (D z) = τ (t z) := by
    rcases hcases z hz with ⟨a, y, ha, hy, rfl⟩ | ⟨s, w, hw, -, rfl⟩
    · rw [hDi a hy, h'.time_left _ (h'.source_left.superset (hi' hy)),
        h.time_left _ (h.source_left.superset (hi hy))]
    · rw [hDr s hw, h'.time_right hv.injective s (hL0 hw), (hLw w hw).1,
        h.time_right hu.injective s (hne hw)]
  -- it is a local diffeomorphism and preserves orientation
  have hτl (a : ℝ) (ha : a < 0) : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ τ a := by
    refine isLocalDiffeomorphAt_of_hasFDerivAt_bijective ((eventually_lt_nhds ha).mono
      fun b hb => (hτd b hb).1) ((hτd a ha).1.differentiableAt (by simp)).hasDerivAt.hasFDerivAt
        ⟨fun b c e => mul_right_cancel₀ (hτd a ha).2.ne' e, fun b => ⟨b / deriv τ a, ?_⟩⟩
    exact div_mul_cancel₀ b (hτd a ha).2.ne'
  have hmid : IsClosed (range fun p : S ⊕ S => u (p, 0)) :=
    (isCompact_range (hu.continuous.comp (by fun_prop))).isClosed
  have hDi' {a : ℝ} {y : Y} (hy : y ∉ range fun p => u (p, 0)) :
      ∀ᶠ q in 𝓝 (a, y), D (i q) = (i' ∘ Prod.map τ Ψ) q := by
    filter_upwards [(continuous_snd.tendsto (a, y)).eventually (hmid.isOpen_compl.mem_nhds hy)]
      with q hq using hDi q.1 hq
  have hloc (z : Z) (hz : t z < 0) :
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D z := by
    rcases hcases z hz with ⟨a, y, ha, hy, rfl⟩ | ⟨s, w, hw, -, rfl⟩
    · exact isLocalDiffeomorphAt_of_eventually_comp_eq
        (h.isJoin.isLocalDiffeomorphAt_left _ (hi hy))
        (((hτl a ha).prodMap (hΨ.isLocalDiffeomorphAt y hy)).comp _ _
          (h'.isJoin.isLocalDiffeomorphAt_left _ (hi' hy))) (hDi' hy)
    · refine isLocalDiffeomorphAt_of_eventually_comp_eq
        (h.isJoin.isLocalDiffeomorphAt_right (s, w) (hne hw))
        ((((Diffeomorph.refl (𝓡 2) S ∞).isLocalDiffeomorph s).prodMap (hLw w hw).2.1).comp _ _
          (h'.isJoin.isLocalDiffeomorphAt_right _ (hL0 hw))) ?_
      filter_upwards [(isOpen_lt (Complex.continuous_im.comp continuous_snd)
        continuous_const).mem_nhds (show (s, w).2.im < 0 from hw)] with q hq using hDr q.1 hq
  have hsep {a : ℝ} {y : Y} (hy : y ∉ range fun p => u (p, 0)) {s : S} {w : ℂ} (hw : w.im < 0)
      (h0 : (fold w).re = 0) : D (i (a, y)) ≠ D (r (s, w)) := fun e => by
    rw [hDi a hy, hDr s hw] at e
    refine h'.re_fold_ne_zero hΦ' ((hΨ.isReglued.apply_mem_iff y).not.2 hy) (hL0 hw) e ?_
    rw [(hLw w hw).1]
    exact h0
  have hinj : InjOn D {z | t z < 0} := by
    intro z hz z' hz' e
    rcases hcases z hz with ⟨a, y, ha, hy, rfl⟩ | ⟨s, w, hw, hw0, rfl⟩ <;>
      rcases hcases z' hz' with ⟨a', y', ha', hy', rfl⟩ | ⟨s', w', hw', hw0', rfl⟩
    · rw [hDi a hy, hDi a' hy'] at e
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (h'.isJoin.injOn_left (hi' hy) (hi' hy') e)
      rw [hτ.injOn ha ha' h1, Ψ.injective h2]
    · exact absurd e (hsep hy hw' hw0')
    · exact absurd e.symm (hsep hy' hw hw0)
    · rw [hDr s hw, hDr s' hw'] at e
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (h'.isJoin.injOn_right (hL0 hw) (hL0 hw') e)
      rw [show s = s' from h1, hL.injOn hw hw' h2]
  have himD : D '' {z | t z < 0} = {z | 0 < t' z} := by
    ext z'
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact him.subset ⟨t z, hz, rfl⟩ |>.trans_eq (htime z hz).symm
    · intro hz
      rcases h'.exists_eq hv.injective z' with ⟨b, y', hy, rfl⟩ | ⟨s, w', hw, -, rfl⟩
      · obtain ⟨y, rfl⟩ := Ψ.surjective y'
        have hy' := (hΨ.isReglued.apply_mem_iff y).not.1 hy
        obtain ⟨a, ha, rfl⟩ := him.superset
          (hz.trans_eq (h'.time_left _ (h'.source_left.superset (hi' hy'))))
        exact ⟨i (a, y), (h.time_left _ (h.source_left.superset (hi hy'))).trans_lt ha, hDi a hy'⟩
      · obtain ⟨w, hw', rfl⟩ := hL.surjOn
          (im_pos_of_im_fold_pos (hz.trans_eq (h'.time_right hv.injective s hw)))
        exact ⟨r (s, w), (h.time_right hu.injective s (hne hw')).trans_lt (im_fold_neg hw'),
          hDr s hw'⟩
  have hor {a : ℝ} (ha : a < 0) {y : Y} (hy : y ∉ range fun p => u (p, 0)) :
      oZ.PreservesAt oZ' D (i (a, y)) := by
    have h1 := hΨ.isLocalDiffeomorphAt y hy
    have h2 : realLine.PreservesAt realLine τ a :=
      Orientation.preservesAt_real_of_deriv_pos rfl rfl (hτd a ha).2
    have h3 := (hτl a ha).mdifferentiableAt (by simp)
    have h4 := (h'.preservesAt_left (τ a, Ψ y) (h'.source_left.superset (hi' hy))).comp
      (f := Prod.map τ Ψ) (x := (a, y))
      (h2.prodMap (hΨ.preservesAt y hy) h3 (h1.mdifferentiableAt (by simp)))
      ((h'.isJoin.isLocalDiffeomorphAt_left _ (hi' hy)).mdifferentiableAt (by simp))
      (h3.prodMap (h1.mdifferentiableAt (by simp)))
    exact Manifold.Orientation.PreservesAt.of_comp_right (j := i) (w := (a, y))
      (h.preservesAt_left _ (h.source_left.superset (hi hy)))
      (h4.congr_of_eventuallyEq (Filter.EventuallyEq.symm (hDi' hy)))
      ((hloc _ ((h.time_left _ (h.source_left.superset (hi hy))).trans_lt ha)).mdifferentiableAt
        (by simp)) ((h.isJoin.isLocalDiffeomorphAt_left _ (hi hy)).mdifferentiableAt (by simp))
  have hor' (z : Z) (hz : t z < 0) : oZ.PreservesAt oZ' D z := by
    rcases hcases z hz with ⟨a, y, ha, hy, rfl⟩ | ⟨s, w, hw, -, rfl⟩
    · exact hor ha hy
    have h1 : IsPreconnected ((fun w => r (s, w)) '' {w | w.im < 0}) :=
      (convex_halfSpace_im_lt 0).isPreconnected.image _ (r.continuousOn.comp (by fun_prop)
        fun w hw => h.source_right.superset (hne hw))
    have h2 {w : ℂ} (hw : w.im < 0) : t (r (s, w)) < 0 :=
      (h.time_right hu.injective s (hne hw)).trans_lt (im_fold_neg hw)
    have h3 : (⟨2, -2⟩ : ℂ).im < 0 := neg_lt_zero.2 two_pos
    refine Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) h1
      ?_ ⟨⟨2, -2⟩, h3, rfl⟩ ?_ ⟨w, hw, rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact hloc _ (h2 hw)
    · rcases hcases _ (h2 h3) with ⟨a, y, ha, hy, e⟩ | ⟨s', w', hw', h0, e⟩
      · beta_reduce
        rw [← e]
        exact hor ha hy
      · have h4 := congrArg Prod.snd (h.isJoin.injOn_right (hne hw') (hne h3) e)
        rw [show w' = ⟨2, -2⟩ from h4, re_fold, Complex.normSq_mk] at h0
        norm_num at h0
  clear_value D
  rcases isEmpty_or_nonempty Z with hZ | hZ
  · have hZ' : IsEmpty Z' := ⟨fun z => hZ.false (r (r'.symm z))⟩
    exact ⟨(Homeomorph.empty : Z ≃ₜ Z').toOpenPartialHomeomorph, Set.ext isEmptyElim,
      Set.ext isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, fun a y => hZ.elim (i (a, y))⟩
  obtain ⟨E, hE, hE', rfl, hE1, hE2⟩ := Manifold.exists_openPartialHomeomorph_of_injOn
    (isOpen_lt h.continuous_time continuous_const) hinj hloc
  exact ⟨E, hE, hE'.trans himD, hE1, hE2, fun z hz => ⟨hor' z (hE.subset hz),
    htime z (hE.subset hz)⟩, fun a y _ hy => hDi a hy⟩

end FurtherProofs.InstantonKnot.Join
