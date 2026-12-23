/-
Homeomorphisms of the sphere fixing a disc.
-/
import Canon.Lemmas.Bordism.StereographicMotion
import Canon.Lemmas.Bordism.StereographicRotation

/-!
# The Alexander trick for the sphere with one hole, and twists of three holes

A homeomorphism of the sphere fixing the disc of radius `1/2` about `0` pointwise is joined to
the identity by a path of orientation-preserving homeomorphisms fixing that disc: turned over,
it is a homeomorphism of the plane which is the identity outside the disc of radius `2`, and this
shrinks to the identity.

## Main results

* `FurtherTheory.SphereDisc.exists_path_of_eq_on_disc`.
* `FurtherTheory.SphereDisc.halfTwistMap_disc`, `secondHalfTwist_disc`: the two half twists of
  the pair of pants with holes about `0`, `2`, `4`, on the discs.
-/

open scoped Manifold ContDiff Topology unitInterval
open Metric Set Filter BordismB BordismB.StereoSphere

noncomputable section

namespace FurtherTheory.SphereDisc

/-- A homeomorphism of the one-point compactification fixing infinity restricts to the plane. -/
theorem exists_restrict (G : OnePoint ℂ ≃ₜ OnePoint ℂ) (hG : G OnePoint.infty = OnePoint.infty) :
    ∃ g : ℂ ≃ₜ ℂ, ∀ z : ℂ, G z = g z := by
  have hne : ∀ (G : OnePoint ℂ ≃ₜ OnePoint ℂ), G OnePoint.infty = OnePoint.infty →
      ∀ z : ℂ, ∃ w : ℂ, G z = w := fun G hG z => by
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1
      (fun e => OnePoint.coe_ne_infty z (G.injective (e.trans hG.symm)))
    exact ⟨w, hw.symm⟩
  choose f hf using hne G hG
  choose f' hf' using hne G.symm (G.symm_apply_eq.2 hG.symm)
  have hc : ∀ (G : OnePoint ℂ ≃ₜ OnePoint ℂ) (f : ℂ → ℂ), (∀ z : ℂ, G z = f z) → Continuous f :=
    fun G f hf => OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff.2
      ((G.continuous.comp OnePoint.continuous_coe).congr fun z => hf z)
  exact ⟨{
    toFun := f
    invFun := f'
    left_inv := fun z => OnePoint.coe_injective ((hf' (f z)).symm.trans (by rw [← hf]; simp))
    right_inv := fun z => OnePoint.coe_injective ((hf (f' z)).symm.trans (by rw [← hf']; simp))
    continuous_toFun := hc G f hf
    continuous_invFun := hc G.symm f' hf' }, hf⟩

/-- A homeomorphism of the plane which is the identity outside the disc of radius `2` is the end
of a family of such homeomorphisms which starts at the identity. -/
theorem exists_shrink (g : ℂ ≃ₜ ℂ) (hg : ∀ z, 2 ≤ ‖z‖ → g z = z) :
    ∃ F : I → ℂ ≃ₜ ℂ, Continuous (fun p : I × ℂ => F p.1 p.2) ∧ (∀ z, F 0 z = z) ∧
      (∀ z, F 1 z = g z) ∧ ∀ t z, 2 ≤ ‖z‖ → F t z = z := by
  classical
  let F : I → ℂ ≃ₜ ℂ := fun t => if ht : (t : ℝ) = 0 then Homeomorph.refl ℂ else
    (Homeomorph.smulOfNeZero (t : ℝ)⁻¹ (inv_ne_zero ht)).trans
      (g.trans (Homeomorph.smulOfNeZero (t : ℝ) ht))
  have hF : ∀ t z, F t z =
      z + (t : ℝ) • (g ((t : ℝ)⁻¹ • z) - (t : ℝ)⁻¹ • z) := fun t z => by
    by_cases ht : (t : ℝ) = 0
    · simp only [F, dif_pos ht]
      simp [ht]
    · simp only [F, dif_neg ht, Homeomorph.trans_apply, Homeomorph.smulOfNeZero_apply]
      rw [smul_sub, smul_smul, mul_inv_cancel₀ ht, one_smul]
      abel
  refine ⟨F, ?_, fun z => by simp [hF], fun z => by simp [hF], fun t z hz => ?_⟩
  · obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ y : ℂ, ‖g y - y‖ ≤ M := by
      obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn
        (g.continuous.sub continuous_id).continuousOn
      refine ⟨max M 0, fun y => ?_⟩
      rcases le_or_gt ‖y‖ 2 with h | h
      · exact (hM y (mem_closedBall_zero_iff.2 h)).trans (le_max_left _ _)
      · rw [hg y h.le, sub_self, norm_zero]; exact le_max_right _ _
    simp_rw [hF]
    refine continuous_snd.add (continuous_iff_continuousAt.2 fun ⟨t₀, x₀⟩ => ?_)
    rcases eq_or_ne (t₀ : ℝ) 0 with ht | ht
    · show Tendsto (fun p : I × ℂ => (p.1 : ℝ) •
        (g ((p.1 : ℝ)⁻¹ • p.2) - (p.1 : ℝ)⁻¹ • p.2)) (𝓝 (t₀, x₀))
        (𝓝 ((t₀ : ℝ) • (g ((t₀ : ℝ)⁻¹ • x₀) - (t₀ : ℝ)⁻¹ • x₀)))
      rw [ht, zero_smul]
      refine Tendsto.zero_smul_isBoundedUnder_le ?_ (isBoundedUnder_of ⟨M, fun p => hM _⟩)
      exact (continuous_subtype_val.comp continuous_fst).tendsto' _ _ ht
    · have h1 : ContinuousAt (fun p : I × ℂ => (p.1 : ℝ)) (t₀, x₀) :=
        (continuous_subtype_val.comp continuous_fst).continuousAt
      have h2 := (h1.inv₀ ht).smul (continuousAt_snd (p := (t₀, x₀)))
      exact h1.smul ((g.continuous.continuousAt.comp h2).sub h2)
  · rw [hF]
    by_cases ht : (t : ℝ) = 0
    · simp [ht]
    · have h : 2 ≤ ‖(t : ℝ)⁻¹ • z‖ := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg t.2.1]
        calc (2 : ℝ) ≤ 1 * ‖z‖ := by rwa [one_mul]
          _ ≤ (t : ℝ)⁻¹ * ‖z‖ := by
              gcongr
              exact (one_le_inv₀ (lt_of_le_of_ne t.2.1 (Ne.symm ht))).2 t.2.2
      rw [hg _ h]
      simp

/-- A family of homeomorphisms of the plane fixing the outside of a disc gives a continuous
family of homeomorphisms of the sphere. -/
theorem continuous_sphereMap {F : I → ℂ ≃ₜ ℂ} (hF : Continuous fun p : I × ℂ => F p.1 p.2)
    {R : ℝ} (hR : ∀ t z, R ≤ ‖z‖ → F t z = z) :
    Continuous fun p : I × (ClosedOrientedManifold.sphere 2).carrier => sphereMap (F p.1) p.2 := by
  have hG : Continuous fun p : I × OnePoint ℂ => (F p.1).onePointCongr p.2 := by
    refine continuous_iff_continuousAt.2 fun ⟨s, x⟩ => ?_
    induction x using OnePoint.rec with
    | infty =>
      refine continuous_snd.continuousAt.congr ?_
      have hN := (OnePoint.isOpen_compl_image_coe.2 ⟨isClosed_closedBall,
        isCompact_closedBall (0 : ℂ) R⟩).mem_nhds OnePoint.infty_notMem_image_coe
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds hN] with ⟨s', y⟩ hp
      induction y using OnePoint.rec with
      | infty => rfl
      | coe z =>
        have hz : R ≤ ‖z‖ := le_of_not_ge fun h =>
          hp ⟨z, mem_closedBall_zero_iff.2 h, rfl⟩
        simp [hR s' z hz]
    | coe z =>
      have hopen : Topology.IsOpenEmbedding (Prod.map id (↑) : I × ℂ → I × OnePoint ℂ) :=
        Topology.IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
      exact (hopen.continuousAt_iff (x := (s, z))).1
        ((OnePoint.continuous_coe.comp hF).continuousAt.congr
          (Eventually.of_forall fun p => by simp))
  exact model.continuous.comp
    (hG.comp (continuous_fst.prodMk (model.symm.continuous.comp continuous_snd)))

/-- **The Alexander trick for the sphere with one hole.**  A homeomorphism of the sphere which
fixes the disc of radius `1/2` about `0` pointwise is joined to the identity by a path of
orientation-preserving homeomorphisms with the same property. -/
theorem exists_path_of_eq_on_disc
    (h : (ClosedOrientedManifold.sphere 2).carrier ≃ₜ (ClosedOrientedManifold.sphere 2).carrier)
    (hd : ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → h (model (z : OnePoint ℂ)) = model (z : OnePoint ℂ)) :
    ∃ H : C(I × (ClosedOrientedManifold.sphere 2).carrier,
        (ClosedOrientedManifold.sphere 2).carrier),
      (∀ x, H (0, x) = x) ∧ (∀ x, H (1, x) = h x) ∧ ∀ t, ∃ k :
        (ClosedOrientedManifold.sphere 2).carrier ≃ₜ (ClosedOrientedManifold.sphere 2).carrier,
        (∀ x, H (t, x) = k x) ∧
        (ClosedOrientedManifold.sphere 2).orientation.HomeomorphPreserves
          (ClosedOrientedManifold.sphere 2).orientation k ∧
        ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → k (model (z : OnePoint ℂ)) = model (z : OnePoint ℂ) := by
  obtain ⟨J, hJ, hJi, hpre⟩ : ∃ J : (ClosedOrientedManifold.sphere 2).carrier ≃ₜ
      (ClosedOrientedManifold.sphere 2).carrier,
      (∀ {z : ℂ}, z ≠ 0 → J (model (z : OnePoint ℂ)) = model ((z⁻¹ : ℂ) : OnePoint ℂ)) ∧
      J (model OnePoint.infty) = model ((0 : ℂ) : OnePoint ℂ) ∧
      (ClosedOrientedManifold.sphere 2).orientation.HomeomorphPreserves
        (ClosedOrientedManifold.sphere 2).orientation J :=
    ⟨_, fun hz => invert_model hz, invert_model_infty, preserves_invert⟩
  have hinv : ∀ z : ℂ, z ≠ 0 → J.symm (model (z : OnePoint ℂ)) =
      model ((z⁻¹ : ℂ) : OnePoint ℂ) := fun z hz => by
    rw [Homeomorph.symm_apply_eq, hJ (inv_ne_zero hz), inv_inv]
  have hinv0 : J.symm (model ((0 : ℂ) : OnePoint ℂ)) = model OnePoint.infty := by
    rw [Homeomorph.symm_apply_eq, hJi]
  let G : OnePoint ℂ ≃ₜ OnePoint ℂ :=
    (model.trans (J.trans (h.trans J.symm))).trans model.symm
  have hG : ∀ y, model (G y) = J.symm (h (J (model y))) := fun y => by simp [G]
  have hG' : G OnePoint.infty = OnePoint.infty := by
    refine model.injective ?_
    rw [hG, hJi, hd 0 (by simp), hinv0]
  obtain ⟨g, hg⟩ := exists_restrict G hG'
  have hgfix : ∀ z, 2 ≤ ‖z‖ → g z = z := fun z hz => by
    have hz0 : z ≠ 0 := fun e => by simp [e] at hz; linarith
    refine OnePoint.coe_injective (model.injective ?_)
    rw [← hg, hG, hJ hz0, hd, hinv _ (inv_ne_zero hz0), inv_inv]
    rw [norm_inv, one_div]
    gcongr
  obtain ⟨F, hFc, hF0, hF1, hFR⟩ := exists_shrink g hgfix
  refine ⟨⟨fun p => J (sphereMap (F p.1) (J.symm p.2)),
      J.continuous.comp ((continuous_sphereMap hFc hFR).comp
        (continuous_fst.prodMk (J.symm.continuous.comp continuous_snd)))⟩,
    fun x => ?_, fun x => ?_, fun t => ⟨J.symm.trans ((sphereMap (F t)).trans J),
      fun x => rfl, ?_, fun z hz => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := J.surjective x
    obtain ⟨y, rfl⟩ := model.surjective x
    show J (sphereMap (F 0) (J.symm (J (model y)))) = _
    rw [Homeomorph.symm_apply_apply]
    induction y using OnePoint.rec with
    | infty => rw [sphereMap_infty]
    | coe z => rw [sphereMap_model, hF0]
  · obtain ⟨x, rfl⟩ := J.surjective x
    obtain ⟨y, rfl⟩ := model.surjective x
    show J (sphereMap (F 1) (J.symm (J (model y)))) = _
    rw [Homeomorph.symm_apply_apply]
    induction y using OnePoint.rec with
    | infty => rw [sphereMap_infty, hJi, hd 0 (by simp)]
    | coe z => rw [sphereMap_model, hF1, ← hg, hG, Homeomorph.apply_symm_apply]
  · exact (hpre.symm_of_isInteriorPoint fun _ _ =>
      BoundarylessManifold.isInteriorPoint).trans_of_isInteriorPoint
      ((preserves_sphereMap hFc hF0 hFR t).trans_of_isInteriorPoint hpre
        fun _ _ => BoundarylessManifold.isInteriorPoint)
      fun _ _ => BoundarylessManifold.isInteriorPoint
  · show J (sphereMap (F t) (J.symm (model (z : OnePoint ℂ)))) = _
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [hinv0, sphereMap_infty, hJi]
    · rw [hinv z hz0, sphereMap_model, hFR, hJ (inv_ne_zero hz0), inv_inv]
      rw [norm_inv, le_inv_comm₀ two_pos (norm_pos_iff.2 hz0)]
      linarith

/-! ### The half twists of the pair of pants -/

open Surface.Planar (halfTwist halfTwist_left halfTwist_right halfTwist_outer turn)

/-- The half twist of the holes at `2` and `4` of the pair of pants. -/
def secondHalfTwist :
    (ClosedOrientedManifold.sphere 2).carrier ≃ₜ (ClosedOrientedManifold.sphere 2).carrier :=
  ((turnMap 4 (-Real.pi) (1 / 2) (3 / 5)).trans (turnMap 2 (-Real.pi) (1 / 2) (3 / 5))).trans
    (turnMap 3 Real.pi (8 / 5) 2)

/-- In the plane it is the half twist about `3`. -/
theorem secondHalfTwist_model (z : ℂ) :
    secondHalfTwist (model (z : OnePoint ℂ)) = model (3 + halfTwist (z - 3) : ℂ) := by
  have e : ∀ (a a' : ℂ) (θ r s : ℝ) (w : ℂ), a' = a + 3 →
      turn a' θ r s (3 + w) = 3 + turn a θ r s w := fun a a' θ r s w ha => by
    subst ha
    simp only [turn, show 3 + w - (a + 3) = w - a by ring]
    ring
  simp only [secondHalfTwist, turnMap, Homeomorph.trans_apply, sphereMap_model]
  change model (turn 3 _ _ _ (turn 2 _ _ _ (turn 4 _ _ _ z)) : ℂ) = _
  obtain ⟨w, rfl⟩ : ∃ w, z = 3 + w := ⟨z - 3, by ring⟩
  rw [e 1 4 _ _ _ _ (by norm_num), e (-1) 2 _ _ _ _ (by norm_num), e 0 3 _ _ _ _ (by norm_num),
    add_sub_cancel_left]
  rfl

/-- The first half twist exchanges the first two discs of the pair of pants, parameter by
parameter, and fixes the third. -/
theorem halfTwistMap_disc (i : Fin 3) (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) :
    halfTwistMap (model ((2 * (i : ℕ) + z / 2 : ℂ) : OnePoint ℂ)) =
      model ((2 * ((_root_.Equiv.swap (0 : Fin 3) 1 i : Fin 3) : ℕ) + z / 2 : ℂ) : OnePoint ℂ) := by
  have hz' : ‖z‖ ≤ 1 := by simpa using hz
  rw [halfTwistMap_model]
  congr 2
  fin_cases i
  · rw [halfTwist_left (by simp; linarith)]
    simp
    ring
  · rw [halfTwist_right (by
      norm_num
      rw [show (2 : ℂ) + z / 2 - 1 - 1 = z / 2 by ring]
      simp
      linarith)]
    simp
    ring
  · rw [halfTwist_outer (by
      have h := norm_sub_norm_le (3 : ℂ) (-(z / 2))
      rw [norm_neg, sub_neg_eq_add] at h
      norm_num at h ⊢
      rw [show (4 : ℂ) + z / 2 - 1 = 3 + z / 2 by ring]
      linarith)]
    simp [_root_.Equiv.swap_apply_of_ne_of_ne]

/-- The half twist of the holes at `2` and `4` preserves orientation. -/
theorem preserves_secondHalfTwist :
    (ClosedOrientedManifold.sphere 2).orientation.HomeomorphPreserves
      (ClosedOrientedManifold.sphere 2).orientation secondHalfTwist :=
  ((preserves_turnMap _ _ _ _ (by norm_num)).trans_of_isInteriorPoint
    (preserves_turnMap _ _ _ _ (by norm_num))
      fun _ _ => BoundarylessManifold.isInteriorPoint).trans_of_isInteriorPoint
    (preserves_turnMap _ _ _ _ (by norm_num)) fun _ _ => BoundarylessManifold.isInteriorPoint

/-- The second half twist exchanges the last two discs of the pair of pants, parameter by
parameter, and fixes the first. -/
theorem secondHalfTwist_disc (i : Fin 3) (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) :
    secondHalfTwist (model ((2 * (i : ℕ) + z / 2 : ℂ) : OnePoint ℂ)) =
      model ((2 * ((_root_.Equiv.swap (1 : Fin 3) 2 i : Fin 3) : ℕ) + z / 2 : ℂ) : OnePoint ℂ) := by
  have hz' : ‖z‖ ≤ 1 := by simpa using hz
  rw [secondHalfTwist_model]
  congr 2
  fin_cases i
  · rw [halfTwist_outer (by
      have h := norm_sub_norm_le (-3 : ℂ) (-(z / 2))
      rw [norm_neg, norm_neg, sub_neg_eq_add] at h
      norm_num at h ⊢
      rw [show z / 2 - 3 = -3 + z / 2 by ring]
      linarith)]
    simp [_root_.Equiv.swap_apply_of_ne_of_ne]
  · rw [halfTwist_left (by
      norm_num
      rw [show (2 : ℂ) + z / 2 - 3 + 1 = z / 2 by ring]
      simp
      linarith)]
    simp
    ring
  · rw [halfTwist_right (by
      norm_num
      rw [show (4 : ℂ) + z / 2 - 3 - 1 = z / 2 by ring]
      simp
      linarith)]
    simp
    ring

end FurtherTheory.SphereDisc
