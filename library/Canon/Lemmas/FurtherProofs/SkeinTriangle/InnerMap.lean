/-
The lines in three space of the matrices of the three changes of a crossing.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.MoveLevel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Straighten
import Canon.Lemmas.FurtherProofs.SkeinTriangle.Axis
import Canon.Lemmas.FurtherProofs.SkeinTriangle.CutPlane

/-!
# The lines over the interior of the ball

The points of each level of the projective plane go to the lines whose matrix has the direction of
the diagonal at the time of the level.  First the point goes to the level of this direction, with
the same coordinates in the solid tori; then the parts of the squared length are changed so that the
diagonal of the matrix has the direction of the level.

## Main definitions

* `FurtherProofs.SkeinTriangle.IsArcMap`: a map of the levels which keeps the arcs.

## Main results

* `FurtherProofs.SkeinTriangle.IsClock.exists_isInnerMap`: the lines over the interior.
-/

open Kirby (ProjectivePlane)
open FurtherProofs.InstantonKnot (direction norm_mul_direction contMDiffAt_direction
  direction_real_mul)
open FurtherProofs.InstantonKnot.Circuit
open scoped ContDiff Manifold Topology ComplexConjugate
open Set

noncomputable section

namespace FurtherProofs.SkeinTriangle

/-- A map of the levels which keeps the arcs, and the levels near their ends. -/
structure IsArcMap (G : Circle → Circle) : Prop where
  contMDiffOn : ContMDiffOn (𝓡 1) (𝓡 1) ∞ G {-1}ᶜ
  mem_arc_iff {z : Circle} (k : Fin 3) : z ≠ -1 → (G z ∈ arc k ↔ z ∈ arc k)
  eventually_eq (j : Fin 3) : ∀ᶠ z in 𝓝 (root j), G z = z

variable {τ : Fin 3 → ℝ} {c : PartialDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ℝ Circle ∞}

/-- The level with the direction of the diagonal at the time of a level. -/
def levelMap (τ : Fin 3 → ℝ) (c : PartialDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ℝ Circle ∞) (z : Circle) :
    Circle :=
  (direction (tripleAxis τ (c.symm z)))⁻¹

theorem IsClock.isArcMap (hc : IsClock τ c) (h₁ : τ 2 + 1 ≤ τ 1) (h₀ : τ 1 + 1 ≤ τ 0) :
    IsArcMap (levelMap τ c) where
  contMDiffOn z hz := by
    rw [← hc.target_eq] at hz
    have h1 := (contDiff_tripleAxis h₁ h₀).contMDiff.contMDiffAt.comp z
      (c.contMDiffOn_invFun.contMDiffAt (c.open_target.mem_nhds hz))
    exact ((contMDiffAt_direction (tripleAxis_ne_zero _ _)).comp z h1).inv.contMDiffWithinAt
  mem_arc_iff {z} k hz := by
    rw [levelMap, ← hc.mem_arc_iff]
    exact (congrArg (· ∈ arc k) (c.right_inv (hc.target_eq.superset hz))).to_iff
  eventually_eq j := by
    obtain ⟨i, hi⟩ : ∃ i, i + 2 + j = 0 := ⟨1 - j, by decide +revert⟩
    have h1 : c (τ i + 1 / 2) = root j := by
      rw [(hc.eventually_eq i).self_of_nhds, tripleAxis_half h₁ h₀, inv_eq_iff_mul_eq_one]
      rw [show (root (i + 2) : ℂ) / 2 = (1 / 2 : ℝ) * root (i + 2) by push_cast; ring,
        direction_real_mul (by norm_num), ← root_add, hi]
      exact Subtype.ext (by simp [coe_root])
    have hj : root j ∈ c.target := h1 ▸ c.map_source (hc.source_eq.superset (mem_univ _))
    have h2 : c.symm (root j) = τ i + 1 / 2 := by
      rw [← h1]
      exact c.left_inv (hc.source_eq.superset (mem_univ _))
    have h3 := (c.contMDiffOn_invFun.contMDiffAt (c.open_target.mem_nhds hj)).continuousAt
    have h4 := hc.eventually_eq i
    rw [← h2] at h4
    filter_upwards [h3.eventually h4, c.open_target.mem_nhds hj] with z hz hz'
    exact hz.symm.trans (c.right_inv hz')

namespace IsArcMap

variable {G : Circle → Circle} (hG : IsArcMap G) {p : ProjectivePlane} {k : Fin 3}
include hG

/-- In the solid tori only the level changes. -/
theorem chart_moveLevel (hp : angle p ≠ -1) (hk : p ∈ (chart k).source) :
    moveLevel (G (angle p)) p ∈ (chart k).source ∧
      chart k (moveLevel (G (angle p)) p) = (G (angle p), tube k p) := by
  have h1 := (chart k).map_source hk
  rw [chart_apply, chart_target] at h1
  replace h1 := h1.imp_right (hG.mem_arc_iff k hp).2
  have h2 := moveLevel_eq_back hk h1
  refine ⟨?_, ?_⟩
  · rw [chart_source] at hk ⊢
    refine ⟨share_monomial_eq_zero_iff.not.2 hk.1, share_monomial_eq_zero_iff.not.2 hk.2.1,
      ?_⟩
    rw [h2, imbalance_back h1]
    have := total_pos h1
    exact neg_ne_zero.2 (mul_ne_zero (Complex.ofReal_ne_zero.2 (by positivity))
      (Circle.coe_ne_zero _))
  · rw [chart_apply, h2, angle_back h1, tube_back h1]

/-- Near the vertices nothing moves. -/
theorem eventually_moveLevel_eq (hp : imbalance p ≠ 0) (hk : ∀ k, p ∉ (chart k).source) :
    ∀ᶠ q in 𝓝 p, moveLevel (G (angle q)) q = q := by
  obtain ⟨j, hj⟩ := exists_angle_eq_root hp hk
  have h1 := hG.eventually_eq j
  rw [← hj] at h1
  filter_upwards [(contMDiffAt_angle hp).continuousAt.eventually h1,
    (continuous_imbalance.isOpen_preimage _ isOpen_compl_singleton).mem_nhds hp] with q hq hq'
  rw [hq, moveLevel_angle hq']

/-- On the new level the point is in the same solid tori. -/
theorem moveLevel_mem_source_iff (hp : p ∈ cutPlane) :
    moveLevel (G (angle p)) p ∈ (chart k).source ↔ p ∈ (chart k).source := by
  refine ⟨fun h => ?_, fun h => (hG.chart_moveLevel hp.2 h).1⟩
  rw [chart_source] at h ⊢
  exact ⟨share_monomial_eq_zero_iff.not.1 h.1, share_monomial_eq_zero_iff.not.1 h.2.1, hp.1⟩

theorem contMDiffAt_moveLevel (hp : p ∈ cutPlane) :
    ContMDiffAt (𝓡 4) (𝓡 4) ∞ (fun q => moveLevel (G (angle q)) q) p := by
  by_cases h : ∃ k, p ∈ (chart k).source
  · obtain ⟨k, hk⟩ := h
    obtain ⟨h0, h1⟩ := hG.chart_moveLevel hp.2 hk
    have h2 := (chart_source k).subset hk
    have h3 := contMDiffAt_snd.comp p (contMDiffAt_chart h2.2.2 h2.1 h2.2.1)
    have h4 := ((hG.contMDiffOn.contMDiffAt (isOpen_compl_singleton.mem_nhds hp.2)).comp p
      (contMDiffAt_angle hp.1)).prodMk h3
    have h5 := (chart k).contMDiffOn_invFun.contMDiffAt ((chart k).open_target.mem_nhds
      (h1 ▸ (chart k).map_source h0))
    refine (h5.comp p h4).congr_of_eventuallyEq ?_
    filter_upwards [(chart k).open_source.mem_nhds hk, (contMDiffAt_angle hp.1).continuousAt
      (isOpen_compl_singleton.mem_nhds hp.2)] with q hq hq'
    obtain ⟨h6, h7⟩ := hG.chart_moveLevel hq' hq
    exact ((chart k).left_inv h6).symm.trans (congrArg _ h7)
  · push Not at h
    exact contMDiffAt_id.congr_of_eventuallyEq (hG.eventually_moveLevel_eq hp.1 h)

/-- The new level, and the distance to the lines. -/
theorem angle_moveLevel (hp : p ∈ cutPlane) : imbalance (moveLevel (G (angle p)) p) ≠ 0 ∧
    angle (moveLevel (G (angle p)) p) = G (angle p) ∧
      ‖(tube 0 (moveLevel (G (angle p)) p)).2‖ = ‖(tube 0 p).2‖ := by
  by_cases h : ∃ k, p ∈ (chart k).source
  · obtain ⟨k, hk⟩ := h
    obtain ⟨h0, h1⟩ := hG.chart_moveLevel hp.2 hk
    rw [chart_apply] at h1
    refine ⟨((chart_source k).subset h0).2.2, congrArg Prod.fst h1, ?_⟩
    have h2 := congrArg (fun q : Circle × Circle × ℂ => ‖q.2.2‖) h1
    simpa only [norm_tube] using h2
  · push Not at h
    obtain ⟨j, hj⟩ := exists_angle_eq_root hp.1 h
    rw [hj, (hG.eventually_eq j).self_of_nhds, ← hj, moveLevel_angle hp.1]
    exact ⟨hp.1, rfl, rfl⟩

/-- On each level the map is injective. -/
theorem eq_of_moveLevel_eq {p' : ProjectivePlane} (hp : p ∈ cutPlane) (hp' : p' ∈ cutPlane)
    (h : angle p = angle p') (h' : moveLevel (G (angle p)) p = moveLevel (G (angle p')) p') :
    p = p' := by
  by_cases hk : ∃ k, p ∈ (chart k).source
  · obtain ⟨k, hk⟩ := hk
    have hk' : p' ∈ (chart k).source := by
      rwa [← hG.moveLevel_mem_source_iff hp', ← h', hG.moveLevel_mem_source_iff hp]
    have h1 := (hG.chart_moveLevel hp.2 hk).2
    rw [h', (hG.chart_moveLevel hp'.2 hk').2] at h1
    refine (chart k).injOn hk hk' ?_
    rw [chart_apply, chart_apply]
    exact Prod.ext h (congrArg Prod.snd h1).symm
  · push Not at hk
    have hk' (k) : p' ∉ (chart k).source := by
      rw [← hG.moveLevel_mem_source_iff hp', ← h', hG.moveLevel_mem_source_iff hp]
      exact hk k
    rwa [(hG.eventually_moveLevel_eq hp.1 hk).self_of_nhds,
      (hG.eventually_moveLevel_eq hp'.1 hk').self_of_nhds] at h'

/-- On each level the map is surjective. -/
theorem exists_moveLevel_eq {z : Circle} (hz : z ≠ -1) (hp : imbalance p ≠ 0) (h : G z = angle p) :
    ∃ q ∈ cutPlane, angle q = z ∧ moveLevel (G (angle q)) q = p := by
  by_cases hk : ∃ k, p ∈ (chart k).source
  · obtain ⟨k, hk⟩ := hk
    have h1 := (chart k).map_source hk
    rw [chart_apply, chart_target, ← h] at h1
    have h2 : (z, tube k p) ∈ (chart k).target := by
      rw [chart_target]
      exact h1.imp_right (hG.mem_arc_iff k hz).1
    have h3 := (chart k).map_target h2
    have h4 := (chart_apply k _).symm.trans ((chart k).right_inv h2)
    have h5 := congrArg Prod.fst h4
    have h6 := hG.chart_moveLevel (h5.trans_ne hz) h3
    refine ⟨(chart k).symm (z, tube k p), ⟨((chart_source k).subset h3).2.2, h5.trans_ne hz⟩, h5,
      (chart k).injOn h6.1 hk ?_⟩
    rw [chart_apply k p, ← h]
    exact h6.2.trans (congrArg₂ Prod.mk (congrArg G h5) (congrArg Prod.snd h4))
  · push Not at hk
    obtain ⟨j, hj⟩ := exists_angle_eq_root hp hk
    obtain ⟨i, rfl⟩ : ∃ i, z = root i := exists_eq_root fun k hk =>
      root_notMem_arc j k (by rwa [← hj, ← h, hG.mem_arc_iff k hz])
    rw [(hG.eventually_eq i).self_of_nhds] at h
    refine ⟨p, ⟨hp, h.symm.trans_ne hz⟩, h.symm, ?_⟩
    rw [← h, (hG.eventually_eq i).self_of_nhds, h, moveLevel_angle hp]

/-- On each level the map is an immersion. -/
theorem eq_zero_of_mfderiv_moveLevel {v : TangentSpace (𝓡 4) p} (hp : p ∈ cutPlane)
    (h : mfderiv (𝓡 4) (𝓡 1) angle p v = 0)
    (h' : mfderiv (𝓡 4) (𝓡 4) (fun q => moveLevel (G (angle q)) q) p v = 0) : v = 0 := by
  by_cases hk : ∃ k, p ∈ (chart k).source
  · obtain ⟨k, hk⟩ := hk
    have h0 := (chart_source k).subset (hG.chart_moveLevel hp.2 hk).1
    have h1 := ((contMDiffAt_snd.comp _ (contMDiffAt_chart h0.2.2 h0.1 h0.2.1)).mdifferentiableAt
      (by simp)).hasMFDerivAt
    have h2 := HasMFDerivAt.comp (f := fun q => moveLevel (G (angle q)) q) p h1
      ((hG.contMDiffAt_moveLevel hp).mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 := ((contMDiffAt_angle hp.1).mdifferentiableAt (by simp)).hasMFDerivAt.prodMk h2
    have h4 := h3.congr_of_eventuallyEq (f₁ := chart k) (by
      filter_upwards [(chart k).open_source.mem_nhds hk, (contMDiffAt_angle hp.1).continuousAt
        (isOpen_compl_singleton.mem_nhds hp.2)] with q hq hq'
      have h5 := (hG.chart_moveLevel hq' hq).2
      rw [chart_apply] at h5 ⊢
      exact congrArg (Prod.mk (angle q)) (congrArg Prod.snd h5).symm)
    refine (((chart k).isLocalDiffeomorphAt _ _ _ hk).mfderivToContinuousLinearEquiv
      (by simp)).injective (Eq.trans ?_ (map_zero _).symm)
    refine (congrArg (fun L : TangentSpace (𝓡 4) p →L[ℝ] _ => L v) h4.mfderiv).trans ?_
    exact Prod.ext h ((congrArg (mfderiv (𝓡 4) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Prod.snd ∘ fun q =>
      (angle q, tube k q)) (moveLevel (G (angle p)) p)) h').trans (map_zero _))
  · push Not at hk
    have h1 := (hasMFDerivAt_id (I := 𝓡 4) p).congr_of_eventuallyEq
      (hG.eventually_moveLevel_eq hp.1 hk)
    rw [h1.mfderiv] at h'
    exact h'

end IsArcMap

/-- The exchange of two coordinates. -/
theorem share_swap (k : Fin 3) (p : ProjectivePlane) :
    share k (monomial (Equiv.swap 1 2) (fun _ => 0) p) = share (Equiv.swap 1 2 k) p := by
  have h : ∑ l, share (Equiv.swap 1 2 l) p = 1 :=
    (Equiv.sum_comp _ fun l => share l p).trans (sum_share p)
  simp [share_monomial, h]

/-- The diagonal of the matrix of the point after the exchange. -/
theorem coneMap_swap_straighten (p : ProjectivePlane) :
    (coneMap (1, monomial (Equiv.swap 1 2) (fun _ => 0) (straighten p))).1 =
      (‖imbalance p‖ / ∑ l, (2 - share l p) * share l p : ℝ) * ((angle p)⁻¹ : Circle) := by
  have h1 : (coneMap (1, monomial (Equiv.swap 1 2) (fun _ => 0) (straighten p))).1 =
      conj (∑ k, (share k (straighten p) : ℂ) * root k) := by
    simp only [coneMap, one_smul, share_swap, map_sum, map_mul, Complex.conj_ofReal]
    rw [← Equiv.sum_comp (Equiv.swap 1 2)]
    simp only [Equiv.swap_apply_self]
    refine Finset.sum_congr rfl fun k _ => congrArg (_ * ·) ?_
    have h2 : Equiv.swap 1 2 k + k = 0 := by decide +revert
    have h3 : root (Equiv.swap 1 2 k) * root k = 1 := by
      rw [← root_add, h2]
      exact Subtype.ext (by simp [coe_root])
    rw [← Circle.coe_inv_eq_conj, eq_inv_iff_mul_eq_one.2 h3]
  rw [h1, sum_share_straighten, ← coe_angle, map_div₀, map_mul, Complex.conj_ofReal,
    Complex.conj_ofReal, Circle.coe_inv_eq_conj]
  push_cast
  ring

/-- **The lines over the interior of the ball.** -/
theorem IsClock.exists_isInnerMap (hc : IsClock τ c) (h₁ : τ 2 + 1 ≤ τ 1) (h₀ : τ 1 + 1 ≤ τ 0) :
    ∃ m, IsInnerMap τ c m := by
  have hG := hc.isArcMap h₁ h₀
  set G := levelMap τ c with hG'
  let K (p : ProjectivePlane) : ProjectivePlane :=
    monomial (Equiv.swap 1 2) (fun _ => 0) (straighten p)
  have hK : ContMDiff (𝓡 4) (𝓡 4) ∞ K :=
    (monomialDiffeomorph (Equiv.swap 1 2) fun _ => 0).contMDiff.comp contMDiff_straighten
  have hKi : Function.Injective K :=
    (monomialDiffeomorph (Equiv.swap 1 2) fun _ => 0).injective.comp injective_straighten
  have hKs : Function.Surjective K :=
    (monomialDiffeomorph (Equiv.swap 1 2) fun _ => 0).surjective.comp surjective_straighten
  have hN (p : ProjectivePlane) := one_pos.trans_le (one_le_sum_straighten p)
  refine ⟨fun p => K (moveLevel (G (angle p)) p), ⟨fun p hp =>
    (hK.contMDiffAt.comp p (hG.contMDiffAt_moveLevel hp)).contMDiffWithinAt, fun {p} _ => ?_,
    fun {p} hp => ?_, fun p hp p' hp' h => ?_, fun {p} v hp h h' => ?_, fun {t s q} hs h => ?_,
    fun {p p'} k hp hp' h h' => ?_, fun {p} hp => ?_, fun {p p'} hp hp' h h1 h2 => ?_⟩⟩
  · exact ⟨_, (congrArg (monomial _ _) monomial_monomial).trans monomial_monomial⟩
  · obtain ⟨h1, h2, -⟩ := hG.angle_moveLevel hp
    show ∃ s : ℝ, 0 < s ∧ (coneMap (1, K (moveLevel (G (angle p)) p))).1 = _
    generalize moveLevel (G (angle p)) p = y at h1 h2 ⊢
    have h3 := norm_pos_iff.2 (tripleAxis_ne_zero τ (c.symm (angle p)))
    have h4 := norm_mul_direction (tripleAxis τ (c.symm (angle p)))
    refine ⟨_, div_pos (div_pos (norm_pos_iff.2 h1) (hN y)) h3, ?_⟩
    rw [coneMap_swap_straighten, h2, hG', levelMap, inv_inv,
      eq_div_of_mul_eq (Complex.ofReal_ne_zero.2 h3.ne') ((mul_comm _ _).trans h4)]
    push_cast
    ring
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact hG.eq_of_moveLevel_eq hp hp' h1 (hKi h2)
  · have h1 := HasMFDerivAt.comp (f := fun q => moveLevel (G (angle q)) q) p
      (contMDiff_straighten.mdifferentiableAt (by simp)).hasMFDerivAt
      ((hG.contMDiffAt_moveLevel hp).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 := HasMFDerivAt.comp p (((monomialDiffeomorph (Equiv.swap 1 2) fun _ =>
      0).contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt) h1
    refine hG.eq_zero_of_mfderiv_moveLevel hp h (eq_zero_of_mfderiv_straighten ?_)
    refine ((monomialDiffeomorph (Equiv.swap 1 2) fun _ => 0).mfderivToContinuousLinearEquiv
      (by simp) _).injective (Eq.trans ?_ (map_zero _).symm)
    exact (congrArg (fun L : TangentSpace (𝓡 4) p →L[ℝ] _ => L v) h2.mfderiv).symm.trans h'
  · obtain ⟨y, rfl⟩ := hKs q
    rw [coneMap_swap_straighten] at h
    have h1 : imbalance y ≠ 0 := fun h0 => by
      rw [h0, norm_zero, zero_div, Complex.ofReal_zero, zero_mul, eq_comm] at h
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 hs.ne') (tripleAxis_ne_zero τ t) h
    have h2 : c t ∈ c.target := c.map_source (hc.source_eq.superset (mem_univ _))
    have h3 : G (c t) = angle y := by
      rw [hG', levelMap, inv_eq_iff_eq_inv,
        ← direction_real_mul (div_pos (norm_pos_iff.2 h1) (hN y)) (angle y)⁻¹, h]
      refine (congrArg (fun t => direction (tripleAxis τ t)) (c.left_inv (hc.source_eq.superset
        (mem_univ _)))).trans ?_
      conv_rhs => rw [← norm_mul_direction (tripleAxis τ t), ← mul_assoc, ← Complex.ofReal_mul]
      exact (direction_real_mul (mul_pos hs (norm_pos_iff.2 (tripleAxis_ne_zero τ t))) _).symm
    rw [hc.target_eq] at h2
    obtain ⟨p, hp, h4, h5⟩ := hG.exists_moveLevel_eq h2 h1 h3
    exact ⟨p, hp, h4, congrArg K h5⟩
  · obtain ⟨h1, h2, h3⟩ := hG.angle_moveLevel hp
    obtain ⟨h1', h2', h3'⟩ := hG.angle_moveLevel hp'
    show share k (K (moveLevel (G (angle p)) p)) = share k (K (moveLevel (G (angle p')) p'))
    generalize moveLevel (G (angle p)) p = y at h1 h2 h3 ⊢
    generalize moveLevel (G (angle p')) p' = y' at h1' h2' h3' ⊢
    have h4 (j : Fin 3) : share j y = share j y' := by
      rw [← part_angle j 0 h1, ← part_angle j 0 h1', h2, h2', h]
      simp only [part, total, gap, h3, h3', h']
    simp only [K, share_swap, share_straighten, h4]
  · obtain ⟨h1, -, h3⟩ := hG.angle_moveLevel hp
    show ‖(coneMap (1, K (moveLevel (G (angle p)) p))).1‖ * ‖(tube 0 p).2‖ ≤ 1
    rw [← h3]
    generalize moveLevel (G (angle p)) p = y at h1 ⊢
    have h4 := norm_pos_iff.2 h1
    have h5 : √(share 0 y * share 1 y * share 2 y) ≤ 1 := Real.sqrt_le_one.2 (mul_le_one₀
      (mul_le_one₀ (share_le_one 0 y) (share_nonneg 1 y) (share_le_one 1 y)) (share_nonneg 2 y)
        (share_le_one 2 y))
    rw [coneMap_swap_straighten, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (div_pos h4 (hN y)).le, norm_tube, div_mul_div_comm, mul_comm,
      mul_div_mul_right _ _ h4.ne', div_le_one (hN y)]
    exact h5.trans (one_le_sum_straighten y)
  · have h3 {p : ProjectivePlane} (h : c.symm (angle p) ∉ Ioo (τ 2) (τ 0 + 1)) :
        G (angle p) = -1 := by
      rw [hG', levelMap, tripleAxis_of_notMem h₁ h₀ h]
      have h4 := norm_mul_direction (-1)
      rw [norm_neg, norm_one, Complex.ofReal_one, one_mul] at h4
      exact inv_eq_of_mul_eq_one_left (Subtype.ext (by simp [h4]))
    have h4 {p : ProjectivePlane} (hp : p ∈ cutPlane) (h : G (angle p) = -1) :
        p ∈ (chart 0).source := by
      have h5 : angle p ∈ arc 0 := by
        rw [← hG.mem_arc_iff 0 hp.2, h]
        show ((-1 : ℂ) * conj (root 0 : ℂ)).re < -1 / 2
        norm_num [coe_root]
      rw [chart_source]
      exact ⟨(share_ne_zero_of_angle_mem hp.1 h5).1, (share_ne_zero_of_angle_mem hp.1 h5).2, hp.1⟩
    obtain ⟨h5, h6⟩ := hG.chart_moveLevel hp.2 (h4 hp (h3 h1))
    obtain ⟨h7, h8⟩ := hG.chart_moveLevel hp'.2 (h4 hp' (h3 h2))
    refine congrArg K ((chart 0).injOn h5 h7 ?_)
    rw [h6, h8, h3 h1, h3 h2, h]

end FurtherProofs.SkeinTriangle
