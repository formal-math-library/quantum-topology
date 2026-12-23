import Canon.Knot.Complement
import Canon.Knot.ConwayMutation
import Canon.Lemmas.Khovanov.Mutation.Mutant
import Canon.Lemmas.Khovanov.Mutation.TurnedPairSides
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Turned pairs are Conway mutations

A turned pair `Knot.TurnedPair L L'` consists of two links of `ℝ³` which agree outside a vertical
cylinder and differ inside by a half turn about an axis, the links meeting a neighbourhood of the
wall of the cylinder in four radial segments. The cylinder is not a ball, but the links stay at a
bounded height, so that a long ellipsoid takes its place.

## Main results

* `Published3.Links.TurnedPair.exists_isMutationAlong`: the second link of a turned pair is the
  mutation of the first one in an ellipsoid, about the same axis.
* `Published3.Links.TurnedPair.isMutant_iff`: mutants in the 3-sphere are the images of
  turned pairs, up to isotopy.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Metric Knot Diagram

noncomputable section

namespace Published3.Links.TurnedPair

variable {n : ℕ} {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- Near a parameter of a point of the wall the distance from the vertical axis takes all values
near `1`. -/
theorem map_norm_vertProj {ρ : ℝ} (hρ : 0 < ρ)
    (hwall : ∀ x, |‖vertProj x‖ - 1| ≤ ρ →
      (x ∈ L.carrier ↔ ∃ k, x = ‖vertProj x‖ • wallPoint k))
    {i : Fin n} {s : ℝ} (hs : ‖vertProj (L i s)‖ = 1) :
    map (fun t => ‖vertProj (L i t)‖) (𝓝 s) = 𝓝 1 := by
  obtain ⟨k, hk⟩ := exists_eq_wallPoint_of_norm_eq_one hρ.le hwall hs
  have hne : vertProj (L i s) ≠ 0 := fun h => by simp [h] at hs
  have hc : ContDiffAt ℝ ∞ (fun t => ‖vertProj (L i t)‖) s :=
    (vertProjL.contDiff.contDiffAt.comp s (L.contDiff i).contDiffAt).norm ℝ hne
  have hd := hc.hasStrictDerivAt (by simp)
  have h0 : deriv (fun t => ‖vertProj (L i t)‖) s ≠ 0 := fun h0 => by
    have h1 := ((hd.hasDerivAt.smul_const (wallPoint k)).congr_of_eventuallyEq
      (eventually_eq_radial hρ hwall hk)).deriv
    exact L.deriv_ne_zero i s (by rw [h1, h0, zero_smul])
  rw [hd.map_nhds_eq h0, hs]

variable (P : Knot.TurnedPair L L')

/-- The velocities at corresponding points on the side `b` of the wall, the wall included. -/
theorem exists_deriv_eq {i j : Fin n} {s t : ℝ} (b : Bool)
    (hb : if b then ‖vertProj (L i s)‖ ≤ 1 else 1 ≤ ‖vertProj (L i s)‖)
    (h : L' j t = P.sideTurn b (L i s)) :
    ∃ c : ℝ, 0 < c ∧ deriv (L' j) t =
      (if b && P.insideReversed then -c else c) • P.sideTurn b (deriv (L i) s) := by
  -- off the wall
  have hoff : ∀ {u v : ℝ}, ‖vertProj (L i u)‖ ≠ 1 → b = decide (‖vertProj (L i u)‖ < 1) →
      L' j v = P.sideTurn b (L i u) → ∃ c : ℝ, 0 < c ∧ deriv (L' j) v =
        (if b && P.insideReversed then -c else c) • P.sideTurn b (deriv (L i) u) := by
    intro u v hu hbu huv
    refine P.exists_deriv_eq ?_ hu hbu
    rw [huv, hbu]
    exact (P.move_move _).symm
  by_cases h1 : ‖vertProj (L i s)‖ = 1
  swap
  · refine hoff h1 ?_ h
    cases b
    · exact (decide_eq_false (not_lt.2 hb)).symm
    · exact (decide_eq_true (lt_of_le_of_ne hb h1)).symm
  have h1' : ‖vertProj (L' j t)‖ = 1 := by rw [h, P.norm_vertProj_sideTurn, h1]
  obtain ⟨k, hk⟩ := exists_eq_wallPoint_of_norm_eq_one P.width_pos.le P.mem_wall h1
  obtain ⟨k', hk'⟩ := exists_eq_wallPoint_of_norm_eq_one P.width_pos.le P.mem_wall' h1'
  have hkk : wallPoint k' = P.sideTurn b (wallPoint k) := by rw [← hk', h, hk]
  obtain ⟨x, hx, hdx, -⟩ := exists_radial_crossing P.width_pos P.mem_wall hk
  obtain ⟨y, hy, hdy, -⟩ := exists_radial_crossing P.width_pos P.mem_wall' hk'
  let S := P.sideTurn b
  let σ : ℝ := if b && P.insideReversed then -1 else 1
  have hσ : ∀ c : ℝ, (if b && P.insideReversed then -c else c) = σ * c := fun c => by
    simp only [σ]; split_ifs <;> simp
  have hσσ : σ * σ = 1 := by simp only [σ]; split_ifs <;> simp
  have hS : S (wallPoint k) ≠ 0 := fun h0 => by
    have := norm_vertProj_wallPoint k
    rw [(map_eq_zero_iff _ S.injective).1 h0, show vertProj 0 = 0 from map_zero vertProjL,
      norm_zero] at this
    exact zero_ne_one this
  have key : 0 < σ * (y * x) := by
    refine lt_of_le_of_ne (not_lt.1 fun hneg => ?_)
      (mul_ne_zero (left_ne_zero_of_mul_eq_one hσσ) (mul_ne_zero hy hx)).symm
    have hg : Continuous fun q : ℝ × ℝ => σ * ⟪deriv (L' j) q.1, S (deriv (L i) q.2)⟫ :=
      continuous_const.mul ((((L'.contDiff j).continuous_deriv (by simp)).comp continuous_fst).inner
        (S.continuous.comp (((L.contDiff i).continuous_deriv (by simp)).comp continuous_snd)))
    have hg0 : σ * ⟪deriv (L' j) t, S (deriv (L i) s)⟫ < 0 := by
      rw [hdx, hdy, hkk, map_smul, real_inner_smul_left, real_inner_smul_right]
      have := real_inner_self_pos.2 hS
      nlinarith
    have hev := (hg.tendsto (t, s)).eventually_lt_const hg0
    rw [nhds_prod_eq] at hev
    obtain ⟨p, hp, q, hq, hpq⟩ := eventually_prod_iff.1 hev
    have hA : {r | ∃ v, p v ∧ L' j v = r • wallPoint k' ∧ ‖vertProj (L' j v)‖ = r} ∈ 𝓝 (1 : ℝ) := by
      rw [← map_norm_vertProj P.width_pos P.mem_wall' h1', mem_map]
      filter_upwards [hp, eventually_eq_radial P.width_pos P.mem_wall' hk'] with v hv hv'
      exact ⟨v, hv, hv', rfl⟩
    have hB : {r | ∃ u, q u ∧ L i u = r • wallPoint k ∧ ‖vertProj (L i u)‖ = r} ∈ 𝓝 (1 : ℝ) := by
      rw [← map_norm_vertProj P.width_pos P.mem_wall h1, mem_map]
      filter_upwards [hq, eventually_eq_radial P.width_pos P.mem_wall hk] with u hu hu'
      exact ⟨u, hu, hu', rfl⟩
    obtain ⟨r, ⟨⟨v, hv, hv', -⟩, u, hu, hu', hur⟩, hr, hbr⟩ :
        ∃ r, r ∈ {r | ∃ v, p v ∧ L' j v = r • wallPoint k' ∧ ‖vertProj (L' j v)‖ = r} ∩
          {r | ∃ u, q u ∧ L i u = r • wallPoint k ∧ ‖vertProj (L i u)‖ = r} ∧
          r ≠ 1 ∧ b = decide (r < 1) := by
      cases b
      · obtain ⟨r, hr, hr'⟩ := Filter.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds
          (inter_mem hA hB)) (self_mem_nhdsWithin : Ioi (1 : ℝ) ∈ 𝓝[>] 1))
        exact ⟨r, hr, (mem_Ioi.1 hr').ne', (decide_eq_false (mem_Ioi.1 hr').not_gt).symm⟩
      · obtain ⟨r, hr, hr'⟩ := Filter.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds
          (inter_mem hA hB)) (self_mem_nhdsWithin : Iio (1 : ℝ) ∈ 𝓝[<] 1))
        exact ⟨r, hr, (mem_Iio.1 hr').ne, (decide_eq_true (mem_Iio.1 hr')).symm⟩
    obtain ⟨c, hc, hd⟩ := hoff (u := u) (v := v) (hur ▸ hr) (hur ▸ hbr)
      (by rw [hv', hu', map_smul, hkk])
    have hlt := hpq hv hu
    simp only [hd, hσ] at hlt
    have hnn := real_inner_self_nonneg (x := S (deriv (L i) u))
    rw [real_inner_smul_left, mul_assoc, ← mul_assoc, ← mul_assoc, hσσ, one_mul] at hlt
    exact absurd hlt (not_lt.2 (mul_nonneg hc.le hnn))
  refine ⟨σ * (y / x), ?_, ?_⟩
  · have : σ * (y / x) = σ * (y * x) / x ^ 2 := by field_simp
    rw [this]
    positivity
  · rw [hσ, hdy, hdx, hkk, map_smul, smul_smul, ← mul_assoc, hσσ, one_mul, div_mul_cancel₀ _ hx]

/-- Space stretched vertically by the factor `K`. -/
def stretch (K : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 fun j => if j = 2 then K * x j else x j
      map_add' := fun x y => by
        ext j
        by_cases h : j = 2 <;> simp [h, mul_add]
      map_smul' := fun c x => by
        ext j
        by_cases h : j = 2 <;> simp [h, mul_left_comm] }

/-- The coordinates of a stretched point. -/
theorem stretch_apply (K : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    stretch K x j = if j = 2 then K * x j else x j :=
  rfl

/-- Stretching keeps the vertical projection. -/
theorem vertProj_stretch (K : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    vertProj (stretch K x) = vertProj x := by
  ext j
  fin_cases j <;> simp [vertProj, stretch_apply]

/-- Horizontal points are not moved. -/
theorem stretch_of_apply_two (K : ℝ) {x : EuclideanSpace ℝ (Fin 3)} (h : x 2 = 0) :
    stretch K x = x := by
  ext j
  fin_cases j <;> simp [stretch_apply, h]

/-- Stretching commutes with the half turns about the axes. -/
theorem stretch_axisTurn (K : ℝ) (a : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    stretch K (axisTurn a x) = axisTurn a (stretch K x) := by
  ext j
  simp only [stretch_apply, axisTurn_apply]
  split_ifs <;> simp

/-- Stretching by a factor that is not zero is injective. -/
theorem stretch_injective {K : ℝ} (hK : K ≠ 0) : Function.Injective (stretch K) := fun x y h => by
  ext j
  have hj := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z j) h
  simp only [stretch_apply] at hj
  split_ifs at hj with h2
  · exact mul_left_cancel₀ hK hj
  · exact hj

/-- The velocity of a component of a link of `ℝ³` is its derivative. -/
theorem velocity_eq_deriv (M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) (t : ℝ) :
    M.velocity i t = deriv (M i) t :=
  (congrArg (fun D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => D 1) mfderiv_eq_fderiv).trans
    fderiv_apply_one_eq_deriv

/-- **A turned pair is a mutation.** The second link of a turned pair is the official mutation of
the first one in the ellipsoid with half axes `1`, `1` and `K`, for a large number `K`, about the
same axis. -/
theorem exists_isMutationAlong : ∃ K : ℝ, K ≠ 0 ∧ L.IsMutationAlong L' (stretch K) P.axis := by
  obtain ⟨H, hH⟩ : ∃ H : ℝ, ∀ x ∈ L.carrier, |x 2| ≤ H := by
    obtain ⟨H, hH⟩ := L.isCompact_carrier.isBounded.exists_norm_le
    exact ⟨H, fun x hx => (Link.abs_apply_two_le_norm x).trans (hH x hx)⟩
  have hH0 : 0 ≤ H := by
    obtain ⟨i, s, -⟩ := exists_apply_eq_wallPoint P.width_pos.le P.mem_wall 0
    exact (abs_nonneg _).trans (hH (L i s) (mem_iUnion.2 ⟨i, mem_range_self s⟩))
  have hw := P.width_pos
  have hw1 := P.width_lt
  obtain ⟨m, hm⟩ : ∃ m, m = (1 - P.width / 2) ^ 2 - (1 - P.width) ^ 2 := ⟨_, rfl⟩
  have hm0 : 0 < m := by nlinarith
  have hm1 : m ≤ 1 := by nlinarith
  obtain ⟨K, hK⟩ : ∃ K, K = (H + 1) / m := ⟨_, rfl⟩
  have hK0 : 0 < K := hK ▸ by positivity
  have hsq : ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ ^ 2 = ‖vertProj x‖ ^ 2 + x 2 ^ 2 := fun x => by
    rw [Link.norm_sq_eq_horizSq_add, Link.norm_vertProj_sq]
  have hle : ∀ x : EuclideanSpace ℝ (Fin 3), ‖vertProj x‖ ≤ ‖x‖ := fun x => by
    have := hsq x
    exact abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (x 2)]) (norm_nonneg _) |>.2
  -- no points of the links lie far from the wall and near the ellipsoid or outside it
  have hfar : ∀ x : EuclideanSpace ℝ (Fin 3), 1 - P.width / 2 ≤ ‖x‖ →
      (stretch K x ∈ L.carrier ∨ stretch K x ∈ L'.carrier) → 1 - P.width ≤ ‖vertProj x‖ := by
    intro x hx hxL
    by_contra! hr
    have h2 : m ≤ |x 2| := by
      have h3 : m ≤ x 2 ^ 2 := by
        have := hsq x
        nlinarith [norm_nonneg (vertProj x)]
      refine abs_le_of_sq_le_sq' ?_ (abs_nonneg _) |>.2
      rw [sq_abs]
      nlinarith
    have h4 : H < |stretch K x 2| := by
      rw [stretch_apply, if_pos rfl, abs_mul, abs_of_pos hK0]
      calc H < H + 1 := lt_add_one H
        _ = K * m := by rw [hK, div_mul_cancel₀ _ hm0.ne']
        _ ≤ K * |x 2| := mul_le_mul_of_nonneg_left h2 hK0.le
    rcases hxL with h | h
    · exact absurd (hH _ h) (not_le.2 h4)
    · rw [P.mem_inside _ (by rw [vertProj_stretch]; linarith)] at h
      refine absurd (hH _ h) (not_le.2 (h4.trans_eq ?_))
      rw [axisTurn_apply]
      split_ifs <;> simp
  have hflat : ∀ x : EuclideanSpace ℝ (Fin 3), 1 - P.width / 2 ≤ ‖x‖ →
      ‖vertProj x‖ ≤ 1 + P.width → (stretch K x ∈ L.carrier ∨ stretch K x ∈ L'.carrier) →
      ‖vertProj x‖ = ‖x‖ ∧ ∃ k, x = ‖x‖ • wallPoint k := by
    intro x hx hx' hxL
    have hr := hfar x hx hxL
    obtain ⟨k, hk⟩ : ∃ k, stretch K x = ‖vertProj x‖ • wallPoint k := by
      have hn : |‖vertProj (stretch K x)‖ - 1| ≤ P.width := by
        rw [vertProj_stretch, abs_le]
        constructor <;> linarith
      rw [← vertProj_stretch K x]
      exact hxL.elim (P.mem_wall _ hn).1 (P.mem_wall' _ hn).1
    have h2 : x 2 = 0 := by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 2) hk
      simpa [stretch_apply, wallPoint, hK0.ne'] using this
    have hn : ‖vertProj x‖ = ‖x‖ := by
      have := hsq x
      rw [h2, zero_pow two_ne_zero, add_zero] at this
      exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this).symm
    rw [stretch_of_apply_two K h2, hn] at hk
    exact ⟨hn, k, hk⟩
  have hsurj : ∀ q, ∃ x, stretch K x = q := fun q =>
    ⟨WithLp.toLp 2 fun j => if j = 2 then K⁻¹ * q j else q j, by
      ext j
      rw [stretch_apply]
      split_ifs with h
      · simp [h, hK0.ne']
      · simp [h]⟩
  have hout : ∀ q ∉ stretch K '' ball 0 1, (q ∈ L.carrier ∨ q ∈ L'.carrier) →
      1 ≤ ‖vertProj q‖ := by
    intro q hq hqL
    obtain ⟨x, rfl⟩ := hsurj q
    have hx : 1 ≤ ‖x‖ := not_lt.1 fun h => hq ⟨x, mem_ball_zero_iff.2 h, rfl⟩
    rw [vertProj_stretch]
    by_contra! hr
    have := (hflat x (by linarith) (by linarith) hqL).1
    linarith
  refine ⟨K, hK0.ne', (stretch K).contMDiff, stretch_injective hK0.ne', fun x => ?_,
    ⟨P.width / 2, half_pos hw, fun x hx => ⟨fun h => ?_, ?_⟩⟩, fun q hq => ?_, fun x hx => ?_,
    fun i t j s he hq => ?_, if P.insideReversed then -1 else 1, fun x hx i t j s w hi hj hv => ?_⟩
  · rw [(stretch K).hasFDerivAt.hasMFDerivAt.mfderiv]
    exact stretch_injective hK0.ne'
  · have hx' := abs_lt.1 hx
    obtain ⟨k, hk⟩ := (hflat x (by linarith) ((hle x).trans (by linarith)) (.inl h)).2
    exact ⟨_, Link.range_wallPoint ▸ mem_range_self k, hk⟩
  · rintro ⟨p, hp, hxp⟩
    have hx' := abs_lt.1 hx
    rw [← Link.range_wallPoint] at hp
    obtain ⟨k, rfl⟩ := hp
    have h2 : x 2 = 0 := by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 2) hxp
      simpa [wallPoint] using this
    have hn : ‖vertProj x‖ = ‖x‖ := by
      have := hsq x
      rw [h2, zero_pow two_ne_zero, add_zero] at this
      exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this).symm
    rw [stretch_of_apply_two K h2]
    exact (P.mem_wall x (by rw [hn, abs_le]; constructor <;> linarith)).2 ⟨k, by rwa [hn]⟩
  · by_cases h : q ∈ L.carrier ∨ q ∈ L'.carrier
    · exact P.mem_outside q (hout q hq h)
    · exact iff_of_false (fun h' => h (.inr h')) fun h' => h (.inl h')
  · rw [Link.halfTurn_eq_axisTurn, stretch_axisTurn]
    have hr : ‖vertProj (stretch K x)‖ ≤ 1 := by
      rw [vertProj_stretch]
      exact (hle x).trans (mem_closedBall_zero_iff.1 hx)
    rcases hr.lt_or_eq with h | h
    · rw [P.mem_inside _ (by rwa [norm_vertProj_axisTurn]), axisTurn_axisTurn]
    · have h0 : |‖vertProj (stretch K x)‖ - 1| ≤ P.width := by
        rw [h, sub_self, abs_zero]
        exact hw.le
      rw [P.mem_wall _ h0, P.mem_wall' _ (by rwa [norm_vertProj_axisTurn]), norm_vertProj_axisTurn]
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨axisPerm P.axis k, by rw [← axisTurn_wallPoint, ← map_smul, ← hk, axisTurn_axisTurn]⟩
      · rintro ⟨k, hk⟩
        exact ⟨axisPerm P.axis k, by rw [← axisTurn_wallPoint, ← map_smul, ← hk]⟩
  · obtain ⟨c, hc, hd⟩ := exists_deriv_eq P (i := i) (j := j) (s := t) (t := s) false
      (hout _ hq (.inl (mem_iUnion.2 ⟨i, mem_range_self t⟩))) he
    refine ⟨c, hc, ?_⟩
    rw [velocity_eq_deriv, velocity_eq_deriv, hd]
    rfl
  · rw [Link.halfTurn_eq_axisTurn, stretch_axisTurn, ← hi] at hj
    have hr : ‖vertProj (L i t)‖ ≤ 1 := by
      rw [hi, vertProj_stretch]
      exact (hle x).trans (mem_closedBall_zero_iff.1 hx)
    obtain ⟨c, hc, hd⟩ := exists_deriv_eq P (i := i) (j := j) (s := t) (t := s) true hr hj
    refine ⟨c, hc, ?_⟩
    have hm : ∀ y v : EuclideanSpace ℝ (Fin 3),
        mfderiv (𝓡 3) (𝓡 3) (stretch K) y v = stretch K v := fun y v =>
      congrArg (fun D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => D v)
        (stretch K).hasFDerivAt.hasMFDerivAt.mfderiv
    have hw' : stretch K w = deriv (L i) t :=
      (hm x w).symm.trans (hv.trans (velocity_eq_deriv L i t))
    have hε : (if true && P.insideReversed then -c else c) =
        (((if P.insideReversed then -1 else 1 : ℤˣ) : ℤ) : ℝ) * c := by
      cases P.insideReversed <;> simp
    refine (velocity_eq_deriv L' j s).trans (hd.trans ?_)
    rw [hε, ← hw']
    refine congrArg _ (Eq.trans ?_ (hm _ _).symm)
    rw [Link.halfTurn_eq_axisTurn, stretch_axisTurn]
    rfl

/-- A mutation is carried to a mutation by an embedding of the ambient manifold. -/
theorem isMutationAlong_map {M M' : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M'] [T2Space M']
    {L L' : Link (𝓡 3) M n} {φ : EuclideanSpace ℝ (Fin 3) → M} {a : Fin 3}
    (h : L.IsMutationAlong L' φ a) {g : M → M'} (hg : ContMDiff (𝓡 3) (𝓡 3) ∞ g)
    (hinj : Function.Injective g) (hd : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) g x)) :
    (L.map g hg hinj hd).IsMutationAlong (L'.map g hg hinj hd) (g ∘ φ) a := by
  let D : M → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := fun y =>
    mfderiv (𝓡 3) (𝓡 3) g y
  have hφ : ∀ x v : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡 3) (𝓡 3) (g ∘ φ) x v =
      D (φ x) (mfderiv (𝓡 3) (𝓡 3) φ x v) := fun x v =>
    congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => T v)
      (mfderiv_comp x (hg.mdifferentiable (by simp) _) (h.contMDiff.mdifferentiable (by simp) x))
  have hv : ∀ (N : Link (𝓡 3) M n) (i : Fin n) (t : ℝ),
      (N.map g hg hinj hd).velocity i t = D (N i t) (N.velocity i t) := fun N i t =>
    congrArg (fun T : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => T 1)
      (mfderiv_comp t (hg.mdifferentiable (by simp) _)
        ((N.contMDiff i).mdifferentiable (by simp) t))
  obtain ⟨δ, hδ, hrad⟩ := h.radial
  obtain ⟨ε, hε⟩ := h.direction_inside
  refine ⟨hg.comp h.contMDiff, hinj.comp h.injective, fun x v v' hvv => ?_,
    ⟨δ, hδ, fun x hx => ?_⟩, fun q hq => ?_, fun x hx => ?_, fun i t j s he hq => ?_, ε,
    fun x hx i t j s w hi hj hw => ?_⟩
  · exact h.mfderiv_injective x (hd _ ((hφ x v).symm.trans (hvv.trans (hφ x v'))))
  · rw [Link.carrier_map, Function.comp_apply, hinj.mem_set_image]
    exact hrad x hx
  · rw [Link.carrier_map, Link.carrier_map]
    have hy : ∀ y, g y = q → y ∉ φ '' ball 0 1 := by
      rintro y rfl ⟨x, hx, rfl⟩
      exact hq ⟨x, hx, rfl⟩
    exact ⟨fun ⟨y, hy', e⟩ => ⟨y, (h.carrier_outside y (hy y e)).1 hy', e⟩,
      fun ⟨y, hy', e⟩ => ⟨y, (h.carrier_outside y (hy y e)).2 hy', e⟩⟩
  · rw [Link.carrier_map, Link.carrier_map, Function.comp_apply, Function.comp_apply,
      hinj.mem_set_image, hinj.mem_set_image]
    exact h.carrier_inside x hx
  · have he' : L' j s = L i t := hinj he
    obtain ⟨c, hc, hcv⟩ := h.direction_outside i t j s he'
      fun ⟨x, hx, e⟩ => hq ⟨x, hx, congrArg g e⟩
    refine ⟨c, hc, ?_⟩
    rw [hv, hv, hcv, he', map_smul]
  · have hi' : L i t = φ x := hinj hi
    have hj' : L' j s = φ (halfTurn a x) := hinj hj
    obtain ⟨c, hc, hcv⟩ := hε x hx i t j s w hi' hj' (hd (φ x) (by
      refine (hφ x w).symm.trans (hw.trans ((hv L i t).trans ?_))
      rw [hi']
      rfl))
    refine ⟨c, hc, (hv L' j s).trans ?_⟩
    rw [hcv, hj']
    exact ((D (φ (halfTurn a x))).map_smul _ _).trans (congrArg _ (hφ _ _).symm)

/-- **Mutants are turned pairs.** Two links of the 3-sphere are official mutants exactly when they
are isotopic to the images of the two links of a turned pair. -/
theorem isMutant_iff {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} :
    L.IsMutant L' ↔ ∃ M M' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
      L.IsotopicB M.toSphere ∧ L'.IsotopicB M'.toSphere ∧ Nonempty (Knot.TurnedPair M M') := by
  refine ⟨Link.IsMutant.exists_turnedPair, ?_⟩
  rintro ⟨M, M', h, h', ⟨P⟩⟩
  obtain ⟨K, -, hK⟩ := exists_isMutationAlong P
  exact ⟨M.toSphere, M'.toSphere, _, P.axis, h, isMutationAlong_map hK _ _ _, h'.symm⟩

end Published3.Links.TurnedPair
