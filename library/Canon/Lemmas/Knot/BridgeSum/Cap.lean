/-
Right-capped representatives of a knot on which the first coordinate has as few maxima as
possible, and the subadditivity of the bridge number.
-/
import Canon.Lemmas.Knot.BridgeSum
import Canon.Lemmas.Knot.BridgeSum.Coord
import Canon.Knot.ConnectedSum
import Canon.Lemmas.Knot.BridgeNumberValues
import Canon.Lemmas.Knot.BridgeNumberInvariance
import Canon.Lemmas.Knot.OneBridge.Family
import Canon.Lemmas.Knot.Translate
import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.Knot.SumUnique.Moebius

/-!
# Capped representatives with the fewest maxima, and subadditivity of the bridge number

Every knot in `ℝ³` is isotopic to a right-capped knot (a knot that agrees with the standard unit
circle on the half space `x > 0`, see `Knot.IsRightCapped`) on which the first coordinate is a
Morse function with exactly as many maxima as the bridge number of the knot.  Gluing two such
representatives along the plane `x = 0` gives a representative of the connected sum on which the
two outermost maxima have merged into one, hence the inequality
`b(K₁ # K₂) + 1 ≤ b(K₁) + b(K₂)`.

The capped representative is built from a representative with the fewest maxima of the first
coordinate by isotopies that do not change the number of these maxima:

* `Knot.BridgeSum.exists_isotopic_normal`: a shift of the parameter, a rotation about the first
  axis and a translation along it put a highest point of the knot at the parameter `0` and at a
  level `a < 1`, with the second coordinate increasing on a cap around that parameter;
* `Knot.BridgeSum.exists_isotopic_cos`: the first coordinate is pushed up, on lines parallel to
  the first axis, until it equals `cos t` on a cap `cos t ≥ b`;
* `Knot.BridgeSum.exists_isotopic_circle`: with the first coordinate fixed, the second and third
  coordinates are moved on a smaller cap to those of the unit circle with its standard parameter;
* `Knot.BridgeSum.exists_isotopic_isRightCapped_of_circle`: the projective map
  `Knot.BridgeSum.boost`, which preserves the unit circle and moves the level of the edge of the
  cap to a negative level, combined with the change of parameter `Knot.SumUnique.angle`, makes
  the cap contain the half circle `x > 0`.

## Main results

* `Knot.BridgeSum.exists_isotopic_isRightCapped_isCoordMorse`: the capped representative.
* `Knot.bridgeNumber_add_one_le_of_isConnectedSum`: if `K` is a connected sum of `K₁` and `K₂`,
  then `b(K) + 1 ≤ b(K₁) + b(K₂)`.
* `Knot.bridgeNumber_add_length_le_of_isIteratedConnectedSum`: if `K` is a connected sum of the
  knots `P₁, …, Pₘ`, then `b(K) + m ≤ b(P₁) + ⋯ + b(Pₘ) + 1`.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Knot

namespace BridgeSum

/-- Every knot is isotopic to a knot on which the first coordinate is a Morse function with as
many maxima as the bridge number. -/
theorem exists_isotopic_isCoordMorse
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB K' ∧ IsCoordMorse K' (bridgeNumber K) := by
  obtain ⟨K₁, h1, hM, hn⟩ := exists_isMorse_encard_eq_bridgeNumber K
  have hv : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  obtain ⟨K', h2, hM', hn'⟩ :=
    (exists_isotopic_direction_iff K (EuclideanSpace.single 0 1) hv (bridgeNumber K)).2
      ⟨K₁, h1, hM 0, hn⟩
  have e : (fun s => inner ℝ (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) (K' 0 s)) =
      fun s => K' 0 s 0 := by
    funext s
    simp [EuclideanSpace.inner_single_left]
  rw [e] at hM' hn'
  exact ⟨K', h2, hM', hn'⟩

/-- Every knot on which the first coordinate is a Morse function is isotopic to one with the same
number of maxima on which, moreover, the first coordinate is largest at the parameter `0` and the
second coordinate increases there. -/
theorem exists_isotopic_top
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) {N : ℕ∞}
    (hK : IsCoordMorse K N) :
    ∃ K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB K' ∧ IsCoordMorse K' N ∧ (∀ s, K' 0 s 0 ≤ K' 0 0 0) ∧
        0 < deriv (fun s => K' 0 s 1) 0 := by
  obtain ⟨t₀, -, hmax⟩ := K.exists_forall_coord_le 0 0
  -- the parameter is shifted so that the maximum is at `0`
  have hφ : ∀ _ : Fin 1, ContDiff ℝ ∞ fun t : ℝ => t + t₀ := fun _ =>
    contDiff_id.add contDiff_const
  have hφd : ∀ t, HasDerivAt (fun t : ℝ => t + t₀) 1 t := fun t => (hasDerivAt_id t).add_const t₀
  have hpos : ∀ (_ : Fin 1) (t : ℝ), 0 < deriv (fun t : ℝ => t + t₀) t := fun _ t => by
    rw [(hφd t).deriv]
    exact one_pos
  have hper : ∀ (_ : Fin 1) (t : ℝ), (t + 2 * Real.pi) + t₀ = (t + t₀) + 2 * Real.pi :=
    fun _ t => by ring
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K₁ = K.reparam (fun _ t => t + t₀) hφ hpos hper := ⟨_, rfl⟩
  have i1 : K.IsotopicB K₁ := hK₁ ▸ K.isotopic_reparam _ hφ hpos hper
  have hK₁' : ∀ t, K₁ 0 t = K 0 (t + t₀) := fun t => by rw [hK₁]; rfl
  have m1 : IsCoordMorse K₁ N := hK.of_comp id (fun t => t + t₀) id (fun _ => 1) Set.univ
    ((hφ 0).of_le (by norm_cast)) (hpos 0) (fun s => ⟨s - t₀, sub_add_cancel s t₀⟩)
    (fun _ => Set.mem_univ _) (fun m _ => hasDerivAt_id m) (fun _ _ => one_pos)
    (fun _ _ => differentiableAt_const _) (Set.injOn_id _) hK₁' (fun t => by rw [hK₁' t]; rfl)
  have hmax₁ : ∀ s, K₁ 0 s 0 ≤ K₁ 0 0 0 := fun s => by
    rw [hK₁' s, hK₁' 0, zero_add]
    exact hmax _
  have hd0 : deriv (fun s => K₁ 0 s 0) 0 = 0 :=
    IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall hmax₁)
  have hne := OneBridge.deriv_coord_ne_zero K₁ 0 hd0
  have hy : HasDerivAt (fun s => K₁ 0 s 1) (deriv (fun s => K₁ 0 s 1) 0) 0 :=
    (((K₁.contDiff_coord 0 1).differentiable (by simp)) 0).hasDerivAt
  have hz : HasDerivAt (fun s => K₁ 0 s 2) (deriv (fun s => K₁ 0 s 2) 0) 0 :=
    (((K₁.contDiff_coord 0 2).differentiable (by simp)) 0).hasDerivAt
  -- a rotation about the first axis makes the second coordinate increase at `0`
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, 0 < deriv (fun s => K₁ 0 s 1) 0 * Real.cos θ -
      deriv (fun s => K₁ 0 s 2) 0 * Real.sin θ := by
    rcases lt_trichotomy (deriv (fun s => K₁ 0 s 1) 0) 0 with hp | hp | hp
    · exact ⟨Real.pi, by rw [Real.cos_pi, Real.sin_pi]; linarith⟩
    · rcases lt_or_gt_of_ne (hne hp) with hq | hq
      · exact ⟨Real.pi / 2, by rw [Real.cos_pi_div_two, Real.sin_pi_div_two]; linarith⟩
      · exact ⟨-(Real.pi / 2), by
          rw [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]; linarith⟩
    · exact ⟨0, by rw [Real.cos_zero, Real.sin_zero]; linarith⟩
  have hK₂ : ∀ t, K₁.mapEquiv (rotX θ) 0 t = rotX θ (K₁ 0 t) := fun t => rfl
  have m2 : IsCoordMorse (K₁.mapEquiv (rotX θ)) N :=
    m1.of_comp (rotX θ) id id (fun _ => 1) Set.univ contDiff_id
      (fun t => by rw [deriv_id]; exact one_pos) Function.surjective_id (fun _ => Set.mem_univ _)
      (fun m _ => hasDerivAt_id m) (fun _ _ => one_pos) (fun _ _ => differentiableAt_const _)
      (rotX θ).injective.injOn hK₂ (fun t => rfl)
  refine ⟨K₁.mapEquiv (rotX θ), i1.trans (K₁.isotopic_mapEquiv_rotX θ), m2, fun s => hmax₁ s, ?_⟩
  have e : (fun s => K₁.mapEquiv (rotX θ) 0 s 1) =
      fun s => K₁ 0 s 1 * Real.cos θ - K₁ 0 s 2 * Real.sin θ := rfl
  have hd : HasDerivAt (fun s => K₁ 0 s 1 * Real.cos θ - K₁ 0 s 2 * Real.sin θ)
      (deriv (fun s => K₁ 0 s 1) 0 * Real.cos θ - deriv (fun s => K₁ 0 s 2) 0 * Real.sin θ) 0 :=
    (hy.mul_const _).sub (hz.mul_const _)
  rw [e, hd.deriv]
  exact hθ

/-- The shape of a knot near a non-degenerate top point.  If the first coordinate is largest at
the parameter `0` and the second coordinate increases there, then on a cap `cos t > a` the first
coordinate increases before `0` and decreases after `0`, the second coordinate increases, and for
every cap `cos t > b` inside it the points of the knot outside the cap that lie on the same line
parallel to the first axis as a point of the cap lie below that point. -/
theorem exists_cap_data
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) {N : ℕ∞}
    (hK : IsCoordMorse K N) (hmax : ∀ s, K 0 s 0 ≤ K 0 0 0)
    (hy0 : 0 < deriv (fun s => K 0 s 1) 0) :
    ∃ a : ℝ, 0 ≤ a ∧ a < 1 ∧
      (∀ t, a < Real.cos t → Real.sin t ≠ 0 →
        deriv (fun s => K 0 s 0) t * Real.sin t < 0) ∧
      (∀ t, a < Real.cos t → 0 < deriv (fun s => K 0 s 1) t) ∧
      ∀ b, a ≤ b → ∀ s t, b < Real.cos s → Real.cos t ≤ b → K 0 s 1 = K 0 t 1 →
        K 0 s 2 = K 0 t 2 → K 0 t 0 < K 0 s 0 := by
  have hπ := Real.pi_pos
  have hx2 : ContDiff ℝ 2 fun s => K 0 s 0 := (K.contDiff_coord 0 0).of_le (by norm_cast)
  have hy2 : ContDiff ℝ 2 fun s => K 0 s 1 := (K.contDiff_coord 0 1).of_le (by norm_cast)
  have hyd : Differentiable ℝ fun s => K 0 s 1 := hy2.differentiable (by norm_num)
  have hxp := K.periodic_coord 0 0
  have hyp := K.periodic_coord 0 1
  have hzp := K.periodic_coord 0 2
  have hxk : ∀ (t : ℝ) (k : ℤ), K 0 (t + k * (2 * Real.pi)) 0 = K 0 t 0 := fun t k =>
    (hxp.int_mul k) t
  have hyk : ∀ (t : ℝ) (k : ℤ), K 0 (t + k * (2 * Real.pi)) 1 = K 0 t 1 := fun t k =>
    (hyp.int_mul k) t
  have hzk : ∀ (t : ℝ) (k : ℤ), K 0 (t + k * (2 * Real.pi)) 2 = K 0 t 2 := fun t k =>
    (hzp.int_mul k) t
  -- the first coordinate rises before `0` and falls after `0`
  obtain ⟨hx0, hx0'⟩ := (NondegenerateCritical.isLocalMax_iff hx2 hK.1 0).1
    (Filter.Eventually.of_forall hmax)
  have hP2 : ∀ᶠ t in 𝓝 (0 : ℝ), Real.sin t ≠ 0 →
      deriv (fun s => K 0 s 0) t * Real.sin t < 0 := by
    have hslope := hasDerivAt_iff_tendsto_slope.1
      ((NondegenerateCritical.differentiable_deriv hx2) 0).hasDerivAt
    have hev := eventually_nhdsWithin_iff.1 (hslope.eventually (gt_mem_nhds hx0'))
    have hevπ : ∀ᶠ t in 𝓝 (0 : ℝ), dist t 0 < Real.pi := Metric.ball_mem_nhds 0 hπ
    filter_upwards [hev, hevπ] with t h1 h2 hsin
    rw [Real.dist_eq, sub_zero] at h2
    have ht0 : t ≠ 0 := fun h => hsin (by rw [h, Real.sin_zero])
    have h3 := h1 ht0
    rw [slope_def_field, hx0, sub_zero, sub_zero] at h3
    rcases lt_or_gt_of_ne ht0 with hneg | hpos
    · have hs : Real.sin t < 0 :=
        Real.sin_neg_of_neg_of_neg_pi_lt hneg (by linarith [(abs_lt.1 h2).1])
      have hd : 0 < deriv (fun s => K 0 s 0) t := by
        by_contra hle
        rw [not_lt] at hle
        exact absurd h3 (not_lt.2 (div_nonneg_of_nonpos hle hneg.le))
      exact mul_neg_of_pos_of_neg hd hs
    · have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi hpos (abs_lt.1 h2).2
      have hd : deriv (fun s => K 0 s 0) t < 0 := by
        by_contra hge
        rw [not_lt] at hge
        exact absurd h3 (not_lt.2 (div_nonneg hge hpos.le))
      exact mul_neg_of_neg_of_pos hd hs
  obtain ⟨a₂, ha₂0, ha₂1, h2⟩ := exists_cap_of_eventually (fun t k ht => by
    rw [Real.sin_add_int_mul_two_pi, ((OneBridge.periodic_deriv hxp).int_mul k) t]
    exact ht) hP2
  -- the second coordinate increases near `0`
  obtain ⟨a₄, ha₄0, ha₄1, h4⟩ := exists_cap_of_eventually
    (P := fun t => 0 < deriv (fun s => K 0 s 1) t) (fun t k ht => by
      rw [((OneBridge.periodic_deriv hyp).int_mul k) t]
      exact ht)
    ((NondegenerateCritical.continuous_deriv hy2).continuousAt.eventually (lt_mem_nhds hy0))
  -- away from the cap the knot stays away from the top point
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun t =>
      (K 0 t 1 - K 0 0 1) ^ 2 + (K 0 t 2 - K 0 0 2) ^ 2 + (K 0 0 0 - K 0 t 0) := ⟨_, rfl⟩
  have hGc : Continuous G := by
    rw [hG]
    exact ((((K.contDiff_coord 0 1).continuous.sub continuous_const).pow 2).add
      (((K.contDiff_coord 0 2).continuous.sub continuous_const).pow 2)).add
      (continuous_const.sub (K.contDiff_coord 0 0).continuous)
  have hGp : ∀ (t : ℝ) (k : ℤ), G (t + k * (2 * Real.pi)) = G t := by
    intro t k
    rw [hG]
    show (K 0 (t + k * (2 * Real.pi)) 1 - K 0 0 1) ^ 2 +
      (K 0 (t + k * (2 * Real.pi)) 2 - K 0 0 2) ^ 2 + (K 0 0 0 - K 0 (t + k * (2 * Real.pi)) 0) = _
    rw [hxk, hyk, hzk]
  have hCc : IsCompact (Icc 0 (2 * Real.pi) ∩ {t | Real.cos t ≤ a₄}) :=
    isCompact_Icc.inter_right (isClosed_le Real.continuous_cos continuous_const)
  have hCne : (Icc 0 (2 * Real.pi) ∩ {t | Real.cos t ≤ a₄}).Nonempty :=
    ⟨Real.pi, ⟨hπ.le, by linarith⟩, by
      show Real.cos Real.pi ≤ a₄
      rw [Real.cos_pi]
      linarith⟩
  have hGpos : ∀ t ∈ Icc 0 (2 * Real.pi) ∩ {t | Real.cos t ≤ a₄}, 0 < G t := by
    rintro t ⟨ht, htc⟩
    have htc' : Real.cos t ≤ a₄ := htc
    by_contra hle
    rw [not_lt, hG] at hle
    have h1 : 0 ≤ (K 0 t 1 - K 0 0 1) ^ 2 := sq_nonneg _
    have h2' : 0 ≤ (K 0 t 2 - K 0 0 2) ^ 2 := sq_nonneg _
    have h3 : 0 ≤ K 0 0 0 - K 0 t 0 := sub_nonneg.2 (hmax t)
    have e1 : (K 0 t 1 - K 0 0 1) ^ 2 = 0 := by linarith
    have e2 : (K 0 t 2 - K 0 0 2) ^ 2 = 0 := by linarith
    have e3 : K 0 0 0 - K 0 t 0 = 0 := by linarith
    obtain ⟨k, hk⟩ := OneBridge.injective_coord K (s := t) (t := 0) (by linarith)
      (sub_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 e1))
      (sub_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 e2))
    rw [sub_zero] at hk
    have ht0 : t ≠ 0 := by
      rintro rfl
      rw [Real.cos_zero] at htc'
      linarith
    have ht1 : t ≠ 2 * Real.pi := by
      rintro rfl
      rw [Real.cos_two_pi] at htc'
      linarith
    exact OneBridge.ne_int_mul_two_pi (lt_of_le_of_ne ht.1 (Ne.symm ht0))
      (lt_of_le_of_ne ht.2 ht1) k hk
  obtain ⟨t₁, ht₁, hmin⟩ := hCc.exists_isMinOn hCne hGc.continuousOn
  have hγ : 0 < G t₁ := hGpos t₁ ht₁
  have hG0 : G 0 = 0 := by
    rw [hG]
    simp
  obtain ⟨a₅, ha₅0, ha₅1, h5⟩ := exists_cap_of_eventually (P := fun t => G t < G t₁ / 2)
    (fun t k ht => by rw [hGp]; exact ht)
    (hGc.continuousAt.eventually (gt_mem_nhds (by rw [hG0]; linarith)))
  refine ⟨max a₂ (max a₄ a₅), le_max_of_le_left ha₂0, max_lt ha₂1 (max_lt ha₄1 ha₅1),
    fun t ht => h2 t (lt_of_le_of_lt (le_max_left _ _) ht),
    fun t ht => h4 t (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) ht),
    fun b hb s t hs ht hy hz => ?_⟩
  have hs₄ : a₄ < Real.cos s :=
    lt_of_le_of_lt (((le_max_left _ _).trans (le_max_right _ _)).trans hb) hs
  have hs₅ : a₅ < Real.cos s :=
    lt_of_le_of_lt (((le_max_right _ _).trans (le_max_right _ _)).trans hb) hs
  by_cases hct : Real.cos t ≤ a₄
  · obtain ⟨t₀, ht₀, k, rfl⟩ := OneBridge.exists_mem_Ico_add_int_mul 0 t
    rw [Real.cos_add_int_mul_two_pi] at hct
    rw [hyk] at hy
    rw [hzk] at hz
    rw [hxk]
    have hmem : t₀ ∈ Icc 0 (2 * Real.pi) ∩ {t | Real.cos t ≤ a₄} :=
      ⟨⟨ht₀.1, by linarith [ht₀.2]⟩, hct⟩
    have h6 : G t₁ ≤ G t₀ := isMinOn_iff.1 hmin t₀ hmem
    have h7 : G s < G t₁ / 2 := h5 s hs₅
    have e : G t₀ = G s + (K 0 s 0 - K 0 t₀ 0) := by
      rw [hG]
      show (K 0 t₀ 1 - K 0 0 1) ^ 2 + (K 0 t₀ 2 - K 0 0 2) ^ 2 + (K 0 0 0 - K 0 t₀ 0) =
        (K 0 s 1 - K 0 0 1) ^ 2 + (K 0 s 2 - K 0 0 2) ^ 2 + (K 0 0 0 - K 0 s 0) +
          (K 0 s 0 - K 0 t₀ 0)
      rw [hy, hz]
      ring
    linarith
  · rw [not_le] at hct
    obtain ⟨k, hk⟩ := cap_injective hyd hyp h4 hs₄ hct hy
    have e : s = t + k * (2 * Real.pi) := by linarith
    rw [e, Real.cos_add_int_mul_two_pi] at hs
    linarith

/-- Every knot on which the first coordinate is a Morse function is isotopic to one with the same
number of maxima which is in normal position near its top point: the first coordinate takes its
largest value `a < 1` at the parameter `0`, on a cap `cos t > a'` with `0 ≤ a' < a` it increases
before `0` and decreases after `0` while the second coordinate increases, and the points of the
knot outside the cap `cos t > a` that lie on the same line parallel to the first axis as a point
of this cap lie below that point. -/
theorem exists_isotopic_normal
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) {N : ℕ∞}
    (hK : IsCoordMorse K N) :
    ∃ (K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (a' a : ℝ),
      K.IsotopicB K' ∧ IsCoordMorse K' N ∧ 0 ≤ a' ∧ a' < a ∧ a < 1 ∧ K' 0 0 0 = a ∧
      (∀ t, K' 0 t 0 ≤ a) ∧
      (∀ t, a' < Real.cos t → Real.sin t ≠ 0 →
        deriv (fun s => K' 0 s 0) t * Real.sin t < 0) ∧
      (∀ t, a' < Real.cos t → 0 < deriv (fun s => K' 0 s 1) t) ∧
      ∀ s t, a < Real.cos s → Real.cos t ≤ a → K' 0 s 1 = K' 0 t 1 → K' 0 s 2 = K' 0 t 2 →
        K' 0 t 0 < K' 0 s 0 := by
  obtain ⟨K₂, i2, m2, hmax, hy0⟩ := exists_isotopic_top K hK
  obtain ⟨a', ha'0, ha'1, h2, h4, h5⟩ := exists_cap_data K₂ m2 hmax hy0
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (a' + 1) / 2 - K₂ 0 0 0 := ⟨_, rfl⟩
  obtain ⟨K₃, hK₃⟩ : ∃ K₃ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K₃ = K₂.translate (EuclideanSpace.single 0 c) := ⟨_, rfl⟩
  have e0 : ∀ t, K₃ 0 t 0 = K₂ 0 t 0 + c := fun t => by
    rw [hK₃]
    simp
  have e1 : ∀ t, K₃ 0 t 1 = K₂ 0 t 1 := fun t => by
    rw [hK₃]
    simp
  have e2 : ∀ t, K₃ 0 t 2 = K₂ 0 t 2 := fun t => by
    rw [hK₃]
    simp
  have m3 : IsCoordMorse K₃ N :=
    m2.of_comp (fun p => p + EuclideanSpace.single 0 c) id (fun m => m + c) (fun _ => 1) Set.univ
      contDiff_id (fun t => by rw [deriv_id]; exact one_pos) Function.surjective_id
      (fun _ => Set.mem_univ _) (fun m _ => (hasDerivAt_id m).add_const c) (fun _ _ => one_pos)
      (fun _ _ => differentiableAt_const _) (add_left_injective _).injOn
      (fun t => by rw [hK₃]; rfl) e0
  have ed0 : deriv (fun s => K₃ 0 s 0) = deriv fun s => K₂ 0 s 0 := by
    have : (fun s => K₃ 0 s 0) = fun s => K₂ 0 s 0 + c := funext e0
    rw [this]
    funext t
    exact deriv_add_const c
  have ed1 : (fun s => K₃ 0 s 1) = fun s => K₂ 0 s 1 := funext e1
  refine ⟨K₃, a', (a' + 1) / 2, i2.trans (hK₃ ▸ (K₂.translate_isotopic _).symm), m3, ha'0,
    by linarith, by linarith, by rw [e0, hc]; ring, fun t => ?_, fun t ht hs => ?_,
    fun t ht => ?_, fun s t hs ht hy hz => ?_⟩
  · rw [e0, hc]
    linarith [hmax t]
  · rw [ed0]
    exact h2 t ht hs
  · rw [ed1]
    exact h4 t ht
  · rw [e0, e0]
    rw [e1, e1] at hy
    rw [e2, e2] at hz
    linarith [h5 ((a' + 1) / 2) (by linarith) s t hs ht hy hz]

/-- The first move: near the top point the first coordinate is replaced by the cosine of the
parameter.  For a knot in the normal position of `Knot.BridgeSum.exists_isotopic_normal` and
`a < b < 1` the knot is isotopic to a knot with the same second and third coordinates and the
same number of maxima of the first coordinate, whose first coordinate is `cos t` where
`cos t ≥ b` and at most `b` elsewhere. -/
theorem exists_isotopic_cos
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) {N : ℕ∞}
    (hK : IsCoordMorse K N) {a' a b : ℝ} (ha'0 : 0 ≤ a') (ha'a : a' < a) (hab : a < b)
    (hb1 : b < 1) (h0 : K 0 0 0 = a) (h1 : ∀ t, K 0 t 0 ≤ a)
    (h2 : ∀ t, a' < Real.cos t → Real.sin t ≠ 0 →
      deriv (fun s => K 0 s 0) t * Real.sin t < 0)
    (h4 : ∀ t, a' < Real.cos t → 0 < deriv (fun s => K 0 s 1) t)
    (h5 : ∀ s t, a < Real.cos s → Real.cos t ≤ a → K 0 s 1 = K 0 t 1 → K 0 s 2 = K 0 t 2 →
      K 0 t 0 < K 0 s 0) :
    ∃ K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB K' ∧ IsCoordMorse K' N ∧ (∀ t, b ≤ Real.cos t → K' 0 t 0 = Real.cos t) ∧
        (∀ t, Real.cos t ≤ b → K' 0 t 0 ≤ b) ∧ (∀ t, K' 0 t 1 = K 0 t 1) ∧
        ∀ t, K' 0 t 2 = K 0 t 2 := by
  obtain ⟨χ, hχc, hχm, hχ0, hχ1, hχn, hχl⟩ := exists_monotone_cutoff hab
  have hxc := K.contDiff_coord 0 0
  have hxd : Differentiable ℝ fun s => K 0 s 0 := hxc.differentiable (by simp)
  have hyd : Differentiable ℝ fun s => K 0 s 1 := (K.contDiff_coord 0 1).differentiable (by simp)
  have hyp := K.periodic_coord 0 1
  have hxk : ∀ t : ℝ, K 0 (t + 2 * Real.pi) 0 = K 0 t 0 := K.periodic_coord 0 0
  have hyk : ∀ t : ℝ, K 0 (t + 2 * Real.pi) 1 = K 0 t 1 := K.periodic_coord 0 1
  have hzk : ∀ t : ℝ, K 0 (t + 2 * Real.pi) 2 = K 0 t 2 := K.periodic_coord 0 2
  -- the correction term is non-negative and vanishes outside the cap
  have hcorr : ∀ r, 0 ≤ χ (Real.cos r) * (Real.cos r - K 0 r 0) := fun r => by
    rcases le_or_gt (Real.cos r) a with h | h
    · rw [hχ0 _ h, zero_mul]
    · exact mul_nonneg (hχn _) (by linarith [h1 r])
  have hnear : ∀ (u t : ℝ), Real.cos t < a →
      (fun s => K 0 s 0 + u * (χ (Real.cos s) * (Real.cos s - K 0 s 0))) =ᶠ[𝓝 t]
        fun s => K 0 s 0 := by
    intro u t ht
    have hev : ∀ᶠ s in 𝓝 t, Real.cos s < a :=
      Real.continuous_cos.continuousAt.eventually (gt_mem_nhds ht)
    filter_upwards [hev] with s hs
    rw [hχ0 _ hs.le]
    ring
  -- the isotopy
  obtain ⟨K', hiso, hK'⟩ := OneBridge.exists_isotopic_of_coordFamily K
    (fun u t => K 0 t 0 + u * (χ (Real.cos t) * (Real.cos t - K 0 t 0)))
    (fun _ t => K 0 t 1) (fun _ t => K 0 t 2)
    ((hxc.comp contDiff_snd).add (contDiff_fst.mul
      ((hχc.comp (Real.contDiff_cos.comp contDiff_snd)).mul
        ((Real.contDiff_cos.comp contDiff_snd).sub (hxc.comp contDiff_snd)))))
    ((K.contDiff_coord 0 1).comp contDiff_snd) ((K.contDiff_coord 0 2).comp contDiff_snd)
    (fun u _ t => by
      show K 0 (t + 2 * Real.pi) 0 + u * (χ (Real.cos (t + 2 * Real.pi)) *
        (Real.cos (t + 2 * Real.pi) - K 0 (t + 2 * Real.pi) 0)) = _
      rw [hxk, Real.cos_add_two_pi])
    (fun _ _ => K.periodic_coord 0 1) (fun _ _ => K.periodic_coord 0 2)
    (fun u _ t hX0 hY0 => by
      by_cases hc : a' < Real.cos t
      · exact absurd hY0 (h4 t hc).ne'
      · rw [not_lt] at hc
        rw [(hnear u t (lt_of_le_of_lt hc ha'a)).deriv_eq] at hX0
        exact OneBridge.deriv_coord_ne_zero K t hX0 hY0)
    (fun u hu s t hX hY hZ => by
      have hX' : K 0 s 0 + u * (χ (Real.cos s) * (Real.cos s - K 0 s 0)) =
          K 0 t 0 + u * (χ (Real.cos t) * (Real.cos t - K 0 t 0)) := hX
      have hY' : K 0 s 1 = K 0 t 1 := hY
      have hZ' : K 0 s 2 = K 0 t 2 := hZ
      have hs0 := mul_nonneg hu.1 (hcorr s)
      have ht0 := mul_nonneg hu.1 (hcorr t)
      rcases le_or_gt (Real.cos s) a with hs | hs <;> rcases le_or_gt (Real.cos t) a with ht | ht
      · rw [hχ0 _ hs, hχ0 _ ht] at hX'
        exact OneBridge.injective_coord K (by linarith) hY' hZ'
      · have := h5 t s ht hs hY'.symm hZ'.symm
        rw [hχ0 _ hs] at hX'
        linarith
      · have := h5 s t hs ht hY' hZ'
        rw [hχ0 _ ht] at hX'
        linarith
      · exact cap_injective hyd hyp h4 (ha'a.trans hs) (ha'a.trans ht) hY')
    (fun t => by
      ext j
      fin_cases j <;> simp)
  have e0 : ∀ t, K' 0 t 0 = K 0 t 0 + χ (Real.cos t) * (Real.cos t - K 0 t 0) := fun t => by
    rw [hK']
    simp
  have e1 : ∀ t, K' 0 t 1 = K 0 t 1 := fun t => by
    rw [hK']
    simp
  have e2 : ∀ t, K' 0 t 2 = K 0 t 2 := fun t => by
    rw [hK']
    simp
  have ef : (fun s => K' 0 s 0) =
      fun s => K 0 s 0 + χ (Real.cos s) * (Real.cos s - K 0 s 0) := funext e0
  have hnear1 : ∀ t, Real.cos t < a → (fun s => K' 0 s 0) =ᶠ[𝓝 t] fun s => K 0 s 0 := by
    intro t ht
    have := hnear 1 t ht
    simp only [one_mul] at this
    rw [ef]
    exact this
  -- the derivative of the new first coordinate
  have hd : ∀ t, HasDerivAt (fun s => K' 0 s 0) (deriv (fun s => K 0 s 0) t +
      (deriv χ (Real.cos t) * -Real.sin t * (Real.cos t - K 0 t 0) +
        χ (Real.cos t) * (-Real.sin t - deriv (fun s => K 0 s 0) t))) t := by
    intro t
    rw [ef]
    have hx := (hxd t).hasDerivAt
    have hχcos : HasDerivAt (fun s => χ (Real.cos s)) (deriv χ (Real.cos t) * -Real.sin t) t :=
      ((hχc.differentiable (by simp)) (Real.cos t)).hasDerivAt.comp t (Real.hasDerivAt_cos t)
    exact hx.add (hχcos.mul ((Real.hasDerivAt_cos t).sub hx))
  have hsign : ∀ t, a' < Real.cos t → Real.sin t ≠ 0 →
      deriv (fun s => K' 0 s 0) t * Real.sin t < 0 := by
    intro t hc hs
    rw [(hd t).deriv]
    have hA := h2 t hc hs
    have hB : 0 < Real.sin t ^ 2 := sq_pos_iff.2 hs
    have hE : 0 ≤ deriv χ (Real.cos t) * (Real.cos t - K 0 t 0) := by
      rcases le_or_gt (Real.cos t) a with h | h
      · rw [deriv_eq_zero_of_nonneg_of_eq_zero hχn (hχ0 _ h), zero_mul]
      · exact mul_nonneg hχm.deriv_nonneg (by linarith [h1 t])
    have hP0 := hχn (Real.cos t)
    have hP1 := hχl (Real.cos t)
    have key : (deriv (fun s => K 0 s 0) t +
        (deriv χ (Real.cos t) * -Real.sin t * (Real.cos t - K 0 t 0) +
          χ (Real.cos t) * (-Real.sin t - deriv (fun s => K 0 s 0) t))) * Real.sin t =
        (1 - χ (Real.cos t)) * (deriv (fun s => K 0 s 0) t * Real.sin t) -
          χ (Real.cos t) * Real.sin t ^ 2 -
          deriv χ (Real.cos t) * (Real.cos t - K 0 t 0) * Real.sin t ^ 2 := by
      ring
    rw [key]
    have t1 : (1 - χ (Real.cos t)) * (deriv (fun s => K 0 s 0) t * Real.sin t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hA.le
    have t2 : 0 ≤ χ (Real.cos t) * Real.sin t ^ 2 := mul_nonneg hP0 hB.le
    have t3 : 0 ≤ deriv χ (Real.cos t) * (Real.cos t - K 0 t 0) * Real.sin t ^ 2 :=
      mul_nonneg hE hB.le
    rcases le_or_gt (χ (Real.cos t)) (1 / 2) with hP | hP
    · have : (1 - χ (Real.cos t)) * (deriv (fun s => K 0 s 0) t * Real.sin t) ≤
          1 / 2 * (deriv (fun s => K 0 s 0) t * Real.sin t) := by nlinarith
      linarith
    · have : 1 / 2 * Real.sin t ^ 2 ≤ χ (Real.cos t) * Real.sin t ^ 2 := by nlinarith
      linarith
  have hcos1 : ∀ t, a ≤ Real.cos t → Real.sin t = 0 → Real.cos t = 1 := by
    intro t hc hs
    have h := Real.sin_sq_add_cos_sq t
    rw [hs] at h
    have h' : (Real.cos t - 1) * (Real.cos t + 1) = 0 := by linarith
    rcases mul_eq_zero.1 h' with h'' | h''
    · linarith
    · linarith
  have hnearcos : ∀ t, Real.cos t = 1 → (fun s => K' 0 s 0) =ᶠ[𝓝 t] Real.cos := by
    intro t ht
    have hev : ∀ᶠ s in 𝓝 t, b < Real.cos s :=
      Real.continuous_cos.continuousAt.eventually (lt_mem_nhds (by rw [ht]; exact hb1))
    filter_upwards [hev] with s hs
    rw [e0, hχ1 _ hs.le]
    ring
  have hM' : ∀ t, deriv (fun s => K' 0 s 0) t = 0 →
      deriv (deriv fun s => K' 0 s 0) t ≠ 0 := by
    intro t ht
    rcases lt_or_ge (Real.cos t) a with hc | hc
    · rw [(hnear1 t hc).deriv.deriv_eq]
      rw [(hnear1 t hc).deriv_eq] at ht
      exact hK.1 t ht
    · by_cases hs : Real.sin t = 0
      · have h1' := hcos1 t hc hs
        rw [(hnearcos t h1').deriv.deriv_eq, Real.deriv_cos']
        have : HasDerivAt (fun x => -Real.sin x) (-Real.cos t) t := (Real.hasDerivAt_sin t).neg
        rw [this.deriv, h1']
        norm_num
      · have := hsign t (lt_of_lt_of_le ha'a hc) hs
        rw [ht, zero_mul] at this
        exact absurd this (lt_irrefl _)
  have hiff : ∀ t, IsLocalMax (fun s => K' 0 s 0) t ↔ IsLocalMax (fun s => K 0 s 0) t := by
    intro t
    rcases lt_or_ge (Real.cos t) a with hc | hc
    · exact ⟨fun h => h.congr (hnear1 t hc), fun h => h.congr (hnear1 t hc).symm⟩
    · by_cases hs : Real.sin t = 0
      · have h1' := hcos1 t hc hs
        have hmaxK : IsLocalMax (fun s => K 0 s 0) t := by
          obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff t).1 h1'
          have hper : K 0 (0 + k * (2 * Real.pi)) 0 = K 0 0 0 :=
            ((K.periodic_coord 0 0).int_mul k) 0
          refine Filter.Eventually.of_forall fun s => ?_
          show K 0 s 0 ≤ K 0 t 0
          rw [← hk, ← zero_add ((k : ℝ) * (2 * Real.pi)), hper, h0]
          exact h1 s
        have hmaxK' : IsLocalMax (fun s => K' 0 s 0) t := by
          refine Filter.Eventually.of_forall fun s => ?_
          show K' 0 s 0 ≤ K' 0 t 0
          rw [e0 t, h1', hχ1 1 hb1.le, e0 s]
          have hc1 := Real.cos_le_one s
          rcases le_or_gt (Real.cos s) a with h | h
          · rw [hχ0 _ h]
            linarith [h1 s]
          · have : χ (Real.cos s) * (Real.cos s - K 0 s 0) ≤ 1 * (Real.cos s - K 0 s 0) :=
              mul_le_mul_of_nonneg_right (hχl _) (by linarith [h1 s])
            linarith
        exact ⟨fun _ => hmaxK, fun _ => hmaxK'⟩
      · have hc' := lt_of_lt_of_le ha'a hc
        constructor
        · intro h
          have := hsign t hc' hs
          rw [h.deriv_eq_zero, zero_mul] at this
          exact absurd this (lt_irrefl _)
        · intro h
          have := h2 t hc' hs
          rw [h.deriv_eq_zero, zero_mul] at this
          exact absurd this (lt_irrefl _)
  refine ⟨K', hiso, hK.of_isLocalMax_iff hM' hiff, fun t ht => ?_, fun t ht => ?_, e1, e2⟩
  · rw [e0, hχ1 _ ht]
    ring
  · rw [e0]
    rcases le_or_gt (Real.cos t) a with h | h
    · rw [hχ0 _ h]
      linarith [h1 t]
    · have : χ (Real.cos t) * (Real.cos t - K 0 t 0) ≤ 1 * (Real.cos t - K 0 t 0) :=
        mul_le_mul_of_nonneg_right (hχl _) (by linarith [h1 t])
      linarith

/-- The second move: near the top point the knot is flattened onto the unit circle of the plane
`z = 0`.  If the first coordinate of the knot is `cos t` where `cos t ≥ b` and at most `b`
elsewhere, and the second coordinate increases on a cap `cos t > a'` with `0 ≤ a' < b`, then for
`b < b₁ < b₂ < 1` the knot is isotopic to a knot with the same first coordinate that runs along
the unit circle where `cos t ≥ b₂`. -/
theorem exists_isotopic_circle
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) {N : ℕ∞}
    (hK : IsCoordMorse K N) {a' b b₁ b₂ : ℝ} (ha'0 : 0 ≤ a') (ha'b : a' < b) (hbb₁ : b < b₁)
    (hb₁₂ : b₁ < b₂) (hb₂ : b₂ < 1) (h1 : ∀ t, b ≤ Real.cos t → K 0 t 0 = Real.cos t)
    (h2 : ∀ t, Real.cos t ≤ b → K 0 t 0 ≤ b)
    (h4 : ∀ t, a' < Real.cos t → 0 < deriv (fun s => K 0 s 1) t) :
    ∃ K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB K' ∧ IsCoordMorse K' N ∧ (∀ t, b₂ ≤ Real.cos t → K' 0 t = unknotCurve t) ∧
        ∀ t, Real.cos t ≤ b₂ → K' 0 t 0 ≤ b₂ := by
  obtain ⟨χ, hχc, -, hχ0, hχ1, hχn, hχl⟩ := exists_monotone_cutoff hb₁₂
  have hxc := K.contDiff_coord 0 0
  have hyc := K.contDiff_coord 0 1
  have hzc := K.contDiff_coord 0 2
  have hyd : Differentiable ℝ fun s => K 0 s 1 := hyc.differentiable (by simp)
  have hyp := K.periodic_coord 0 1
  have hyk : ∀ t : ℝ, K 0 (t + 2 * Real.pi) 1 = K 0 t 1 := K.periodic_coord 0 1
  have hzk : ∀ t : ℝ, K 0 (t + 2 * Real.pi) 2 = K 0 t 2 := K.periodic_coord 0 2
  have hyki : ∀ (t : ℝ) (k : ℤ), K 0 (t + k * (2 * Real.pi)) 1 = K 0 t 1 := fun t k =>
    (hyp.int_mul k) t
  have hχcos : ContDiff ℝ ∞ fun p : ℝ × ℝ => χ (Real.cos p.2) :=
    hχc.comp (Real.contDiff_cos.comp contDiff_snd)
  have hcos1 : ∀ t, b₁ ≤ Real.cos t → Real.sin t = 0 → Real.cos t = 1 := by
    intro t hc hs
    have h := Real.sin_sq_add_cos_sq t
    rw [hs] at h
    have h' : (Real.cos t - 1) * (Real.cos t + 1) = 0 := by linarith
    rcases mul_eq_zero.1 h' with h'' | h''
    · linarith
    · linarith
  have hxle : ∀ t, Real.cos t ≤ b₁ → K 0 t 0 ≤ b₁ := by
    intro t ht
    rcases le_or_gt (Real.cos t) b with h | h
    · linarith [h2 t h]
    · rw [h1 t h.le]
      exact ht
  obtain ⟨K', hiso, hK'⟩ := OneBridge.exists_isotopic_of_coordFamily K
    (fun _ t => K 0 t 0)
    (fun u t => K 0 t 1 + u * (χ (Real.cos t) * (Real.sin t - K 0 t 1)))
    (fun u t => K 0 t 2 - u * (χ (Real.cos t) * K 0 t 2))
    (hxc.comp contDiff_snd)
    ((hyc.comp contDiff_snd).add (contDiff_fst.mul
      (hχcos.mul ((Real.contDiff_sin.comp contDiff_snd).sub (hyc.comp contDiff_snd)))))
    ((hzc.comp contDiff_snd).sub (contDiff_fst.mul (hχcos.mul (hzc.comp contDiff_snd))))
    (fun _ _ => K.periodic_coord 0 0)
    (fun u _ t => by
      show K 0 (t + 2 * Real.pi) 1 + u * (χ (Real.cos (t + 2 * Real.pi)) *
        (Real.sin (t + 2 * Real.pi) - K 0 (t + 2 * Real.pi) 1)) = _
      rw [hyk, Real.cos_add_two_pi, Real.sin_add_two_pi])
    (fun u _ t => by
      show K 0 (t + 2 * Real.pi) 2 - u * (χ (Real.cos (t + 2 * Real.pi)) *
        K 0 (t + 2 * Real.pi) 2) = _
      rw [hzk, Real.cos_add_two_pi])
    (fun u hu t hX0 hY0 => by
      rcases lt_or_ge (Real.cos t) b₁ with hc | hc
      · have hev : ∀ᶠ s in 𝓝 t, Real.cos s < b₁ :=
          Real.continuous_cos.continuousAt.eventually (gt_mem_nhds hc)
        have heqY : (fun s => K 0 s 1 + u * (χ (Real.cos s) * (Real.sin s - K 0 s 1))) =ᶠ[𝓝 t]
            fun s => K 0 s 1 := by
          filter_upwards [hev] with s hs
          rw [hχ0 _ hs.le]
          ring
        have heqZ : (fun s => K 0 s 2 - u * (χ (Real.cos s) * K 0 s 2)) =ᶠ[𝓝 t]
            fun s => K 0 s 2 := by
          filter_upwards [hev] with s hs
          rw [hχ0 _ hs.le]
          ring
        rw [heqY.deriv_eq] at hY0
        rw [heqZ.deriv_eq]
        exact OneBridge.deriv_coord_ne_zero K t hX0 hY0
      · exfalso
        have hevb : ∀ᶠ s in 𝓝 t, b < Real.cos s :=
          Real.continuous_cos.continuousAt.eventually (lt_mem_nhds (lt_of_lt_of_le hbb₁ hc))
        have heqX : (fun s => K 0 s 0) =ᶠ[𝓝 t] Real.cos := by
          filter_upwards [hevb] with s hs
          exact h1 s hs.le
        rw [heqX.deriv_eq, Real.deriv_cos, neg_eq_zero] at hX0
        have hc1 := hcos1 t hc hX0
        have hev2 : ∀ᶠ s in 𝓝 t, b₂ < Real.cos s :=
          Real.continuous_cos.continuousAt.eventually (lt_mem_nhds (by rw [hc1]; exact hb₂))
        have heqY : (fun s => K 0 s 1 + u * (χ (Real.cos s) * (Real.sin s - K 0 s 1))) =ᶠ[𝓝 t]
            fun s => K 0 s 1 + u * (Real.sin s - K 0 s 1) := by
          filter_upwards [hev2] with s hs
          rw [hχ1 _ hs.le, one_mul]
        have hy := (hyd t).hasDerivAt
        have hdY : HasDerivAt (fun s => K 0 s 1 + u * (Real.sin s - K 0 s 1))
            (deriv (fun s => K 0 s 1) t + u * (Real.cos t - deriv (fun s => K 0 s 1) t)) t :=
          hy.add (((Real.hasDerivAt_sin t).sub hy).const_mul u)
        rw [heqY.deriv_eq, hdY.deriv, hc1] at hY0
        have hpos := h4 t (by rw [hc1]; linarith)
        rcases le_or_gt u (1 / 2) with hu' | hu'
        · nlinarith [hu.1, hu.2]
        · nlinarith [hu.1, hu.2])
    (fun u hu s t hX hY hZ => by
      have hX' : K 0 s 0 = K 0 t 0 := hX
      have hY' : K 0 s 1 + u * (χ (Real.cos s) * (Real.sin s - K 0 s 1)) =
          K 0 t 1 + u * (χ (Real.cos t) * (Real.sin t - K 0 t 1)) := hY
      have hZ' : K 0 s 2 - u * (χ (Real.cos s) * K 0 s 2) =
          K 0 t 2 - u * (χ (Real.cos t) * K 0 t 2) := hZ
      rcases le_or_gt (Real.cos s) b₁ with hs | hs <;>
        rcases le_or_gt (Real.cos t) b₁ with ht | ht
      · rw [hχ0 _ hs, hχ0 _ ht] at hY' hZ'
        exact OneBridge.injective_coord K hX' (by linarith) (by linarith)
      · have := hxle s hs
        rw [hX', h1 t (hbb₁.le.trans ht.le)] at this
        linarith
      · have := hxle t ht
        rw [← hX', h1 s (hbb₁.le.trans hs.le)] at this
        linarith
      · rw [h1 s (hbb₁.le.trans hs.le), h1 t (hbb₁.le.trans ht.le)] at hX'
        obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.1 hX'
        · exact ⟨-k, by push_cast; linarith⟩
        · by_cases hsin : Real.sin s = 0
          · obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff s).1 (hcos1 s hs.le hsin)
            exact ⟨2 * n - k, by push_cast; linarith⟩
          · exfalso
            have et : t = -s + k * (2 * Real.pi) := by linarith
            have hct : Real.cos t = Real.cos s := hX'.symm
            have hst : Real.sin t = -Real.sin s := by
              rw [et, Real.sin_add_int_mul_two_pi, Real.sin_neg]
            have hyt : K 0 t 1 = K 0 (-s) 1 := by rw [et, hyki]
            rw [hct, hst, hyt] at hY'
            have hP0 := hχn (Real.cos s)
            have hP1 := hχl (Real.cos s)
            have hw0 : 0 ≤ u * χ (Real.cos s) := mul_nonneg hu.1 hP0
            have hw1 : u * χ (Real.cos s) ≤ 1 := by nlinarith [hu.1, hu.2]
            have hcs : a' < Real.cos s := by linarith
            have key : (1 - u * χ (Real.cos s)) * (K 0 s 1 - K 0 (-s) 1) +
                2 * (u * χ (Real.cos s)) * Real.sin s = 0 := by linarith
            rcases lt_or_gt_of_ne hsin with hneg | hpos
            · have hlt : K 0 s 1 < K 0 (-s) 1 := by
                have := cap_partner_lt hyd hyp h4 (s := -s) (by rwa [Real.cos_neg])
                  (by rw [Real.sin_neg]; linarith)
                rwa [neg_neg] at this
              rcases le_or_gt (u * χ (Real.cos s)) (1 / 2) with hw | hw
              · nlinarith
              · nlinarith
            · have hlt : K 0 (-s) 1 < K 0 s 1 := cap_partner_lt hyd hyp h4 hcs hpos
              rcases le_or_gt (u * χ (Real.cos s)) (1 / 2) with hw | hw
              · nlinarith
              · nlinarith)
    (fun t => by
      ext j
      fin_cases j <;> simp)
  have e0 : ∀ t, K' 0 t 0 = K 0 t 0 := fun t => by
    rw [hK']
    simp
  have ef : (fun s => K' 0 s 0) = fun s => K 0 s 0 := funext e0
  refine ⟨K', hiso, hK.of_isLocalMax_iff (by rw [ef]; exact hK.1) (fun t => by rw [ef]),
    fun t ht => ?_, fun t ht => ?_⟩
  · rw [hK']
    have hb : b ≤ Real.cos t := by linarith
    ext j
    fin_cases j
    · simp [unknotCurve, h1 t hb]
    · simp [unknotCurve, hχ1 _ ht]
    · simp [unknotCurve, hχ1 _ ht]
  · rw [e0]
    rcases le_or_gt (Real.cos t) b with h | h
    · linarith [h2 t h]
    · rw [h1 t h.le]
      exact ht

/-! ### A projective map that opens the cap

For `0 ≤ l < 1` the map `(x, y, z) ↦ (boost l x, boostScale l x * y, boostScale l x * z)` is a
projective transformation of the half-space `x ≤ 1`.  It maps every plane `x = const` to a plane
`x = const`, in an increasing way, and it maps the unit sphere to itself; on the unit circle of
the plane `z = 0` it is the Möbius transformation that is undone by the change of parameter
`Knot.SumUnique.angle l`. -/

/-- The action on the first coordinate of the projective map that opens the cap:
`m ↦ ((1 + l²) m - 2 l) / (1 + l² - 2 l m)`. -/
noncomputable def boost (l m : ℝ) : ℝ := ((1 + l ^ 2) * m - 2 * l) / (1 + l ^ 2 - 2 * l * m)

/-- The factor by which the projective map that opens the cap scales the second and the third
coordinate on the plane `x = m`: `(1 - l²) / (1 + l² - 2 l m)`. -/
noncomputable def boostScale (l m : ℝ) : ℝ := (1 - l ^ 2) / (1 + l ^ 2 - 2 * l * m)

/-- The denominator of `boost l` and `boostScale l` is positive on the half-line `m ≤ 1`. -/
theorem boost_den_pos {l m : ℝ} (hl0 : 0 ≤ l) (hl1 : l < 1) (hm : m ≤ 1) :
    0 < 1 + l ^ 2 - 2 * l * m := by
  nlinarith [mul_nonneg hl0 (sub_nonneg.2 hm), sq_nonneg (1 - l), mul_pos (sub_pos.2 hl1)
    (sub_pos.2 hl1)]

/-- For `l = 0` the map `boost l` is the identity. -/
theorem boost_zero (m : ℝ) : boost 0 m = m := by
  simp [boost]

/-- For `l = 0` the factor `boostScale l` is `1`. -/
theorem boostScale_zero (m : ℝ) : boostScale 0 m = 1 := by
  simp [boostScale]

/-- The factor `boostScale l` is positive on the half-line `m ≤ 1`. -/
theorem boostScale_pos {l m : ℝ} (hl0 : 0 ≤ l) (hl1 : l < 1) (hm : m ≤ 1) :
    0 < boostScale l m :=
  div_pos (by nlinarith) (boost_den_pos hl0 hl1 hm)

/-- The derivative of `boost l`. -/
theorem hasDerivAt_boost {l m : ℝ} (h : 1 + l ^ 2 - 2 * l * m ≠ 0) :
    HasDerivAt (boost l) ((1 - l ^ 2) ^ 2 / (1 + l ^ 2 - 2 * l * m) ^ 2) m := by
  have h1 : HasDerivAt (fun m : ℝ => (1 + l ^ 2) * m - 2 * l) (1 + l ^ 2) m := by
    simpa using ((hasDerivAt_id m).const_mul (1 + l ^ 2)).sub_const (2 * l)
  have h2 : HasDerivAt (fun m : ℝ => 1 + l ^ 2 - 2 * l * m) (-(2 * l)) m := by
    simpa using ((hasDerivAt_id m).const_mul (2 * l)).const_sub (1 + l ^ 2)
  have h3 := h1.fun_div h2 h
  have e : ((1 + l ^ 2) * (1 + l ^ 2 - 2 * l * m) - ((1 + l ^ 2) * m - 2 * l) * -(2 * l)) /
      (1 + l ^ 2 - 2 * l * m) ^ 2 = (1 - l ^ 2) ^ 2 / (1 + l ^ 2 - 2 * l * m) ^ 2 := by
    congr 1
    ring
  rw [e] at h3
  exact h3

/-- The factor `boostScale l` is differentiable where its denominator does not vanish. -/
theorem differentiableAt_boostScale {l m : ℝ} (h : 1 + l ^ 2 - 2 * l * m ≠ 0) :
    DifferentiableAt ℝ (boostScale l) m :=
  (differentiableAt_const _).div
    ((differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id)) h

/-- The map `boost l` is injective on the half-line `m ≤ 1`. -/
theorem boost_injOn {l m m' : ℝ} (hl0 : 0 ≤ l) (hl1 : l < 1) (hm : m ≤ 1) (hm' : m' ≤ 1)
    (h : boost l m = boost l m') : m = m' := by
  have hd := boost_den_pos hl0 hl1 hm
  have hd' := boost_den_pos hl0 hl1 hm'
  unfold boost at h
  rw [div_eq_div_iff hd.ne' hd'.ne'] at h
  have h1 : (1 - l ^ 2) ^ 2 * (m - m') = 0 := by linarith
  have h2 : (1 - l ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (by nlinarith)
  have h3 := (mul_eq_zero.1 h1).resolve_left h2
  linarith

/-- The maps `(l, m) ↦ boost l m` is smooth along smooth data on which the denominator does not
vanish. -/
theorem contDiff_boost_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {l m : G → ℝ}
    (hl : ContDiff ℝ ∞ l) (hm : ContDiff ℝ ∞ m) (h : ∀ p, 1 + l p ^ 2 - 2 * l p * m p ≠ 0) :
    ContDiff ℝ ∞ fun p => boost (l p) (m p) :=
  (((contDiff_const.add (hl.pow 2)).mul hm).sub (contDiff_const.mul hl)).div
    ((contDiff_const.add (hl.pow 2)).sub ((contDiff_const.mul hl).mul hm)) h

/-- The maps `(l, m) ↦ boostScale l m` is smooth along smooth data on which the denominator does
not vanish. -/
theorem contDiff_boostScale_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {l m : G → ℝ} (hl : ContDiff ℝ ∞ l) (hm : ContDiff ℝ ∞ m)
    (h : ∀ p, 1 + l p ^ 2 - 2 * l p * m p ≠ 0) :
    ContDiff ℝ ∞ fun p => boostScale (l p) (m p) :=
  (contDiff_const.sub (hl.pow 2)).div
    ((contDiff_const.add (hl.pow 2)).sub ((contDiff_const.mul hl).mul hm)) h

/-- On the unit circle the projective map undoes the change of parameter `Knot.SumUnique.angle`:
the first coordinate. -/
theorem boost_cos_angle {l : ℝ} (hl : |l| < 1) (t : ℝ) :
    boost l (Real.cos (SumUnique.angle l t)) = Real.cos t := by
  have hE := SumUnique.one_add_two_mul_cos_add_sq_pos hl t
  have hl' : 1 - l ^ 2 ≠ 0 := by
    have := abs_lt.1 hl
    nlinarith
  rw [SumUnique.cos_angle hl]
  unfold boost
  generalize hEdef : 1 + 2 * l * Real.cos t + l ^ 2 = E at hE ⊢
  have hE' : E ≠ 0 := hE.ne'
  have e : 1 + l ^ 2 - 2 * l * (((1 + l ^ 2) * Real.cos t + 2 * l) / E) =
      (1 - l ^ 2) ^ 2 / E := by
    field_simp
    rw [← hEdef]
    ring
  have e' : (1 + l ^ 2) * (((1 + l ^ 2) * Real.cos t + 2 * l) / E) - 2 * l =
      (1 - l ^ 2) ^ 2 * Real.cos t / E := by
    field_simp
    rw [← hEdef]
    ring
  rw [e, e']
  field_simp

/-- On the unit circle the projective map undoes the change of parameter `Knot.SumUnique.angle`:
the second coordinate. -/
theorem boostScale_mul_sin_angle {l : ℝ} (hl : |l| < 1) (t : ℝ) :
    boostScale l (Real.cos (SumUnique.angle l t)) * Real.sin (SumUnique.angle l t) =
      Real.sin t := by
  have hE := SumUnique.one_add_two_mul_cos_add_sq_pos hl t
  have hl' : 1 - l ^ 2 ≠ 0 := by
    have := abs_lt.1 hl
    nlinarith
  rw [SumUnique.cos_angle hl, SumUnique.sin_angle hl]
  unfold boostScale
  generalize hEdef : 1 + 2 * l * Real.cos t + l ^ 2 = E at hE ⊢
  have hE' : E ≠ 0 := hE.ne'
  have e : 1 + l ^ 2 - 2 * l * (((1 + l ^ 2) * Real.cos t + 2 * l) / E) =
      (1 - l ^ 2) ^ 2 / E := by
    field_simp
    rw [← hEdef]
    ring
  rw [e]
  field_simp

/-- The change of parameter `Knot.SumUnique.angle l` is onto. -/
theorem surjective_angle {l : ℝ} (hl : |l| < 1) : Function.Surjective (SumUnique.angle l) := by
  have hc : Continuous (SumUnique.angle l) :=
    (SumUnique.contDiff_angle_comp (l := fun _ : ℝ => l) (τ := fun t : ℝ => t) contDiff_const
      contDiff_id (fun _ => hl)).continuous
  have h0 : SumUnique.angle l 0 = 0 := by
    simp [SumUnique.angle]
  have hn : ∀ n : ℤ, SumUnique.angle l (n * (2 * Real.pi)) = n * (2 * Real.pi) := fun n => by
    have := SumUnique.angle_add_int_mul_two_pi l 0 n
    rwa [zero_add, h0, zero_add] at this
  intro τ
  have hπ := Real.two_pi_pos
  have h1 : (⌊τ / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) ≤ τ :=
    (le_div_iff₀ hπ).1 (Int.floor_le _)
  have h2 : τ ≤ ((⌊τ / (2 * Real.pi)⌋ + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
    have := (div_lt_iff₀ hπ).1 (Int.lt_floor_add_one (τ / (2 * Real.pi)))
    push_cast
    linarith
  have hle : (⌊τ / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) ≤
      ((⌊τ / (2 * Real.pi)⌋ + 1 : ℤ) : ℝ) * (2 * Real.pi) := h1.trans h2
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc hle hc.continuousOn
    (show τ ∈ Icc (SumUnique.angle l (⌊τ / (2 * Real.pi)⌋ * (2 * Real.pi)))
      (SumUnique.angle l ((⌊τ / (2 * Real.pi)⌋ + 1 : ℤ) * (2 * Real.pi))) by
      rw [hn, hn]
      exact ⟨h1, h2⟩)
  exact ⟨t, ht⟩

/-- The third move: the cap is opened.  If a knot runs along the unit circle where `cos t ≥ β`,
for some `β` in `[0, 1)`, and its first coordinate is at most `β` elsewhere, then the knot is
isotopic to a right-capped knot with the same number of maxima of the first coordinate. -/
theorem exists_isotopic_isRightCapped_of_circle
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) {N : ℕ∞}
    (hK : IsCoordMorse K N) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (h1 : ∀ t, β ≤ Real.cos t → K 0 t = unknotCurve t)
    (h2 : ∀ t, Real.cos t ≤ β → K 0 t 0 ≤ β) :
    ∃ K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB K' ∧ IsCoordMorse K' N ∧ IsRightCapped (K' 0) := by
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = (1 + β) / 2 := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρdef]; linarith
  have hρ1 : ρ < 1 := by rw [hρdef]; linarith
  have hρ : |ρ| < 1 := abs_lt.2 ⟨by linarith, hρ1⟩
  have hρ2 : 0 < 1 - ρ ^ 2 := by nlinarith
  have hnum : (1 + ρ ^ 2) * β - 2 * ρ < 0 := by
    have e : (1 + ρ ^ 2) * β - 2 * ρ = (β - 1) * (4 + β * (β + 3)) / 4 := by
      rw [hρdef]
      ring
    rw [e]
    have : (β - 1) * (4 + β * (β + 3)) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (by nlinarith)
    linarith
  have hx1 : ∀ t, K 0 t 0 ≤ 1 := by
    intro t
    rcases le_or_gt β (Real.cos t) with h | h
    · rw [h1 t h]
      exact Real.cos_le_one t
    · linarith [h2 t h.le]
  -- the change of parameter
  have hφc : ContDiff ℝ ∞ (SumUnique.angle ρ) :=
    SumUnique.contDiff_angle_comp (l := fun _ : ℝ => ρ) (τ := fun t : ℝ => t) contDiff_const
      contDiff_id (fun _ => hρ)
  obtain ⟨Kr, hKr⟩ : ∃ Kr : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      Kr = K.reparam (fun _ => SumUnique.angle ρ) (fun _ => hφc)
        (fun _ t => SumUnique.deriv_angle_pos hρ t)
        (fun _ t => SumUnique.angle_add_two_pi ρ t) := ⟨_, rfl⟩
  have ir : K.IsotopicB Kr := hKr ▸ K.isotopic_reparam _ _ _ _
  have hKr' : ∀ t, Kr 0 t = K 0 (SumUnique.angle ρ t) := fun t => by rw [hKr]; rfl
  have hxr1 : ∀ t, Kr 0 t 0 ≤ 1 := fun t => by rw [hKr']; exact hx1 _
  have hxd : Differentiable ℝ fun s => Kr 0 s 0 := (Kr.contDiff_coord 0 0).differentiable (by simp)
  have hyd : Differentiable ℝ fun s => Kr 0 s 1 := (Kr.contDiff_coord 0 1).differentiable (by simp)
  have hzd : Differentiable ℝ fun s => Kr 0 s 2 := (Kr.contDiff_coord 0 2).differentiable (by simp)
  have hxk : ∀ t : ℝ, Kr 0 (t + 2 * Real.pi) 0 = Kr 0 t 0 := Kr.periodic_coord 0 0
  have hyk : ∀ t : ℝ, Kr 0 (t + 2 * Real.pi) 1 = Kr 0 t 1 := Kr.periodic_coord 0 1
  have hzk : ∀ t : ℝ, Kr 0 (t + 2 * Real.pi) 2 = Kr 0 t 2 := Kr.periodic_coord 0 2
  -- the family of projective maps
  have hl : ∀ u : ℝ, 0 ≤ ρ * Real.smoothTransition u ∧ ρ * Real.smoothTransition u < 1 :=
    fun u => ⟨mul_nonneg hρ0.le (Real.smoothTransition.nonneg u), by
      nlinarith [Real.smoothTransition.le_one u, Real.smoothTransition.nonneg u]⟩
  have hden : ∀ u t : ℝ, 1 + (ρ * Real.smoothTransition u) ^ 2 -
      2 * (ρ * Real.smoothTransition u) * Kr 0 t 0 ≠ 0 := fun u t =>
    (boost_den_pos (hl u).1 (hl u).2 (hxr1 t)).ne'
  have hlc : ContDiff ℝ ∞ fun p : ℝ × ℝ => ρ * Real.smoothTransition p.1 :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp contDiff_fst)
  have hxc : ContDiff ℝ ∞ fun p : ℝ × ℝ => Kr 0 p.2 0 :=
    (Kr.contDiff_coord 0 0).comp contDiff_snd
  obtain ⟨K', hiso, hK'⟩ := OneBridge.exists_isotopic_of_coordFamily Kr
    (fun u t => boost (ρ * Real.smoothTransition u) (Kr 0 t 0))
    (fun u t => boostScale (ρ * Real.smoothTransition u) (Kr 0 t 0) * Kr 0 t 1)
    (fun u t => boostScale (ρ * Real.smoothTransition u) (Kr 0 t 0) * Kr 0 t 2)
    (contDiff_boost_comp hlc hxc fun p => hden p.1 p.2)
    ((contDiff_boostScale_comp hlc hxc fun p => hden p.1 p.2).mul
      ((Kr.contDiff_coord 0 1).comp contDiff_snd))
    ((contDiff_boostScale_comp hlc hxc fun p => hden p.1 p.2).mul
      ((Kr.contDiff_coord 0 2).comp contDiff_snd))
    (fun u _ t => by
      show boost _ (Kr 0 (t + 2 * Real.pi) 0) = _
      rw [hxk])
    (fun u _ t => by
      show boostScale _ (Kr 0 (t + 2 * Real.pi) 0) * Kr 0 (t + 2 * Real.pi) 1 = _
      rw [hxk, hyk])
    (fun u _ t => by
      show boostScale _ (Kr 0 (t + 2 * Real.pi) 0) * Kr 0 (t + 2 * Real.pi) 2 = _
      rw [hxk, hzk])
    (fun u _ t hX0 hY0 => by
      have hlu := hl u
      generalize ρ * Real.smoothTransition u = l at hlu hX0 hY0 ⊢
      have hD := boost_den_pos hlu.1 hlu.2 (hxr1 t)
      have hl2 : 0 < 1 - l ^ 2 := by nlinarith [hlu.1, hlu.2]
      have hx := (hxd t).hasDerivAt
      have hXd : HasDerivAt (fun s => boost l (Kr 0 s 0))
          ((1 - l ^ 2) ^ 2 / (1 + l ^ 2 - 2 * l * Kr 0 t 0) ^ 2 *
            deriv (fun s => Kr 0 s 0) t) t :=
        HasDerivAt.comp (h₂ := boost l) (h := fun s => Kr 0 s 0) t (hasDerivAt_boost hD.ne') hx
      rw [hXd.deriv] at hX0
      have hx0 : deriv (fun s => Kr 0 s 0) t = 0 :=
        (mul_eq_zero.1 hX0).resolve_left (div_pos (pow_pos hl2 2) (pow_pos hD 2)).ne'
      have hS : HasDerivAt (fun s => boostScale l (Kr 0 s 0))
          (deriv (boostScale l) (Kr 0 t 0) * deriv (fun s => Kr 0 s 0) t) t :=
        HasDerivAt.comp (h₂ := boostScale l) (h := fun s => Kr 0 s 0) t
          (differentiableAt_boostScale hD.ne').hasDerivAt hx
      have hSpos := boostScale_pos hlu.1 hlu.2 (hxr1 t)
      rw [(hS.fun_mul (hyd t).hasDerivAt).deriv, hx0, mul_zero, zero_mul, zero_add] at hY0
      have hy0 : deriv (fun s => Kr 0 s 1) t = 0 := (mul_eq_zero.1 hY0).resolve_left hSpos.ne'
      rw [(hS.fun_mul (hzd t).hasDerivAt).deriv, hx0, mul_zero, zero_mul, zero_add]
      exact mul_ne_zero hSpos.ne' (OneBridge.deriv_coord_ne_zero Kr t hx0 hy0))
    (fun u _ s t hX hY hZ => by
      have hlu := hl u
      generalize ρ * Real.smoothTransition u = l at hlu hX hY hZ
      have hX' : boost l (Kr 0 s 0) = boost l (Kr 0 t 0) := hX
      have hY' : boostScale l (Kr 0 s 0) * Kr 0 s 1 = boostScale l (Kr 0 t 0) * Kr 0 t 1 := hY
      have hZ' : boostScale l (Kr 0 s 0) * Kr 0 s 2 = boostScale l (Kr 0 t 0) * Kr 0 t 2 := hZ
      have e0 := boost_injOn hlu.1 hlu.2 (hxr1 s) (hxr1 t) hX'
      rw [e0] at hY' hZ'
      have hS := (boostScale_pos hlu.1 hlu.2 (hxr1 t)).ne'
      exact OneBridge.injective_coord Kr e0 (mul_left_cancel₀ hS hY') (mul_left_cancel₀ hS hZ'))
    (fun t => by
      ext j
      fin_cases j <;> simp [Real.smoothTransition.zero, boost_zero, boostScale_zero])
  have hK'' : ∀ t, K' 0 t = !₂[boost ρ (K 0 (SumUnique.angle ρ t) 0),
      boostScale ρ (K 0 (SumUnique.angle ρ t) 0) * K 0 (SumUnique.angle ρ t) 1,
      boostScale ρ (K 0 (SumUnique.angle ρ t) 0) * K 0 (SumUnique.angle ρ t) 2] := by
    intro t
    rw [hK' t]
    show !₂[boost (ρ * Real.smoothTransition 1) (Kr 0 t 0),
      boostScale (ρ * Real.smoothTransition 1) (Kr 0 t 0) * Kr 0 t 1,
      boostScale (ρ * Real.smoothTransition 1) (Kr 0 t 0) * Kr 0 t 2] = _
    rw [Real.smoothTransition.one, mul_one, hKr' t]
  -- on the cap the new knot is the unit circle
  have hcap : ∀ t, β ≤ Real.cos (SumUnique.angle ρ t) → K' 0 t = unknotCurve t := by
    intro t hs
    rw [hK'' t, h1 _ hs]
    have e0 : unknotCurve (SumUnique.angle ρ t) 0 = Real.cos (SumUnique.angle ρ t) := rfl
    have e1 : unknotCurve (SumUnique.angle ρ t) 1 = Real.sin (SumUnique.angle ρ t) := rfl
    have e2 : unknotCurve (SumUnique.angle ρ t) 2 = 0 := rfl
    rw [e0, e1, e2, boost_cos_angle hρ t, boostScale_mul_sin_angle hρ t, mul_zero]
    rfl
  have hDβ : 0 < 1 + ρ ^ 2 - 2 * ρ * β := boost_den_pos hρ0.le hρ1 hβ1.le
  have hcapped : IsRightCapped (K' 0) := by
    refine ⟨boost ρ β, div_neg_of_neg_of_pos hnum hDβ, fun t ht => ?_, fun t ht => ?_⟩
    · refine hcap t ?_
      rw [SumUnique.cos_angle hρ, le_div_iff₀ (SumUnique.one_add_two_mul_cos_add_sq_pos hρ t)]
      have h3 := mul_lt_mul_of_pos_right ht hDβ
      have h4 : boost ρ β * (1 + ρ ^ 2 - 2 * ρ * β) = (1 + ρ ^ 2) * β - 2 * ρ :=
        div_mul_cancel₀ _ hDβ.ne'
      rw [h4] at h3
      nlinarith
    · rcases le_or_gt β (Real.cos (SumUnique.angle ρ t)) with hs | hs
      · rw [hcap t hs]
        exact ht
      · rw [hK'' t]
        show boost ρ (K 0 (SumUnique.angle ρ t) 0) < 0
        have h5 := h2 _ hs.le
        exact div_neg_of_neg_of_pos (by nlinarith) (boost_den_pos hρ0.le hρ1 (hx1 _))
  have hmorse : IsCoordMorse K' N := by
    refine hK.of_comp (fun p => !₂[boost ρ (p 0), boostScale ρ (p 0) * p 1,
        boostScale ρ (p 0) * p 2]) (SumUnique.angle ρ) (boost ρ)
      (fun m => (1 - ρ ^ 2) ^ 2 / (1 + ρ ^ 2 - 2 * ρ * m) ^ 2) (Set.Iic 1)
      (hφc.of_le (by norm_cast)) (SumUnique.deriv_angle_pos hρ) (surjective_angle hρ) hx1
      (fun m hm => hasDerivAt_boost (boost_den_pos hρ0.le hρ1 hm).ne')
      (fun m hm => div_pos (pow_pos hρ2 2) (pow_pos (boost_den_pos hρ0.le hρ1 hm) 2))
      (fun m hm => (differentiableAt_const _).div
        (((differentiableAt_const _).sub
          ((differentiableAt_const _).mul differentiableAt_id)).pow 2)
        (pow_ne_zero 2 (boost_den_pos hρ0.le hρ1 hm).ne')) ?_ hK'' (fun t => by rw [hK'' t]; rfl)
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ h
    have g0 : boost ρ (K 0 s 0) = boost ρ (K 0 t 0) :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have g1 : boostScale ρ (K 0 s 0) * K 0 s 1 = boostScale ρ (K 0 t 0) * K 0 t 1 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    have g2 : boostScale ρ (K 0 s 0) * K 0 s 2 = boostScale ρ (K 0 t 0) * K 0 t 2 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    have e0 := boost_injOn hρ0.le hρ1 (hx1 s) (hx1 t) g0
    rw [e0] at g1 g2
    have hS := (boostScale_pos hρ0.le hρ1 (hx1 t)).ne'
    ext j
    fin_cases j
    · exact e0
    · exact mul_left_cancel₀ hS g1
    · exact mul_left_cancel₀ hS g2
  exact ⟨K', ir.trans hiso, hmorse, hcapped⟩

/-- **A capped representative with the fewest maxima.**  Every knot in `ℝ³` is isotopic to a
right-capped knot on which the first coordinate has only non-degenerate critical points and has
a local maximum at exactly as many points as the bridge number of the knot. -/
theorem exists_isotopic_isRightCapped_isCoordMorse
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      k.IsotopicB K ∧ IsRightCapped (k 0) ∧ IsCoordMorse k (bridgeNumber K) := by
  obtain ⟨K₀, i0, m0⟩ := exists_isotopic_isCoordMorse K
  obtain ⟨K₁, a', a, i1, m1, ha'0, ha'a, ha1, h0, h1, h2, h4, h5⟩ := exists_isotopic_normal K₀ m0
  obtain ⟨K₂, i2, m2, c1, c2, e1, e2⟩ := exists_isotopic_cos K₁ m1 ha'0 ha'a
    (show a < (2 * a + 1) / 3 by linarith) (show (2 * a + 1) / 3 < 1 by linarith) h0 h1 h2 h4 h5
  have h4' : ∀ t, a' < Real.cos t → 0 < deriv (fun s => K₂ 0 s 1) t := by
    have e : (fun s => K₂ 0 s 1) = fun s => K₁ 0 s 1 := funext e1
    rw [e]
    exact h4
  obtain ⟨K₃, i3, m3, d1, d2⟩ := exists_isotopic_circle K₂ m2 ha'0
    (show a' < (2 * a + 1) / 3 by linarith)
    (show (2 * a + 1) / 3 < (a + 1) / 2 by linarith)
    (show (a + 1) / 2 < (a + 2) / 3 by linarith) (show (a + 2) / 3 < 1 by linarith) c1 c2 h4'
  obtain ⟨K₄, i4, m4, hcap⟩ := exists_isotopic_isRightCapped_of_circle K₃ m3
    (show (0 : ℝ) ≤ (a + 2) / 3 by linarith) (show (a + 2) / 3 < 1 by linarith) d1 d2
  exact ⟨K₄, ((((i0.trans i1).trans i2).trans i3).trans i4).symm, hcap, m4⟩

end BridgeSum

/-- **Subadditivity of the bridge number.**  If the knot `K` is a connected sum of the knots `K₁`
and `K₂`, then `b(K) + 1 ≤ b(K₁) + b(K₂)`: capped representatives of the summands with the
fewest maxima glue to a representative of `K` on which the two outermost maxima have merged. -/
theorem bridgeNumber_add_one_le_of_isConnectedSum
    {K₁ K₂ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsConnectedSum K₁ K₂ K) : bridgeNumber K + 1 ≤ bridgeNumber K₁ + bridgeNumber K₂ := by
  obtain ⟨k₁, i₁, c₁, m₁, e₁⟩ := BridgeSum.exists_isotopic_isRightCapped_isCoordMorse K₁
  obtain ⟨k₂, i₂, c₂, m₂, e₂⟩ := BridgeSum.exists_isotopic_isRightCapped_isCoordMorse K₂
  exact bridgeNumber_add_one_le_of_isRightCapped h i₁ c₁ m₁ e₁ i₂ c₂ m₂ e₂

/-- **Subadditivity of the bridge number for several summands.**  If the knot `K` is a connected
sum of the knots of the list `Ps`, then `b(K) + m ≤ b(P₁) + ⋯ + b(Pₘ) + 1`, where `m` is the
number of summands: each summand contributes its bridge number less one. -/
theorem bridgeNumber_add_length_le_of_isIteratedConnectedSum :
    ∀ {Ps : List (Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)}
      {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1},
      IsIteratedConnectedSum Ps K →
        bridgeNumber K + Ps.length ≤ (Ps.map bridgeNumber).sum + 1
  | [], K, h => by
    have e : bridgeNumber K = 1 := (bridgeNumber_eq_of_isotopic h).trans bridgeNumber_unknot
    simp [e]
  | [P], K, h => by
    have e : bridgeNumber K = bridgeNumber P := bridgeNumber_eq_of_isotopic h
    simp [e]
  | P :: Q :: Ps, K, h => by
    obtain ⟨K', h', hs⟩ := h
    have h1 := bridgeNumber_add_one_le_of_isConnectedSum hs
    have h2 := bridgeNumber_add_length_le_of_isIteratedConnectedSum h'
    simp only [List.length_cons, List.map_cons, List.sum_cons] at h2 ⊢
    omega

end Knot
