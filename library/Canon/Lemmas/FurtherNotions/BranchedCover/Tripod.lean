/-
The quotient of space by the half-turns about the three axes.
-/
import Canon.Lemmas.Topology.BranchedCover.FiniteGroup
import Canon.Lemmas.Topology.BranchedCover.SheetCount
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# A branched covering over a vertex

The map `(x, y, z) ↦ (x² - y², y² - z², x y z)` of space is the quotient by the four rotations
that change an even number of signs.  It is branched over the image of the three axes, which is
three half-lines from the origin.  At the origin the index of branching is four, and no chart takes
the branch set to an axis.

## Main results

* `FurtherNotions.tripodMap_eq_iff`, `FurtherNotions.surjective_tripodMap`: the map is this quotient.
* `FurtherNotions.isBranchedCovering_tripodMap`: it is a branched covering.
* `FurtherNotions.ncard_preimage_tripodMap`: it has four sheets.
* `FurtherNotions.hasIndexOfBranching_tripodMap`: the index at the vertex.
* `FurtherNotions.not_exists_chart_tripod`: there is no flat chart at the vertex.
-/

open Set Metric Topology

namespace FurtherNotions

/-- The quotient map of space by the rotations that change an even number of signs. -/
def tripodMap (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 ^ 2 - p.2.1 ^ 2, p.2.1 ^ 2 - p.2.2 ^ 2, p.1 * p.2.1 * p.2.2)

/-- The image of the three axes: three half-lines from the origin. -/
def tripod : Set (ℝ × ℝ × ℝ) :=
  {q | ∃ s : ℝ, 0 ≤ s ∧ (q = (s, 0, 0) ∨ q = (-s, s, 0) ∨ q = (0, -s, 0))}

theorem continuous_tripodMap : Continuous tripodMap := by
  unfold tripodMap
  fun_prop

theorem tripodMap_zero : tripodMap 0 = 0 := by
  simp [tripodMap]

theorem zero_mem_tripod : (0 : ℝ × ℝ × ℝ) ∈ tripod :=
  ⟨0, le_rfl, .inl rfl⟩

/-- Three non-negative numbers are determined by their differences and their product. -/
private theorem eq_of_mul_eq {a b c a' b' c' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ha' : 0 ≤ a') (hb' : 0 ≤ b') (hc' : 0 ≤ c') (h1 : a - b = a' - b') (h2 : b - c = b' - c')
    (h : a * b * c = a' * b' * c') : c = c' := by
  have key : ∀ {a b c a' b' c' : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ c → a - b = a' - b' → b - c = b' - c' →
      c < c' → a * b * c < a' * b' * c' := fun ha hb hc h1 h2 h =>
    mul_lt_mul'' (mul_lt_mul'' (by linarith) (by linarith) ha hb) h (mul_nonneg ha hb) hc
  rcases lt_trichotomy c c' with h3 | h3 | h3
  · exact absurd h (key ha hb hc h1 h2 h3).ne
  · exact h3
  · exact absurd h (key ha' hb' hc' h1.symm h2.symm h3).ne'

/-- **The fibres** are the orbits of the rotations that change an even number of signs. -/
theorem tripodMap_eq_iff {x y z x' y' z' : ℝ} :
    tripodMap (x', y', z') = tripodMap (x, y, z) ↔
      (x', y', z') = (x, y, z) ∨ (x', y', z') = (x, -y, -z) ∨ (x', y', z') = (-x, y, -z) ∨
        (x', y', z') = (-x, -y, z) := by
  simp only [tripodMap, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hz : z' ^ 2 = z ^ 2 := eq_of_mul_eq (sq_nonneg x') (sq_nonneg y') (sq_nonneg z')
      (sq_nonneg x) (sq_nonneg y) (sq_nonneg z) h1 h2 (by rw [← mul_pow, ← mul_pow, h3]; ring)
    have hy : y' ^ 2 = y ^ 2 := by linarith
    have hx : x' ^ 2 = x ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hx with hx | hx <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hy with hy | hy <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hz with hz | hz <;>
    rw [hx, hy, hz] at h3 ⊢
    all_goals first
      | (simp; done)
      | rcases mul_eq_zero.1 (show x * y * z = 0 by linarith) with h4 | rfl
        · rcases mul_eq_zero.1 h4 with rfl | rfl <;> simp
        · simp
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
      refine ⟨?_, ?_, ?_⟩ <;> ring

/-- The quotient map is onto. -/
theorem surjective_tripodMap : Function.Surjective tripodMap := by
  rintro ⟨u, v, w⟩
  obtain ⟨c, h1, h2, h3, hc⟩ : ∃ c, 0 ≤ c ∧ 0 ≤ c + v ∧ 0 ≤ c + v + u ∧
      (c + v + u) * (c + v) * c = w ^ 2 := by
    set c₀ := max 0 (max (-v) (-v - u))
    have h1 : 0 ≤ c₀ := le_max_left ..
    have h2 : -v ≤ c₀ := (le_max_left ..).trans (le_max_right ..)
    have h3 : -v - u ≤ c₀ := (le_max_right ..).trans (le_max_right ..)
    have h0 : (c₀ + v + u) * (c₀ + v) * c₀ = 0 := by
      rcases max_choice 0 (max (-v) (-v - u)) with h | h
      · rw [show c₀ = 0 from h, mul_zero]
      · rcases max_choice (-v) (-v - u) with h' | h'
        · rw [show c₀ = -v from h.trans h']; ring
        · rw [show c₀ = -v - u from h.trans h']; ring
    obtain ⟨d, hd, hwd⟩ : ∃ d, 1 ≤ d ∧ w ^ 2 ≤ d := ⟨1 + w ^ 2, by nlinarith, by linarith⟩
    have h4 : w ^ 2 ≤ (c₀ + d + v + u) * (c₀ + d + v) * (c₀ + d) :=
      calc w ^ 2 ≤ d * d * d := by nlinarith
        _ ≤ _ := mul_le_mul (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))
          (by linarith) (by linarith) (mul_nonneg (by linarith) (by linarith))
    obtain ⟨c, hc, hcw⟩ := intermediate_value_Icc (f := fun c => (c + v + u) * (c + v) * c)
      (show c₀ ≤ c₀ + d by linarith) (by fun_prop)
      (show w ^ 2 ∈ Icc _ _ from ⟨h0.trans_le (sq_nonneg w), h4⟩)
    exact ⟨c, by linarith [hc.1], by linarith [hc.1], by linarith [hc.1], hcw⟩
  have hw : √(c + v + u) * √(c + v) * √c = |w| := by
    rw [← Real.sqrt_mul h3, ← Real.sqrt_mul (mul_nonneg h3 h2), hc, Real.sqrt_sq_eq_abs]
  rcases abs_choice w with h | h
  · refine ⟨(√(c + v + u), √(c + v), √c), ?_⟩
    simp only [tripodMap, Real.sq_sqrt h1, Real.sq_sqrt h2, Real.sq_sqrt h3, hw, h]
    simp
  · refine ⟨(-√(c + v + u), √(c + v), √c), ?_⟩
    simp only [tripodMap, neg_sq, Real.sq_sqrt h1, Real.sq_sqrt h2, Real.sq_sqrt h3, neg_mul, hw, h]
    simp

/-- The quotient map is proper. -/
theorem isProperMap_tripodMap : IsProperMap tripodMap := by
  refine isProperMap_iff_isCompact_preimage.2 ⟨continuous_tripodMap, fun {K} hK => ?_⟩
  obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
  refine isCompact_of_isClosed_isBounded (hK.isClosed.preimage continuous_tripodMap)
    (isBounded_iff_forall_norm_le.2 ⟨5 * C + 1, fun p hp => ?_⟩)
  obtain ⟨h1, h2, h3⟩ : |p.1 ^ 2 - p.2.1 ^ 2| ≤ C ∧ |p.2.1 ^ 2 - p.2.2 ^ 2| ≤ C ∧
      |p.1 * p.2.1 * p.2.2| ≤ C := by
    simpa [tripodMap, Prod.norm_def] using hC _ hp
  have h0 : 0 ≤ C := (abs_nonneg _).trans h1
  rw [abs_le] at h1 h2
  have h3' : p.1 ^ 2 * p.2.1 ^ 2 * p.2.2 ^ 2 ≤ C ^ 2 := by
    rw [← mul_pow, ← mul_pow, ← sq_abs]
    gcongr
  have hz : p.2.2 ^ 2 ≤ 3 * C + 1 := by
    by_contra! h
    have h4 : (C + 1) * (C + 1) * (C + 1) ≤ p.1 ^ 2 * p.2.1 ^ 2 * p.2.2 ^ 2 := by
      gcongr <;> linarith
    nlinarith
  have key : ∀ a : ℝ, a ^ 2 ≤ 5 * C + 1 → |a| ≤ 5 * C + 1 := fun a ha =>
    abs_le_of_sq_le_sq (ha.trans (by nlinarith)) (by linarith)
  exact max_le (key _ (by linarith)) (max_le (key _ (by linarith)) (key _ (by linarith)))

/-- The axes are the points over the three half-lines. -/
theorem tripodMap_mem_tripod_iff {x y z : ℝ} : tripodMap (x, y, z) ∈ tripod ↔
    (y = 0 ∧ z = 0) ∨ (x = 0 ∧ z = 0) ∨ x = 0 ∧ y = 0 := by
  constructor
  · rintro ⟨s, hs, h⟩
    have h0 : ∀ {a : ℝ}, a ^ 2 ≤ 0 → a = 0 := fun h => pow_eq_zero_iff two_ne_zero |>.1
      (h.antisymm (sq_nonneg _))
    have hx := sq_nonneg x
    have hy := sq_nonneg y
    have hz := sq_nonneg z
    simp only [tripodMap, Prod.mk.injEq, mul_eq_zero] at h
    rcases h with ⟨h1, h2, (rfl | rfl) | rfl⟩ | ⟨h1, h2, (rfl | rfl) | rfl⟩ |
      ⟨h1, h2, (rfl | rfl) | rfl⟩ <;>
      first
      | exact .inl ⟨h0 (by linarith), h0 (by linarith)⟩
      | exact .inr (.inl ⟨h0 (by linarith), h0 (by linarith)⟩)
      | exact .inr (.inr ⟨h0 (by linarith), h0 (by linarith)⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨x ^ 2, sq_nonneg x, .inl (by simp [tripodMap])⟩
    · exact ⟨y ^ 2, sq_nonneg y, .inr (.inl (by simp [tripodMap]))⟩
    · exact ⟨z ^ 2, sq_nonneg z, .inr (.inr (by simp [tripodMap]))⟩


/-- A convex open set in space stays connected when the three axes are taken away. -/
theorem isConnected_diff_axes {V : Set (ℝ × ℝ × ℝ)} (hV : IsOpen V) (hc : Convex ℝ V)
    (hne : V.Nonempty) : IsConnected (V \ tripodMap ⁻¹' tripod) := by
  let L : ℝ → ℝ → ℝ → ℝ × ℝ × ℝ →L[ℝ] ℝ := fun a b c =>
    a • .fst .. + (b • .fst .. + c • .snd ..) ∘L .snd ..
  have hLq : ∀ a b c q, L a b c q = a * q.1 + (b * q.2.1 + c * q.2.2) := fun _ _ _ _ => rfl
  have hL : ∀ a b c, a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 → Dense {q | L a b c q ≠ 0} := fun a b c h => by
    refine (dense_compl_singleton (0 : ℝ)).preimage (ContinuousLinearMap.isOpenMap_of_ne_zero _ ?_)
    intro h0
    have h1 := DFunLike.congr_fun h0 (1, 0, 0)
    have h2 := DFunLike.congr_fun h0 (0, 1, 0)
    have h3 := DFunLike.congr_fun h0 (0, 0, 1)
    simp [hLq] at h1 h2 h3
    tauto
  have ho : ∀ a b c, IsOpen {q | L a b c q ≠ 0} := fun a b c =>
    isOpen_compl_singleton.preimage (L a b c).continuous
  -- the points that are seen from a point `p` off the axes
  let S : ℝ × ℝ × ℝ → Set (ℝ × ℝ × ℝ) := fun p =>
    {q | L p.2.1 (-p.1) 0 q ≠ 0} ∩ {q | L p.2.2 0 (-p.1) q ≠ 0} ∩ {q | L 0 p.2.2 (-p.2.1) q ≠ 0}
  have hSo : ∀ p, IsOpen (S p) := fun p => ((ho ..).inter (ho ..)).inter (ho ..)
  have hS : ∀ p ∉ tripodMap ⁻¹' tripod, Dense (S p) := fun ⟨x, y, z⟩ hp => by
    rw [mem_preimage, tripodMap_mem_tripod_iff] at hp
    refine ((hL _ _ _ ?_).inter_of_isOpen_left (hL _ _ _ ?_) (ho ..)).inter_of_isOpen_right
      (hL _ _ _ ?_) (ho ..) <;> simp <;> tauto
  have hseg : ∀ p ∈ V \ tripodMap ⁻¹' tripod, ∀ q ∈ V ∩ S p,
      segment ℝ p q ⊆ V \ tripodMap ⁻¹' tripod := by
    rintro ⟨x, y, z⟩ ⟨hp, hpB⟩ ⟨x', y', z'⟩ ⟨hq, hqS⟩ _ ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨hc hp hq ha hb hab, fun h => ?_⟩
    have hb0 : b ≠ 0 := by
      rintro rfl
      obtain rfl : a = 1 := by simpa using hab
      exact hpB (by simpa using h)
    simp only [S, hLq, mem_inter_iff, mem_ofPred_eq, ne_eq] at hqS
    obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ : (a * y + b * y' = 0 ∧ a * z + b * z' = 0) ∨
        (a * x + b * x' = 0 ∧ a * z + b * z' = 0) ∨ a * x + b * x' = 0 ∧ a * y + b * y' = 0 :=
      tripodMap_mem_tripod_iff.1 h
    · exact hqS.2 (mul_left_cancel₀ hb0 (by linear_combination z * h1 - y * h2))
    · exact hqS.1.2 (mul_left_cancel₀ hb0 (by linear_combination z * h1 - x * h2))
    · exact hqS.1.1 (mul_left_cancel₀ hb0 (by linear_combination y * h1 - x * h2))
  refine ⟨?_, isPreconnected_of_forall_pair fun p hp q hq => ?_⟩
  · obtain ⟨⟨x, y, z⟩, hV, hx, hy⟩ := ((hL 1 0 0 (by simp)).inter_of_isOpen_left
      (hL 0 1 0 (by simp)) (ho ..)).inter_open_nonempty V hV hne
    refine ⟨_, hV, fun h => ?_⟩
    simp only [hLq, mem_ofPred_eq] at hx hy
    rcases tripodMap_mem_tripod_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hx hy
  · obtain ⟨c, hcV, hcp, hcq⟩ := ((hS p hp.2).inter_of_isOpen_left (hS q hq.2)
      (hSo p)).inter_open_nonempty V hV hne
    exact ⟨segment ℝ p c ∪ segment ℝ q c,
      union_subset (hseg p hp c ⟨hcV, hcp⟩) (hseg q hq c ⟨hcV, hcq⟩), .inl (left_mem_segment ..),
      .inr (left_mem_segment ..), (convex_segment _ _).isPreconnected.union c (right_mem_segment ..)
        (right_mem_segment ..) (convex_segment _ _).isPreconnected⟩

/-- **The quotient map of space by the four rotations is a branched covering** over the three
half-lines. -/
theorem isBranchedCovering_tripodMap : IsBranchedCovering tripodMap tripod := by
  let _ : MulAction (ℤˣ × ℤˣ) (ℝ × ℝ × ℝ) :=
    { smul g p := (g.1 • p.1, g.2 • p.2.1, (g.1 * g.2) • p.2.2)
      one_smul p := show ((1 : ℤˣ) • p.1, (1 : ℤˣ) • p.2.1, ((1 : ℤˣ) * 1) • p.2.2) = p by simp
      mul_smul g h p := show ((g.1 * h.1) • p.1, (g.2 * h.2) • p.2.1,
          (g.1 * h.1 * (g.2 * h.2)) • p.2.2) = (g.1 • h.1 • p.1, g.2 • h.2 • p.2.1,
            (g.1 * g.2) • (h.1 * h.2) • p.2.2) by
        rw [mul_smul, mul_smul, mul_mul_mul_comm, mul_smul] }
  have hsmul : ∀ (g : ℤˣ × ℤˣ) (p : ℝ × ℝ × ℝ),
      g • p = (g.1 • p.1, g.2 • p.2.1, (g.1 * g.2) • p.2.2) := fun _ _ => rfl
  have : ContinuousConstSMul (ℤˣ × ℤˣ) (ℝ × ℝ × ℝ) := ⟨fun g => by
    simp only [hsmul]
    fun_prop⟩
  refine (isProperMap_tripodMap.isClosedMap.isQuotientMap continuous_tripodMap
    surjective_tripodMap).isBranchedCovering (G := ℤˣ × ℤˣ) ?_ ?_ fun x N hN => ?_
  · rintro ⟨x', y', z'⟩ ⟨x, y, z⟩
    rw [tripodMap_eq_iff, MulAction.mem_orbit_iff]
    constructor
    · rintro (h | h | h | h)
      · exact ⟨(1, 1), by simp [hsmul, h]⟩
      · exact ⟨(1, -1), by simp [hsmul, h]⟩
      · exact ⟨(-1, 1), by simp [hsmul, h]⟩
      · exact ⟨(-1, -1), by simp [hsmul, h]⟩
    · rintro ⟨⟨a, b⟩, h⟩
      rw [← h]
      obtain rfl | rfl := Int.units_eq_one_or a <;> obtain rfl | rfl := Int.units_eq_one_or b <;>
        simp [hsmul]
  · rintro ⟨x, y, z⟩ h
    rw [tripodMap_mem_tripod_iff] at h
    refine (Subgroup.eq_bot_iff_forall _).2 ?_
    rintro ⟨a, b⟩ hg
    rw [MulAction.mem_stabilizer_iff, hsmul] at hg
    obtain rfl | rfl := Int.units_eq_one_or a <;> obtain rfl | rfl := Int.units_eq_one_or b <;>
      simp [neg_eq_self] at hg ⊢ <;> tauto
  · obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 hN
    exact ⟨_, hrN, isOpen_ball, mem_ball_self hr,
      isConnected_diff_axes isOpen_ball (convex_ball x r) ⟨x, mem_ball_self hr⟩⟩


/-- **Off the three half-lines the map has four sheets.** -/
theorem ncard_preimage_tripodMap {q : ℝ × ℝ × ℝ} (hq : q ∉ tripod) :
    (tripodMap ⁻¹' {q}).ncard = 4 := by
  obtain ⟨⟨x, y, z⟩, rfl⟩ := surjective_tripodMap q
  have hyz : y = 0 → z ≠ 0 := fun hy hz =>
    hq ⟨x ^ 2, sq_nonneg x, .inl (by simp [tripodMap, hy, hz])⟩
  have hxz : x = 0 → z ≠ 0 := fun hx hz =>
    hq ⟨y ^ 2, sq_nonneg y, .inr (.inl (by simp [tripodMap, hx, hz]))⟩
  have hxy : x = 0 → y ≠ 0 := fun hx hy =>
    hq ⟨z ^ 2, sq_nonneg z, .inr (.inr (by simp [tripodMap, hx, hy]))⟩
  have h : tripodMap ⁻¹' {tripodMap (x, y, z)} =
      {(x, y, z), (x, -y, -z), (-x, y, -z), (-x, -y, z)} := by
    ext ⟨x', y', z'⟩
    exact tripodMap_eq_iff
  rw [h, ncard_insert_of_notMem, ncard_insert_of_notMem, ncard_pair]
  all_goals
    simp only [ne_eq, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq, self_eq_neg, neg_eq_self,
      true_and, and_true]
    tauto

/-- Over the three half-lines the map has two sheets, outside their common end. -/
theorem ncard_preimage_tripodMap_of_mem {q : ℝ × ℝ × ℝ} (hq : q ∈ tripod) (h0 : q ≠ 0) :
    (tripodMap ⁻¹' {q}).ncard = 2 := by
  obtain ⟨s, hs, h⟩ := hq
  have hs' : √s ≠ 0 := fun e => h0 <| by
    rw [(Real.sqrt_eq_zero hs).1 e] at h
    exact (by simpa using h : q = (0, 0, 0))
  rcases h with rfl | rfl | rfl
  · rw [show tripodMap ⁻¹' {(s, 0, 0)} = {(√s, 0, 0), (-√s, 0, 0)} from ?_, ncard_pair]
    · simpa [self_eq_neg] using hs'
    · ext ⟨x', y', z'⟩
      rw [mem_preimage, mem_singleton_iff,
        show ((s, 0, 0) : ℝ × ℝ × ℝ) = tripodMap (√s, 0, 0) by simp [tripodMap, Real.sq_sqrt hs],
        tripodMap_eq_iff]
      simp
  · rw [show tripodMap ⁻¹' {(-s, s, 0)} = {(0, √s, 0), (0, -√s, 0)} from ?_, ncard_pair]
    · simpa [self_eq_neg] using hs'
    · ext ⟨x', y', z'⟩
      rw [mem_preimage, mem_singleton_iff,
        show ((-s, s, 0) : ℝ × ℝ × ℝ) = tripodMap (0, √s, 0) by simp [tripodMap, Real.sq_sqrt hs],
        tripodMap_eq_iff]
      simp
      tauto
  · rw [show tripodMap ⁻¹' {(0, -s, 0)} = {(0, 0, √s), (0, 0, -√s)} from ?_, ncard_pair]
    · simpa [self_eq_neg] using hs'
    · ext ⟨x', y', z'⟩
      rw [mem_preimage, mem_singleton_iff,
        show ((0, -s, 0) : ℝ × ℝ × ℝ) = tripodMap (0, 0, √s) by simp [tripodMap, Real.sq_sqrt hs],
        tripodMap_eq_iff]
      simp
      tauto

/-- Over the common end of the half-lines there is one point. -/
theorem preimage_tripodMap_zero : tripodMap ⁻¹' {0} = {0} := by
  ext ⟨x, y, z⟩
  have h := tripodMap_eq_iff (x := 0) (y := 0) (z := 0) (x' := x) (y' := y) (z' := z)
  simp only [neg_zero, or_self] at h
  rwa [show tripodMap (0, 0, 0) = 0 from tripodMap_zero] at h

/-- The boxes about the vertex. -/
def tripodBox (r : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Ioo (-r ^ 2) (r ^ 2) ×ˢ Ioo (-r ^ 2) (r ^ 2) ×ˢ Ioo (-r ^ 3) (r ^ 3)

/-- The preimage of a box about the vertex is connected. -/
theorem isPathConnected_preimage_tripodBox {r : ℝ} (hr : 0 < r) :
    IsPathConnected (tripodMap ⁻¹' tripodBox r) := by
  have key : ∀ {u t : ℝ} {n : ℕ}, 0 ≤ t → t ≤ 1 → u ∈ Ioo (-r ^ n) (r ^ n) →
      t ^ n * u ∈ Ioo (-r ^ n) (r ^ n) := fun {u t n} h0 h1 hu => by
    refine abs_lt.1 ((abs_mul _ _).trans_lt (lt_of_le_of_lt ?_ (abs_lt.2 hu)))
    exact mul_le_of_le_one_left (abs_nonneg u) (by
      rw [abs_of_nonneg (pow_nonneg h0 n)]
      exact pow_le_one₀ h0 h1)
  refine StarConvex.isPathConnected (a := 0) (starConvex_zero_iff.2 fun p hp t h0 h1 => ?_) ?_
  · have h : tripodMap (t • p) =
        (t ^ 2 * (tripodMap p).1, t ^ 2 * (tripodMap p).2.1, t ^ 3 * (tripodMap p).2.2) := by
      simp only [tripodMap, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_⟩ <;> ring
    rw [mem_preimage, h]
    exact ⟨key h0 h1 hp.1, key h0 h1 hp.2.1, key h0 h1 hp.2.2⟩
  · rw [mem_preimage, tripodMap_zero]
    simp [tripodBox, hr]

/-- **The index of branching at the vertex** is four. -/
theorem hasIndexOfBranching_tripodMap : HasIndexOfBranching tripodMap tripod 0 4 := by
  rw [isBranchedCovering_tripodMap.hasIndexOfBranching_iff isProperMap_tripodMap, tripodMap_zero]
  refine ⟨by norm_num, zero_mem_tripod, fun W hW => ?_⟩
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.1 hW
  obtain ⟨r, hr, hr1, hrε⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ r < ε :=
    ⟨min 1 (ε / 2), by positivity, min_le_left .., (min_le_right ..).trans_lt (by linarith)⟩
  have hpow : ∀ n : ℕ, n ≠ 0 → r ^ n < ε := fun n hn => (pow_le_of_le_one hr.le hr1 hn).trans_lt hrε
  have hO : IsOpen (tripodBox r) := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
  have h0 : (0 : ℝ × ℝ × ℝ) ∈ tripodBox r := by simp [tripodBox, hr]
  have hcomp : connectedComponentIn (tripodMap ⁻¹' tripodBox r) 0 = tripodMap ⁻¹' tripodBox r :=
    (isPathConnected_preimage_tripodBox hr).isConnected.isPreconnected.connectedComponentIn
      (by rwa [mem_preimage, tripodMap_zero])
  refine ⟨tripodBox r, fun q hq => hεW ?_, hO, h0, ?_, ?_⟩
  · have h : ∀ {u : ℝ} {n : ℕ}, n ≠ 0 → u ∈ Ioo (-r ^ n) (r ^ n) → dist u 0 < ε := fun hn hu => by
      rw [dist_zero_right, Real.norm_eq_abs]
      exact (abs_lt.2 hu).trans (hpow _ hn)
    exact max_lt (h two_ne_zero hq.1) (max_lt (h two_ne_zero hq.2.1) (h three_ne_zero hq.2.2))
  · exact (isConnected_Ioo (neg_lt_self (by positivity))).prod
      ((isConnected_Ioo (neg_lt_self (by positivity))).prod
        (isConnected_Ioo (neg_lt_self (by positivity))))
  · intro q hq hqB
    rw [hcomp, inter_eq_right.2 (preimage_mono (singleton_subset_iff.2 hq))]
    exact ncard_preimage_tripodMap hqB

/-- Of three points different from a given one, two are joined by a segment that avoids it. -/
private theorem exists_notMem_segment {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {t₀ : F}
    {t : Fin 3 → F} (ht : ∀ i, t i ≠ t₀) : ∃ i j, i ≠ j ∧ t₀ ∉ segment ℝ (t i) (t j) := by
  by_contra! h
  have hray : ∀ i j, i ≠ j → SameRay ℝ (t₀ - t i) (t j - t₀) := fun i j hij =>
    mem_segment_iff_sameRay.1 (h i j hij)
  have h02 : SameRay ℝ (t₀ - t 0) (t₀ - t 2) := (hray 0 1 (by decide)).trans
    (by simpa using (hray 1 2 (by decide)).neg) fun h1 => absurd (sub_eq_zero.1 h1) (ht 1)
  have h3 := h02.symm.trans (hray 0 2 (by decide)) fun h1 => absurd (sub_eq_zero.1 h1).symm (ht 0)
  rw [← neg_sub] at h3
  exact ht 2 (sub_eq_zero.1 (eq_zero_of_sameRay_self_neg h3.symm))

/-- **There is no flat chart at the vertex**: no local coordinates of space take the three
half-lines to an axis. -/
theorem not_exists_chart_tripod {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : OpenPartialHomeomorph (ℝ × ℝ × ℝ) (ℂ × F)) (h0 : 0 ∈ e.source) :
    ¬ ∀ q ∈ e.source, q ∈ tripod ↔ (e q).1 = 0 := fun h => by
  obtain ⟨t₀, he0⟩ : ∃ t₀, e 0 = (0, t₀) :=
    ⟨_, Prod.ext ((h 0 h0).1 zero_mem_tripod) rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    (e.open_target.preimage (by fun_prop : Continuous fun t : F => ((0 : ℂ), t))) t₀
    (by rw [mem_preimage, ← he0]; exact e.map_source h0)
  -- the half-lines and linear forms that separate them
  let v : Fin 3 → ℝ × ℝ × ℝ := ![(1, 0, 0), (-1, 1, 0), (0, -1, 0)]
  let ℓ : Fin 3 → ℝ × ℝ × ℝ → ℝ := fun i q => ![2, -1, -1] i * q.1 + ![1, 1, -2] i * q.2.1
  have hℓc : ∀ i, Continuous (ℓ i) := fun i => by fun_prop
  have hv : ∀ i, ∀ s : ℝ, 0 ≤ s → s • v i ∈ tripod := fun i s hs =>
    ⟨s, hs, by fin_cases i <;> simp [v]⟩
  have hpos : ∀ i, ∀ s : ℝ, 0 < s → 0 < ℓ i (s • v i) := fun i s hs => by
    fin_cases i <;> simp [v, ℓ] <;> linarith
  have hneg : ∀ i j, ∀ s : ℝ, i ≠ j → 0 < s → ℓ i (s • v j) < 0 := fun i j s hij hs => by
    fin_cases i <;> fin_cases j <;> simp [v, ℓ] at hij ⊢ <;> linarith
  have hzero : ∀ i, ∀ q ∈ tripod, ℓ i q = 0 → q = 0 := by
    rintro i q ⟨s, -, hq⟩ h
    suffices s = 0 by
      subst this
      exact (by simpa using hq : q = (0, 0, 0))
    rcases hq with rfl | rfl | rfl <;> fin_cases i <;> simp [ℓ] at h <;> linarith
  -- a point on each of them near the vertex
  have hev : ∀ i, ∀ᶠ s in 𝓝[>] (0 : ℝ),
      s • v i ∈ e.source ∧ (e (s • v i)).2 ∈ ball t₀ ε := fun i => by
    have h1 : Filter.Tendsto (fun s : ℝ => s • v i) (𝓝[>] 0) (𝓝 0) :=
      ((by fun_prop : Continuous fun s : ℝ => s • v i).tendsto' 0 0 (zero_smul _ _)).mono_left
        nhdsWithin_le_nhds
    refine (h1.eventually (e.open_source.mem_nhds h0)).and ?_
    have h2 : Filter.Tendsto (fun q => (e q).2) (𝓝 0) (𝓝 t₀) := by
      have := (continuous_snd.tendsto (e 0)).comp (e.continuousAt h0)
      rwa [he0] at this
    exact (h2.comp h1).eventually (ball_mem_nhds t₀ hε)
  obtain ⟨s, hs, hs0⟩ := ((Filter.eventually_all.2 hev).and self_mem_nhdsWithin).exists
  have hes : ∀ i, e (s • v i) = (0, (e (s • v i)).2) := fun i =>
    Prod.ext ((h _ (hs i).1).1 (hv i s hs0.le)) rfl
  obtain ⟨i, j, hij, hseg⟩ := exists_notMem_segment (t₀ := t₀) (t := fun i => (e (s • v i)).2)
    fun i hi => (hpos i s hs0).ne' <| by
      rw [e.injOn (hs i).1 h0 ((hes i).trans (by rw [hi, he0]))]
      simp [ℓ]
  -- the segment between two of them runs through the vertex
  let σ : ℝ → F := AffineMap.lineMap (e (s • v i)).2 (e (s • v j)).2
  have hσ : ∀ r ∈ Icc (0 : ℝ) 1, ((0 : ℂ), σ r) ∈ e.target := fun r hr =>
    hball ((convex_ball t₀ ε).lineMap_mem (hs i).2 (hs j).2 hr)
  have hγ : ContinuousOn (fun r => ℓ i (e.symm (0, σ r))) (Icc 0 1) :=
    (hℓc i).comp_continuousOn (e.continuousOn_symm.comp
      (continuous_const.prodMk AffineMap.lineMap_continuous).continuousOn hσ)
  have h0' : e.symm (0, σ 0) = s • v i := by
    rw [show σ 0 = (e (s • v i)).2 from AffineMap.lineMap_apply_zero .., ← hes, e.left_inv (hs i).1]
  have h1' : e.symm (0, σ 1) = s • v j := by
    rw [show σ 1 = (e (s • v j)).2 from AffineMap.lineMap_apply_one .., ← hes, e.left_inv (hs j).1]
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' zero_le_one hγ
    ⟨(h1' ▸ hneg i j s hij hs0).le, (h0' ▸ hpos i s hs0).le⟩
  have her : e (e.symm (0, σ r)) = (0, σ r) := e.right_inv (hσ r hr)
  have hmem := (h _ (e.map_target (hσ r hr))).2 (by rw [her])
  rw [hzero i _ hmem hr0, he0] at her
  rw [segment_eq_image_lineMap] at hseg
  exact hseg ⟨r, hr, (congrArg Prod.snd her).symm⟩

end FurtherNotions
