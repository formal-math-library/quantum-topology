/-
A cobordism of genus one from the round unknot to itself.
-/
import Canon.Lemmas.Knot.Cobordism.HandleCylinder
import Canon.Lemmas.Surface.TorusSlab

/-!
# A cobordism of genus one

The cylinder with a handle (`Knot.HandleCylinder.carrier`) is a link cobordism from the round
unknot to itself.  Its part between the times `0` and `1` is homeomorphic to the part
`|y| ≤ √3 / 2` of the standard surface of genus one: the point `(x, y, z)` of the torus goes to
the point with `x₁ = x / √(1 - y²)`, `t = 1/2 + y / √(12 (1 - y²))` and `x₀` of the sign of `z`.

## Main results

* `Knot.LinkCobordism.exists_genus_one`: a link cobordism from the round unknot to itself whose
  surface has genus one and two boundary circles.
-/

open scoped ContDiff Topology

noncomputable section

namespace Knot.HandleCylinder

open Surface

/-- The square root of `G` with the sign of `f` is continuous when `G` vanishes with `f`. -/
theorem continuous_signed_sqrt {X : Type*} [TopologicalSpace X] {f G : X → ℝ} (hf : Continuous f)
    (hG : Continuous G) (h0 : ∀ x, f x = 0 → G x = 0) :
    Continuous fun x => if 0 ≤ f x then √(G x) else -√(G x) := by
  refine hG.sqrt.if ?_ hG.sqrt.neg
  intro x hx
  have : f x = 0 := (frontier_le_subset_eq continuous_const hf hx).symm
  simp [h0 x this]

theorem sq_signed_sqrt {a G : ℝ} (hG : 0 ≤ G) : (if 0 ≤ a then √G else -√G) ^ 2 = G := by
  split_ifs <;> simp [Real.sq_sqrt hG]

theorem sign_signed_sqrt {a G : ℝ} (hG : 0 ≤ G) (h0 : G = 0 → a = 0) :
    (0 ≤ (if 0 ≤ a then √G else -√G) ↔ 0 ≤ a) := by
  split_ifs with h
  · simp [h, Real.sqrt_nonneg]
  · have : 0 < G := hG.lt_of_ne fun he => h (h0 he.symm).ge
    have := Real.sqrt_pos.2 this
    constructor <;> intro h' <;> linarith

theorem signed_sqrt_sq (a : ℝ) : (if 0 ≤ a then √(a ^ 2) else -√(a ^ 2)) = a := by
  split_ifs with h
  · exact Real.sqrt_sq h
  · rw [Real.sqrt_sq_eq_abs, abs_of_neg (not_le.1 h), neg_neg]

/-- The time over the coordinate `y` of the torus. -/
def slabTime (y : ℝ) : ℝ := 1 / 2 + y / √(12 * (1 - y ^ 2))

/-- The coordinate `y` of the torus over a time. -/
def slabHeight (t : ℝ) : ℝ := √12 * (t - 1 / 2) * √(timeFactor t)

theorem one_sub_slabHeight_sq (t : ℝ) : 1 - slabHeight t ^ 2 = timeFactor t := by
  rw [slabHeight, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (timeFactor_pos t).le,
    timeFactor]
  have : (1 : ℝ) + 12 * (t - 1 / 2) ^ 2 ≠ 0 := by positivity
  field_simp
  ring

theorem timeFactor_slabTime {y : ℝ} (hy : y ^ 2 < 1) : timeFactor (slabTime y) = 1 - y ^ 2 := by
  rw [slabTime, timeFactor, add_sub_cancel_left, div_pow, Real.sq_sqrt (by linarith)]
  have : 1 - y ^ 2 ≠ 0 := by linarith
  field_simp
  ring

theorem slabHeight_slabTime {y : ℝ} (hy : y ^ 2 < 1) : slabHeight (slabTime y) = y := by
  rw [slabHeight, timeFactor_slabTime hy, slabTime, add_sub_cancel_left,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 12)]
  have h1 : √(12 : ℝ) ≠ 0 := by positivity
  have h2 : √(1 - y ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  field_simp

theorem slabTime_slabHeight (t : ℝ) : slabTime (slabHeight t) = t := by
  have h1 : √(12 : ℝ) ≠ 0 := by positivity
  have h2 : √(timeFactor t) ≠ 0 := (Real.sqrt_pos.2 (timeFactor_pos t)).ne'
  rw [slabTime, one_sub_slabHeight_sq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 12), slabHeight]
  field_simp
  ring

theorem slabTime_mem_Icc_iff {y : ℝ} (hy : y ^ 2 < 1) :
    (0 ≤ slabTime y ∧ slabTime y ≤ 1) ↔ |y| ≤ √3 / 2 := by
  have h : (0 ≤ slabTime y ∧ slabTime y ≤ 1) ↔ (y / √(12 * (1 - y ^ 2))) ^ 2 ≤ 1 / 4 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, sq_le_sq, abs_of_pos (by norm_num : (0:ℝ) < 1/2),
      abs_le, slabTime]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [h, div_pow, Real.sq_sqrt (by linarith), div_le_iff₀ (by linarith),
    show √3 / 2 = √(3 / 4) by
      rw [Real.sqrt_div (by norm_num) 4, show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)],
    ← Real.sqrt_sq_eq_abs, Real.sqrt_le_sqrt_iff (by norm_num)]
  constructor <;> intro h <;> linarith

theorem nonneg_iff_of_sq {u : ℝ} :
    0 ≤ u * (8 / 9 - u) ↔ 0 ≤ u ∧ u ≤ 8 / 9 := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => mul_nonneg h.1 (by linarith [h.2])⟩ <;>
    by_contra hu <;> nlinarith [not_le.1 hu]

theorem eq_standard_factor (x y : ℝ) :
    (1 - x ^ 2 - y ^ 2) * (x ^ 2 + y ^ 2 - 1 / 9) =
      (1 - x ^ 2 - y ^ 2) * (8 / 9 - (1 - x ^ 2 - y ^ 2)) := by ring

/-- The map from the slab of the torus to the surface. -/
def fromSlab (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) × ℝ :=
  (point₃
    (if 0 ≤ q 2 then √(profile (q 0 / √(1 - q 1 ^ 2)) (slabTime (q 1)))
      else -√(profile (q 0 / √(1 - q 1 ^ 2)) (slabTime (q 1))))
    (q 0 / √(1 - q 1 ^ 2)) 0, slabTime (q 1))

/-- The map from the surface to the slab of the torus. -/
def toSlab (p : EuclideanSpace ℝ (Fin 3) × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  point₃ (p.1 1 * √(timeFactor p.2)) (slabHeight p.2)
    (if 0 ≤ p.1 0 then √((1 - p.1 1 ^ 2) * timeFactor p.2 *
        (8 / 9 - (1 - p.1 1 ^ 2) * timeFactor p.2))
      else -√((1 - p.1 1 ^ 2) * timeFactor p.2 *
        (8 / 9 - (1 - p.1 1 ^ 2) * timeFactor p.2)))

/-- The slab of the torus. -/
def slab : Set (EuclideanSpace ℝ (Fin 3)) := {q | q ∈ standard 1 ∧ |q 1| ≤ √3 / 2}

theorem sq_lt_one {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ slab) : q 1 ^ 2 < 1 := by
  have h := hq.2
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [abs_nonneg (q 1), sq_abs (q 1), Real.sqrt_nonneg 3]

theorem slab_facts {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ slab) :
    (1 - (q 0 / √(1 - q 1 ^ 2)) ^ 2) * timeFactor (slabTime (q 1)) = 1 - q 0 ^ 2 - q 1 ^ 2 ∧
    0 ≤ profile (q 0 / √(1 - q 1 ^ 2)) (slabTime (q 1)) ∧
    (profile (q 0 / √(1 - q 1 ^ 2)) (slabTime (q 1)) = 0 ↔ q 2 = 0) := by
  have hy := sq_lt_one hq
  have hy' : 1 - q 1 ^ 2 ≠ 0 := by linarith
  set u := 1 - q 0 ^ 2 - q 1 ^ 2 with hu
  have hu' : (1 - (q 0 / √(1 - q 1 ^ 2)) ^ 2) * timeFactor (slabTime (q 1)) = u := by
    rw [timeFactor_slabTime hy, div_pow, Real.sq_sqrt (by linarith), hu]
    field_simp
    ring
  have hT := mem_standard_one_iff.1 hq.1
  rw [eq_standard_factor, ← hu] at hT
  have hu01 : 0 ≤ u ∧ u ≤ 8 / 9 := nonneg_iff_of_sq.1 (hT ▸ sq_nonneg _)
  have hs : 1 - (q 0 / √(1 - q 1 ^ 2)) ^ 2 = u / (1 - q 1 ^ 2) := by
    rw [← hu', timeFactor_slabTime hy, mul_div_assoc, div_self hy', mul_one]
  refine ⟨hu', ?_, ?_⟩
  · rw [profile, hu']
    exact mul_nonneg (hs ▸ div_nonneg hu01.1 (by linarith)) (holeFactor_nonneg_iff.2 hu01.2)
  · rw [profile, hu', mul_eq_zero, hs, div_eq_zero_iff, or_iff_left hy', holeFactor_eq_zero_iff,
      ← sq_eq_zero_iff (a := q 2), hT, mul_eq_zero]
    exact or_congr_right ⟨fun h => by linarith, fun h => by linarith⟩

theorem fromSlab_mem {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ slab) :
    fromSlab q ∈ carrier ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1} := by
  refine ⟨⟨by simp [fromSlab], ?_⟩, (slabTime_mem_Icc_iff (sq_lt_one hq)).2 hq.2⟩
  simp only [fromSlab, point₃_zero, point₃_one]
  exact sq_signed_sqrt (slab_facts hq).2.1

theorem surface_facts {p : EuclideanSpace ℝ (Fin 3) × ℝ} (hp : p ∈ carrier) :
    0 ≤ (1 - p.1 1 ^ 2) * timeFactor p.2 * (8 / 9 - (1 - p.1 1 ^ 2) * timeFactor p.2) ∧
    ((1 - p.1 1 ^ 2) * timeFactor p.2 * (8 / 9 - (1 - p.1 1 ^ 2) * timeFactor p.2) = 0 ↔
      p.1 0 = 0) := by
  have h0 : 0 ≤ profile (p.1 1) p.2 := hp.2 ▸ sq_nonneg _
  have hs : 0 ≤ 1 - p.1 1 ^ 2 := by linarith [sq_le_one_of_profile_nonneg h0]
  have hκ := timeFactor_pos p.2
  refine ⟨?_, ?_⟩
  · rw [nonneg_iff_of_sq]
    refine ⟨mul_nonneg hs hκ.le, ?_⟩
    by_contra hu
    rcases eq_or_ne (1 - p.1 1 ^ 2) 0 with hz | hz
    · rw [hz, zero_mul] at hu
      norm_num at hu
    · exact hu (holeFactor_nonneg_iff.1 (nonneg_of_mul_nonneg_right h0
        (hs.lt_of_ne (Ne.symm hz))))
  · rw [← sq_eq_zero_iff (a := p.1 0), hp.2, profile, mul_eq_zero, mul_eq_zero, mul_eq_zero,
      or_iff_left hκ.ne', holeFactor_eq_zero_iff]
    exact or_congr_right ⟨fun h => by linarith, fun h => by linarith⟩

theorem toSlab_mem {p : EuclideanSpace ℝ (Fin 3) × ℝ}
    (hp : p ∈ carrier ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1}) : toSlab p ∈ slab := by
  refine ⟨mem_standard_one_iff.2 ?_, ?_⟩
  · simp only [toSlab, point₃_zero, point₃_one, point₃_two]
    rw [sq_signed_sqrt (surface_facts hp.1).1, eq_standard_factor, mul_pow,
      Real.sq_sqrt (timeFactor_pos _).le, ← one_sub_slabHeight_sq p.2]
    ring
  · simp only [toSlab, point₃_one]
    have hy : slabHeight p.2 ^ 2 < 1 := by
      linarith [one_sub_slabHeight_sq p.2, timeFactor_pos p.2]
    rw [← slabTime_mem_Icc_iff hy, slabTime_slabHeight]
    exact hp.2

theorem fromSlab_toSlab {p : EuclideanSpace ℝ (Fin 3) × ℝ} (hp : p ∈ carrier) :
    fromSlab (toSlab p) = p := by
  have hκ := Real.sqrt_pos.2 (timeFactor_pos p.2)
  have hq : p.1 1 * √(timeFactor p.2) / √(1 - slabHeight p.2 ^ 2) = p.1 1 := by
    rw [one_sub_slabHeight_sq, mul_div_assoc, div_self hκ.ne', mul_one]
  refine Prod.ext ?_ (by simp [fromSlab, toSlab, slabTime_slabHeight])
  simp only [fromSlab, toSlab, point₃_zero, point₃_one, point₃_two, hq, slabTime_slabHeight]
  refine Eq.trans ?_ (point₃_eta p.1)
  rw [hp.1, ← hp.2]
  congr 1
  rw [if_congr (sign_signed_sqrt (surface_facts hp).1 fun h => (surface_facts hp).2.1 h) rfl rfl,
    signed_sqrt_sq]

theorem toSlab_fromSlab {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ slab) :
    toSlab (fromSlab q) = q := by
  have hy := sq_lt_one hq
  have hu := (slab_facts hq).1
  have hs : √(1 - q 1 ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  simp only [fromSlab, toSlab, point₃_zero, point₃_one, slabHeight_slabTime hy, hu]
  refine Eq.trans ?_ (point₃_eta q)
  rw [timeFactor_slabTime hy]
  congr 1
  · field_simp
  · rw [if_congr (sign_signed_sqrt (slab_facts hq).2.1 fun h => (slab_facts hq).2.2.1 h) rfl rfl,
      ← eq_standard_factor, ← mem_standard_one_iff.1 hq.1, signed_sqrt_sq]

theorem continuous_slab_coord (i : Fin 3) : Continuous fun q : slab => q.1 i :=
  (EuclideanSpace.proj i).continuous.comp continuous_subtype_val

theorem continuous_fromSlab : Continuous fun q : slab => fromSlab q.1 := by
  have h1 := continuous_slab_coord 1
  have hne : ∀ q : slab, √(1 - q.1 1 ^ 2) ≠ 0 := fun q =>
    (Real.sqrt_pos.2 (by linarith [sq_lt_one q.2])).ne'
  have hs : Continuous fun q : slab => q.1 0 / √(1 - q.1 1 ^ 2) :=
    (continuous_slab_coord 0).div (continuous_const.sub (h1.pow 2)).sqrt hne
  have ht : Continuous fun q : slab => slabTime (q.1 1) := by
    refine continuous_const.add (h1.div (continuous_const.mul
      (continuous_const.sub (h1.pow 2))).sqrt fun q => ?_)
    exact (Real.sqrt_pos.2 (by linarith [sq_lt_one q.2])).ne'
  have hP : Continuous fun q : slab => profile (q.1 0 / √(1 - q.1 1 ^ 2)) (slabTime (q.1 1)) :=
    (continuous_const.sub (hs.pow 2)).mul (contDiff_holeFactor.continuous.comp
      ((continuous_const.sub (hs.pow 2)).mul (contDiff_timeFactor.continuous.comp ht)))
  exact (continuous_point₃ (continuous_signed_sqrt (continuous_slab_coord 2) hP
    fun q h => (slab_facts q.2).2.2.2 h) hs continuous_const).prodMk ht

theorem continuous_toSlab :
    Continuous fun p : ↥(carrier ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1}) => toSlab p.1 := by
  have hc : ∀ i : Fin 3,
      Continuous fun p : ↥(carrier ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1}) => p.1.1 i := fun i =>
    (EuclideanSpace.proj i).continuous.comp (continuous_fst.comp continuous_subtype_val)
  have hκ : Continuous fun p : ↥(carrier ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1}) => timeFactor p.1.2 :=
    contDiff_timeFactor.continuous.comp (continuous_snd.comp continuous_subtype_val)
  refine continuous_point₃ ((hc 1).mul hκ.sqrt) ((continuous_const.mul
    ((continuous_snd.comp continuous_subtype_val).sub continuous_const)).mul hκ.sqrt) ?_
  exact continuous_signed_sqrt (hc 0) (((continuous_const.sub ((hc 1).pow 2)).mul hκ).mul
    (continuous_const.sub ((continuous_const.sub ((hc 1).pow 2)).mul hκ)))
    fun p h => (surface_facts p.2.1).2.2 h

/-- The surface between the times `0` and `1` is homeomorphic to the slab of the torus. -/
def homeomorph : slab ≃ₜ ↥(carrier ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1}) where
  toFun q := ⟨fromSlab q, fromSlab_mem q.2⟩
  invFun p := ⟨toSlab p, toSlab_mem p.2⟩
  left_inv q := Subtype.ext (toSlab_fromSlab q.2)
  right_inv p := Subtype.ext (fromSlab_toSlab p.2.1)
  continuous_toFun := continuous_fromSlab.subtype_mk _
  continuous_invFun := continuous_toSlab.subtype_mk _

theorem isCompact_slab : IsCompact slab := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2).of_isClosed_subset ?_ ?_
  · have hc : ∀ i : Fin 3, Continuous fun q : EuclideanSpace ℝ (Fin 3) => q i := fun i =>
      (EuclideanSpace.proj i).continuous
    have h : slab = {q | q 2 ^ 2 = (1 - q 0 ^ 2 - q 1 ^ 2) * (q 0 ^ 2 + q 1 ^ 2 - 1 / 9)} ∩
        {q | |q 1| ≤ √3 / 2} := by
      ext q
      exact and_congr_left fun _ => mem_standard_one_iff
    rw [h]
    exact (isClosed_eq ((hc 2).pow 2) (((continuous_const.sub ((hc 0).pow 2)).sub ((hc 1).pow 2)).mul
      ((((hc 0).pow 2).add ((hc 1).pow 2)).sub continuous_const))).inter
      (isClosed_le (hc 1).abs continuous_const)
  · intro q hq
    have hT := mem_standard_one_iff.1 hq.1
    rw [eq_standard_factor] at hT
    obtain ⟨h0, h1⟩ := nonneg_iff_of_sq.1 (hT ▸ sq_nonneg (q 2))
    rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
      EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
    nlinarith

end Knot.HandleCylinder

namespace Knot

open HandleCylinder

/-- **A cobordism of genus one.**  The cylinder over the round unknot with one handle: a link
cobordism from the round unknot to itself whose surface is connected of genus one with two
boundary circles. -/
theorem LinkCobordism.exists_genus_one :
    ∃ S : LinkCobordism unknot unknot, Surface.IsOfType S.surface 1 2 0 := by
  have hend : ∀ t, t < 1 / 6 ∨ 5 / 6 < t →
      (∀ x, (x, t) ∈ HandleCylinder.carrier ↔ x ∈ unknot.carrier) ∧
        ∀ (i : Fin 1) s, HandleCylinder.coframe (unknot i s, t) = collarCoframe (deriv (unknot i) s) :=
    fun t ht => ⟨fun x => by
      rw [mem_carrier_unknot_iff]
      show (x 2 = 0 ∧ x 0 ^ 2 = profile (x 1) t) ↔ _
      rw [profile_eq ht, and_comm]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, h2⟩,
      fun _ s => coframe_unknot ht s⟩
  refine ⟨{
    carrier := HandleCylinder.carrier
    coframe := HandleCylinder.coframe
    exists_chart' := fun _ hp => exists_chart hp
    isCompact' := ?_
    bottom' := ⟨1 / 6, by norm_num, fun t ht => hend t (Or.inl ht)⟩
    top' := ⟨1 / 6, by norm_num, fun t ht => hend t (Or.inr (by linarith))⟩ },
    Surface.isOfType_standard_one_slab.of_homeomorph homeomorph⟩
  have := isCompact_iff_compactSpace.1 isCompact_slab
  rw [isCompact_iff_compactSpace]
  exact homeomorph.compactSpace

end Knot
