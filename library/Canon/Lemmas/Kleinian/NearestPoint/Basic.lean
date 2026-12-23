/-
Nearest points in closed convex future cones of Minkowski space.
-/
import Canon.Lemmas.Hyperbolic.SheetVector
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Order.Compact

/-!
# Nearest points in a convex future cone

A closed convex cone `C` of future causal vectors of Minkowski space cuts the hyperboloid in a
closed convex set of hyperbolic space.  For a future causal vector `u` the unit vector `y` of `C`
at which the pairing with `u` is least is characterised by `⟨u, y⟩ ⟨y, z⟩ ≤ ⟨u, z⟩` for all `z` in
`C`.  For timelike `u` it is the nearest point; for a null `u` outside `C` it is the point where
the smallest horoball at the ideal point of `u` touches the set.

## Main definitions

* `Kleinian.IsFutureCone C`: closed convex cones of future causal vectors with a timelike member.
* `Kleinian.IsNearest C u y`: the variational characterisation of the nearest unit vector.
* `Kleinian.nearest C u`: a choice of it.

## Main results

* `Kleinian.IsNearest.unique`, `Kleinian.exists_isNearest`.
* `Kleinian.isClosed_setOf_isNearest`: the graph is closed.
* `Kleinian.continuousOn_nearest`: the nearest vector depends continuously on `u`.
* `Kleinian.IsNearest.map`: equivariance under linear maps that keep the pairing and the cone.
-/

noncomputable section

open Set Filter Topology
open UpperHalfSpace (minkowskiPairing minkowskiPairing_comm minkowskiPairing_pos
  minkowskiPairing_self_neg minkowskiPairing_add_left minkowskiPairing_add_right
  minkowskiPairing_sub_left minkowskiPairing_sub_right minkowskiPairing_smul_left
  minkowskiPairing_smul_right sq_space_le)

namespace Kleinian

/-- The Minkowski pairing is continuous in both vectors together. -/
theorem continuous_minkowskiPairing :
    Continuous fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => minkowskiPairing p.1 p.2 := by
  simp only [minkowskiPairing]
  fun_prop

/-- The Minkowski pairing of two continuous families is continuous. -/
theorem _root_.Continuous.minkowskiPairing {Z : Type*} [TopologicalSpace Z]
    {f g : Z → Fin 4 → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun z => UpperHalfSpace.minkowskiPairing (f z) (g z) :=
  continuous_minkowskiPairing.comp (hf.prodMk hg)

/-- Two future causal vectors pair nonnegatively. -/
theorem minkowskiPairing_nonneg {x y : Fin 4 → ℝ} (hx : 0 ≤ minkowskiPairing x x) (hx0 : 0 ≤ x 0)
    (hy : 0 ≤ minkowskiPairing y y) (hy0 : 0 ≤ y 0) : 0 ≤ minkowskiPairing x y := by
  simp only [minkowskiPairing] at *
  have h := sq_space_le x y
  have h1 : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 ≤ x 0 ^ 2 := by nlinarith
  have h2 : y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 ≤ y 0 ^ 2 := by nlinarith
  have h3 : (x 1 * y 1 + x 2 * y 2 + x 3 * y 3) ^ 2 ≤ (x 0 * y 0) ^ 2 := by
    rw [mul_pow]
    exact h.trans (mul_le_mul h1 h2 (by positivity) (sq_nonneg _))
  nlinarith [abs_le_of_sq_le_sq h3 (mul_nonneg hx0 hy0),
    le_abs_self (x 1 * y 1 + x 2 * y 2 + x 3 * y 3)]

/-- The coordinates of a future causal vector are at most its time coordinate. -/
theorem abs_le_time {x : Fin 4 → ℝ} (hx : 0 ≤ minkowskiPairing x x) (hx0 : 0 ≤ x 0) (i : Fin 4) :
    |x i| ≤ x 0 := by
  refine abs_le_of_sq_le_sq ?_ hx0
  simp only [minkowskiPairing] at hx
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]

/-- A future causal vector with time coordinate zero is zero. -/
theorem eq_zero_of_time_eq_zero {x : Fin 4 → ℝ} (hx : 0 ≤ minkowskiPairing x x) (h : x 0 = 0) :
    x = 0 :=
  funext fun i => abs_nonpos_iff.1 ((abs_le_time hx h.ge i).trans h.le)

/-- A nonzero causal vector with nonnegative time coordinate has positive time coordinate. -/
theorem time_pos {x : Fin 4 → ℝ} (hne : x ≠ 0) (hx : 0 ≤ minkowskiPairing x x) (hx0 : 0 ≤ x 0) :
    0 < x 0 :=
  hx0.lt_of_ne fun h => hne (eq_zero_of_time_eq_zero hx h.symm)

/-- The reversed Cauchy–Schwarz inequality for a unit vector and any vector. -/
theorem sq_le_minkowskiPairing_sq {y : Fin 4 → ℝ} (hy : minkowskiPairing y y = 1)
    (z : Fin 4 → ℝ) : minkowskiPairing z z ≤ minkowskiPairing y z ^ 2 := by
  by_cases hw : z - minkowskiPairing y z • y = 0
  · rw [sub_eq_zero] at hw
    conv_lhs => rw [hw]
    rw [minkowskiPairing_smul_left, minkowskiPairing_smul_right, hy, mul_one, ← sq]
  · have h := minkowskiPairing_self_neg hw (hy.symm ▸ one_pos) (by
      rw [minkowskiPairing_sub_left, minkowskiPairing_smul_left, hy, minkowskiPairing_comm z y]
      ring)
    simp only [minkowskiPairing_sub_left, minkowskiPairing_sub_right, minkowskiPairing_smul_left,
      minkowskiPairing_smul_right, hy, minkowskiPairing_comm z y] at h
    nlinarith

/-- Two unit future vectors whose pairing is at most one are equal. -/
theorem eq_of_minkowskiPairing_le_one {x y : Fin 4 → ℝ} (hx : minkowskiPairing x x = 1)
    (hx0 : 0 < x 0) (hy : minkowskiPairing y y = 1) (hy0 : 0 < y 0)
    (h : minkowskiPairing x y ≤ 1) : x = y := by
  have hp := minkowskiPairing_pos (hx.symm ▸ zero_le_one) hx0 (hy.symm ▸ one_pos) hy0
  have h1 : 1 ≤ minkowskiPairing x y := by
    nlinarith [sq_le_minkowskiPairing_sq hx y]
  have e : minkowskiPairing x y = 1 := h.antisymm h1
  by_contra hne
  have hs : 0 < minkowskiPairing (x + y) (x + y) := by
    simp only [minkowskiPairing_add_left, minkowskiPairing_add_right, hx, hy,
      minkowskiPairing_comm y x, e]
    norm_num
  have := minkowskiPairing_self_neg (sub_ne_zero.2 hne) hs (by
    simp only [minkowskiPairing_add_right, minkowskiPairing_sub_left, hx, hy,
      minkowskiPairing_comm y x, e]
    ring)
  simp only [minkowskiPairing_sub_left, minkowskiPairing_sub_right, hx, hy,
    minkowskiPairing_comm y x, e] at this
  linarith

/-- A closed convex cone of future causal vectors with a timelike member. -/
structure IsFutureCone (C : Set (Fin 4 → ℝ)) : Prop where
  /-- The cone is closed. -/
  isClosed : IsClosed C
  /-- The cone is convex. -/
  convex : Convex ℝ C
  /-- Nonnegative multiples stay in the cone. -/
  smul_mem : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ C, t • x ∈ C
  /-- The members are causal. -/
  causal : ∀ x ∈ C, 0 ≤ minkowskiPairing x x
  /-- The members point to the future. -/
  future : ∀ x ∈ C, 0 ≤ x 0
  /-- Some member is timelike. -/
  exists_timelike : ∃ x ∈ C, 0 < minkowskiPairing x x

variable {C : Set (Fin 4 → ℝ)}

/-- A convex cone is closed under addition. -/
theorem IsFutureCone.add_mem (hC : IsFutureCone C) {x y : Fin 4 → ℝ} (hx : x ∈ C) (hy : y ∈ C) :
    x + y ∈ C := by
  have h := hC.smul_mem 2 zero_le_two _
    (hC.convex hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  rwa [smul_add, smul_smul, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul,
    one_smul] at h

/-- The slice of the cone at time one is compact. -/
theorem IsFutureCone.isCompact_slice (hC : IsFutureCone C) :
    IsCompact (C ∩ {x | x 0 = 1}) := by
  refine (isCompact_closedBall (0 : Fin 4 → ℝ) 1).of_isClosed_subset
    (hC.isClosed.inter (isClosed_eq (continuous_apply 0) continuous_const)) fun x hx => ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  exact fun i => (abs_le_time (hC.causal x hx.1) (hC.future x hx.1) i).trans_eq hx.2

/-- `y` is the nearest unit vector of `C` to `u`. -/
structure IsNearest (C : Set (Fin 4 → ℝ)) (u y : Fin 4 → ℝ) : Prop where
  /-- The nearest vector lies in the cone. -/
  mem : y ∈ C
  /-- It is a unit vector. -/
  unit : minkowskiPairing y y = 1
  /-- The variational inequality. -/
  le : ∀ z ∈ C, minkowskiPairing u y * minkowskiPairing y z ≤ minkowskiPairing u z

variable {u y z : Fin 4 → ℝ}

/-- The nearest vector points to the future. -/
theorem IsNearest.zero_pos (hC : IsFutureCone C) (h : IsNearest C u y) : 0 < y 0 :=
  time_pos (fun e => by simpa [e, minkowskiPairing] using h.unit) (h.unit.symm ▸ zero_le_one)
    (hC.future y h.mem)

/-- A nonzero future causal vector pairs positively with its nearest vector. -/
theorem IsNearest.pairing_pos (hC : IsFutureCone C) (h : IsNearest C u y) (hne : u ≠ 0)
    (hu : 0 ≤ minkowskiPairing u u) (hu0 : 0 ≤ u 0) : 0 < minkowskiPairing u y :=
  minkowskiPairing_pos hu (time_pos hne hu hu0) (h.unit.symm ▸ one_pos) (h.zero_pos hC)

/-- The nearest vector minimises the pairing among the members of square at least one. -/
theorem IsNearest.pairing_le (hC : IsFutureCone C) (h : IsNearest C u y)
    (hu : 0 ≤ minkowskiPairing u u) (hu0 : 0 ≤ u 0) (hz : z ∈ C)
    (hz1 : 1 ≤ minkowskiPairing z z) : minkowskiPairing u y ≤ minkowskiPairing u z := by
  have ha := minkowskiPairing_nonneg hu hu0 (h.unit.symm ▸ zero_le_one) (h.zero_pos hC).le
  have hb := minkowskiPairing_nonneg (h.unit.symm ▸ zero_le_one) (h.zero_pos hC).le
    (hC.causal z hz) (hC.future z hz)
  have h1 : 1 ≤ minkowskiPairing y z := by
    nlinarith [sq_le_minkowskiPairing_sq h.unit z]
  exact (le_mul_of_one_le_right ha h1).trans (h.le z hz)

/-- **Uniqueness of the nearest vector.** -/
theorem IsNearest.unique (hC : IsFutureCone C) (h : IsNearest C u y) {y' : Fin 4 → ℝ}
    (h' : IsNearest C u y') (hne : u ≠ 0) (hu : 0 ≤ minkowskiPairing u u) (hu0 : 0 ≤ u 0) :
    y = y' := by
  have ha := h.pairing_pos hC hne hu hu0
  have ha' := h'.pairing_pos hC hne hu hu0
  refine eq_of_minkowskiPairing_le_one h.unit (h.zero_pos hC) h'.unit (h'.zero_pos hC) ?_
  have h1 := h.le y' h'.mem
  have h2 := h'.le y h.mem
  rw [minkowskiPairing_comm y' y] at h2
  nlinarith [mul_pos ha ha']

/-- A null vector of the cone has no nearest vector. -/
theorem IsNearest.notMem_of_null (hC : IsFutureCone C) (h : IsNearest C u y) (hne : u ≠ 0)
    (hu : minkowskiPairing u u = 0) : u ∉ C := fun hmem => by
  have ha := h.pairing_pos hC hne hu.ge (hC.future u hmem)
  have h1 := h.le u hmem
  rw [minkowskiPairing_comm y u, hu] at h1
  nlinarith

/-- A member of the cone of square one is its own nearest vector. -/
theorem isNearest_self (hy : y ∈ C) (h1 : minkowskiPairing y y = 1) : IsNearest C y y :=
  ⟨hy, h1, fun z _ => by rw [h1, one_mul]⟩

/-- Positive multiples have the same nearest vector. -/
theorem IsNearest.smul {t : ℝ} (ht : 0 ≤ t) (h : IsNearest C u y) : IsNearest C (t • u) y :=
  ⟨h.mem, h.unit, fun z hz => by
    rw [minkowskiPairing_smul_left, minkowskiPairing_smul_left, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.le z hz) ht⟩

/-- Equivariance: a linear map that keeps the pairing and carries the cone onto itself carries
nearest vectors to nearest vectors. -/
theorem IsNearest.map (L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
    (hL : ∀ a b, minkowskiPairing (L a) (L b) = minkowskiPairing a b) (hLC : L '' C = C)
    (h : IsNearest C u y) : IsNearest C (L u) (L y) := by
  refine ⟨hLC ▸ mem_image_of_mem L h.mem, by rw [hL, h.unit], fun z hz => ?_⟩
  rw [← hLC] at hz
  obtain ⟨z', hz', rfl⟩ := hz
  simpa only [hL] using h.le z' hz'

/-- The pairs of a vector and a nearest vector of it form a closed set. -/
theorem isClosed_setOf_isNearest (hC : IsFutureCone C) :
    IsClosed {p : (Fin 4 → ℝ) × (Fin 4 → ℝ) | IsNearest C p.1 p.2} := by
  have e : {p : (Fin 4 → ℝ) × (Fin 4 → ℝ) | IsNearest C p.1 p.2} =
      (Prod.snd ⁻¹' C ∩ {p | minkowskiPairing p.2 p.2 = 1}) ∩
        ⋂ z ∈ C, {p | minkowskiPairing p.1 p.2 * minkowskiPairing p.2 z ≤
          minkowskiPairing p.1 z} := by
    ext p
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter]
    exact ⟨fun h => ⟨⟨h.mem, h.unit⟩, h.le⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
  rw [e]
  exact ((hC.isClosed.preimage continuous_snd).inter
    (isClosed_eq (continuous_snd.minkowskiPairing continuous_snd) continuous_const)).inter
      (isClosed_biInter fun z _ => isClosed_le
        ((continuous_fst.minkowskiPairing continuous_snd).mul
          (continuous_snd.minkowskiPairing continuous_const))
        (continuous_fst.minkowskiPairing continuous_const))

/-- A vector pairs with all nonzero members of the cone positively if it is future timelike, or
future null and outside the cone. -/
theorem pairing_pos_of_timelike_or_notMem (hC : IsFutureCone C) (hne : u ≠ 0)
    (hu : 0 ≤ minkowskiPairing u u) (hu0 : 0 ≤ u 0)
    (h : 0 < minkowskiPairing u u ∨ u ∉ C) (hz : z ∈ C) (hz0 : z ≠ 0) :
    0 < minkowskiPairing u z := by
  have hzc := hC.causal z hz
  have hzp := time_pos hz0 hzc (hC.future z hz)
  refine (minkowskiPairing_nonneg hu hu0 hzc (hC.future z hz)).lt_of_ne fun h0 => ?_
  rcases h with h | h
  · exact absurd h0 (minkowskiPairing_comm u z ▸
      (minkowskiPairing_pos hzc hzp h (time_pos hne hu hu0)).ne)
  · refine h ?_
    have hu1 := time_pos hne hu hu0
    have hd : z 0 • u - u 0 • z = 0 := by
      have hself : 0 ≤ minkowskiPairing (z 0 • u - u 0 • z) (z 0 • u - u 0 • z) := by
        simp only [minkowskiPairing_sub_left, minkowskiPairing_sub_right,
          minkowskiPairing_smul_left, minkowskiPairing_smul_right, minkowskiPairing_comm z u,
          ← h0, mul_zero, sub_zero, zero_sub]
        nlinarith [mul_nonneg (mul_self_nonneg (z 0)) hu, mul_nonneg (mul_self_nonneg (u 0)) hzc]
      exact eq_zero_of_time_eq_zero hself (by simp [mul_comm])
    have e : u = (u 0 / z 0) • z := by
      have h' := sub_eq_zero.1 hd
      rw [div_eq_inv_mul, mul_smul, ← h', smul_smul, inv_mul_cancel₀ hzp.ne', one_smul]
    rw [e]
    exact hC.smul_mem _ (div_nonneg hu0 hzp.le) z hz

/-- The pairing with `u` is bounded below by the time coordinate, uniformly near `u`. -/
theorem exists_pairing_lowerBound (hC : IsFutureCone C)
    (h : ∀ z ∈ C, z ≠ 0 → 0 < minkowskiPairing u z) :
    ∃ δ, 0 < δ ∧ ∀ᶠ v in 𝓝 u, ∀ z ∈ C, δ * z 0 ≤ minkowskiPairing v z := by
  obtain ⟨δ, hδ, hδK⟩ := hC.isCompact_slice.exists_forall_le' (a := (0 : ℝ))
    (continuous_const.minkowskiPairing continuous_id).continuousOn
    fun z hz => h z hz.1 fun e => by simpa [e] using hz.2
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  have hev : ∀ᶠ v in 𝓝 u, ∀ z ∈ C ∩ {x | x 0 = 1}, δ / 2 < minkowskiPairing v z := by
    refine hC.isCompact_slice.eventually_forall_of_forall_eventually fun z hz => ?_
    exact (continuous_minkowskiPairing.continuousAt).eventually_const_lt
      (lt_of_lt_of_le (half_lt_self hδ) (hδK z hz))
  filter_upwards [hev] with v hv z hz
  by_cases hz0 : z = 0
  · subst hz0
    simp [minkowskiPairing]
  have hp := time_pos hz0 (hC.causal z hz) (hC.future z hz)
  have := hv ((z 0)⁻¹ • z) ⟨hC.smul_mem _ (inv_nonneg.2 hp.le) z hz,
    by simp [inv_mul_cancel₀ hp.ne']⟩
  rw [minkowskiPairing_smul_right, inv_mul_eq_div, lt_div_iff₀ hp] at this
  exact this.le

/-- Near a vector that pairs positively with the cone, nearest vectors stay in a compact set. -/
theorem exists_isCompact_nearest (hC : IsFutureCone C)
    (h : ∀ z ∈ C, z ≠ 0 → 0 < minkowskiPairing u z) :
    ∃ Q : Set (Fin 4 → ℝ), IsCompact Q ∧ ∀ᶠ v in 𝓝 u, 0 ≤ minkowskiPairing v v → 0 ≤ v 0 →
      ∀ y, IsNearest C v y → y ∈ Q := by
  obtain ⟨δ, hδ, hev⟩ := exists_pairing_lowerBound hC h
  obtain ⟨x, hxC, hx⟩ := hC.exists_timelike
  set s := (Real.sqrt (minkowskiPairing x x))⁻¹ with hs
  have hsx : 1 ≤ minkowskiPairing (s • x) (s • x) := by
    rw [minkowskiPairing_smul_left, minkowskiPairing_smul_right, ← mul_assoc, hs, ← mul_inv,
      Real.mul_self_sqrt hx.le, inv_mul_cancel₀ hx.ne']
  refine ⟨Metric.closedBall 0 ((minkowskiPairing u (s • x) + 1) / δ),
    isCompact_closedBall _ _, ?_⟩
  filter_upwards [hev, (continuous_id.minkowskiPairing continuous_const).continuousAt
    |>.eventually_lt_const (lt_add_one (minkowskiPairing u (s • x)))] with v hv hvb hvv hv0 y hy
  have hyb : y 0 ≤ (minkowskiPairing u (s • x) + 1) / δ := by
    rw [le_div_iff₀ hδ, mul_comm]
    exact (hv y hy.mem).trans ((hy.pairing_le hC hvv hv0
      (hC.smul_mem _ (inv_nonneg.2 (Real.sqrt_nonneg _)) x hxC) hsx).trans hvb.le)
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg ((hy.zero_pos hC).le.trans hyb)]
  exact fun i => (abs_le_time (hy.unit.symm ▸ zero_le_one) (hy.zero_pos hC).le i).trans hyb

/-- **Existence of the nearest vector** for a vector that is future timelike, or future null and
outside the cone. -/
theorem exists_isNearest (hC : IsFutureCone C) (hne : u ≠ 0)
    (hu : 0 ≤ minkowskiPairing u u) (hu0 : 0 ≤ u 0)
    (h : 0 < minkowskiPairing u u ∨ u ∉ C) : ∃ y, IsNearest C u y := by
  have hpos := fun z (hz : z ∈ C) => pairing_pos_of_timelike_or_notMem hC hne hu hu0 h hz
  obtain ⟨δ, hδ, hev⟩ := exists_pairing_lowerBound hC hpos
  have hlb := hev.self_of_nhds
  set f := fun z => minkowskiPairing u z
  set S := C ∩ {z | 1 ≤ minkowskiPairing z z} with hSdef
  have hnorm : ∀ x ∈ C, 0 < minkowskiPairing x x →
      (Real.sqrt (minkowskiPairing x x))⁻¹ • x ∈ S := fun x hxC hx => by
    refine ⟨hC.smul_mem _ (inv_nonneg.2 (Real.sqrt_nonneg _)) x hxC, ?_⟩
    show 1 ≤ minkowskiPairing _ _
    rw [minkowskiPairing_smul_left, minkowskiPairing_smul_right, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt hx.le, inv_mul_cancel₀ hx.ne']
  obtain ⟨x, hxC, hx⟩ := hC.exists_timelike
  set x₁ := (Real.sqrt (minkowskiPairing x x))⁻¹ • x
  have hx₁ : x₁ ∈ S := hnorm x hxC hx
  have hSc : IsCompact (S ∩ {z | f z ≤ f x₁}) := by
    refine (isCompact_closedBall (0 : Fin 4 → ℝ) (f x₁ / δ)).of_isClosed_subset
      ((hC.isClosed.inter (isClosed_le continuous_const
        (continuous_id.minkowskiPairing continuous_id))).inter
        (isClosed_le (continuous_const.minkowskiPairing continuous_id) continuous_const))
      fun z hz => ?_
    have hz0 : z 0 ≤ f x₁ / δ := by
      rw [le_div_iff₀ hδ, mul_comm]
      exact (hlb z hz.1.1).trans hz.2
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg ((hC.future z hz.1.1).trans hz0)]
    exact fun i => (abs_le_time (hC.causal z hz.1.1) (hC.future z hz.1.1) i).trans hz0
  obtain ⟨y, hy, hmin⟩ := hSc.exists_isMinOn ⟨x₁, hx₁, le_refl (f x₁)⟩
    (continuous_const.minkowskiPairing continuous_id).continuousOn
  have hminS : ∀ z ∈ S, f y ≤ f z := fun z hz => by
    by_cases hz' : f z ≤ f x₁
    · exact hmin ⟨hz, hz'⟩
    · exact hy.2.trans (not_le.1 hz').le
  obtain ⟨⟨hyC, hy1⟩, -⟩ := hy
  have hy1' : 1 ≤ minkowskiPairing y y := hy1
  have hy0 : y ≠ 0 := fun e => by norm_num [e, minkowskiPairing] at hy1'
  have ha : 0 < f y := hpos y hyC hy0
  -- the scaled members do not pair less
  have key : ∀ w ∈ C, 0 < minkowskiPairing w w →
      f y * Real.sqrt (minkowskiPairing w w) ≤ f w := fun w hwC hw => by
    have := hminS _ (hnorm w hwC hw)
    rw [show f ((Real.sqrt (minkowskiPairing w w))⁻¹ • w) =
        (Real.sqrt (minkowskiPairing w w))⁻¹ * f w from minkowskiPairing_smul_right _ _ _,
      inv_mul_eq_div, le_div_iff₀ (Real.sqrt_pos.2 hw)] at this
    exact this
  have hunit : minkowskiPairing y y = 1 := by
    refine le_antisymm ?_ hy1'
    have h1 := key y hyC (zero_lt_one.trans_le hy1')
    exact Real.sqrt_le_one.1 (le_of_mul_le_mul_left (h1.trans_eq (mul_one _).symm) ha)
  refine ⟨y, hyC, hunit, fun z hz => ?_⟩
  show f y * minkowskiPairing y z ≤ f z
  by_contra hlt
  push Not at hlt
  set q := f y * minkowskiPairing y z - f z
  set r := f z ^ 2 - f y ^ 2 * minkowskiPairing z z
  have hq : 0 < q := sub_pos.2 hlt
  set t := min 1 (f y * q / (|r| + 1))
  have ht : 0 < t := lt_min one_pos (by positivity)
  have hyz := minkowskiPairing_nonneg (hC.causal y hyC) (hC.future y hyC) (hC.causal z hz)
    (hC.future z hz)
  have hw : minkowskiPairing (y + t • z) (y + t • z) =
      1 + 2 * t * minkowskiPairing y z + t ^ 2 * minkowskiPairing z z := by
    simp only [minkowskiPairing_add_left, minkowskiPairing_add_right, minkowskiPairing_smul_left,
      minkowskiPairing_smul_right, minkowskiPairing_comm z y, hunit]
    ring
  have hwpos : 0 < minkowskiPairing (y + t • z) (y + t • z) := by
    rw [hw]; nlinarith [hC.causal z hz, mul_nonneg ht.le hyz]
  have h1 := key _ (hC.add_mem hyC (hC.smul_mem t ht.le z hz)) hwpos
  rw [show f (y + t • z) = f y + t * f z by
    simp only [f, minkowskiPairing_add_right, minkowskiPairing_smul_right]] at h1
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_pow, Real.sq_sqrt hwpos.le, hw] at h2
  have h3 : 2 * f y * q * t ≤ r * t * t := by simp only [q, r]; linarith
  have h4 : 2 * f y * q ≤ r * t := le_of_mul_le_mul_right h3 ht
  have h5 : t * (|r| + 1) ≤ f y * q := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  nlinarith [le_abs_self r, mul_pos ha hq]

open Classical in
/-- A choice of nearest vector, zero where there is none. -/
def nearest (C : Set (Fin 4 → ℝ)) (u : Fin 4 → ℝ) : Fin 4 → ℝ :=
  if h : ∃ y, IsNearest C u y then h.choose else 0

/-- Where a nearest vector exists, `nearest` is one. -/
theorem isNearest_nearest (h : ∃ y, IsNearest C u y) : IsNearest C u (nearest C u) := by
  rw [nearest, dif_pos h]
  exact h.choose_spec

/-- The value of `nearest` at a nonzero future causal vector. -/
theorem nearest_eq (hC : IsFutureCone C) (h : IsNearest C u y) (hne : u ≠ 0)
    (hu : 0 ≤ minkowskiPairing u u) (hu0 : 0 ≤ u 0) : nearest C u = y :=
  (isNearest_nearest ⟨y, h⟩).unique hC h hne hu hu0

/-- The vectors that have a nearest vector: the future timelike ones and the future null ones
outside the cone. -/
def sees (C : Set (Fin 4 → ℝ)) : Set (Fin 4 → ℝ) :=
  {u | u ≠ 0 ∧ 0 ≤ minkowskiPairing u u ∧ 0 ≤ u 0 ∧ (0 < minkowskiPairing u u ∨ u ∉ C)}

/-- **Continuity of the nearest vector.** -/
theorem continuousOn_nearest (hC : IsFutureCone C) : ContinuousOn (nearest C) (sees C) := by
  intro u ⟨hne, hu, hu0, hor⟩
  obtain ⟨Q, hQ, hev⟩ := exists_isCompact_nearest hC fun z hz =>
    pairing_pos_of_timelike_or_notMem hC hne hu hu0 hor hz
  have hgraph : ∀ᶠ v in 𝓝[sees C] u, nearest C v ∈ Q ∧ IsNearest C v (nearest C v) := by
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with v hv ⟨h1, h2, h3, h4⟩
    have := isNearest_nearest (exists_isNearest hC h1 h2 h3 h4)
    exact ⟨hv h2 h3 _ this, this⟩
  refine hQ.tendsto_nhds_of_unique_mapClusterPt (hgraph.mono fun _ h => h.1) fun y _ hy => ?_
  refine (nearest_eq hC ?_ hne hu hu0).symm
  have hc : ClusterPt (u, y) (𝓟 {p | IsNearest C p.1 p.2}) := by
    have h1 : MapClusterPt (u, y) (𝓝[sees C] u) fun v => (v, nearest C v) := by
      rw [((𝓝 u).basis_sets.prod_nhds (𝓝 y).basis_sets).mapClusterPt_iff_frequently]
      rintro ⟨s, t⟩ ⟨hs, ht⟩
      exact (Filter.Frequently.and_eventually (hy.frequently ht)
        (mem_nhdsWithin_of_mem_nhds hs)).mono fun _ h => ⟨h.2, h.1⟩
    exact h1.clusterPt.mono (le_principal_iff.2 (mem_map.2 (hgraph.mono fun _ h => h.2)))
  exact (isClosed_setOf_isNearest hC).closure_subset (mem_closure_iff_clusterPt.2 hc)

end Kleinian
