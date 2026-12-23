/-
The boundary of the model one-handlebody is the boundary of a hollow ball.
-/
import Canon.Bridge.Proofs.Kirby.DottedStraighten.Coordinates
import Canon.Lemmas.HandleCalculus.Model.Basic
import Canon.Lemmas.Kirby.DottedBasic

/-!
# The boundary of the model as a hollow sphere

The boundary of the model lies over the unit disc with holes of radius `1 / (3 k)`, with a circle
over every inner point.  Pushing the holes out to circles of a slightly greater radius `outer k`,
and letting the circles over the collars so swept out shrink to the centres of the flat discs,
gives the boundary of the hollow ball of the greater circles.

## Main results

* `HandleCalculus.Model.exists_homeomorph_hollowSphere`: the boundary of the model is homeomorphic
  to the boundary of a hollow ball with as many discs as the model has holes.
-/

noncomputable section

open Set Metric Filter Topology Function
open Kirby (secondCoord firstCoord hollowSphere hollowBall IsDotConfiguration)
open Surface.StandardModel (hole profile)

namespace HandleCalculus.Model

variable {k : ℕ}

/-- The centre of a hole. -/
def centre (k : ℕ) (i : Fin k) : ℂ := ((-1 + (2 * (i : ℝ) + 1) / k : ℝ) : ℂ)

/-- The radius of the holes. -/
def inner (k : ℕ) : ℝ := 1 / (3 * (k : ℝ))

/-- A radius slightly greater than that of the holes. -/
def outer (k : ℕ) : ℝ := inner k + 1 / (3 * (k : ℝ) + 1)

/-- The greater radius is greater and positive. -/
theorem inner_lt_outer (k : ℕ) : inner k < outer k ∧ 0 < outer k ∧ 0 ≤ inner k := by
  have h₁ : 0 < 1 / (3 * (k : ℝ) + 1) := by positivity
  have h₂ : 0 ≤ inner k := by unfold inner; positivity
  exact ⟨by simp only [outer]; linarith, by simp only [outer]; linarith, h₂⟩

/-- The factor of a hole, read with the centre. -/
theorem hole_eq (i : Fin k) (v : ℂ) :
    hole k i v.re v.im = ‖v - centre k i‖ ^ 2 - inner k ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [hole, centre, inner, sq]

/-- A point is outside a hole when the factor is not negative. -/
theorem hole_nonneg_iff (i : Fin k) (v : ℂ) :
    0 ≤ hole k i v.re v.im ↔ inner k ≤ ‖v - centre k i‖ := by
  rw [hole_eq, sub_nonneg]
  exact pow_le_pow_iff_left₀ (inner_lt_outer k).2.2 (norm_nonneg _) two_ne_zero

/-- The greater circles are apart. -/
theorem two_outer_lt {i j : Fin k} (h : i ≠ j) : 2 * outer k < ‖centre k i - centre k j‖ := by
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (Fin.pos i)
  have e : centre k i - centre k j = ((2 * ((i : ℝ) - j) / k : ℝ) : ℂ) := by
    simp only [centre, ← Complex.ofReal_sub]
    congr 1
    field_simp
    ring
  have hij : (1 : ℝ) ≤ |(i : ℝ) - j| := by
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne h) with h' | h'
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h'
      exact le_abs.2 (.inr (by linarith))
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h'
      exact le_abs.2 (.inl (by linarith))
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_two,
    abs_of_pos (by linarith : (0 : ℝ) < k)]
  have h₁ : 1 / (3 * (k : ℝ) + 1) < 1 / (3 * (k : ℝ)) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have h₂ : 4 * (1 / (3 * (k : ℝ))) ≤ 2 * |(i : ℝ) - j| / k := by
    rw [le_div_iff₀ (by linarith)]
    field_simp
    linarith
  simp only [outer, inner]
  linarith

/-- The greater circles are inside the unit disc. -/
theorem norm_centre_add_outer (i : Fin k) : ‖centre k i‖ + outer k < 1 := by
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (Fin.pos i)
  have hi : (i : ℝ) + 1 ≤ k := by exact_mod_cast i.2
  have h₀ : |(-1 + (2 * (i : ℝ) + 1) / k)| ≤ 1 - 1 / k := by
    rw [abs_le]
    have e₁ : (2 * (i : ℝ) + 1) / k + 1 / k ≤ 2 := by
      rw [← add_div, div_le_iff₀ (by linarith)]
      linarith
    have e₂ : 1 / (k : ℝ) ≤ (2 * (i : ℝ) + 1) / k := by
      gcongr
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg _
      linarith
    constructor <;> linarith
  have h₁ : 1 / (3 * (k : ℝ) + 1) < 1 / (3 * (k : ℝ)) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have h₂ : 3 * (1 / (3 * (k : ℝ))) = 1 / k := by field_simp
  rw [centre, Complex.norm_real, Real.norm_eq_abs]
  simp only [outer, inner]
  linarith [show (0 : ℝ) < 1 / (3 * k) by positivity]

/-- A point near one centre is far from the others. -/
theorem outer_lt_of_le {i j : Fin k} (h : i ≠ j) {v : ℂ} (hv : ‖v - centre k i‖ ≤ outer k) :
    outer k < ‖v - centre k j‖ := by
  have h₁ := two_outer_lt h
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (centre k i) v (centre k j)
  rw [norm_sub_rev (centre k i) v] at h₂
  linarith

/-- The greater circles form a configuration of discs. -/
theorem isDotConfiguration_centre (k : ℕ) :
    IsDotConfiguration (range (centre k)) (outer k) := by
  refine ⟨finite_range _, (inner_lt_outer k).2.1, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact norm_centre_add_outer i
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    exact two_outer_lt fun e => h (congrArg _ e)

/-- The push of the holes out to the greater circles. -/
def push (k : ℕ) (v : ℂ) : ℂ :=
  v + ∑ i, max 0 (outer k / ‖v - centre k i‖ - 1) • (v - centre k i)

/-- The share of the radius kept over a point of the disc with holes. -/
def share (k : ℕ) (v : ℂ) : ℝ :=
  ∏ i, min 1 ((‖v - centre k i‖ - inner k) / (outer k - inner k))

/-- Away from the collars nothing moves. -/
theorem push_of_far {v : ℂ} (h : ∀ i, outer k ≤ ‖v - centre k i‖) :
    push k v = v ∧ share k v = 1 := by
  have hio := (inner_lt_outer k).1
  constructor
  · refine add_eq_left.2 (Finset.sum_eq_zero fun i _ => ?_)
    rw [max_eq_left (sub_nonpos.2 (div_le_one_of_le₀ (h i) (norm_nonneg _))), zero_smul]
  · refine Finset.prod_eq_one fun i _ => min_eq_left ?_
    rw [one_le_div (by linarith)]
    linarith [h i]

/-- In a collar the points go radially to the greater circle. -/
theorem push_of_near {v : ℂ} {i : Fin k} (h₀ : inner k ≤ ‖v - centre k i‖)
    (h : ‖v - centre k i‖ ≤ outer k) :
    push k v = centre k i + (outer k / ‖v - centre k i‖) • (v - centre k i) ∧
      share k v = (‖v - centre k i‖ - inner k) / (outer k - inner k) := by
  have hio := (inner_lt_outer k).1
  have hρ : 0 < inner k := Surface.StandardModel.radius_pos i
  have hz : ∀ j ∈ Finset.univ, j ≠ i →
      max 0 (outer k / ‖v - centre k j‖ - 1) • (v - centre k j) = 0 := fun j _ hj => by
    rw [max_eq_left (sub_nonpos.2 (div_le_one_of_le₀ (outer_lt_of_le (Ne.symm hj) h).le
      (norm_nonneg _))), zero_smul]
  have ho : ∀ j ∈ Finset.univ, j ≠ i →
      min 1 ((‖v - centre k j‖ - inner k) / (outer k - inner k)) = 1 := fun j _ hj => by
    refine min_eq_left ?_
    rw [one_le_div (by linarith)]
    linarith [outer_lt_of_le (Ne.symm hj) h]
  constructor
  · rw [push, Finset.sum_eq_single i hz (by simp), max_eq_right, sub_smul, one_smul]
    · ring
    · rw [sub_nonneg, one_le_div (hρ.trans_le h₀)]
      exact h
  · rw [share, Finset.prod_eq_single i ho (by simp), min_eq_right]
    rw [div_le_one (by linarith)]
    linarith

/-- The push ends on the greater circle. -/
theorem norm_push_sub_of_near {v : ℂ} {i : Fin k} (h₀ : inner k ≤ ‖v - centre k i‖)
    (h : ‖v - centre k i‖ ≤ outer k) : ‖push k v - centre k i‖ = outer k := by
  have hs : 0 < ‖v - centre k i‖ := (Surface.StandardModel.radius_pos i).trans_le h₀
  rw [(push_of_near h₀ h).1, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
    (by positivity [(inner_lt_outer k).2.1]), div_mul_cancel₀ _ hs.ne']

/-- A point is in a collar or away from all of them. -/
theorem near_or_far (k : ℕ) (v : ℂ) :
    (∃ i, ‖v - centre k i‖ < outer k) ∨ ∀ i, outer k ≤ ‖v - centre k i‖ := by
  by_cases h : ∃ i, ‖v - centre k i‖ < outer k
  · exact .inl h
  · exact .inr fun i => not_lt.1 fun hi => h ⟨i, hi⟩

/-- The disc with holes. -/
def region (k : ℕ) : Set ℂ := {v | ‖v‖ ≤ 1 ∧ ∀ i, inner k ≤ ‖v - centre k i‖}

/-- The profile is nonnegative on the disc with holes. -/
theorem profile_nonneg_iff_mem (v : ℂ) : 0 ≤ profile k v.re v.im ↔ v ∈ region k := by
  rw [Surface.StandardModel.profile_nonneg_iff]
  refine and_congr ?_ (forall_congr' fun i => hole_nonneg_iff i v)
  rw [← sq_le_one_iff₀ (norm_nonneg v), Complex.sq_norm, Complex.normSq_apply]
  constructor <;> intro h <;> nlinarith

/-- The push carries the disc with holes into the disc with the greater holes. -/
theorem push_mem {v : ℂ} (hv : v ∈ region k) :
    ‖push k v‖ ≤ 1 ∧ ∀ j, outer k ≤ ‖push k v - centre k j‖ := by
  rcases near_or_far k v with ⟨i, hi⟩ | h
  · have e := norm_push_sub_of_near (hv.2 i) hi.le
    refine ⟨?_, fun j => ?_⟩
    · have := norm_centre_add_outer i
      have := norm_le_norm_add_norm_sub' (push k v) (centre k i)
      linarith
    · rcases eq_or_ne i j with rfl | hj
      · exact e.ge
      · exact (outer_lt_of_le hj e.le).le
  · rw [(push_of_far h).1]
    exact ⟨hv.1, h⟩

/-- The share is between zero and one. -/
theorem share_mem {v : ℂ} (hv : v ∈ region k) : share k v ∈ Icc (0 : ℝ) 1 := by
  have hio := (inner_lt_outer k).1
  have h0 : ∀ i, (0 : ℝ) ≤ min 1 ((‖v - centre k i‖ - inner k) / (outer k - inner k)) :=
    fun i => le_min zero_le_one (div_nonneg (sub_nonneg.2 (hv.2 i)) (by linarith))
  exact ⟨Finset.prod_nonneg fun i _ => h0 i,
    Finset.prod_le_one (fun i _ => h0 i) fun i _ => min_le_left _ _⟩

/-- The radius of the circle over a point of the disc with holes. -/
def radius (k : ℕ) (v : ℂ) : ℝ := √(1 - ‖push k v‖ ^ 2) * share k v

/-- The radius is not negative. -/
theorem radius_nonneg {v : ℂ} (hv : v ∈ region k) : 0 ≤ radius k v :=
  mul_nonneg (Real.sqrt_nonneg _) (share_mem hv).1

/-- The radius vanishes exactly at the rim. -/
theorem radius_eq_zero_iff {v : ℂ} (hv : v ∈ region k) :
    radius k v = 0 ↔ profile k v.re v.im = 0 := by
  have hio := (inner_lt_outer k).1
  have hH : ∀ i, hole k i v.re v.im = 0 ↔ ‖v - centre k i‖ = inner k := fun i => by
    rw [hole_eq, sub_eq_zero, pow_left_inj₀ (norm_nonneg _) (inner_lt_outer k).2.2 two_ne_zero]
  have hU : 1 - v.re ^ 2 - v.im ^ 2 = 0 ↔ ‖v‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg v) two_ne_zero, Complex.sq_norm,
      Complex.normSq_apply]
    constructor <;> intro h <;> linarith
  rw [Surface.StandardModel.profile_eq_zero_iff, hU, radius, mul_eq_zero]
  simp only [hH]
  rcases near_or_far k v with ⟨i, hi⟩ | h
  · have hg : ‖push k v‖ < 1 := by
      have := norm_push_sub_of_near (hv.2 i) hi.le
      have := norm_centre_add_outer i
      have := norm_le_norm_add_norm_sub' (push k v) (centre k i)
      linarith
    have hv1 : ‖v‖ ≠ 1 := fun e => by
      have := norm_centre_add_outer i
      have := norm_le_norm_add_norm_sub' v (centre k i)
      linarith
    have hs : √(1 - ‖push k v‖ ^ 2) ≠ 0 :=
      (Real.sqrt_pos.2 (by nlinarith [norm_nonneg (push k v)])).ne'
    rw [or_iff_right hs, or_iff_right hv1, (push_of_near (hv.2 i) hi.le).2, div_eq_zero_iff,
      or_iff_left (by linarith : outer k - inner k ≠ 0), sub_eq_zero]
    refine ⟨fun e => ⟨i, e⟩, fun ⟨j, hj⟩ => ?_⟩
    rcases eq_or_ne i j with rfl | hne
    · exact hj
    · linarith [outer_lt_of_le hne hi.le]
  · rw [(push_of_far h).1, (push_of_far h).2, Real.sqrt_eq_zero', or_iff_left one_ne_zero]
    refine ⟨fun e => .inl ?_, ?_⟩
    · nlinarith [hv.1, norm_nonneg v]
    · rintro (e | ⟨i, hi⟩)
      · rw [e]; norm_num
      · linarith [h i]

/-- The first two coordinates of a point. -/
def base (q : EuclideanSpace ℝ (Fin 4)) : ℂ := ⟨q 0, q 1⟩

/-- The map from the boundary of the model to the boundary of the hollow ball. -/
def toHollow (k : ℕ) (q : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  Kirby.Straightening.join
    (radius k (base q) • ((‖secondCoord q‖⁻¹ : ℝ) • secondCoord q)) (push k (base q))

/-- A point of the boundary of the model: the last coordinates over the disc with holes. -/
theorem mem_frontier_model_iff {q : EuclideanSpace ℝ (Fin 4)} :
    q ∈ frontier (Trisection.model k) ↔
      base q ∈ region k ∧ ‖secondCoord q‖ ^ 2 = profile k (base q).re (base q).im := by
  have e : ‖secondCoord q‖ ^ 2 = q 2 ^ 2 + q 3 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [secondCoord, sq]
  rw [frontier_model, mem_ofPred_eq, height, sub_eq_zero, ← profile_nonneg_iff_mem, e]
  refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
  show 0 ≤ profile k (q 0) (q 1)
  rw [← h]
  positivity

/-- The length of the first coordinate of the image. -/
theorem norm_firstCoord_toHollow {q : EuclideanSpace ℝ (Fin 4)}
    (hq : q ∈ frontier (Trisection.model k)) :
    ‖firstCoord (toHollow k q)‖ = radius k (base q) := by
  obtain ⟨hv, hu⟩ := mem_frontier_model_iff.1 hq
  rw [toHollow, Kirby.Straightening.firstCoord_join, norm_smul, norm_smul,
    Real.norm_of_nonneg (radius_nonneg hv), norm_inv, norm_norm]
  rcases eq_or_ne ‖secondCoord q‖ 0 with h | h
  · rw [h, zero_pow two_ne_zero] at hu
    rw [(radius_eq_zero_iff hv).2 hu.symm, zero_mul]
  · rw [inv_mul_cancel₀ h, mul_one]

/-- The image is in the boundary of the hollow ball. -/
theorem mapsTo_toHollow (k : ℕ) :
    MapsTo (toHollow k) (frontier (Trisection.model k))
      (hollowSphere (range (centre k)) (outer k)) := by
  intro q hq
  obtain ⟨hv, -⟩ := mem_frontier_model_iff.1 hq
  have hz := norm_firstCoord_toHollow hq
  have hw : secondCoord (toHollow k q) = push k (base q) := Kirby.Straightening.secondCoord_join _ _
  obtain ⟨hg, hfar⟩ := push_mem hv
  have hsh := share_mem hv
  have hn : ‖toHollow k q‖ ^ 2 =
      (1 - ‖push k (base q)‖ ^ 2) * share k (base q) ^ 2 + ‖push k (base q)‖ ^ 2 := by
    rw [Kirby.Straightening.norm_sq_eq, hz, hw, radius, mul_pow, Real.sq_sqrt
      (by nlinarith [norm_nonneg (push k (base q))])]
  have hle : ‖toHollow k q‖ ≤ 1 := by
    refine (sq_le_one_iff₀ (norm_nonneg _)).1 ?_
    rw [hn]
    have h1 : share k (base q) ^ 2 ≤ 1 := pow_le_one₀ hsh.1 hsh.2
    have h2 : 0 ≤ 1 - ‖push k (base q)‖ ^ 2 := by nlinarith [norm_nonneg (push k (base q))]
    nlinarith
  refine ⟨⟨hle, ?_⟩, ?_⟩
  · rintro _ ⟨i, rfl⟩
    rw [hw]
    exact hfar i
  · rcases near_or_far k (base q) with ⟨i, hi⟩ | h
    · exact .inr ⟨_, ⟨i, rfl⟩, by rw [hw]; exact norm_push_sub_of_near (hv.2 i) hi.le⟩
    · refine .inl ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_)
      rw [hn, (push_of_far h).2]
      ring

/-- The point of the disc with holes over a given image. -/
theorem base_eq_of_push {v : ℂ} (hv : v ∈ region k) :
    (∀ i, ‖push k v - centre k i‖ = outer k →
      v = centre k i + ((inner k + (outer k - inner k) * share k v) / outer k) •
        (push k v - centre k i)) ∧
    ((∀ i, ‖push k v - centre k i‖ ≠ outer k) → v = push k v) := by
  have hio := inner_lt_outer k
  rcases near_or_far k v with ⟨j, hj⟩ | h
  · have e := norm_push_sub_of_near (hv.2 j) hj.le
    refine ⟨fun i hi => ?_, fun h => absurd e (h j)⟩
    obtain rfl : i = j := by
      by_contra hne
      linarith [outer_lt_of_le (Ne.symm hne) e.le]
    obtain ⟨hp, hs⟩ := push_of_near (hv.2 i) hj.le
    rw [hp, hs, add_sub_cancel_left, smul_smul, mul_div_cancel₀ _ (by linarith :
      outer k - inner k ≠ 0), add_sub_cancel, div_mul_div_cancel₀ hio.2.1.ne', div_self
      ((Surface.StandardModel.radius_pos i).trans_le (hv.2 i)).ne', one_smul, add_sub_cancel]
  · obtain ⟨hp, hs⟩ := push_of_far h
    refine ⟨fun i hi => ?_, fun _ => hp.symm⟩
    rw [hp, hs, mul_one, add_sub_cancel, div_self hio.2.1.ne', one_smul, add_sub_cancel]

/-- The map is injective on the boundary of the model. -/
theorem injOn_toHollow (k : ℕ) : InjOn (toHollow k) (frontier (Trisection.model k)) := by
  intro q hq q' hq' h
  obtain ⟨hv, hu⟩ := mem_frontier_model_iff.1 hq
  obtain ⟨hv', hu'⟩ := mem_frontier_model_iff.1 hq'
  have hw : push k (base q) = push k (base q') := by
    simpa [toHollow] using congrArg secondCoord h
  have hz : radius k (base q) = radius k (base q') := by
    rw [← norm_firstCoord_toHollow hq, ← norm_firstCoord_toHollow hq', h]
  have hb : base q = base q' := by
    by_cases hc : ∃ i, ‖push k (base q) - centre k i‖ = outer k
    · obtain ⟨i, hi⟩ := hc
      have hlt : ‖push k (base q)‖ < 1 := by
        have := norm_centre_add_outer i
        have := norm_le_norm_add_norm_sub' (push k (base q)) (centre k i)
        linarith
      have hs : share k (base q) = share k (base q') := by
        simp only [radius, ← hw] at hz
        exact mul_left_cancel₀ (Real.sqrt_pos.2
          (by nlinarith [norm_nonneg (push k (base q))])).ne' hz
      rw [(base_eq_of_push hv).1 i hi, (base_eq_of_push hv').1 i (hw ▸ hi), hw, hs]
    · rw [(base_eq_of_push hv).2 fun i hi => hc ⟨i, hi⟩,
        (base_eq_of_push hv').2 fun i hi => hc ⟨i, hw ▸ hi⟩, hw]
  have hu2 : secondCoord q = secondCoord q' := by
    have hn : ‖secondCoord q‖ = ‖secondCoord q'‖ :=
      (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by rw [hu, hu', hb])
    rcases eq_or_ne ‖secondCoord q‖ 0 with h0 | h0
    · rw [norm_eq_zero.1 h0, norm_eq_zero.1 (hn.symm.trans h0)]
    · have hr : radius k (base q) ≠ 0 := fun e => h0 (by
        rw [(radius_eq_zero_iff hv).1 e] at hu
        exact pow_eq_zero_iff two_ne_zero |>.1 hu)
      have hf := congrArg firstCoord h
      simp only [toHollow, Kirby.Straightening.firstCoord_join, ← hz, ← hn] at hf
      exact smul_right_injective ℂ (inv_ne_zero h0) (smul_right_injective ℂ hr hf)
  ext j
  fin_cases j
  exacts [congrArg Complex.re hb, congrArg Complex.im hb, congrArg Complex.re hu2,
    congrArg Complex.im hu2]

/-- Every point of the disc with the greater holes and every share come from the disc with
holes. -/
theorem exists_push_eq {w : ℂ} (hw : ‖w‖ ≤ 1) (hfar : ∀ i, outer k ≤ ‖w - centre k i‖) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hoff : (∀ i, ‖w - centre k i‖ ≠ outer k) → s = 1) :
    ∃ v ∈ region k, push k v = w ∧ share k v = s := by
  have hio := inner_lt_outer k
  by_cases hc : ∃ i, ‖w - centre k i‖ = outer k
  · obtain ⟨i, hi⟩ := hc
    have hρ : 0 < inner k := Surface.StandardModel.radius_pos i
    set r := (inner k + (outer k - inner k) * s) / outer k with hr
    have h1 : inner k / outer k ≤ r ∧ r ≤ 1 := by
      refine ⟨?_, (div_le_one hio.2.1).2 (by nlinarith [hs.2])⟩
      exact div_le_div_of_nonneg_right (by nlinarith [hs.1]) hio.2.1.le
    set v := centre k i + r • (w - centre k i) with hv
    have hd : ‖v - centre k i‖ = inner k + (outer k - inner k) * s := by
      rw [hv, add_sub_cancel_left, norm_smul, hi, Real.norm_of_nonneg
        ((div_nonneg hρ.le hio.2.1.le).trans h1.1), hr, div_mul_cancel₀ _ hio.2.1.ne']
    have hn₀ : inner k ≤ ‖v - centre k i‖ := by rw [hd]; nlinarith [hs.1]
    have hn₁ : ‖v - centre k i‖ ≤ outer k := by rw [hd]; nlinarith [hs.2]
    obtain ⟨hp, hsh⟩ := push_of_near hn₀ hn₁
    refine ⟨v, ⟨?_, fun j => ?_⟩, ?_, ?_⟩
    · have := norm_centre_add_outer i
      have := norm_le_norm_add_norm_sub' v (centre k i)
      linarith
    · rcases eq_or_ne i j with rfl | hj
      · exact hn₀
      · linarith [outer_lt_of_le hj hn₁]
    · rw [hp, hd, hv, add_sub_cancel_left, smul_smul, hr,
        div_mul_div_cancel₀ (show inner k + (outer k - inner k) * s ≠ 0 by nlinarith [hs.1]),
        div_self hio.2.1.ne', one_smul, add_sub_cancel]
    · rw [hsh, hd, add_sub_cancel_left, mul_div_cancel_left₀ _ (by linarith)]
  · obtain ⟨hp, hsh⟩ := push_of_far hfar
    exact ⟨w, ⟨hw, fun i => hio.1.le.trans (hfar i)⟩, hp,
      hsh.trans (hoff fun i hi => hc ⟨i, hi⟩).symm⟩

/-- The map is onto the boundary of the hollow ball. -/
theorem surjOn_toHollow (k : ℕ) :
    SurjOn (toHollow k) (frontier (Trisection.model k))
      (hollowSphere (range (centre k)) (outer k)) := by
  rintro p ⟨⟨hp, hfar⟩, hbd⟩
  set z := firstCoord p
  set w := secondCoord p
  have hw : ‖w‖ ≤ 1 := (Kirby.norm_secondCoord_le p).trans hp
  have hfar' : ∀ i, outer k ≤ ‖w - centre k i‖ := fun i => hfar _ ⟨i, rfl⟩
  have hsum : ‖z‖ ^ 2 + ‖w‖ ^ 2 ≤ 1 := by
    rw [← Kirby.Straightening.norm_sq_eq]
    exact pow_le_one₀ (norm_nonneg _) hp
  set R := √(1 - ‖w‖ ^ 2) with hR
  have hzR : ‖z‖ ≤ R := Real.le_sqrt_of_sq_le (by linarith)
  obtain ⟨s, hs, hsR, hoff⟩ : ∃ s ∈ Icc (0 : ℝ) 1, R * s = ‖z‖ ∧
      ((∀ i, ‖w - centre k i‖ ≠ outer k) → s = 1) := by
    rcases eq_or_ne R 0 with h0 | h0
    · exact ⟨1, right_mem_Icc.2 zero_le_one, by
        rw [mul_one]; linarith [norm_nonneg z], fun _ => rfl⟩
    · refine ⟨‖z‖ / R, ⟨div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _),
        div_le_one_of_le₀ hzR (Real.sqrt_nonneg _)⟩, mul_div_cancel₀ _ h0, fun hoff => ?_⟩
      rcases hbd with h1 | ⟨_, ⟨i, rfl⟩, hi⟩
      · have e : ‖z‖ = R := by
          rw [hR, ← Real.sqrt_sq (norm_nonneg z)]
          congr 1
          have h2 := Kirby.Straightening.norm_sq_eq p
          rw [h1] at h2
          linarith
        rw [e, div_self h0]
      · exact absurd hi (hoff i)
  obtain ⟨v, hv, hpv, hsv⟩ := exists_push_eq hw hfar' hs hoff
  have hrad : radius k v = ‖z‖ := by rw [radius, hpv, hsv, ← hR, hsR]
  set P := profile k v.re v.im with hP
  set u : ℂ := (√P * ‖z‖⁻¹ : ℝ) • z with hu
  have hP0 : 0 ≤ P := (profile_nonneg_iff_mem v).2 hv
  have hq : point v u.re u.im ∈ frontier (Trisection.model k) := by
    rw [mem_frontier_model_iff]
    refine ⟨by simpa [base, point] using hv, ?_⟩
    have eb : base (point v u.re u.im) = v := by simp [base, point]
    have eu : secondCoord (point v u.re u.im) = u := by simp [secondCoord, point]
    rw [eb, eu, ← hP, hu, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc]
    rcases eq_or_ne ‖z‖ 0 with h0 | h0
    · rw [h0, mul_zero, mul_zero, zero_pow two_ne_zero]
      exact ((radius_eq_zero_iff hv).1 (hrad.trans h0)).symm
    · rw [inv_mul_cancel₀ h0, mul_one, Real.sq_sqrt hP0]
  refine ⟨_, hq, ?_⟩
  have hz := norm_firstCoord_toHollow hq
  have eb : base (point v u.re u.im) = v := by simp [base, point]
  have eu : secondCoord (point v u.re u.im) = u := by simp [secondCoord, point]
  rw [eb] at hz
  refine Kirby.Straightening.ext_coords ?_ (by simp [toHollow, eb, hpv, w])
  rcases eq_or_ne ‖z‖ 0 with h0 | h0
  · rw [hrad, h0] at hz
    exact (norm_eq_zero.1 hz).trans (norm_eq_zero.1 h0).symm
  · have hPne : √P ≠ 0 := fun e => h0 (by
      rw [← hrad, (radius_eq_zero_iff hv).2]
      exact (Real.sqrt_eq_zero hP0).1 e)
    have hnu : ‖u‖ = √P := by
      rw [hu, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc, inv_mul_cancel₀ h0,
        mul_one]
    simp only [toHollow, Kirby.Straightening.firstCoord_join, eb, eu, hrad, hnu]
    rw [hu, smul_smul, smul_smul]
    conv_rhs => rw [show firstCoord p = (1 : ℝ) • z from (one_smul ℝ z).symm]
    congr 1
    field_simp

/-- The map is continuous on the boundary of the model. -/
theorem continuousOn_toHollow (k : ℕ) :
    ContinuousOn (toHollow k) (frontier (Trisection.model k)) := by
  have hu : Continuous fun q : EuclideanSpace ℝ (Fin 4) => secondCoord q :=
    Kirby.continuous_secondCoord
  have hb : Continuous base := by
    have e : base = fun q => ((q 0 : ℝ) : ℂ) + ((q 1 : ℝ) : ℂ) * Complex.I := by
      funext q; apply Complex.ext <;> simp [base]
    rw [e]
    fun_prop
  have hio := (inner_lt_outer k).1
  have hp : ContinuousOn (push k) (region k) := by
    unfold push
    refine continuousOn_id.add (continuousOn_finsetSum _ fun i _ => ?_)
    refine (continuousOn_const.sup ((continuousOn_const.div
      (continuous_id.sub continuous_const).norm.continuousOn fun v hv => ?_).sub
        continuousOn_const)).smul (continuous_id.sub continuous_const).continuousOn
    exact ((Surface.StandardModel.radius_pos i).trans_le (hv.2 i)).ne'
  have hr : ContinuousOn (radius k) (region k) := by
    unfold radius share
    exact ((continuousOn_const.sub (hp.norm.pow 2)).sqrt).mul
      (Continuous.continuousOn (by fun_prop))
  have hmaps : MapsTo base (frontier (Trisection.model k)) (region k) :=
    fun q hq => (mem_frontier_model_iff.1 hq).1
  refine Kirby.Straightening.continuousOn_join ?_ (hp.comp hb.continuousOn hmaps)
  intro q hq
  have hR := (hr.comp hb.continuousOn hmaps) q hq
  by_cases h : secondCoord q = 0
  · obtain ⟨hv, he⟩ := mem_frontier_model_iff.1 hq
    have h0 : radius k (base q) = 0 :=
      (radius_eq_zero_iff hv).2 (by rw [← he, h]; simp)
    unfold ContinuousWithinAt at hR ⊢
    simp only [h, smul_zero]
    rw [comp_apply, h0] at hR
    refine squeeze_zero_norm (fun x => ?_) (tendsto_norm_zero.comp hR)
    simp only [comp_apply, norm_smul, norm_inv, norm_norm]
    exact mul_le_of_le_one_right (norm_nonneg _) inv_mul_le_one
  · exact hR.smul ((((hu.continuousAt).norm.inv₀ (norm_ne_zero_iff.2 h)).smul
      hu.continuousAt).continuousWithinAt)

/-- The boundary of the model is the boundary of the hollow ball with the greater circles. -/
theorem nonempty_homeomorph_hollowSphere (k : ℕ) :
    Nonempty (frontier (Trisection.model k) ≃ₜ hollowSphere (range (centre k)) (outer k)) := by
  have : CompactSpace (frontier (Trisection.model k)) :=
    isCompact_iff_compactSpace.1 ((isCompact_model k).of_isClosed_subset isClosed_frontier
      (isClosed_model k).frontier_subset)
  let e := Equiv.ofBijective ((mapsTo_toHollow k).restrict)
    ⟨(mapsTo_toHollow k).restrict_inj.2 (injOn_toHollow k),
      fun p => let ⟨q, hq, h⟩ := surjOn_toHollow k p.2; ⟨⟨q, hq⟩, Subtype.ext h⟩⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2
    (f := e) ((continuousOn_toHollow k).mapsToRestrict (mapsTo_toHollow k))⟩

/-- **The boundary of the model is the boundary of a hollow ball** with as many discs as the model
has holes. -/
theorem exists_homeomorph_hollowSphere (k : ℕ) :
    ∃ (c : Fin k → ℂ) (ε : ℝ), Injective c ∧ IsDotConfiguration (range c) ε ∧
      Nonempty (frontier (Trisection.model k) ≃ₜ hollowSphere (range c) ε) := by
  refine ⟨centre k, outer k, fun i j h => ?_, isDotConfiguration_centre k,
    nonempty_homeomorph_hollowSphere k⟩
  by_contra hij
  have := two_outer_lt hij
  rw [h, sub_self, norm_zero] at this
  linarith [(inner_lt_outer k).2.1]

end HandleCalculus.Model

end
