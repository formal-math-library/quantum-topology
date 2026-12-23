/-
Pictures of two arcs of the cube are string tangles of the cube.
-/
import Canon.Lemmas.Homfly.Writhe.Picture
import Canon.Lemmas.Links2.TangentHalfSpace
import Canon.Published2.StringTangle

/-!
# Pictures of two arcs

The proofs about the writhe use pictures of two arcs of the standard cube, run over `[-3, 3]`, each
with a side vector.  The official notion is that of a framed string tangle with two strings, run
over `[0, 1]`.

## Main results

* `Published2.Links.SkeinPicture.isPicture_arc`: a string tangle is a picture.
* `Published2.Links.SkeinPicture.exists_stringTangle_iff`: the pictures that are string tangles.
-/

noncomputable section

namespace Published2.Links.SkeinPicture

open Homfly.Writhe Set Skein
open scoped ContDiff

variable (T : StringTangle standardBall 2)

/-- The strings of a tangle with two strings, run over `[-3, 3]`. -/
def arc (r : Fin 2) (x : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  T.string r (6⁻¹ * x + 2⁻¹)

/-- The vectors along the strings, run over `[-3, 3]`. -/
def side (r : Fin 2) (x : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  T.framing r (6⁻¹ * x + 2⁻¹)

/-- The velocity of a string run over `[-3, 3]`. -/
theorem deriv_arc (r : Fin 2) (x : ℝ) :
    deriv (arc T r) x = (6⁻¹ : ℝ) • deriv (T.string r) (6⁻¹ * x + 2⁻¹) :=
  (deriv_comp_mul_left 6⁻¹ (fun y => T.string r (y + 2⁻¹)) x).trans
    (by rw [deriv_comp_add_const])

/-- The parameters in `[-3, 3]` are run over `[0, 1]`. -/
theorem param_mem {x : ℝ} (hx : x ∈ Icc (-3 : ℝ) 3) : 6⁻¹ * x + 2⁻¹ ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith [hx.1], by linarith [hx.2]⟩

variable {T} in
/-- A string of a tangle lies in the cube. -/
theorem string_mem_standardBall (r : Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    T.string r t ∈ standardBall := by
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · exact T.string_mem r t (by simp [← h0])
  rcases eq_or_lt_of_le ht.2 with h1 | h1
  · exact T.string_mem r t (by simp [h1])
  exact interior_subset (T.string_mem_interior r t ⟨h0, h1⟩)

/-- A linear function that is largest on the face of a point `p` of the cube. -/
theorem exists_face {p f : EuclideanSpace ℝ (Fin 3)} {a : Fin 3} (ha : |p a| = 3) (hf : f a = 0) :
    ∃ ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ, (∀ q ∈ standardBall, ℓ q ≤ 3) ∧ ℓ p = 3 ∧
      (∀ v, ℓ v = 3⁻¹ * (p a * v a)) ∧ ℓ f = 0 := by
  have h (v : EuclideanSpace ℝ (Fin 3)) : ((3⁻¹ * p a) • EuclideanSpace.proj a :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) v = 3⁻¹ * (p a * v a) := by
    simp [mul_assoc]
  refine ⟨(3⁻¹ * p a) • EuclideanSpace.proj a, fun q hq => ?_, ?_, h, by rw [h, hf]; simp⟩
  · rw [h]
    have h1 : p a * q a ≤ 3 * 3 := (le_abs_self _).trans (by
      rw [abs_mul, ha]
      exact mul_le_mul_of_nonneg_left (hq a) (by norm_num))
    linarith
  · rw [h, ← abs_mul_abs_self, ha]
    norm_num

/-- Where a string touches a face of the cube, its parts point into the cube. -/
theorem mul_deriv_string_nonpos (r : Fin 2) {t y : ℝ} {a : Fin 3} (ht : t ∈ Icc (0 : ℝ) 1)
    (hy : t + y ∈ Icc (0 : ℝ) 1) (ha : |T.string r t a| = 3) :
    y * (T.string r t a * deriv (T.string r) t a) ≤ 0 := by
  have h : IsLocalMaxOn (fun u => T.string r t a * T.string r u a) (Icc 0 1) t := by
    refine eventually_mem_nhdsWithin.mono fun u hu => ?_
    calc T.string r t a * T.string r u a ≤ |T.string r t a| * |T.string r u a| :=
          (le_abs_self _).trans (abs_mul _ _).le
      _ ≤ |T.string r t a| * |T.string r t a| :=
          mul_le_mul_of_nonneg_left ((string_mem_standardBall r hu a).trans ha.ge) (abs_nonneg _)
      _ = T.string r t a * T.string r t a := abs_mul_abs_self _
  have hd : HasDerivAt (fun u => T.string r t a * T.string r u a)
      (T.string r t a * deriv (T.string r) t a) t :=
    ((EuclideanSpace.proj a : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
      ((T.contDiff_string r).differentiable (by simp) t).hasDerivAt).const_mul _
  have hy' : y ∈ posTangentConeAt (Icc (0 : ℝ) 1) t := by
    have := sub_mem_posTangentConeAt_of_segment_subset ((convex_Icc (0 : ℝ) 1).segment_subset ht hy)
    rwa [add_sub_cancel_left] at this
  simpa using h.hasFDerivWithinAt_nonpos hd.hasFDerivAt.hasFDerivWithinAt hy'

/-- **A string tangle of the cube with two strings is a picture.** -/
theorem isPicture_arc : IsPicture (arc T) (side T) where
  contDiff r := (T.contDiff_string r).comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  deriv_ne r x hx := by
    rw [deriv_arc]
    exact smul_ne_zero (by norm_num) ((T.linearIndependent r _ (param_mem hx)).ne_zero 0)
  inj r r' x hx y hy h := by
    obtain ⟨h1, h2⟩ := T.string_injective r r' _ (param_mem hx) _ (param_mem hy) h
    exact ⟨h1, by linarith⟩
  mem r x hx := string_mem_standardBall r (param_mem hx)
  exit r := by
    obtain ⟨a, h1, -, h2, h3⟩ := (exists_posTangentConeAt_standardBall_iff
      (T.string_mem r 1 (by simp))).1 (T.transverse r 1 (by simp))
    obtain ⟨ℓ, hℓ, hp, hv, hf⟩ := exists_face h1 h3
    have e : (6⁻¹ * 3 + 2⁻¹ : ℝ) = 1 := by norm_num
    refine ⟨ℓ, hℓ, by rw [arc, e, hp], ?_, by rw [side, e, hf]⟩
    have h4 : T.string r 1 a ≠ 0 := fun h0 => by
      rw [h0, abs_zero] at h1
      norm_num at h1
    rw [deriv_arc, e, map_smul, hv, smul_eq_mul]
    have := lt_of_le_of_ne (mul_deriv_string_nonpos T r (y := -1) (by simp) (by simp) h1)
      (mul_ne_zero (by norm_num) (mul_ne_zero h4 h2))
    linarith
  entry r := by
    obtain ⟨a, h1, -, h2, h3⟩ := (exists_posTangentConeAt_standardBall_iff
      (T.string_mem r 0 (by simp))).1 (T.transverse r 0 (by simp))
    obtain ⟨ℓ, hℓ, hp, hv, hf⟩ := exists_face h1 h3
    have e : (6⁻¹ * (-3) + 2⁻¹ : ℝ) = 0 := by norm_num
    refine ⟨ℓ, hℓ, by rw [arc, e, hp], ?_, by rw [side, e, hf]⟩
    have h4 : T.string r 0 a ≠ 0 := fun h0 => by
      rw [h0, abs_zero] at h1
      norm_num at h1
    rw [deriv_arc, e, map_smul, hv, smul_eq_mul]
    have := lt_of_le_of_ne (mul_deriv_string_nonpos T r (y := 1) (by simp) (by simp) h1)
      (mul_ne_zero one_ne_zero (mul_ne_zero h4 h2))
    linarith

/-- A linear function with values at most `3` on the cube, and equal to `3` at a point of the cube,
is constant in the directions in which the point lies inside the cube. -/
theorem apply_single_eq_zero {ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hℓ : ∀ q ∈ standardBall, ℓ q ≤ 3) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardBall)
    (h : ℓ p = 3) {b : Fin 3} (hb : |p b| < 3) : ℓ (EuclideanSpace.single b 1) = 0 := by
  have key : ∀ s : ℝ, |s| ≤ 3 - |p b| → s * ℓ (EuclideanSpace.single b 1) ≤ 0 := by
    intro s hs
    have h1 := hℓ (p + s • EuclideanSpace.single b 1) fun c => by
      rcases eq_or_ne c b with rfl | hc
      · simpa using (abs_add_le _ _).trans (by linarith)
      · simpa [hc] using hp c
    rw [map_add, map_smul, h, smul_eq_mul] at h1
    linarith
  have h1 := key (3 - |p b|) (abs_of_pos (by linarith)).le
  have h2 := key (-(3 - |p b|)) (by rw [abs_neg, abs_of_pos (by linarith)])
  have h3 : 0 < 3 - |p b| := by linarith
  exact (mul_eq_zero.1 (le_antisymm h1 (by linarith))).resolve_left h3.ne'

/-- A linear function that is largest at a point inside a face depends on the coordinate of the face
alone. -/
theorem apply_eq_mul {ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hℓ : ∀ q ∈ standardBall, ℓ q ≤ 3) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardBall)
    (h : ℓ p = 3) {a : Fin 3} (ha : ∀ b ≠ a, |p b| < 3) :
    |p a| = 3 ∧ ∃ k ≠ (0 : ℝ), ∀ v, ℓ v = k * v a := by
  have h1 : ∀ v, ℓ v = ℓ (EuclideanSpace.single a 1) * v a := by
    intro v
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v]
    rw [map_sum, Finset.sum_eq_single a]
    · simp [mul_comm]
    · intro b _ hb
      simp [apply_single_eq_zero hℓ hp h (ha b hb)]
    · simp
  have h2 : ℓ (EuclideanSpace.single a 1) ≠ 0 := fun h0 => by
    rw [h1, h0, zero_mul] at h
    norm_num at h
  exact ⟨le_antisymm (hp a) (not_lt.1 fun h3 => h2 (apply_single_eq_zero hℓ hp h h3)), _, h2, h1⟩

/-- Independence of two vectors does not depend on the length of the first one. -/
theorem linearIndependent_smul {v w : EuclideanSpace ℝ (Fin 3)} {c : ℝ} (hc : c ≠ 0) :
    LinearIndependent ℝ ![c • v, w] ↔ LinearIndependent ℝ ![v, w] := by
  simpa using LinearIndependent.pair_smul_smul_iff (x := v) (y := w) hc.isUnit isUnit_one

/-- **The pictures that are string tangles.**  Two arcs with side vectors are the strings and the
framing of a string tangle of the cube, run over `[-3, 3]`, if and only if they form a picture, the
side vectors are smooth and nowhere tangent to the arcs, and the arcs lie inside the cube except for
their ends, which lie inside faces. -/
theorem exists_stringTangle_iff {β M : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)} :
    (∃ T : StringTangle standardBall 2, arc T = β ∧ side T = M) ↔
      IsPicture β M ∧ (∀ r, ContDiff ℝ ∞ (M r)) ∧
        (∀ r, ∀ x ∈ Icc (-3 : ℝ) 3, LinearIndependent ℝ ![deriv (β r) x, M r x]) ∧
        (∀ r, ∀ x ∈ Ioo (-3 : ℝ) 3, β r x ∈ interior standardBall) ∧
        ∀ r, ∀ x ∈ ({-3, 3} : Set ℝ), ∃ a, ∀ b ≠ a, |β r x b| < 3 := by
  constructor
  · rintro ⟨T, rfl, rfl⟩
    refine ⟨isPicture_arc T, fun r => (T.contDiff_framing r).comp
      ((contDiff_const.mul contDiff_id).add contDiff_const), fun r x hx => ?_, fun r x hx =>
      T.string_mem_interior r _ ⟨by linarith [hx.1], by linarith [hx.2]⟩, fun r x hx => ?_⟩
    · rw [deriv_arc]
      exact (linearIndependent_smul (by norm_num)).2 (T.linearIndependent r _ (param_mem hx))
    · have ht : 6⁻¹ * x + 2⁻¹ ∈ ({0, 1} : Set ℝ) := by
        rcases hx with rfl | rfl <;> norm_num
      obtain ⟨a, -, h, -⟩ := (exists_posTangentConeAt_standardBall_iff
        (T.string_mem r _ ht)).1 (T.transverse r _ ht)
      exact ⟨a, h⟩
  · rintro ⟨h, hM, hi, hint, hface⟩
    have hd : ∀ r t, deriv (fun t => β r (6 * t - 3)) t = (6 : ℝ) • deriv (β r) (6 * t - 3) :=
      fun r t => (deriv_comp_mul_left 6 (fun y => β r (y - 3)) t).trans (by
        rw [deriv_comp_sub_const])
    have hp : ∀ t ∈ Icc (0 : ℝ) 1, 6 * t - 3 ∈ Icc (-3 : ℝ) 3 := fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨{
      string r t := β r (6 * t - 3)
      framing r t := M r (6 * t - 3)
      contDiff_string r := (h.contDiff r).comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
      contDiff_framing r := (hM r).comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
      string_injective i j s hs t ht e := ?_
      linearIndependent r t ht := ?_
      string_mem_interior r t ht := hint r _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
      string_mem r t ht := ?_
      transverse r t ht := ?_ }, ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := h.inj i j _ (hp s hs) _ (hp t ht) e
      exact ⟨h1, by linarith⟩
    · rw [hd]
      exact (linearIndependent_smul (by norm_num)).2 (hi r _ (hp t ht))
    · refine h.mem r _ (hp t ?_)
      rcases ht with rfl | rfl <;> simp
    · have hx : 6 * t - 3 ∈ ({-3, 3} : Set ℝ) := by
        rcases ht with rfl | rfl <;> norm_num
      have hmem := h.mem r _ (hp t (by rcases ht with rfl | rfl <;> simp))
      obtain ⟨a, ha⟩ := hface r _ hx
      have hl : ∃ ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ, (∀ p ∈ standardBall, ℓ p ≤ 3) ∧
          ℓ (β r (6 * t - 3)) = 3 ∧ ℓ (deriv (β r) (6 * t - 3)) ≠ 0 ∧
          ℓ (M r (6 * t - 3)) = 0 := by
        rcases hx with hx | hx <;> rw [hx]
        · obtain ⟨ℓ, h1, h2, h3, h4⟩ := h.entry r
          exact ⟨ℓ, h1, h2, h3.ne, h4⟩
        · obtain ⟨ℓ, h1, h2, h3, h4⟩ := h.exit r
          exact ⟨ℓ, h1, h2, h3.ne', h4⟩
      obtain ⟨ℓ, h1, h2, h3, h4⟩ := hl
      obtain ⟨h5, k, hk, h6⟩ := apply_eq_mul h1 hmem h2 ha
      rw [h6] at h3 h4
      refine (exists_posTangentConeAt_standardBall_iff hmem).2
        ⟨a, h5, ha, ?_, (mul_eq_zero.1 h4).resolve_left hk⟩
      rw [hd]
      exact mul_ne_zero (by norm_num) (right_ne_zero_of_mul h3)
    · ext r x
      simp only [arc]
      ring_nf
    · ext r x
      simp only [side]
      ring_nf

end Published2.Links.SkeinPicture
