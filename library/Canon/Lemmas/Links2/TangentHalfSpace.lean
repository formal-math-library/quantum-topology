/-
The tangent half-spaces of balls and cubes.
-/
import Canon.Skein.Module
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Tangent half-spaces of balls and cubes

At a boundary point of a round ball the vectors that point into the ball form a half-space.  In the
cube `[-3, 3]³` this is so at the points inside the faces, and at no others.

## Main results

* `Published2.notMem_interior_of_posTangentConeAt_eq`: there is no tangent half-space at an inner
  point.
* `Published2.posTangentConeAt_closedBall`: the half-space at a boundary point of a round ball.
* `Published2.exists_posTangentConeAt_standardBall_iff`: the points of the cube with a tangent
  half-space.
-/

open Set Filter Metric
open scoped Topology

namespace Published2

/-- A set has no tangent half-space at an inner point. -/
theorem notMem_interior_of_posTangentConeAt_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Set E} {p v : E} {l : E →L[ℝ] ℝ} (hl : posTangentConeAt B p = {w | 0 ≤ l w})
    (hv : l v ≠ 0) : p ∉ interior B := by
  intro hp
  have huniv : posTangentConeAt B p = univ := by
    refine eq_univ_of_forall fun w => ?_
    refine mem_posTangentConeAt_of_frequently_mem (Eventually.frequently ?_)
    have hlim : Tendsto (fun t : ℝ => p + t • w) (𝓝[>] 0) (𝓝 p) :=
      tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
    exact hlim.eventually (mem_interior_iff_mem_nhds.1 hp)
  rw [huniv] at hl
  have h1 : 0 ≤ l v := hl.subset (mem_univ v)
  have h2 : 0 ≤ l (-v) := hl.subset (mem_univ (-v))
  rw [map_neg] at h2
  exact hv (le_antisymm (by linarith) h1)

/-! ### Round balls -/

/-- At a boundary point of a round ball the tangent cone is the half-space behind the tangent
plane. -/
theorem posTangentConeAt_closedBall {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c p : E} {r : ℝ} (hr : 0 < r) (hp : p ∈ sphere c r) :
    posTangentConeAt (closedBall c r) p = {w | inner ℝ (p - c) w ≤ 0} := by
  have hpr : ‖p - c‖ = r := mem_sphere_iff_norm.1 hp
  refine Subset.antisymm (fun w hw => ?_) fun w hw => ?_
  · have h : IsLocalMaxOn (fun q : E => inner ℝ (p - c) q) (closedBall c r) p := by
      refine eventually_mem_nhdsWithin.mono fun q hq => ?_
      have h1 : inner ℝ (p - c) (q - c) ≤ inner ℝ (p - c) (p - c) := by
        refine (real_inner_le_norm _ _).trans ?_
        rw [real_inner_self_eq_norm_mul_norm, hpr]
        exact mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hq) hr.le
      rw [inner_sub_right, inner_sub_right] at h1
      exact sub_le_sub_iff_right _ |>.1 h1
    have h' : HasFDerivWithinAt (fun q : E => inner ℝ (p - c) q) (innerSL ℝ (p - c))
        (closedBall c r) p := (innerSL ℝ (p - c)).hasFDerivWithinAt
    exact h.hasFDerivWithinAt_nonpos h' hw
  · have hcl : IsClosed (posTangentConeAt (closedBall c r) p) := by
      rw [posTangentConeAt, tangentConeAt_def]
      exact isClosed_setOfPred_clusterPt
    have key : ∀ v : E, inner ℝ (p - c) v < 0 → v ∈ posTangentConeAt (closedBall c r) p := by
      intro v hv
      refine mem_posTangentConeAt_of_frequently_mem (Eventually.frequently ?_)
      have hlim : Tendsto (fun t : ℝ => 2 * inner ℝ (p - c) v + t * ‖v‖ ^ 2) (𝓝[>] 0)
          (𝓝 (2 * inner ℝ (p - c) v)) :=
        tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
      filter_upwards [hlim.eventually (gt_mem_nhds (by linarith : 2 * inner ℝ (p - c) v < 0)),
        eventually_mem_nhdsWithin] with t ht ht0
      have ht0 : 0 < t := ht0
      rw [mem_closedBall_iff_norm, ← abs_of_pos hr, ← abs_norm, ← sq_le_sq]
      have h1 : p + t • v - c = (p - c) + t • v := by abel
      rw [h1, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg ht0.le, hpr]
      nlinarith
    have hsub : closure {v | inner ℝ (p - c) v < 0} ⊆ posTangentConeAt (closedBall c r) p :=
      closure_minimal key hcl
    refine hsub ?_
    have hlim : Tendsto (fun ε : ℝ => w - ε • (p - c)) (𝓝[>] 0) (𝓝 w) :=
      tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
    refine mem_closure_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun ε hε => ?_)
    have hε : 0 < ε := hε
    have hw : inner ℝ (p - c) w ≤ 0 := hw
    rw [mem_ofPred_eq, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hpr]
    nlinarith [mul_pos hε (pow_pos hr 2)]

/-! ### The cube -/

/-- The interior of the cube. -/
theorem mem_interior_standardBall {p : EuclideanSpace ℝ (Fin 3)} (h : ∀ a, |p a| < 3) :
    p ∈ interior Skein.standardBall := by
  refine mem_interior.2 ⟨{q | ∀ a, |q a| < 3}, fun q hq a => (hq a).le, ?_, h⟩
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite fun a =>
    isOpen_lt (continuous_abs.comp
      (EuclideanSpace.proj a : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous) continuous_const

/-- A vector that points out of the cube through a face is not in the tangent cone. -/
theorem mul_nonpos_of_mem_posTangentConeAt {p v : EuclideanSpace ℝ (Fin 3)} {a : Fin 3}
    (ha : |p a| = 3) (hv : v ∈ posTangentConeAt Skein.standardBall p) : p a * v a ≤ 0 := by
  have h : IsLocalMaxOn (fun q : EuclideanSpace ℝ (Fin 3) => p a * q a) Skein.standardBall p := by
    refine eventually_mem_nhdsWithin.mono fun q hq => ?_
    calc p a * q a ≤ |p a| * |q a| := (le_abs_self _).trans (abs_mul _ _).le
      _ ≤ |p a| * |p a| := mul_le_mul_of_nonneg_left ((hq a).trans ha.ge) (abs_nonneg _)
      _ = p a * p a := abs_mul_abs_self _
  have h' : HasFDerivWithinAt (fun q : EuclideanSpace ℝ (Fin 3) => p a * q a)
      (p a • EuclideanSpace.proj a : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) Skein.standardBall p :=
    (p a • EuclideanSpace.proj a : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivWithinAt
  exact h.hasFDerivWithinAt_nonpos h' hv

/-- At a point inside a face of the cube the tangent cone is the half-space of the face. -/
theorem posTangentConeAt_standardBall {p : EuclideanSpace ℝ (Fin 3)} {a : Fin 3}
    (ha : |p a| = 3) (hb : ∀ b ≠ a, |p b| < 3) :
    posTangentConeAt Skein.standardBall p = {v | p a * v a ≤ 0} := by
  refine Subset.antisymm (fun v => mul_nonpos_of_mem_posTangentConeAt ha) fun v hv => ?_
  refine mem_posTangentConeAt_of_frequently_mem (Eventually.frequently ?_)
  suffices H : ∀ b, ∀ᶠ t : ℝ in 𝓝[>] 0, |p b + t * v b| ≤ 3 from
    (eventually_all.2 H).mono fun t ht b => by simpa using ht b
  intro b
  have hlim : Tendsto (fun t : ℝ => p b + t * v b) (𝓝[>] 0) (𝓝 (p b)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  by_cases hba : b = a
  · subst hba
    have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < p b * (p b + t * v b) := by
      refine (hlim.const_mul (p b)).eventually (lt_mem_nhds ?_)
      rw [← abs_mul_abs_self, ha]
      norm_num
    have hv : p b * v b ≤ 0 := hv
    filter_upwards [h1, eventually_mem_nhdsWithin] with t h1 ht
    have ht : 0 < t := ht
    rcases (abs_eq (by norm_num)).1 ha with h | h <;> rw [h] at h1 hv ⊢ <;>
      rw [abs_le] <;> constructor <;> nlinarith
  · exact (hlim.abs.eventually (gt_mem_nhds (hb b hba))).mono fun t ht => ht.le

/-- A point `p` of the cube has a tangent half-space, whose boundary plane contains the vector `f`
and not the vector `v`, if and only if it lies inside a face, to which `f` is parallel and `v` is
not. -/
theorem exists_posTangentConeAt_standardBall_iff {p v f : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ Skein.standardBall) :
    (∃ l : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
      posTangentConeAt Skein.standardBall p = {w | 0 ≤ l w} ∧ l v ≠ 0 ∧ l f = 0) ↔
      ∃ a, |p a| = 3 ∧ (∀ b ≠ a, |p b| < 3) ∧ v a ≠ 0 ∧ f a = 0 := by
  constructor
  · rintro ⟨l, hl, hv, hf⟩
    have key : ∀ a, |p a| = 3 → ∀ w : EuclideanSpace ℝ (Fin 3), l w = 0 → w a = 0 := by
      intro a ha w hw
      have h1 := mul_nonpos_of_mem_posTangentConeAt ha (v := w) (by rw [hl]; exact hw.ge)
      have h2 := mul_nonpos_of_mem_posTangentConeAt ha (v := -w) (by
        rw [hl]
        change 0 ≤ l (-w)
        rw [map_neg, hw, neg_zero])
      have h3 : p a * w a = 0 := le_antisymm h1 (by
        have : p a * (-w) a = -(p a * w a) := by simp
        linarith)
      refine (mul_eq_zero.1 h3).resolve_left fun h0 => ?_
      rw [h0, abs_zero] at ha
      norm_num at ha
    have hex : ∃ a, |p a| = 3 := by
      by_contra! hne
      exact notMem_interior_of_posTangentConeAt_eq hl hv
        (mem_interior_standardBall fun a => lt_of_le_of_ne (hp a) (hne a))
    obtain ⟨a, ha⟩ := hex
    refine ⟨a, ha, fun b hba => lt_of_le_of_ne (hp b) fun hb => ?_, fun hva => ?_, key a ha f hf⟩
    · have h1 := key a ha (l (EuclideanSpace.single b 1) • EuclideanSpace.single a 1 -
        l (EuclideanSpace.single a 1) • EuclideanSpace.single b 1) (by simp [mul_comm])
      have h2 := key b hb (l (EuclideanSpace.single b 1) • EuclideanSpace.single a 1 -
        l (EuclideanSpace.single a 1) • EuclideanSpace.single b 1) (by simp [mul_comm])
      simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, hba, hba.symm,
        if_true, if_false, mul_one, mul_zero, sub_zero, zero_sub, neg_eq_zero] at h1 h2
      have h3 := key a ha (EuclideanSpace.single a 1) h2
      simp at h3
    · have h1 := key a ha (l v • EuclideanSpace.single a 1 - l (EuclideanSpace.single a 1) • v)
        (by simp [mul_comm])
      exact hv (by simpa [hva] using h1)
  · rintro ⟨a, ha, hb, hv, hf⟩
    refine ⟨-(p a • EuclideanSpace.proj a), ?_, ?_, ?_⟩
    · rw [posTangentConeAt_standardBall ha hb]
      ext w
      simp
    · have h0 : p a ≠ 0 := fun h0 => by
        rw [h0, abs_zero] at ha
        norm_num at ha
      simpa [h0] using hv
    · simp [hf]

end Published2
