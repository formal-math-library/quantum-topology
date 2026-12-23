/-
A path transport with given values on the leaves of a planar Y-clasper.
-/
import Canon.Lemmas.Clasper.CoreWinding
import Canon.Lemmas.FurtherTheory.HomologyCylinders.HoledDouble
import Canon.Lemmas.FurtherTheory.HomologyCylinders.TransportTwist

/-!
# A representation with given values on the leaves

The leaves of the flat Y-clasper run round the three holes of a disc.  If a surface lies over the
complement of these holes, then some path transport of it takes given values on the leaves.  It is
the trivial one, twisted inside the strips along the outward rays of the holes.

## Main results

* `FurtherTheory.HomologyCylinders.exists_leafTransport`.
-/

open Set Metric Topology Clasper FundamentalGroup
open scoped ComplexConjugate

noncomputable section

namespace FurtherTheory.HomologyCylinders

/-- The plane turned so that the place `k` lies on the positive axis. -/
def turned (k : Fin 3) (ζ : ℂ) : ℂ := ζ * conj (slotDir k)

theorem turned_slotDir_mul (k : Fin 3) (ζ : ℂ) : turned k (slotDir k * ζ) = ζ := by
  rw [turned, mul_right_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_slotDir]
  simp

theorem norm_turned (k : Fin 3) (ζ : ℂ) : ‖turned k ζ‖ = ‖ζ‖ := by
  rw [turned, norm_mul, Complex.norm_conj, norm_slotDir, mul_one]

theorem re_turned_slotDir {i j : Fin 3} (h : i ≠ j) : (turned j (slotDir i)).re = -1 / 2 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [turned, slotDir_eq_cases, slotDir_eq_cases]
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | skip
  all_goals simp [Complex.mul_re]
  all_goals linarith

/-- The strip along the outward ray at the place `k`. -/
def rayStrip (k : Fin 3) : Set ℂ := {ζ | 26 / 5 ≤ (turned k ζ).re ∧ |(turned k ζ).im| ≤ 1 / 8}

theorem isClosed_rayStrip (k : Fin 3) : IsClosed (rayStrip k) := by
  have : Continuous (turned k) := continuous_id.mul continuous_const
  exact (isClosed_le continuous_const (Complex.continuous_re.comp this)).inter
    (isClosed_le (Complex.continuous_im.comp this).abs continuous_const)

/-- A point near the ray at one place is far from the strips at the others. -/
theorem notMem_rayStrip {i j : Fin 3} (h : i ≠ j) {ζ : ℂ} (h0 : 0 ≤ ζ.re) (h1 : |ζ.im| ≤ 1 / 8) :
    slotDir i * ζ ∉ rayStrip j := fun ⟨h2, _⟩ => by
  have e : turned j (slotDir i * ζ) = turned j (slotDir i) * ζ := by
    simp only [turned]
    ring
  have h3 : |(turned j (slotDir i)).im| ≤ 1 := (Complex.abs_im_le_norm _).trans (by
    rw [norm_turned, norm_slotDir])
  have h4 : |(turned j (slotDir i)).im * ζ.im| ≤ 1 * (1 / 8) := by
    rw [abs_mul]
    exact mul_le_mul h3 h1 (abs_nonneg _) one_pos.le
  rw [e, Complex.mul_re, re_turned_slotDir h] at h2
  have := (abs_le.1 h4).1
  linarith

/-- The winding about the hole at the place `k`, seen in the strip outside. -/
theorem exists_rayWinding {X : Type*} [TopologicalSpace X] (r : C(X, ℂ)) (k : Fin 3)
    (hr : ∀ q, 2 / 5 ≤ ‖r q - 26 / 5 * slotDir k‖) :
    ∃ Φ : C(X, Circle), (∀ q, Φ q = wedgeCollapse (26 / 5 - turned k (r q))) ∧
      ∀ q, r q ∉ rayStrip k → Φ q = 1 := by
  have hne : ∀ q, 26 / 5 - turned k (r q) ≠ 0 := fun q h => by
    have h2 : turned k (r q - 26 / 5 * slotDir k) = turned k (r q) - 26 / 5 := by
      have h1 := turned_slotDir_mul k (26 / 5)
      simp only [turned] at h1 ⊢
      linear_combination -h1
    have h3 := hr q
    rw [← norm_turned k, h2, norm_sub_rev, h, norm_zero] at h3
    norm_num at h3
  have hc : Continuous fun q => 26 / 5 - turned k (r q) :=
    continuous_const.sub (r.continuous.mul continuous_const)
  refine ⟨⟨_, continuousOn_wedgeCollapse.comp_continuous hc hne⟩, fun q => rfl, fun q hq =>
    wedgeCollapse_eq_one fun ⟨h1, h2⟩ => hq ⟨?_, ?_⟩⟩
  · have h3 : (26 / 5 - turned k (r q)).re = 26 / 5 - (turned k (r q)).re := by
      rw [Complex.sub_re]
      norm_num
    linarith
  · have h3 : (26 / 5 - turned k (r q)).im = -(turned k (r q)).im := by
      rw [Complex.sub_im]
      norm_num
    have h4 := h2.trans_le (min_le_left _ _)
    rw [h3, abs_neg] at h4
    linarith

/-- The degree of the collapse along a circle about the origin that is moved to the right. -/
theorem degree_wedgeCollapse_circle (f : C(Circle, Circle))
    (hf : ∀ z : Circle, f z = wedgeCollapse (1 + ((2 + 1 / 20 : ℝ) : ℂ) * z)) :
    Circle.degree f = -1 := by
  let f' : C(Circle, Circle) := ⟨fun z => (f z)⁻¹, f.continuous.inv⟩
  have h1 : Circle.degree f' = 1 := Circle.degree_eq_one_of_forall_ne_neg fun z h => by
    have hu : (1 + ((2 + 1 / 20 : ℝ) : ℂ) * (z : ℂ)).im = (2 + 1 / 20) * (z : ℂ).im := by
      rw [Complex.add_im, Complex.im_ofReal_mul, Complex.one_im, zero_add]
    have hv : (1 + ((2 + 1 / 20 : ℝ) : ℂ) * (z : ℂ)).re = 1 + (2 + 1 / 20) * (z : ℂ).re := by
      rw [Complex.add_re, Complex.re_ofReal_mul, Complex.one_re]
    have h2 : wedgeCollapse (1 + ((2 + 1 / 20 : ℝ) : ℂ) * z) = (-z)⁻¹ := by
      rw [← hf, ← h]
      exact (inv_inv _).symm
    have h3 := wedgeCollapse_im_mul_im_nonpos (1 + ((2 + 1 / 20 : ℝ) : ℂ) * z)
    rw [h2, hu, Circle.coe_inv_eq_conj, Circle.coe_neg, map_neg, Complex.neg_im, Complex.conj_im,
      neg_neg] at h3
    have him : (z : ℂ).im = 0 := by
      by_contra hne
      have := mul_self_pos.2 hne
      nlinarith
    have hn : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
      rw [← Complex.normSq_apply, Circle.normSq_coe]
    rw [him, mul_zero, add_zero] at hn
    rcases mul_self_eq_one_iff.1 hn with hre | hre
    · have hz : z = 1 := Circle.ext (Complex.ext hre him)
      rw [wedgeCollapse_of_re_nonneg (by rw [hv, hre]; norm_num), hz] at h2
      have := congrArg (fun c : Circle => (c : ℂ).re) h2
      norm_num at this
    · have hz : z = -1 := Circle.ext (Complex.ext (by simpa using hre) (by simpa using him))
      rw [wedgeCollapse_of_im_eq_zero (by rw [hv, hre]; norm_num) (by rw [hu, him, mul_zero]),
        hz] at h2
      have := congrArg (fun c : Circle => (c : ℂ).re) h2
      norm_num at this
  have h2 := Circle.degree_zpow_mul_zpow f' f' (-1) 0
  rw [h1] at h2
  exact (congrArg Circle.degree (ContinuousMap.ext fun z => by simp [f'])).trans h2

/-- The parallel of the leaf at a place, projected to the plane. -/
def leafPoint (i : Fin 3) (z : Circle) : ℂ := slotDir i * (21 / 5 - ((2 + 1 / 20 : ℝ) : ℂ) * z)

/-- **A representation with given values on the leaves**: a surface over the plane with three holes
has a path transport with given values on the leaves which is trivial over the outward ray of the
first place. -/
theorem exists_leafTransport {X G : Type*} [TopologicalSpace X] [Group G] (r : C(X, ℂ))
    (hr : ∀ q k, 2 / 5 ≤ ‖r q - 26 / 5 * slotDir k‖) {a : Fin 3 → G} (ha : a 0 = 1) :
    ∃ τ : PathTransport X G,
      (∀ i (ℓ : C(Circle, X)), (∀ z, r (ℓ z) = leafPoint i z) →
        τ.toFun (circleLoop ℓ) = (a i)⁻¹) ∧
      ∀ {x y : X} (p : Path x y), (∀ s, ∃ c : ℝ, 0 ≤ c ∧ r (p s) = c) → τ.toFun p = 1 := by
  choose Φ hΦ hΦ1 using fun k => exists_rayWinding r k fun q => hr q k
  have hK : ∀ k, IsClosed (r ⁻¹' rayStrip k) := fun k =>
    (isClosed_rayStrip k).preimage r.continuous
  have hdis : Pairwise fun i j => Disjoint (r ⁻¹' rayStrip i) (r ⁻¹' rayStrip j) := fun i j h =>
    disjoint_left.2 fun q hi hj => by
      have e : r q = slotDir i * turned i (r q) := by
        have := turned_slotDir_mul i (r q)
        simp only [turned] at this ⊢
        linear_combination -this
      have h1 : r q ∈ rayStrip i := hi
      exact notMem_rayStrip h (by linarith [h1.1]) h1.2 (e ▸ hj : slotDir i * _ ∈ rayStrip j)
  let τ₀ : PathTransport X G := ⟨fun _ => 1, fun _ _ => (mul_one 1).symm, fun _ => rfl⟩
  obtain ⟨τ, -, h2, -⟩ := PathTransport.exists_twists hK hdis (W := fun _ => univ)
    (fun _ => isOpen_univ) (fun _ => subset_univ _) τ₀ (u := fun _ _ => 1)
    (fun i x y p _ => by simp [τ₀]) Φ (fun i q hq => hΦ1 i q hq) a
  refine ⟨τ, fun i ℓ hℓ => ?_, fun p hp => ?_⟩
  · rw [h2 i (circleLoop ℓ) (fun _ => mem_univ _) fun j hj t h => ?_]
    · rw [PathTransport.winding_circleLoop, degree_wedgeCollapse_circle _ fun z => ?_]
      · simp
      · show Φ i (ℓ z) = _
        rw [hΦ, hℓ, leafPoint, turned_slotDir_mul]
        congr 1
        ring
    · obtain ⟨z, hz⟩ : ∃ z, circleLoop ℓ t = ℓ z := ⟨_, rfl⟩
      have h1 : r (circleLoop ℓ t) ∈ rayStrip j := h
      rw [hz, hℓ] at h1
      have e : turned j (leafPoint i z) = ((21 / 5 : ℝ) : ℂ) * turned j (slotDir i) -
          ((2 + 1 / 20 : ℝ) : ℂ) * turned j (slotDir i * z) := by
        simp only [turned, leafPoint]
        push_cast
        ring
      have h3 := (abs_le.1 ((Complex.abs_re_le_norm (turned j (slotDir i * z))).trans_eq (by
        rw [norm_turned, norm_mul, norm_slotDir, Circle.norm_coe, one_mul]))).1
      have h4 := h1.1
      rw [e, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
        re_turned_slotDir hj.symm] at h4
      linarith
  · rw [h2 0 p (fun _ => mem_univ _) fun j hj t h => ?_]
    · simp [ha]
    · obtain ⟨c, hc, hct⟩ := hp t
      have h1 : r (p t) ∈ rayStrip j := h
      have h3 : slotDir 0 = 1 := by simp [slotDir_eq_cases]
      rw [hct, ← one_mul (c : ℂ), ← h3] at h1
      exact notMem_rayStrip hj.symm (by simpa using hc) (by simp) h1

end FurtherTheory.HomologyCylinders

end
