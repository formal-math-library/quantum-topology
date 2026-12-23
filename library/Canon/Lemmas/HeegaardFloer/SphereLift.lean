/-
Lifts of families of points of the Riemann sphere to non-zero pairs of complex numbers.
-/
import Canon.Lemmas.RiemannSurface.SphereCharts
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Homogeneous coordinates of a family of points of the sphere

A non-zero pair `v` of complex numbers gives the point `v.1 / v.2` of the Riemann sphere.  A
continuous family of points over a compact space that contracts to a point can be written with a
continuous family of such pairs: subdivide the contraction into steps so small that consecutive
points are never opposite, and project the pairs of one step orthogonally to the lines of the
next.

## Main results

* `HeegaardFloer.SphereLift.toSphere`: the point given by a pair.
* `HeegaardFloer.SphereLift.exists_lift`: the lift of a contractible compact family.
* `HeegaardFloer.SphereLift.exists_lift_of_homotopy`: the lift of a family of disks over an
  interval, as a function on `ℝ × ℂ`.
-/

open Set Metric OnePoint
open Canon.Models.RiemannSphereOnePoint

open scoped Topology ComplexConjugate unitInterval

open Topology

noncomputable section

namespace HeegaardFloer

namespace SphereLift

/-- The point `v.1 / v.2` of the sphere given by a pair of complex numbers; it is `∞` when
`v.2 = 0`. -/
def toSphere (v : ℂ × ℂ) : OnePoint ℂ :=
  if v.2 = 0 then ∞ else ((v.1 / v.2 : ℂ) : OnePoint ℂ)

/-- A pair with second entry zero gives the point at infinity. -/
theorem toSphere_of_snd_eq_zero {v : ℂ × ℂ} (h : v.2 = 0) : toSphere v = ∞ := if_pos h

/-- A pair with non-zero second entry gives the quotient of its entries. -/
theorem toSphere_of_snd_ne_zero {v : ℂ × ℂ} (h : v.2 ≠ 0) :
    toSphere v = ((v.1 / v.2 : ℂ) : OnePoint ℂ) := if_neg h

/-- A non-zero pair gives a point `z` of the plane exactly when its first entry is `z` times its
second. -/
theorem toSphere_eq_coe_iff {v : ℂ × ℂ} (hv : v ≠ 0) {z : ℂ} :
    toSphere v = (z : OnePoint ℂ) ↔ v.1 = z * v.2 := by
  by_cases h : v.2 = 0
  · simp only [toSphere_of_snd_eq_zero h, OnePoint.infty_ne_coe, h, mul_zero, false_iff]
    exact fun h1 => hv (Prod.ext h1 h)
  · rw [toSphere_of_snd_ne_zero h, OnePoint.coe_eq_coe, div_eq_iff h]

/-- A pair gives the point at infinity exactly when its second entry is zero. -/
theorem toSphere_eq_infty_iff {v : ℂ × ℂ} : toSphere v = (∞ : OnePoint ℂ) ↔ v.2 = 0 := by
  by_cases h : v.2 = 0
  · simp [toSphere_of_snd_eq_zero h, h]
  · simp [toSphere_of_snd_ne_zero h, h]

/-- Exchanging the entries inverts the point. -/
theorem sphereInv_toSphere {v : ℂ × ℂ} (hv : v ≠ 0) :
    sphereInv (toSphere v) = toSphere v.swap := by
  by_cases h2 : v.2 = 0
  · have h1 : v.1 ≠ 0 := fun h1 => hv (Prod.ext h1 h2)
    rw [toSphere_of_snd_eq_zero h2, sphereInv_infty, toSphere_of_snd_ne_zero (v := v.swap) h1]
    simp [h2]
  · rw [toSphere_of_snd_ne_zero h2]
    by_cases h1 : v.1 = 0
    · rw [toSphere_of_snd_eq_zero (v := v.swap) h1]
      simp [h1]
    · rw [sphereInv_coe_of_ne (div_ne_zero h1 h2), toSphere_of_snd_ne_zero (v := v.swap) h1,
        inv_div]
      rfl

/-- The orthogonal projection of a pair to the line of the pairs that give the point `x`. -/
def lineProj (x : OnePoint ℂ) (v : ℂ × ℂ) : ℂ × ℂ :=
  x.elim (v.1, 0) fun z =>
    ((conj z * v.1 + v.2) / (conj z * z + 1) * z, (conj z * v.1 + v.2) / (conj z * z + 1))

/-- The denominator of the projection does not vanish. -/
theorem conj_mul_self_add_one_ne_zero (z : ℂ) : conj z * z + 1 ≠ 0 := by
  intro h
  have h1 := congrArg Complex.re h
  simp at h1
  nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im]

/-- The projection to the line of a point of the plane. -/
theorem lineProj_coe (z : ℂ) (v : ℂ × ℂ) :
    lineProj z v =
      ((conj z * v.1 + v.2) / (conj z * z + 1) * z, (conj z * v.1 + v.2) / (conj z * z + 1)) :=
  rfl

/-- The projection to the line of the point at infinity. -/
theorem lineProj_infty (v : ℂ × ℂ) : lineProj ∞ v = (v.1, 0) := rfl

/-- The projection commutes with multiplication by complex numbers. -/
theorem lineProj_smul (x : OnePoint ℂ) (c : ℂ) (v : ℂ × ℂ) :
    lineProj x (c • v) = c • lineProj x v := by
  induction x using OnePoint.rec with
  | infty => simp [lineProj_infty]
  | coe z =>
    simp only [lineProj_coe, Prod.smul_mk, smul_eq_mul, Prod.smul_fst, Prod.smul_snd]
    refine Prod.ext ?_ ?_ <;> simp only <;> ring

/-- A non-zero projection to the line of a point gives the point. -/
theorem toSphere_lineProj {x : OnePoint ℂ} {v : ℂ × ℂ} (h : lineProj x v ≠ 0) :
    toSphere (lineProj x v) = x := by
  induction x using OnePoint.rec with
  | infty => exact toSphere_of_snd_eq_zero rfl
  | coe z =>
    rw [toSphere_eq_coe_iff h, lineProj_coe, mul_comm]

/-- A pair is its own projection to its line. -/
theorem lineProj_toSphere (v : ℂ × ℂ) : lineProj (toSphere v) v = v := by
  by_cases h : v.2 = 0
  · rw [toSphere_of_snd_eq_zero h, lineProj_infty]
    exact Prod.ext rfl h.symm
  · rw [toSphere_of_snd_ne_zero h, lineProj_coe]
    have hd := conj_mul_self_add_one_ne_zero (v.1 / v.2)
    have h2 : (conj (v.1 / v.2) * v.1 + v.2) / (conj (v.1 / v.2) * (v.1 / v.2) + 1) = v.2 := by
      rw [div_eq_iff hd]
      field_simp
    rw [h2]
    exact Prod.ext (mul_div_cancel₀ _ h) rfl

/-- Inverting the point exchanges the entries of the projection. -/
theorem lineProj_sphereInv (x : OnePoint ℂ) (v : ℂ × ℂ) :
    lineProj (sphereInv x) v.swap = (lineProj x v).swap := by
  induction x using OnePoint.rec with
  | infty => simp [lineProj_infty, lineProj_coe]
  | coe z =>
    rcases eq_or_ne z 0 with rfl | hz
    · simp [lineProj_infty, lineProj_coe]
    · rw [sphereInv_coe_of_ne hz, lineProj_coe, lineProj_coe]
      have hd := conj_mul_self_add_one_ne_zero z
      have hc : conj z ≠ 0 := (map_ne_zero _).2 hz
      have hnum : conj z⁻¹ * v.2 + v.1 = (conj z * v.1 + v.2) / conj z := by
        rw [map_inv₀]
        field_simp
        ring
      have hden : conj z⁻¹ * z⁻¹ + 1 = (conj z * z + 1) / (conj z * z) := by
        rw [map_inv₀]
        field_simp
        ring
      have hkey : (conj z⁻¹ * v.2 + v.1) / (conj z⁻¹ * z⁻¹ + 1) =
          (conj z * v.1 + v.2) / (conj z * z + 1) * z := by
        rw [hnum, hden, div_div_div_eq, mul_comm (conj z) (conj z * z + 1),
          mul_div_mul_comm, mul_comm (conj z) z, mul_div_assoc, div_self hc, mul_one]
      simp only [Prod.fst_swap, Prod.snd_swap, Prod.swap_prod_mk]
      rw [hkey, mul_assoc, mul_inv_cancel₀ hz, mul_one]

/-- The projection depends continuously on the point and the pair. -/
theorem continuous_lineProj :
    Continuous fun p : OnePoint ℂ × (ℂ × ℂ) => lineProj p.1 p.2 := by
  have hplane : ∀ (z : ℂ) (v : ℂ × ℂ),
      ContinuousAt (fun p : OnePoint ℂ × (ℂ × ℂ) => lineProj p.1 p.2) ((z : OnePoint ℂ), v) := by
    intro z v
    have hemb : IsOpenEmbedding fun p : ℂ × (ℂ × ℂ) => ((p.1 : OnePoint ℂ), p.2) :=
      OnePoint.isOpenEmbedding_coe.prodMap IsOpenEmbedding.id
    rw [← hemb.continuousAt_iff (x := (z, v))]
    have h : Continuous fun p : ℂ × (ℂ × ℂ) =>
        ((conj p.1 * p.2.1 + p.2.2) / (conj p.1 * p.1 + 1) * p.1,
          (conj p.1 * p.2.1 + p.2.2) / (conj p.1 * p.1 + 1)) := by
      have h1 : Continuous fun p : ℂ × (ℂ × ℂ) =>
          (conj p.1 * p.2.1 + p.2.2) / (conj p.1 * p.1 + 1) :=
        Continuous.div (by fun_prop) (by fun_prop) fun p => conj_mul_self_add_one_ne_zero p.1
      exact (h1.mul continuous_fst).prodMk h1
    exact h.continuousAt
  rw [continuous_iff_continuousAt]
  rintro ⟨x, v⟩
  induction x using OnePoint.rec with
  | infty =>
    have heq : (fun p : OnePoint ℂ × (ℂ × ℂ) => lineProj p.1 p.2) = fun p =>
        (lineProj (sphereInv p.1) p.2.swap).swap := by
      funext p
      rw [lineProj_sphereInv, Prod.swap_swap]
    rw [heq]
    have hin : ContinuousAt (fun p : OnePoint ℂ × (ℂ × ℂ) => (sphereInv p.1, p.2.swap))
        ((∞ : OnePoint ℂ), v) :=
      ((continuous_sphereInv.comp continuous_fst).prodMk
        (continuous_swap.comp continuous_snd)).continuousAt
    exact continuous_swap.continuousAt.comp
      (((hplane 0 v.swap)).comp_of_eq hin (by simp))
  | coe z => exact hplane z v

/-- The point given by a pair depends continuously on a non-zero pair. -/
theorem continuousAt_toSphere {v : ℂ × ℂ} (hv : v ≠ 0) : ContinuousAt toSphere v := by
  have hplane : ∀ {w : ℂ × ℂ}, w.2 ≠ 0 → ContinuousAt toSphere w := by
    intro w hw
    refine ContinuousAt.congr (f := fun u : ℂ × ℂ => ((u.1 / u.2 : ℂ) : OnePoint ℂ)) ?_ ?_
    · exact OnePoint.continuous_coe.continuousAt.comp
        (continuousAt_fst.div continuousAt_snd hw)
    · filter_upwards [continuousAt_snd.eventually_ne hw] with u hu
      exact (toSphere_of_snd_ne_zero hu).symm
  by_cases h2 : v.2 = 0
  · have h1 : v.1 ≠ 0 := fun h1 => hv (Prod.ext h1 h2)
    refine ContinuousAt.congr (f := fun u : ℂ × ℂ => sphereInv (toSphere u.swap)) ?_ ?_
    · exact continuous_sphereInv.continuousAt.comp
        ((hplane (w := v.swap) h1).comp continuous_swap.continuousAt)
    · filter_upwards [continuousAt_id.eventually_ne hv] with u hu
      have hu' : u.swap ≠ 0 := fun h => hu (by simpa using congrArg Prod.swap h)
      change sphereInv (toSphere u.swap) = toSphere u
      rw [sphereInv_toSphere hu', Prod.swap_swap]
  · exact hplane h2

/-! ### Points that are not opposite -/

/-- How far from opposite two points are: the sizes of the projections to the line of `x'` of
the projections of the unit pairs to the line of `x`. -/
def overlap (x x' : OnePoint ℂ) : ℝ :=
  ‖lineProj x' (lineProj x (1, 0))‖ + ‖lineProj x' (lineProj x (0, 1))‖

/-- The overlap is continuous. -/
theorem continuous_overlap : Continuous fun p : OnePoint ℂ × OnePoint ℂ => overlap p.1 p.2 := by
  have h : ∀ e : ℂ × ℂ, Continuous fun p : OnePoint ℂ × OnePoint ℂ =>
      ‖lineProj p.2 (lineProj p.1 e)‖ := fun e =>
    (continuous_lineProj.comp (continuous_snd.prodMk
      (continuous_lineProj.comp (continuous_fst.prodMk continuous_const)))).norm
  exact (h (1, 0)).add (h (0, 1))

/-- Every projection to the line of the point of a non-zero pair `v` is a multiple of `v`. -/
theorem exists_lineProj_eq_smul {v : ℂ × ℂ} (hv : v ≠ 0) (e : ℂ × ℂ) :
    ∃ c : ℂ, lineProj (toSphere v) e = c • v := by
  by_cases h : v.2 = 0
  · have h1 : v.1 ≠ 0 := fun h1 => hv (Prod.ext h1 h)
    refine ⟨e.1 / v.1, ?_⟩
    rw [toSphere_of_snd_eq_zero h, lineProj_infty]
    exact Prod.ext (div_mul_cancel₀ _ h1).symm (by simp [h])
  · rw [toSphere_of_snd_ne_zero h, lineProj_coe]
    set m := (conj (v.1 / v.2) * e.1 + e.2) / (conj (v.1 / v.2) * (v.1 / v.2) + 1)
    refine ⟨m / v.2, Prod.ext ?_ ?_⟩
    · simp only [Prod.smul_fst, smul_eq_mul]
      ring
    · simp only [Prod.smul_snd, smul_eq_mul]
      exact (div_mul_cancel₀ _ h).symm

/-- If two points are not opposite, a non-zero pair of the first projects to a non-zero pair of
the second. -/
theorem lineProj_ne_zero_of_overlap {v : ℂ × ℂ} (hv : v ≠ 0) {x' : OnePoint ℂ}
    (h : overlap (toSphere v) x' ≠ 0) : lineProj x' v ≠ 0 := by
  intro h0
  apply h
  obtain ⟨c, hc⟩ := exists_lineProj_eq_smul hv (1, 0)
  obtain ⟨c', hc'⟩ := exists_lineProj_eq_smul hv (0, 1)
  simp [overlap, hc, hc', lineProj_smul, h0]

/-- A point is not opposite to itself. -/
theorem overlap_self_ne_zero (x : OnePoint ℂ) : overlap x x ≠ 0 := by
  have hidem : ∀ e, lineProj x e ≠ 0 → lineProj x (lineProj x e) = lineProj x e := by
    intro e he
    conv_lhs => rw [← toSphere_lineProj he]
    rw [toSphere_lineProj he]
    have := lineProj_toSphere (lineProj x e)
    rwa [toSphere_lineProj he] at this
  intro h
  obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (norm_nonneg _) (norm_nonneg _)).1 h
  rw [norm_eq_zero] at h1 h2
  induction x using OnePoint.rec with
  | infty => simp [lineProj_infty] at h1
  | coe z =>
    have hd := conj_mul_self_add_one_ne_zero z
    have he : lineProj (z : OnePoint ℂ) (0, 1) ≠ 0 := by
      intro h0
      have := congrArg Prod.snd h0
      simp [lineProj_coe, hd] at this
    exact he (((hidem _ he).symm.trans h2))

/-! ### Lifts -/

/-- A continuous family of points of the sphere over a compact space, contracted to one point,
has a continuous lift to the non-zero pairs. -/
theorem exists_lift {P : Type*} [TopologicalSpace P] [CompactSpace P]
    (G : C(I × P, OnePoint ℂ)) (x₀ : OnePoint ℂ) (h0 : ∀ p, G (0, p) = x₀) :
    ∃ L : C(P, ℂ × ℂ), ∀ p, L p ≠ 0 ∧ toSphere (L p) = G (1, p) := by
  -- a step of the subdivision
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ (r r' : I) (p : P),
      |(r : ℝ) - r'| ≤ 1 / ((N : ℝ) + 1) → overlap (G (r, p)) (G (r', p)) ≠ 0 := by
    let f : (I × I) × P → ℝ := fun q => overlap (G (q.1.1, q.2)) (G (q.1.2, q.2))
    have hf : Continuous f := continuous_overlap.comp
      ((G.continuous.comp (by fun_prop : Continuous fun q : (I × I) × P => (q.1.1, q.2))).prodMk
        (G.continuous.comp (by fun_prop : Continuous fun q : (I × I) × P => (q.1.2, q.2))))
    let dist' : (I × I) × P → ℝ := fun q => |((q.1.1 : I) : ℝ) - ((q.1.2 : I) : ℝ)|
    have hd : Continuous dist' := by fun_prop
    have hK : IsClosed (dist' '' (f ⁻¹' {0})) :=
      (((isClosed_singleton.preimage hf).isCompact).image hd).isClosed
    have hmem : (0 : ℝ) ∈ (dist' '' (f ⁻¹' {0}))ᶜ := by
      rintro ⟨⟨⟨r, r'⟩, p⟩, hq, hr⟩
      have hrr : r = r' := Subtype.ext (by linarith [abs_eq_zero.1 hr])
      subst hrr
      exact overlap_self_ne_zero _ hq
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hK.isOpen_compl 0 hmem
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun r r' p hrr hov => ?_⟩
    refine hball ?_ ⟨((r, r'), p), hov, rfl⟩
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _)]
    exact lt_of_le_of_lt hrr hN
  -- a pair over the starting point
  obtain ⟨v₀, hv₀, hv₀x⟩ : ∃ v : ℂ × ℂ, v ≠ 0 ∧ toSphere v = x₀ := by
    induction x₀ using OnePoint.rec with
    | infty => exact ⟨(1, 0), by simp, toSphere_of_snd_eq_zero rfl⟩
    | coe z =>
      refine ⟨(z, 1), by simp, ?_⟩
      rw [toSphere_of_snd_ne_zero (by simp)]
      simp
  have hN0 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have key : ∀ k : ℕ, (hk : k ≤ N + 1) → ∃ L : C(P, ℂ × ℂ), ∀ p, L p ≠ 0 ∧ toSphere (L p) =
      G (⟨(k : ℝ) / ((N : ℝ) + 1), by positivity, by
        rw [div_le_one hN0]; exact_mod_cast hk⟩, p) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨ContinuousMap.const P v₀, fun p => ⟨hv₀, ?_⟩⟩
      rw [ContinuousMap.const_apply, hv₀x, ← h0 p]
      congr 2
      exact Subtype.ext (by simp)
    | succ k ih =>
      intro hk
      obtain ⟨L, hL⟩ := ih (by omega)
      set r : I := ⟨((k + 1 : ℕ) : ℝ) / ((N : ℝ) + 1), by positivity, by
        rw [div_le_one hN0]; exact_mod_cast hk⟩
      refine ⟨⟨fun p => lineProj (G (r, p)) (L p), continuous_lineProj.comp
        ((G.continuous.comp (by fun_prop)).prodMk L.continuous)⟩, fun p => ?_⟩
      obtain ⟨hL0, hLp⟩ := hL p
      have hne : lineProj (G (r, p)) (L p) ≠ 0 := by
        refine lineProj_ne_zero_of_overlap hL0 ?_
        rw [hLp]
        refine hN _ _ p (le_of_eq ?_)
        simp only [r]
        push_cast
        rw [← sub_div, sub_add_cancel_left, abs_div, abs_neg, abs_one, abs_of_pos hN0]
      exact ⟨hne, toSphere_lineProj hne⟩
  obtain ⟨L, hL⟩ := key (N + 1) le_rfl
  refine ⟨L, fun p => ⟨(hL p).1, (hL p).2.trans ?_⟩⟩
  congr 2
  exact Subtype.ext (by push_cast; exact div_self hN0.ne')

open Classical in
/-- A continuous family of disks in the sphere over an interval has a continuous lift: a function
of the parameter and the point, continuous on the product of the interval and the closed disk. -/
theorem exists_lift_of_homotopy (F : C(I × closedBall (0 : ℂ) 1, OnePoint ℂ)) :
    ∃ L : ℝ → ℂ → ℂ × ℂ,
      ContinuousOn (fun p : ℝ × ℂ => L p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1) ∧
      ∀ (s : I) (z : closedBall (0 : ℂ) 1), L s z ≠ 0 ∧ toSphere (L s z) = F (s, z) := by
  have hmem : ∀ (r : I) (z : closedBall (0 : ℂ) 1), ((r : ℝ) : ℂ) * z ∈ closedBall (0 : ℂ) 1 := by
    intro r z
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_one₀ (abs_le.2 ⟨by linarith [r.2.1], r.2.2⟩) (norm_nonneg _)
      (mem_closedBall_zero_iff.1 z.2)
  let G : C(I × (I × closedBall (0 : ℂ) 1), OnePoint ℂ) :=
    ⟨fun q => F (q.1 * q.2.1, ⟨((q.1 : ℝ) : ℂ) * q.2.2, hmem q.1 q.2.2⟩), F.continuous.comp
      (by fun_prop)⟩
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  obtain ⟨L, hL⟩ := exists_lift G (F (0, ⟨0, by simp⟩)) fun p => by
    change F (0 * p.1, _) = _
    congr 2
    · simp
    · exact Subtype.ext (by simp)
  refine ⟨fun s z => if h : z ∈ closedBall (0 : ℂ) 1 then
    L (projIcc 0 1 zero_le_one s, ⟨z, h⟩) else 0, ?_, fun s z => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have h : (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1).domRestrict
        (fun p : ℝ × ℂ => if h : p.2 ∈ closedBall (0 : ℂ) 1 then
          L (projIcc 0 1 zero_le_one p.1, ⟨p.2, h⟩) else 0) =
        fun p => L (projIcc 0 1 zero_le_one p.1.1, ⟨p.1.2, p.2.2⟩) := by
      funext p
      simp only [Set.domRestrict_apply]
      rw [dif_pos p.2.2]
    rw [h]
    exact L.continuous.comp ((continuous_projIcc.comp (continuous_fst.comp continuous_subtype_val))
      |>.prodMk (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _))
  · simp only
    rw [dif_pos z.2, projIcc_val]
    refine ⟨(hL _).1, (hL _).2.trans ?_⟩
    change F (1 * s, _) = F (s, z)
    congr 2
    · simp
    · exact Subtype.ext (by simp)

end SphereLift

end HeegaardFloer
