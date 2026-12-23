/-
Parallel loops of the torus with marked points between them.
-/
import Canon.Lemmas.MarkedSurface.IrreducibleDiagrams
import Mathlib.Topology.Homotopy.Lifting

/-!
# Parallel loops of the torus with marked points between them

The loops `Circle × {1}` and `Circle × {-1}` of the torus cut it into two annuli.  With a marked
point in each of the two annuli they are no longer isotopic, although a homeomorphism that fixes the
marked points carries one to the other.

## Main results

* `FurtherNotions.isIrreducible_torus_loop_of_finite`: the loop `Circle × {1}` is irreducible,
  wherever the marked points lie.
* `FurtherNotions.isIrreducible_separated_loops`: with marked points on both sides the two loops are
  irreducible curves that are not isotopic.
* `FurtherNotions.exists_homeomorph_separated_loops`: a homeomorphism carries one to the other.
-/

open MarkedSurface Set Topology

namespace FurtherNotions

/-- The points `(1, i)` and `(1, -i)` of the torus, on the two sides of the loops `Circle × {1}` and
`Circle × {-1}`. -/
def separatingPoints : Set (Circle × Circle) :=
  {(1, Circle.exp (Real.pi / 2)), (1, Circle.exp (-(Real.pi / 2)))}

/-- The loop `Circle × {1}` of the torus is an irreducible diagram, wherever the marked points lie,
if finitely many lie on it. -/
theorem isIrreducible_torus_loop_of_finite {M : Set (Circle × Circle)}
    (hM : ({q : Circle × Circle | q.2 = 1} ∩ M).Finite) :
    IsIrreducible M {q : Circle × Circle | q.2 = 1} := by
  refine ⟨⟨isIrreducible_torus_loop.1.isCompact, fun p hp _ => Or.inl (planarAt_torus_loop hp),
    fun p hp _ => ⟨{1, -1}, by simp, by simp, Or.inl ?_⟩, hM⟩, fun p hp _ => planarAt_torus_loop hp,
    ?_, ?_, ?_⟩
  · have h : star {1, -1} = {z : ℂ | z.im = 0} := by
      ext z
      constructor
      · rintro ⟨u, hu, t, -, rfl⟩
        rcases Finset.mem_insert.1 hu with rfl | hu
        · simp
        · rw [Finset.mem_singleton.1 hu]
          simp
      · intro hz
        rcases le_total 0 z.re with h | h
        · exact ⟨1, by simp, z.re, h, Complex.ext (by simp) (by simpa using hz)⟩
        · exact ⟨-1, by simp, -z.re, neg_nonneg.2 h, Complex.ext (by simp) (by simpa using hz)⟩
    rw [h]
    exact planarAt_torus_loop hp
  · rintro K' ⟨B, C, hBC, hK, -⟩
    exact not_isDisk_of_subset_torus_loop hBC (hK ▸ subset_union_right)
  · rintro K' p ⟨B, C, hBC, hK, -⟩
    exact not_isDisk_of_subset_torus_loop hBC (hK ▸ subset_union_right)
  · rintro ⟨B, C, K', p, hBC, -, hK, -⟩
    exact not_isDisk_of_subset_torus_loop hBC (hK ▸ subset_union_right)

/-- An isotopy of the torus that fixes the points `(1, i)` and `(1, -i)` does not carry the loop
`Circle × {1}` to the loop `Circle × {-1}`. -/
theorem not_ambientIsotopic_separated_loops :
    ¬ AmbientIsotopic separatingPoints {q : Circle × Circle | q.2 = 1}
      {q : Circle × Circle | q.2 = -1} := by
  rintro ⟨H, hc, h0, hfix, himg⟩
  -- the movement of the second coordinate, lifted to the real line
  let K : C(unitInterval × (Circle × Circle), Circle) :=
    ⟨fun x => (H x.1 x.2).2 / x.2.2, (continuous_snd.comp hc).div' (by fun_prop)⟩
  have hK0 : ∀ z, K (0, z) = Circle.exp (ContinuousMap.const (Circle × Circle) (0 : ℝ) z) :=
    fun z => by simp [K, h0]
  let L := Circle.isCoveringMap_exp.liftHomotopy K (ContinuousMap.const _ 0) hK0
  have hL : ∀ x, Circle.exp (L x) = K x := fun x =>
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts K _ hK0) x
  have hL0 : ∀ z, L (0, z) = 0 := Circle.isCoveringMap_exp.liftHomotopy_zero K _ hK0
  -- it is zero at the marked points
  have hM : ∀ z ∈ separatingPoints, L (1, z) = 0 := fun z hz => by
    refine (Circle.isCoveringMap_exp.const_of_comp
      (g := fun t : unitInterval => L (t, z)) (by fun_prop) (fun t t' => ?_) 1 0).trans (hL0 z)
    rw [hL, hL]
    simp [K, hfix _ z hz]
  let F : ℝ → ℝ := fun s => s + L (1, (1, Circle.exp s))
  have hF : Continuous F := by fun_prop
  have hexp : ∀ s, Circle.exp (F s) = (H 1 (1, Circle.exp s)).2 := fun s => by
    rw [Circle.exp_add, hL]
    exact mul_div_cancel _ _
  -- the first loop goes to the height `c` over the second loop, and nothing else does
  obtain ⟨c, hc⟩ : ∃ c, L (1, (1, 1)) = c := ⟨_, rfl⟩
  have hc1 : Circle.exp c = -1 := by
    have h : H 1 (1, 1) ∈ {q : Circle × Circle | q.2 = -1} := himg ▸ ⟨(1, 1), rfl, rfl⟩
    have h1 := hexp 0
    simp only [F, Circle.exp_zero, zero_add, hc] at h1
    exact h1.trans h
  have hs0 : ∀ s, F s = c → s = 0 := fun s hs => by
    have h : H 1 (1, Circle.exp s) ∈ {q : Circle × Circle | q.2 = -1} := by
      rw [mem_ofPred_eq, ← hexp, hs, hc1]
    rw [← himg] at h
    obtain ⟨q, hq, hqs⟩ := h
    have h1 : Circle.exp s = 1 := (congrArg Prod.snd ((H 1).injective hqs)).symm.trans hq
    simpa [F, h1, hc] using hs
  -- so `c` lies between the heights of the two marked points
  have hπ := Real.pi_pos
  have hlt : c < Real.pi / 2 := by
    by_contra! h
    obtain ⟨s, hs, hsc⟩ := intermediate_value_Icc (show Real.pi / 2 ≤ 2 * Real.pi by linarith)
      hF.continuousOn (show c ∈ Icc (F (Real.pi / 2)) (F (2 * Real.pi)) from
        ⟨by simpa only [F, hM _ (Or.inl rfl), add_zero], by simp [F, hc, hπ.le]⟩)
    linarith [hs.1, hs0 s hsc]
  have hgt : -(Real.pi / 2) < c := by
    by_contra! h
    obtain ⟨s, hs, hsc⟩ := intermediate_value_Icc
      (show -(2 * Real.pi) ≤ -(Real.pi / 2) by linarith) hF.continuousOn
      (show c ∈ Icc (F (-(2 * Real.pi))) (F (-(Real.pi / 2))) from
        ⟨by simp [F, hc, hπ.le, Circle.exp_neg], by simpa only [F, hM _ (Or.inr rfl), add_zero]⟩)
    linarith [hs.2, hs0 s hsc]
  have h1 := Real.cos_pos_of_mem_Ioo ⟨hgt, hlt⟩
  have h2 := congrArg (fun z : Circle => (z : ℂ).re) hc1
  simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at h2
  rw [h2] at h1
  norm_num at h1

/-- A homeomorphism of the torus fixes the points `(1, i)` and `(1, -i)` and carries the loop
`Circle × {1}` to the loop `Circle × {-1}`: the map `(z, w) ↦ (z⁻¹, - w⁻¹)`. -/
theorem exists_homeomorph_separated_loops :
    ∃ f : Circle × Circle ≃ₜ Circle × Circle, (∀ x ∈ separatingPoints, f x = x) ∧
      f '' {q : Circle × Circle | q.2 = 1} = {q : Circle × Circle | q.2 = -1} := by
  refine ⟨(Homeomorph.inv Circle).prodCongr
    ((Homeomorph.inv Circle).trans (Homeomorph.mulLeft (-1))), ?_, ?_⟩
  · rintro x (rfl | rfl)
    · refine Prod.ext inv_one ?_
      change -1 * (Circle.exp (Real.pi / 2))⁻¹ = Circle.exp (Real.pi / 2)
      rw [← circle_exp_pi, ← Circle.exp_neg, ← Circle.exp_add]
      ring_nf
    · refine Prod.ext inv_one ?_
      change -1 * (Circle.exp (-(Real.pi / 2)))⁻¹ = Circle.exp (-(Real.pi / 2))
      rw [← circle_exp_pi, ← Circle.exp_neg, ← Circle.exp_add, Circle.exp_eq_exp]
      exact ⟨1, by ring⟩
  · ext ⟨z, w⟩
    constructor
    · rintro ⟨⟨z', w'⟩, hw, h⟩
      have hw' : w' = 1 := hw
      refine (congrArg Prod.snd h).symm.trans ?_
      change -1 * w'⁻¹ = -1
      rw [hw', inv_one, mul_one]
    · intro hw
      have hw' : w = -1 := hw
      refine ⟨(z⁻¹, 1), rfl, Prod.ext (inv_inv z) ?_⟩
      change -1 * (1 : Circle)⁻¹ = w
      rw [hw', inv_one, mul_one]

/-- A non-zero angle of absolute value below `2π` does not give the point `1` of the circle. -/
theorem circle_exp_ne_one {t : ℝ} (h0 : t ≠ 0) (h : |t| < 2 * Real.pi) : Circle.exp t ≠ 1 := by
  intro h1
  obtain ⟨n, rfl⟩ := Circle.exp_eq_one.1 h1
  have hn : n ≠ 0 := fun hn => h0 (by simp [hn])
  have h2 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  rw [abs_mul, abs_of_pos Real.two_pi_pos] at h
  nlinarith [Real.pi_pos]

/-- The loop `Circle × {1}` of the torus is connected, also without one of its points. -/
theorem isConnected_torus_loop_diff {M : Set (Circle × Circle)}
    (hM : ({q : Circle × Circle | q.2 = 1} ∩ M).Subsingleton) :
    IsConnected ({q : Circle × Circle | q.2 = 1} \ M) := by
  rcases hM.eq_empty_or_singleton with h | ⟨p, h⟩
  · rw [← sdiff_inter_self_eq_sdiff, inter_comm, h]
    exact isConnected_torus_loop
  have hp : p.2 = 1 := (h.symm ▸ mem_singleton p : p ∈ {q : Circle × Circle | q.2 = 1} ∩ M).1
  have himg : {q : Circle × Circle | q.2 = 1} \ M =
      (fun t : ℝ => ((p.1 * Circle.exp t, 1) : Circle × Circle)) '' Ioo 0 (2 * Real.pi) := by
    rw [← sdiff_inter_self_eq_sdiff, inter_comm, h]
    ext q
    constructor
    · rintro ⟨hq, hqp⟩
      obtain ⟨θ, hlt, hle, hθ⟩ : ∃ θ : ℝ, -Real.pi < θ ∧ θ ≤ Real.pi ∧ p.1 * Circle.exp θ = q.1 :=
        ⟨_, Complex.neg_pi_lt_arg (q.1 / p.1 : Circle), Complex.arg_le_pi _, by
          rw [Circle.exp_arg, mul_div_cancel]⟩
      rcases lt_trichotomy θ 0 with h0 | rfl | h0
      · exact ⟨θ + 2 * Real.pi, ⟨by linarith, by linarith⟩, Prod.ext
          (by simpa [Circle.exp_add] using hθ) hq.symm⟩
      · rw [Circle.exp_zero, mul_one] at hθ
        exact absurd (Prod.ext hθ.symm (hq.trans hp.symm)) hqp
      · exact ⟨θ, ⟨h0, by linarith⟩, Prod.ext hθ hq.symm⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨rfl, fun h => ?_⟩
      have h1 : p.1 * Circle.exp t = p.1 := congrArg Prod.fst h
      exact circle_exp_ne_one ht.1.ne' (by rw [abs_of_pos ht.1]; exact ht.2) (mul_eq_left.1 h1)
  rw [himg]
  exact (isConnected_Ioo (by positivity)).image _ (by fun_prop)

/-- The points `(1, i)` and `(1, -i)` do not lie on the loop `Circle × {1}`. -/
theorem torus_loop_inter_separatingPoints :
    {q : Circle × Circle | q.2 = 1} ∩ separatingPoints = ∅ := by
  have hπ := Real.pi_pos
  have h : |Real.pi / 2| < 2 * Real.pi := by
    rw [abs_of_pos (by positivity)]
    linarith
  refine eq_empty_of_forall_notMem ?_
  rintro x ⟨hx, rfl | rfl⟩
  · exact circle_exp_ne_one (by positivity) h hx
  · exact circle_exp_ne_one (neg_ne_zero.2 (by positivity)) (by rwa [abs_neg]) hx

/-- With marked points on both sides the loops `Circle × {1}` and `Circle × {-1}` of the torus are
two irreducible curves that do not meet and are not isotopic. -/
theorem isIrreducible_separated_loops :
    (IsIrreducible separatingPoints {q : Circle × Circle | q.2 = 1} ∧
        IsConnected ({q : Circle × Circle | q.2 = 1} \ separatingPoints)) ∧
      (IsIrreducible separatingPoints {q : Circle × Circle | q.2 = -1} ∧
        IsConnected ({q : Circle × Circle | q.2 = -1} \ separatingPoints)) ∧
      {q : Circle × Circle | q.2 = 1} ∩ {q | q.2 = -1} ⊆ separatingPoints ∧
      ¬ AmbientIsotopic separatingPoints {q : Circle × Circle | q.2 = 1} {q | q.2 = -1} := by
  obtain ⟨f, hf, hfC⟩ := exists_homeomorph_separated_loops
  have hfM : f '' separatingPoints = separatingPoints := by
    rw [image_congr hf, image_id']
  have hM := torus_loop_inter_separatingPoints
  have hC : IsIrreducible separatingPoints {q : Circle × Circle | q.2 = 1} ∧
      IsConnected ({q : Circle × Circle | q.2 = 1} \ separatingPoints) :=
    ⟨isIrreducible_torus_loop_of_finite (by simp [hM]), isConnected_torus_loop_diff (by simp [hM])⟩
  refine ⟨hC, ?_, fun q hq => ?_, not_ambientIsotopic_separated_loops⟩
  · have h1 := hC.1.image f
    have h2 := hC.2.image f f.continuous.continuousOn
    rw [image_sdiff f.injective] at h2
    rw [hfM, hfC] at h1 h2
    exact ⟨h1, h2⟩
  · refine absurd ((circle_exp_pi.trans hq.2.symm).trans hq.1)
      (circle_exp_ne_one Real.pi_ne_zero ?_)
    rw [abs_of_pos Real.pi_pos]
    linarith [Real.pi_pos]

end FurtherNotions
