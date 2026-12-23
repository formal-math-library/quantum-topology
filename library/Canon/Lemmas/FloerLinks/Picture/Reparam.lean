/-
Changes of the parameter of a circle that send given parameters to nodes.
-/
import Canon.Lemmas.Diagram.PolygonLoop
import Canon.Lemmas.Knot.Cobordism.Isotopy
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Forcing nodes

Finitely many parameters of a circle become nodes of all polygons with a suitable number of edges
after a change of the parameter, which can keep countably many other parameters off all nodes.

## Main results

* `FloerLinks.Picture.exists_nodeParam`: the change of the parameter.
-/

open Set

open scoped ContDiff

noncomputable section

namespace FloerLinks.Picture

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ)

/-- The cosine of a difference is one only at congruent parameters. -/
theorem one_sub_cos_ne_zero {x y : ℝ} (h : ∀ z : ℤ, x ≠ y + z * (2 * Real.pi)) :
    1 - Real.cos (x - y) ≠ 0 := fun h0 => by
  obtain ⟨z, hz⟩ := (Real.cos_eq_one_iff _).1 (sub_eq_zero.1 h0).symm
  exact h z (by linarith)

/-- The function of period `2π` that is one at the parameter `a l` and zero at the others. -/
def nodeBump (l : ι) (y : ℝ) : ℝ :=
  ∏ l' ∈ Finset.univ.erase l, (1 - Real.cos (y - a l')) / (1 - Real.cos (a l - a l'))

/-- The function of period `2π` that vanishes at the parameters `a` only. -/
def nodeWeight (y : ℝ) : ℝ := ∏ l, (1 - Real.cos (y - a l))

/-- A smooth periodic function has a bounded derivative. -/
theorem exists_forall_abs_deriv_le {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hp : Function.Periodic g (2 * Real.pi)) : ∃ C, 0 ≤ C ∧ ∀ y, |deriv g y| ≤ C := by
  have hc : Continuous fun y => |deriv g y| := (hg.continuous_deriv (by simp)).abs
  have hd : Function.Periodic (fun y => |deriv g y|) (2 * Real.pi) := fun y => by
    show |deriv g (y + 2 * Real.pi)| = |deriv g y|
    rw [← deriv_comp_add_const g (2 * Real.pi) y, funext hp]
  obtain ⟨y₀, -, hy₀⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.2 Real.two_pi_pos.le) hc.continuousOn
  refine ⟨|deriv g y₀|, abs_nonneg _, fun y => ?_⟩
  obtain ⟨x, hx, hxy⟩ := hd.exists_mem_Ico₀ Real.two_pi_pos y
  rw [hxy]
  exact hy₀ (Ico_subset_Icc_self hx)

/-- **Forced nodes.**  A change of the parameter of a circle makes the parameters `a` nodes of
every polygon whose number of edges is a multiple of one number, and takes no node of any polygon
to the parameters in a countable set `D`. -/
theorem exists_nodeParam (ha : ∀ l l', l ≠ l' → ∀ z : ℤ, a l ≠ a l' + z * (2 * Real.pi))
    {D : Set ℝ} (hD : D.Countable) (haD : ∀ x ∈ D, ∀ l (z : ℤ), x ≠ a l + z * (2 * Real.pi)) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ x, 0 < deriv φ x) ∧
      (∀ x, φ (x + 2 * Real.pi) = φ x + 2 * Real.pi) ∧
      (∃ K : ℕ, 0 < K ∧ ∀ N : ℕ, K ∣ N + 1 → ∀ l,
        ∃ z : ℤ, φ (Diagram.polygonAngle N z) = a l) ∧
      ∀ x ∈ D, ∀ (N : ℕ) (z : ℤ), φ (Diagram.polygonAngle N z) ≠ x := by
  have hb : ∀ l, ContDiff ℝ ∞ (nodeBump a l) := fun l => by unfold nodeBump; fun_prop
  have hw : ContDiff ℝ ∞ (nodeWeight a) := by unfold nodeWeight; fun_prop
  have hcos : ∀ y c : ℝ, Real.cos (y + 2 * Real.pi - c) = Real.cos (y - c) := fun y c => by
    rw [add_sub_right_comm, Real.cos_add_two_pi]
  have hbp : ∀ l, Function.Periodic (nodeBump a l) (2 * Real.pi) := fun l y => by
    simp only [nodeBump, hcos]
  have hwp : Function.Periodic (nodeWeight a) (2 * Real.pi) := fun y => by
    simp only [nodeWeight, hcos]
  choose C hC0 hC using fun l => exists_forall_abs_deriv_le (hb l) (hbp l)
  obtain ⟨W, hW0, hW⟩ := exists_forall_abs_deriv_le hw hwp
  obtain ⟨η, hη0, hη⟩ : ∃ η, 0 < η ∧ η * (W + ∑ l, C l) < 1 := by
    have hS : 0 ≤ W + ∑ l, C l := add_nonneg hW0 (Finset.sum_nonneg fun l _ => hC0 l)
    refine ⟨1 / (W + ∑ l, C l + 1), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, one_mul, div_lt_one (by linarith)]
    linarith
  choose q hq0 hq1 using fun l => exists_rat_btwn
    (show (a l - η) / (2 * Real.pi) < (a l + η) / (2 * Real.pi) from
      div_lt_div_of_pos_right (by linarith) Real.two_pi_pos)
  set ξ : ι → ℝ := fun l => (q l : ℝ) * (2 * Real.pi) - a l
  have hξ : ∀ l, |ξ l| ≤ η := fun l => by
    have h1 := (div_lt_iff₀ Real.two_pi_pos).1 (hq0 l)
    have h2 := (lt_div_iff₀ Real.two_pi_pos).1 (hq1 l)
    exact abs_le.2 ⟨by simp only [ξ]; linarith, by simp only [ξ]; linarith⟩
  -- the weight avoids the countably many bad values
  set B : Set ℝ := ⋃ (q : ℚ), (fun y => ((q : ℝ) * (2 * Real.pi) - y - ∑ l, ξ l * nodeBump a l y) /
    nodeWeight a y) '' D
  obtain ⟨t, ⟨ht0, ht1⟩, ht⟩ : ∃ t ∈ Ioo 0 η, t ∉ B := by
    have hB : B.Countable := countable_iUnion fun _ => hD.image _
    obtain ⟨t, h1, h2⟩ := (hB.dense_compl ℝ).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hη0)
    exact ⟨t, h2, h1⟩
  set ψ : ℝ → ℝ := fun y => y + ∑ l, ξ l * nodeBump a l y + t * nodeWeight a y with hψ
  have hψs : ContDiff ℝ ∞ ψ := by fun_prop
  have hψd : ∀ y, 0 < deriv ψ y := fun y => by
    have h1 : HasDerivAt ψ (1 + ∑ l, ξ l * deriv (nodeBump a l) y + t * deriv (nodeWeight a) y) y :=
      ((hasDerivAt_id y).add (HasDerivAt.fun_sum fun l _ =>
        (((hb l).differentiable (by simp)) y).hasDerivAt.const_mul (ξ l))).add
        (((hw.differentiable (by simp)) y).hasDerivAt.const_mul t)
    rw [h1.deriv]
    have h2 : |∑ l, ξ l * deriv (nodeBump a l) y| ≤ η * ∑ l, C l := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
      rw [abs_mul]
      exact mul_le_mul (hξ l) (hC l y) (abs_nonneg _) hη0.le
    have h3 : |t * deriv (nodeWeight a) y| ≤ η * W := by
      rw [abs_mul, abs_of_pos ht0]
      exact mul_le_mul ht1.le (hW y) (abs_nonneg _) hη0.le
    linarith [(abs_le.1 h2).1, (abs_le.1 h3).1, mul_add η W (∑ l, C l)]
  have hψp : ∀ y, ψ (y + 2 * Real.pi) = ψ y + 2 * Real.pi := fun y => by
    simp only [hψ, fun l => hbp l y, hwp y]
    ring
  have hψn : ∀ y (z : ℤ), ψ (y + z * (2 * Real.pi)) = ψ y + z * (2 * Real.pi) := fun y z => by
    simp only [hψ, fun l => (hbp l).int_mul z y, hwp.int_mul z y]
    ring
  have hsurj : Function.Surjective ψ := by
    intro y
    obtain ⟨z, hz1, hz2⟩ : ∃ z : ℤ, ψ (z * (2 * Real.pi)) ≤ y ∧
        y ≤ ψ ((z + 1 : ℤ) * (2 * Real.pi)) := by
      refine ⟨⌊(y - ψ 0) / (2 * Real.pi)⌋, ?_, ?_⟩
      · have := (le_div_iff₀ Real.two_pi_pos).1 (Int.floor_le ((y - ψ 0) / (2 * Real.pi)))
        have h0 := hψn 0 ⌊(y - ψ 0) / (2 * Real.pi)⌋
        rw [zero_add] at h0
        linarith
      · have := (div_lt_iff₀ Real.two_pi_pos).1 (Int.lt_floor_add_one ((y - ψ 0) / (2 * Real.pi)))
        have h0 := hψn 0 (⌊(y - ψ 0) / (2 * Real.pi)⌋ + 1)
        rw [zero_add] at h0
        push_cast at this h0 ⊢
        linarith
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc
      (by push_cast; linarith [Real.two_pi_pos]) hψs.continuous.continuousOn ⟨hz1, hz2⟩
    exact ⟨x, hx⟩
  obtain ⟨e, he, hes⟩ := Knot.exists_equiv_of_deriv_pos hψs hψd hsurj
  have hφψ : ∀ y, e.symm (ψ y) = y := fun y => by rw [← he, Equiv.symm_apply_apply]
  have hψφ : ∀ x, ψ (e.symm x) = x := fun x => by rw [← he, Equiv.apply_symm_apply]
  refine ⟨e.symm, hes, fun x => ?_, fun x => ?_, ?_, fun x hx N z hxz => ?_⟩
  · have h1 := (((hψs.differentiable (by simp)) (e.symm x)).hasDerivAt.comp x
      ((hes.differentiable (by simp)) x).hasDerivAt).deriv
    rw [show ψ ∘ e.symm = id from funext hψφ, deriv_id] at h1
    exact pos_of_mul_pos_right (h1 ▸ one_pos) (hψd _).le
  · rw [← hψφ x, ← hψp, hφψ, hψφ]
  · refine ⟨∏ l, (q l).den, Finset.prod_pos fun l _ => (q l).pos, fun N hN l => ?_⟩
    obtain ⟨p, hp⟩ := (Finset.dvd_prod_of_mem _ (Finset.mem_univ l)).trans hN
    refine ⟨(q l).num * p, ?_⟩
    have hval : ψ (a l) = q l * (2 * Real.pi) := by
      have h1 : ∑ l', ξ l' * nodeBump a l' (a l) = ξ l := by
        rw [Finset.sum_eq_single l (fun l' _ hne => ?_) (by simp)]
        · rw [show nodeBump a l (a l) = 1 from Finset.prod_eq_one fun l' hl' =>
            div_self (one_sub_cos_ne_zero (ha l l' (Finset.ne_of_mem_erase hl').symm)), mul_one]
        · rw [show nodeBump a l' (a l) = 0 from Finset.prod_eq_zero
            (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ l⟩) (by simp), mul_zero]
      have h2 : nodeWeight a (a l) = 0 := Finset.prod_eq_zero (Finset.mem_univ l) (by simp)
      simp only [hψ, h1, h2]
      ring
    have hangle : Diagram.polygonAngle N (((q l).num * p : ℤ) : ℝ) = ψ (a l) := by
      rw [hval, Diagram.polygonAngle, Rat.cast_def]
      have e1 : (N : ℝ) + 1 = ((q l).den : ℝ) * p := by exact_mod_cast hp
      have h0 : ((q l).den : ℝ) * p ≠ 0 := e1 ▸ by positivity
      have hp0 : (p : ℝ) ≠ 0 := right_ne_zero_of_mul h0
      have hd0 : ((q l).den : ℝ) ≠ 0 := left_ne_zero_of_mul h0
      rw [e1]
      push_cast
      field_simp
    rw [hangle, hφψ]
  · refine ht (mem_iUnion.2 ⟨(z : ℚ) / (N + 1), x, hx, ?_⟩)
    have hw0 : nodeWeight a x ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun l _ => one_sub_cos_ne_zero (haD x hx l)
    have h1 : ψ x = Diagram.polygonAngle N z := by rw [← hxz, hψφ]
    simp only [hψ, Diagram.polygonAngle] at h1
    rw [div_eq_iff hw0]
    push_cast
    rw [div_mul_eq_mul_div, show (z : ℝ) * (2 * Real.pi) = 2 * Real.pi * z by ring]
    linarith

end FloerLinks.Picture
