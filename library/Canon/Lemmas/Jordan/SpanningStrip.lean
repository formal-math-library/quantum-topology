/-
A thin strip along an arc between two nested Jordan curves.
-/
import Canon.Lemmas.Jordan.SpanningArc

/-!
# The complement of a thin strip

An arc runs between two nested Jordan curves.  The closed region between the curves without a thin
strip along the arc is a closed Jordan domain, and a compact set apart from the arc lies in it when
the strip is thin enough.

## Main results

* `Jordan.exists_isJordanCurve_off_arc`.
-/

open Set Metric Function

namespace Jordan

/-- The sector of the round annulus of the points with argument between `-c` and `c`. -/
theorem exists_isJordanCurve_sector {c : ℝ} (hc : 0 < c) (hcπ : c < Real.pi) :
    ∃ J : Set ℂ, IsJordanCurve J ∧
      (∀ w, w ∈ inside J ↔ (1 < ‖w‖ ∧ ‖w‖ < 2) ∧ |w.arg| < c) ∧
      ∀ w, w ∈ cell J ↔ (1 ≤ ‖w‖ ∧ ‖w‖ ≤ 2) ∧ |w.arg| ≤ c := by
  let E : ℂ → ℂ := fun w =>
    ((1 + w.im : ℝ) : ℂ) * Complex.exp (((2 * w.re - 1) * c : ℝ) * Complex.I)
  have hEc : Continuous E := by fun_prop
  have hsq : cell (frontier unitSquare) = unitSquare := inside_union_frontier_unitSquare
  have hnorm : ∀ w ∈ unitSquare, ‖E w‖ = 1 + w.im := fun w hw => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [hw.2.2.1])]
  have habs : ∀ w ∈ unitSquare, |(2 * w.re - 1) * c| ≤ c := fun w hw => by
    rw [abs_mul, abs_of_pos hc]
    exact mul_le_of_le_one_left hc.le (abs_le.2 ⟨by linarith [hw.1], by linarith [hw.2.1]⟩)
  have harg : ∀ w ∈ unitSquare, (E w).arg = (2 * w.re - 1) * c := fun w hw => by
    have h := abs_le.1 (habs w hw)
    rw [Complex.arg_real_mul _ (by linarith [hw.2.2.1]), Complex.exp_mul_I,
      Complex.arg_cos_add_sin_mul_I ⟨by linarith [h.1], by linarith [h.2]⟩]
  have hEi : InjOn E unitSquare := fun w hw w' hw' h => by
    have h1 := congrArg norm h
    have h2 := congrArg Complex.arg h
    rw [hnorm w hw, hnorm w' hw'] at h1
    rw [harg w hw, harg w' hw'] at h2
    exact Complex.ext (by linarith [mul_right_cancel₀ hc.ne' h2]) (by linarith)
  obtain ⟨hJ, hcell⟩ := image_cell_eq isJordanCurve_frontier_unitSquare (f := E)
    hEc.continuousOn (by rwa [hsq])
  rw [hsq] at hcell
  have hpre : ∀ w : ℂ, (1 ≤ ‖w‖ ∧ ‖w‖ ≤ 2) ∧ |w.arg| ≤ c →
      ∃ v ∈ unitSquare, E v = w ∧ v.im = ‖w‖ - 1 ∧ (2 * v.re - 1) * c = w.arg := fun w hw => by
    have h := abs_le.1 hw.2
    have h1 : -1 ≤ w.arg / c := by rw [le_div_iff₀ hc]; linarith
    have h2 : w.arg / c ≤ 1 := by rw [div_le_iff₀ hc]; linarith
    have h3 : (2 * ((1 + w.arg / c) / 2) - 1) * c = w.arg := by field_simp; ring
    refine ⟨⟨(1 + w.arg / c) / 2, ‖w‖ - 1⟩, ⟨by simp only; linarith, by simp only; linarith,
      by simp only; linarith [hw.1.1], by simp only; linarith [hw.1.2]⟩, ?_, rfl, h3⟩
    simp only [E, h3, add_sub_cancel]
    exact Complex.norm_mul_exp_arg_mul_I w
  have hmem : ∀ w, w ∈ cell (E '' frontier unitSquare) ↔ (1 ≤ ‖w‖ ∧ ‖w‖ ≤ 2) ∧ |w.arg| ≤ c :=
    fun w => by
      rw [← hcell]
      constructor
      · rintro ⟨v, hv, rfl⟩
        rw [hnorm v hv, harg v hv]
        exact ⟨⟨by linarith [hv.2.2.1], by linarith [hv.2.2.2]⟩, habs v hv⟩
      · intro hw
        obtain ⟨v, hv, rfl, -⟩ := hpre w hw
        exact mem_image_of_mem E hv
  have hfr : ∀ v ∈ unitSquare, v ∈ frontier unitSquare ↔
      ¬((1 < ‖E v‖ ∧ ‖E v‖ < 2) ∧ |(E v).arg| < c) := fun v hv => by
    rw [frontier_unitSquare, hnorm v hv, harg v hv, abs_mul, abs_of_pos hc,
      mul_lt_iff_lt_one_left hc, abs_lt]
    obtain ⟨h1, h2, h3, h4⟩ := hv
    constructor
    · rintro ⟨-, h | h | h | h⟩ ⟨⟨h5, h6⟩, h7, h8⟩ <;> linarith
    · intro h
      refine ⟨⟨h1, h2, h3, h4⟩, ?_⟩
      by_contra! h'
      refine h ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · linarith [lt_of_le_of_ne h3 (Ne.symm h'.1)]
      · linarith [lt_of_le_of_ne h4 h'.2.2.2]
      · linarith [lt_of_le_of_ne h1 (Ne.symm h'.2.1)]
      · linarith [lt_of_le_of_ne h2 h'.2.2.1]
  refine ⟨E '' frontier unitSquare, hJ, fun w => ⟨fun hw => ?_, fun hw => ?_⟩, hmem⟩
  · obtain ⟨v, hv, rfl, -⟩ := hpre w ((hmem w).1 (Or.inl hw))
    by_contra h
    exact disjoint_left.1 (disjoint_inside _) hw (mem_image_of_mem E ((hfr v hv).2 h))
  · refine ((hmem w).2 ⟨⟨hw.1.1.le, hw.1.2.le⟩, hw.2.le⟩).resolve_right ?_
    rintro ⟨v, hv, rfl⟩
    exact (hfr v (isClosed_unitSquare.frontier_subset hv)).1 hv hw

variable {J L C : Set ℂ} {q : ℂ} {γ : Circle → ℂ}

/-- **The complement of a thin strip.**  An arc `L` runs between the Jordan curve `γ` and the Jordan
curve `J` around it, and a compact set `C` in the closed region between the two curves does not meet
`L`.  Some Jordan curve has its inside between the two curves and off `L`, and its closed domain
contains `C`; the points of `C` on the new curve lie on the old ones. -/
theorem exists_isJordanCurve_off_arc (hγ : Continuous γ) (hinj : Injective γ)
    (hJ : IsJordanCurve J) (h01 : range γ ⊆ inside J) {ζ₀ : Circle} (hq : q ∈ J)
    (hL : IsArc L (γ ζ₀) q) (hLs : L ⊆ inside J ∩ outside (range γ) ∪ {γ ζ₀, q})
    (hC : IsCompact C) (hCs : C ⊆ cell J \ inside (range γ)) (hCL : Disjoint C L) :
    ∃ J' : Set ℂ, IsJordanCurve J' ∧ inside J' ⊆ (inside J \ cell (range γ)) \ L ∧
      C ⊆ inside J' ∪ J' ∩ (J ∪ range γ) := by
  obtain ⟨Ψ, hΨK, hΨJ, hΨL⟩ := exists_homeomorph_spanning_arc hγ hinj hJ h01 hq hL hLs
    (u := -1) (by rw [norm_neg, norm_one])
  have hin : ∀ (K : Set ℂ) (r : ℝ), 0 < r → Ψ '' K = sphere 0 r →
      ∀ z, (z ∈ inside K ↔ ‖Ψ z‖ < r) ∧ (z ∈ K ↔ ‖Ψ z‖ = r) := fun K r hr h z =>
    ⟨by rw [← Ψ.injective.mem_set_image, ← inside_image, h, inside_sphere hr, mem_ball_zero_iff],
      by rw [← Ψ.injective.mem_set_image, h, mem_sphere_zero_iff_norm]⟩
  have hK := hin _ 1 one_pos hΨK
  have hJ2 := hin _ 2 two_pos hΨJ
  have hring : ∀ z ∈ C, 1 ≤ ‖Ψ z‖ ∧ ‖Ψ z‖ ≤ 2 := fun z hz =>
    ⟨not_lt.1 fun h => (hCs hz).2 ((hK z).1.2 h),
      (hCs hz).1.elim (fun h => ((hJ2 z).1.1 h).le) fun h => ((hJ2 z).2.1 h).le⟩
  -- the argument is bounded away from that of the segment
  have hslit : ∀ z ∈ C, Ψ z ∈ Complex.slitPlane := fun z hz => by
    have h0 : Ψ z ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans_le (hring z hz).1)
    refine Complex.mem_slitPlane_iff_arg.2 ⟨fun h => disjoint_left.1 hCL hz ?_, h0⟩
    rw [← Ψ.injective.mem_set_image, hΨL]
    refine ⟨‖Ψ z‖, hring z hz, ?_⟩
    have := Complex.norm_mul_exp_arg_mul_I (Ψ z)
    rwa [h, Complex.exp_pi_mul_I] at this
  obtain ⟨c, hc, hcπ, hCc⟩ : ∃ c, 0 < c ∧ c < Real.pi ∧ ∀ z ∈ C, |(Ψ z).arg| < c := by
    rcases C.eq_empty_or_nonempty with rfl | hne
    · exact ⟨Real.pi / 2, by positivity, by linarith [Real.pi_pos], fun z hz => hz.elim⟩
    · obtain ⟨z₀, hz₀, hmax⟩ := hC.exists_isMaxOn hne (f := fun z => |(Ψ z).arg|) fun z hz =>
        ((Complex.continuousAt_arg (hslit z hz)).comp
          Ψ.continuous.continuousAt).abs.continuousWithinAt
      have hlt : |(Ψ z₀).arg| < Real.pi := abs_lt.2 ⟨Complex.neg_pi_lt_arg _,
        (Complex.arg_le_pi _).lt_of_ne (Complex.mem_slitPlane_iff_arg.1 (hslit z₀ hz₀)).1⟩
      exact ⟨(|(Ψ z₀).arg| + Real.pi) / 2, by positivity, by linarith,
        fun z hz => (hmax hz).trans_lt (by linarith)⟩
  obtain ⟨J₀, hJ₀, hin₀, hcell₀⟩ := exists_isJordanCurve_sector hc hcπ
  have himem : ∀ (K : Set ℂ) z, z ∈ Ψ.symm '' K ↔ Ψ z ∈ K := fun K z => by
    rw [Ψ.image_symm, mem_preimage]
  refine ⟨Ψ.symm '' J₀, hJ₀.image Ψ.symm, fun z hz => ?_, fun z hz => ?_⟩
  · rw [inside_image, himem, hin₀] at hz
    refine ⟨⟨(hJ2 z).1.2 hz.1.2, fun h => ?_⟩, fun h => ?_⟩
    · rcases h with h | h
      · exact (hz.1.1.trans ((hK z).1.1 h)).false
      · exact (hz.1.1.trans_eq ((hK z).2.1 h)).false
    · obtain ⟨t, ht, htz⟩ := hΨL.subset (mem_image_of_mem Ψ h)
      have : (Ψ z).arg = Real.pi := by
        rw [← htz, ← Complex.arg_ofReal_of_neg (x := -t) (by linarith [ht.1])]
        simp
      rw [this, abs_of_pos Real.pi_pos] at hz
      linarith [hz.2]
  · rw [mem_union, mem_inter_iff, inside_image, himem, himem]
    rcases (hcell₀ (Ψ z)).2 ⟨hring z hz, (hCc z hz).le⟩ with h | h
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      by_contra hn
      rw [mem_union, (hJ2 z).2, (hK z).2, not_or] at hn
      exact disjoint_left.1 (disjoint_inside J₀) ((hin₀ _).2
        ⟨⟨(hring z hz).1.lt_of_ne' hn.2, (hring z hz).2.lt_of_ne hn.1⟩, hCc z hz⟩) h

end Jordan
