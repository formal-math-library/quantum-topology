/-
The inner side of a collar of the first annulus in plane coordinates.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Straight
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Draw.Parameters

/-!
# The strip of a collar

The inner side of a collar of the first annulus is a strip of the surface around the loop of the
vertical axis, covered by the plane strip `-1 ≤ y ≤ 1` with period one in the first coordinate.
In it the two loops are the lines `y = 0` and `t ∈ ℤ`, and there are no α-circles.

## Main definitions

* `FloerTheory.BorderedUniqueness.FingerDrawing.strip`: the coordinates.

## Main results

* `FloerTheory.BorderedUniqueness.FingerDrawing.strip_eq_strip_iff`: their fibres.
* `FloerTheory.BorderedUniqueness.FingerDrawing.isOpen_preimage_strip_image`: they are open.
-/

open Set Topology BorderedFloer BorderedFloer.GeometricTwist

noncomputable section

namespace FloerTheory.BorderedUniqueness.FingerDrawing

theorem exp_two_pi_eq_iff {s t : ℝ} :
    Circle.exp (2 * Real.pi * s) = Circle.exp (2 * Real.pi * t) ↔ ∃ i : ℤ, s = t + i := by
  rw [Circle.exp_eq_exp]
  refine exists_congr fun i => ⟨fun e => ?_, fun e => by rw [e]; ring⟩
  have := Real.pi_pos
  nlinarith

theorem exp_two_pi_eq_one_iff {t : ℝ} :
    Circle.exp (2 * Real.pi * t) = 1 ↔ ∃ i : ℤ, t + i = 0 := by
  rw [show (1 : Circle) = Circle.exp (2 * Real.pi * 0) by simp, exp_two_pi_eq_iff]
  exact ⟨fun ⟨i, e⟩ => ⟨-i, by simp [e]⟩, fun ⟨i, e⟩ => ⟨-i, by simp; linarith⟩⟩

theorem exists_eq_exp_two_pi (u : Circle) :
    ∃ t ∈ Ico (0 : ℝ) 1, u = Circle.exp (2 * Real.pi * t) := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  refine ⟨Int.fract (θ / (2 * Real.pi)), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
  have hd : θ = 2 * Real.pi * (θ / (2 * Real.pi)) := by
    have := Real.pi_pos
    field_simp
  rw [eq_comm]
  conv_rhs => rw [hd]
  refine exp_two_pi_eq_iff.2 ⟨-⌊θ / (2 * Real.pi)⌋, ?_⟩
  rw [Int.fract]
  push_cast
  ring

variable {M : Type*} [TopologicalSpace M] {g : ℕ} {bd : Set M} {φ : ℝ × ℝ → M} {C U : Set M}
  {D : Fin g → Metric.closedBall (0 : ℂ) 1 → M} {G : Fin 2 → Circle × Icc (0 : ℝ) 1 → M} {w : ℝ}

/-- The point of a collar at given plane coordinates on its inner side. -/
def strip (W : AnnulusCollar bd φ C U D G w) (p : ℝ × ℝ) : M :=
  W.toFun (Circle.exp (2 * Real.pi * p.1), projIcc (-1) 1 (by norm_num) p.2, 0)

variable (W : AnnulusCollar bd φ C U D G w)

theorem strip_of_mem {t y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    strip W (t, y) = W.toFun (Circle.exp (2 * Real.pi * t), ⟨y, hy⟩, 0) := by
  rw [strip, projIcc_of_mem _ hy]

theorem continuous_strip : Continuous (strip W) := by
  have := W.isEmbedding.continuous
  unfold strip
  fun_prop

theorem strip_mem (p : ℝ × ℝ) : strip W p ∈ C ∩ U :=
  ⟨W.subset ⟨_, rfl⟩, (W.mem_U_iff _).2 rfl⟩

theorem strip_add_int (p : ℝ × ℝ) (i : ℤ) : strip W (p.1 + i, p.2) = strip W p := by
  simp only [strip, exp_two_pi_eq_iff.2 ⟨i, rfl⟩]

theorem strip_eq_strip_iff {p q : ℝ × ℝ} (hp : p.2 ∈ Icc (-1 : ℝ) 1) (hq : q.2 ∈ Icc (-1 : ℝ) 1) :
    strip W p = strip W q ↔ p.2 = q.2 ∧ ∃ i : ℤ, p.1 = q.1 + i := by
  obtain ⟨s, x⟩ := p
  obtain ⟨t, y⟩ := q
  simp only at hp hq
  rw [strip_of_mem W hp, strip_of_mem W hq, W.isEmbedding.injective.eq_iff, Prod.ext_iff,
    Prod.ext_iff, exp_two_pi_eq_iff]
  simp only [Subtype.mk.injEq, and_true]
  exact and_comm

/-- A point of the surface in the collar has coordinates with first one in the first period. -/
theorem exists_eq_strip {p : Circle × Icc (-1 : ℝ) 1 × Icc (0 : ℝ) 1} (hp : W.toFun p ∈ U) :
    ∃ t ∈ Ico (0 : ℝ) 1, W.toFun p = strip W (t, p.2.1) := by
  obtain ⟨u, x, r⟩ := p
  obtain ⟨t, ht, rfl⟩ := exists_eq_exp_two_pi u
  obtain rfl : r = 0 := Subtype.ext ((W.mem_U_iff _).1 hp)
  exact ⟨t, ht, (strip_of_mem W x.2).symm⟩

theorem mem_range_strip_iff {x : M} :
    x ∈ range (strip W) ↔ x ∈ range W.toFun ∧ x ∈ U := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨⟨_, rfl⟩, (strip_mem W p).2⟩
  · rintro ⟨⟨p, rfl⟩, hU⟩
    obtain ⟨t, -, e⟩ := exists_eq_strip W hU
    exact ⟨_, e.symm⟩

/-- A part of the strip is its part over one period. -/
theorem strip_image_univ_prod (K : Set ℝ) :
    strip W '' (univ ×ˢ K) = strip W '' (Icc 0 1 ×ˢ K) := by
  refine (image_mono (prod_mono (subset_univ _) subset_rfl)).antisymm' ?_
  rintro _ ⟨⟨t, y⟩, ⟨-, hy⟩, rfl⟩
  refine ⟨(Int.fract t, y), ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, hy⟩, ?_⟩
  have e := strip_add_int W (t, y) (-⌊t⌋)
  rw [← e]
  simp [Int.fract, sub_eq_add_neg]

theorem isClosed_strip_image [T2Space M] {K : Set ℝ} (hK : IsCompact K) :
    IsClosed (strip W '' (univ ×ˢ K)) := by
  rw [strip_image_univ_prod]
  exact ((isCompact_Icc.prod hK).image (continuous_strip W)).isClosed

/-- An open set of the open strip goes to an open set of the surface. -/
theorem isOpen_preimage_strip_image {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hV1 : V ⊆ univ ×ˢ Ioo (-1 : ℝ) 1) :
    IsOpen ((↑) ⁻¹' (strip W '' V) : Set ↥(C ∩ U)) := by
  obtain ⟨O, hO, hOC⟩ := W.exists_isOpen
  let q : ℝ × ℝ → Circle × ℝ := fun p => (Circle.exp (2 * Real.pi * p.1), p.2)
  have hexp : IsOpenMap fun t : ℝ => Circle.exp (2 * Real.pi * t) :=
    isLocalHomeomorph_circleExp.isOpenMap.comp
      (Homeomorph.mulLeft₀ (2 * Real.pi) (by positivity)).isOpenMap
  have hq : IsOpen (q '' V) := (hexp.prodMap IsOpenMap.id) V hV
  -- an open set of the collar with this trace on its inner side
  let Z : Set (Circle × Icc (-1 : ℝ) 1 × Icc (0 : ℝ) 1) :=
    (fun p => (p.1, (p.2.1 : ℝ))) ⁻¹' (q '' V)
  obtain ⟨O', hO', hO'Z⟩ := W.isEmbedding.isInducing.isOpen_iff.1 (hq.preimage
    (show Continuous fun p : Circle × Icc (-1 : ℝ) 1 × Icc (0 : ℝ) 1 =>
      (p.1, (p.2.1 : ℝ)) by fun_prop))
  convert (hO.inter hO').preimage (continuous_subtype_val (p := (· ∈ C ∩ U))) using 1
  ext ⟨x, hx⟩
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hy := (hV1 hp).2
    refine ⟨(hOC.superset ⟨_, ?_, (strip_of_mem W (Ioo_subset_Icc_self hy)).symm⟩).1, ?_⟩
    · exact hy
    · show strip W p ∈ O'
      rw [strip_of_mem W (Ioo_subset_Icc_self hy)]
      exact hO'Z.superset ⟨p, hp, rfl⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨p, hp, e⟩ := hOC.subset ⟨h1, hx.1⟩
    simp only at e
    subst e
    obtain ⟨v, hv, e⟩ := hO'Z.subset h2
    obtain ⟨u, y, r⟩ := p
    simp only [q, Prod.mk.injEq] at e
    obtain ⟨rfl, e⟩ := e
    obtain rfl : r = 0 := Subtype.ext ((W.mem_U_iff _).1 hx.2)
    refine ⟨v, hv, ?_⟩
    obtain ⟨t, z⟩ := v
    simp only at e
    subst e
    exact strip_of_mem W y.2

/-! ### The old curves -/

variable {a : Fin g → Circle → M} {b : Fin (g + 1) → Circle → M} {l : Fin 2 → Circle → M}

theorem strip_notMem_range_alpha
    (hDa : ∀ i (x : Metric.closedBall (0 : ℂ) 1) (u : Circle), (x : ℂ) = u → D i x = a i u)
    (p : ℝ × ℝ) (i : Fin g) : strip W p ∉ range (a i) := by
  rintro ⟨u, hu⟩
  rw [← hDa i ⟨(u : ℂ), by simp [Circle.norm_coe]⟩ u rfl] at hu
  exact disjoint_left.1 (W.disjoint_disc i) ⟨_, rfl⟩ ⟨_, hu⟩

theorem loop_zero_eq_strip (hGl : ∀ s u, G s (u, 0) = l s u) (t : ℝ) :
    l 0 (Circle.exp (2 * Real.pi * t)) = strip W (t, 0) := by
  rw [strip_of_mem W (by norm_num), W.apply_zero, hGl]

theorem strip_mem_range_loop_zero_iff (hGl : ∀ s u, G s (u, 0) = l s u) {p : ℝ × ℝ}
    (hp : p.2 ∈ Icc (-1 : ℝ) 1) : strip W p ∈ range (l 0) ↔ p.2 = 0 := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨t, -, rfl⟩ := exists_eq_exp_two_pi u
    rw [loop_zero_eq_strip W hGl, eq_comm, strip_eq_strip_iff W hp (by norm_num)] at hu
    exact hu.1
  · obtain ⟨t, y⟩ := p
    rintro (rfl : y = 0)
    exact ⟨_, loop_zero_eq_strip W hGl t⟩

theorem strip_mem_range_loop_one_iff (hGl : ∀ s u, G s (u, 0) = l s u) {p : ℝ × ℝ}
    (hp : p.2 ∈ Icc (-1 : ℝ) 1) : strip W p ∈ range (l 1) ↔ ∃ i : ℤ, p.1 + i = 0 := by
  obtain ⟨t, y⟩ := p
  simp only at hp ⊢
  rw [strip_of_mem W hp]
  constructor
  · rintro ⟨u, hu⟩
    exact exp_two_pi_eq_one_iff.1 ((W.meet_one u 0 _).1 ((hGl 1 u).trans hu)).1
  · intro e
    refine ⟨Circle.exp (2 * Real.pi * (w * y)), ?_⟩
    rw [← hGl]
    exact (W.meet_one _ _ _).2 ⟨exp_two_pi_eq_one_iff.2 e, rfl, rfl⟩

variable {m n : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {P : Finset (Fin m × ZMod 4)} {pt : Fin m → M}
  {c : Fin m → OpenPartialHomeomorph ↥(C ∩ U) ℂ} {s : TwistSite p₀ edge low P n} {θ : ℕ → ℝ}

theorem isKnots_of_isStraight (hW : IsStraight W b pt c s θ) {R : ℕ} (hR : R ≤ n) :
    IsKnots n R θ :=
  ⟨hW.strictMonoOn, hW.zero, hW.succ_last, hR⟩

theorem strip_mem_upper_iff (hW : IsStraight W b pt c s θ) (p : ℝ × ℝ) :
    strip W p ∈ ⋃ j, range (b j) ↔ p ∈ fibres n θ := by
  rw [strip, hW.mem_upper_iff]
  constructor
  · rintro ⟨k, hk, hk', e⟩
    obtain ⟨i, e⟩ := exp_two_pi_eq_iff.1 e
    exact ⟨-i, k, hk, hk', by simp; linarith⟩
  · rintro ⟨i, k, hk, hk', e⟩
    exact ⟨k, hk, hk', exp_two_pi_eq_iff.2 ⟨-i, by simp; linarith⟩⟩

theorem pt_eq_strip (hW : IsStraight W b pt c s θ) {k : ℕ} (hk : k ≤ n) :
    pt (s.pt k) = strip W (θ k, 0) := by
  rw [strip_of_mem W (by norm_num), ← hW.apply_pt k hk]

end FloerTheory.BorderedUniqueness.FingerDrawing

end
