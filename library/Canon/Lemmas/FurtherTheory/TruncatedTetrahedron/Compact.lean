/-
Compact truncated tetrahedra.
-/
import Canon.Geometry.Hyperbolic.TruncatedTetrahedron.Volume
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.Edges
import Mathlib.Topology.Order.Compact

/-!
# Compact truncated tetrahedra

The closed cone over a truncated tetrahedron in Minkowski space contains a lightlike vector exactly
when an edge lies at infinity.  So a truncated tetrahedron is compact exactly when all six of its
edges meet hyperbolic space.

## Main results

* `FurtherTheory.isCompact_toSet_iff`: compact means hyperideal.
-/

noncomputable section

open UpperHalfSpace UpperHalfSpace.TruncatedTetrahedron

namespace FurtherTheory

/-- The coordinates of a point of the half-space are continuous. -/
theorem continuous_coe_apply (i : Fin 3) : Continuous fun p : UpperHalfSpace => p.1 i :=
  (EuclideanSpace.proj i).continuous.comp continuous_induced_dom

/-- The vector of a point depends continuously on the point. -/
theorem continuous_toMinkowski : Continuous toMinkowski := by
  have h := continuous_coe_apply
  refine continuous_pi fun i => ?_
  fin_cases i <;>
    simp only [toMinkowski, Matrix.cons_val, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one]
  · exact Continuous.div (by fun_prop) (by fun_prop) fun p => by have := p.height_pos; positivity
  · exact (h 0).div (h 2) fun p => p.height_pos.ne'
  · exact (h 1).div (h 2) fun p => p.height_pos.ne'
  · exact Continuous.div (by fun_prop) (by fun_prop) fun p => by have := p.height_pos; positivity

/-- The pairing with a fixed vector is continuous. -/
theorem continuous_toMinkowski_pairing (y : Fin 4 → ℝ) :
    Continuous fun p : UpperHalfSpace => minkowskiPairing (toMinkowski p) y := by
  have h : ∀ i, Continuous fun p : UpperHalfSpace => toMinkowski p i := fun i =>
    (continuous_apply i).comp continuous_toMinkowski
  simp only [minkowskiPairing]
  fun_prop

/-- A hyperbolic ball is compact. -/
theorem isCompact_toMinkowski_le (C : ℝ) :
    IsCompact {p : UpperHalfSpace | toMinkowski p 0 ≤ C} := by
  rcases le_or_gt C 0 with hC | hC
  · convert isCompact_empty
    exact Set.eq_empty_of_forall_notMem fun p hp => (toMinkowski_zero_pos p).not_ge (hp.trans hC)
  · rw [Topology.IsInducing.isCompact_iff (f := UpperHalfSpace.coe) ⟨rfl⟩]
    have himage : UpperHalfSpace.coe '' {p : UpperHalfSpace | toMinkowski p 0 ≤ C} =
        {v : EuclideanSpace ℝ (Fin 3) | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + 1 ≤ 2 * C * v 2} := by
      ext v
      constructor
      · rintro ⟨p, hp, rfl⟩
        have := p.height_pos
        simp only [toMinkowski, Matrix.cons_val, Set.mem_ofPred_eq] at hp ⊢
        rw [div_le_iff₀ (by positivity)] at hp
        linarith
      · intro hv
        simp only [Set.mem_ofPred_eq] at hv
        have h2 : 0 < v 2 := by
          by_contra h
          nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), not_lt.1 h]
        refine ⟨⟨v, h2⟩, ?_, rfl⟩
        simp only [toMinkowski, Matrix.cons_val, Set.mem_ofPred_eq]
        rw [div_le_iff₀ (by positivity)]
        linarith
    rw [himage]
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_le (by fun_prop) (by fun_prop)) ?_
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 3)))
      (r := 2 * C)).subset fun v hv => ?_
    simp only [Set.mem_ofPred_eq] at hv
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity)]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2 - 2 * C)]

variable {T : TruncatedTetrahedron}

/-- A truncated tetrahedron is closed. -/
theorem isClosed_toSet (T : TruncatedTetrahedron) : IsClosed T.toSet := by
  simp only [toSet, Set.ofPred_forall, Set.ofPred_and]
  exact isClosed_iInter fun i =>
    (isClosed_le continuous_const (continuous_toMinkowski_pairing _)).inter
      (isClosed_le continuous_const (continuous_toMinkowski_pairing _))

/-- The cone over a hyperideal tetrahedron, truncated by the polar planes of its vertices, has only
timelike vectors. -/
theorem minkowskiPairing_self_pos_of_isHyperideal (hT : T.IsHyperideal) {y : Fin 4 → ℝ} (hy : y ≠ 0)
    (h : ∀ i, 0 ≤ minkowskiPairing y (T.unitNormal i) ∧ 0 ≤ minkowskiPairing y (T.dualVertex i)) :
    0 < minkowskiPairing y y := by
  have hterm : ∀ s ∈ Finset.univ, 0 ≤ minkowskiPairing y (T.unitNormal s) *
      minkowskiPairing (T.dualVertex s) y := fun s _ =>
    mul_nonneg (h s).1 (minkowskiPairing_comm _ _ ▸ (h s).2)
  have hsum := T.minkowskiPairing_eq_sum y y
  refine (hsum ▸ Finset.sum_nonneg hterm).lt_of_ne fun h0 => ?_
  have hz : ∀ s, minkowskiPairing y (T.unitNormal s) * minkowskiPairing (T.dualVertex s) y = 0 :=
    fun s => (Finset.sum_eq_zero_iff_of_nonneg hterm).1 (hsum.symm.trans h0.symm) s
      (Finset.mem_univ s)
  -- two vertices enter with positive weights, and `y` is orthogonal to both
  obtain ⟨s, hs⟩ : ∃ s, minkowskiPairing y (T.unitNormal s) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hy (eq_zero_of_dual T.minkowskiPairing_dualVertex_unitNormal hc)
  have hs' : minkowskiPairing (T.dualVertex s) y = 0 := (mul_eq_zero.1 (hz s)).resolve_left hs
  obtain ⟨r, hrs, hr⟩ : ∃ r, r ≠ s ∧ minkowskiPairing y (T.unitNormal r) ≠ 0 := by
    by_contra hc
    push Not at hc
    have he := T.minkowskiPairing_eq_sum y (T.dualVertex s)
    rw [Finset.sum_eq_single s (fun r _ hr => by rw [hc r hr, zero_mul]) (by simp),
      minkowskiPairing_comm, hs'] at he
    exact mul_ne_zero hs (T.minkowskiPairing_dualVertex_self_neg s).ne he.symm
  have hr' : minkowskiPairing (T.dualVertex r) y = 0 := (mul_eq_zero.1 (hz r)).resolve_left hr
  obtain ⟨e, he2, he3⟩ := exists_perm_apply_two_three hrs
  obtain ⟨x, hx0, hx1⟩ := hT (e 0) (e 1) (e.injective.ne (by decide))
  have hx : ∀ i, minkowskiPairing (toMinkowski x) (T.normal i) = 0 →
      minkowskiPairing (toMinkowski x) (T.unitNormal i) = 0 := fun i hi => by
    rw [unitNormal, minkowskiPairing_smul_right, hi, mul_zero]
  have hxy : minkowskiPairing (toMinkowski x) y = 0 := by
    rw [T.minkowskiPairing_eq_sum, ← Equiv.sum_comp e, Fin.sum_univ_four, hx _ hx0.2, hx _ hx1.2,
      he2, he3, hs', hr']
    simp
  have := minkowskiPairing_self_neg hy ((toMinkowski_self x).symm ▸ one_pos)
    ((minkowskiPairing_comm _ _).trans hxy)
  exact this.ne h0.symm

/-- A hyperideal tetrahedron is compact. -/
theorem isCompact_toSet_of_isHyperideal (hT : T.IsHyperideal) : IsCompact T.toSet := by
  set K : Set (Fin 4 → ℝ) := {y | ∀ i, 0 ≤ minkowskiPairing y (T.unitNormal i) ∧
    0 ≤ minkowskiPairing y (T.dualVertex i)} with hK
  have hcont : ∀ z : Fin 4 → ℝ, Continuous fun y : Fin 4 → ℝ => minkowskiPairing y z := fun z => by
    simp only [minkowskiPairing]; fun_prop
  have hclosed : IsClosed K := by
    simp only [hK, Set.ofPred_forall, Set.ofPred_and]
    exact isClosed_iInter fun i => (isClosed_le continuous_const (hcont _)).inter
      (isClosed_le continuous_const (hcont _))
  have hcompact : IsCompact (Metric.sphere (0 : Fin 4 → ℝ) 1 ∩ K) :=
    (isCompact_sphere _ _).inter_right hclosed
  obtain ⟨ε, hε, hmin⟩ : ∃ ε : ℝ, 0 < ε ∧
      ∀ y ∈ Metric.sphere (0 : Fin 4 → ℝ) 1 ∩ K, ε ≤ minkowskiPairing y y := by
    rcases (Metric.sphere (0 : Fin 4 → ℝ) 1 ∩ K).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun y hy => by simp [h] at hy⟩
    · obtain ⟨y, hy, hm⟩ := hcompact.exists_isMinOn h
        (f := fun y => minkowskiPairing y y) (by simp only [minkowskiPairing]; fun_prop)
      exact ⟨_, minkowskiPairing_self_pos_of_isHyperideal hT
        (fun h0 => by simp [h0] at hy) hy.2, fun z hz => hm hz⟩
  refine (isCompact_toMinkowski_le (√ε⁻¹)).of_isClosed_subset (isClosed_toSet T) fun p hp => ?_
  set x := toMinkowski p with hx
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 fun h => (toMinkowski_zero_pos p).ne' (congrFun h 0)
  have hm := hmin (‖x‖⁻¹ • x) ⟨by simp [norm_smul, hx0.ne'], fun i => by
    rw [T.toSet_eq] at hp
    simp only [minkowskiPairing_smul_left]
    exact ⟨mul_nonneg (inv_nonneg.2 hx0.le) (hp i).1, mul_nonneg (inv_nonneg.2 hx0.le) (hp i).2⟩⟩
  rw [minkowskiPairing_smul_left, minkowskiPairing_smul_right, toMinkowski_self, mul_one] at hm
  refine (le_abs_self _).trans ((norm_le_pi_norm x 0).trans (Real.le_sqrt_of_sq_le ?_))
  rw [← mul_inv, ← sq] at hm
  exact (le_inv_comm₀ hε (by positivity)).1 hm

/-- If an edge does not meet hyperbolic space, the closed cone over the truncated tetrahedron
contains a lightlike vector: the point at infinity of the edge. -/
theorem exists_lightlike {i j : Fin 4} (hij : i ≠ j) (hne : ¬(T.edge i j).Nonempty) :
    ∃ w : Fin 4 → ℝ, minkowskiPairing w w = 0 ∧ 0 < minkowskiPairing T.axis w ∧
      ∀ s, 0 ≤ minkowskiPairing w (T.unitNormal s) ∧ 0 ≤ minkowskiPairing w (T.dualVertex s) := by
  rw [edge_nonempty_iff_normalGram T hij, not_lt] at hne
  obtain ⟨k, hik, hjk⟩ : ∃ k, i ≠ k ∧ j ≠ k := by
    clear hij hne
    revert i j
    decide
  obtain ⟨e, rfl, rfl, -⟩ := exists_perm_apply_zero_one_two hij hik hjk
  have h23 : e 2 ≠ e 3 := e.injective.ne (by decide)
  set A := minkowskiPairing (T.dualVertex (e 2)) (T.dualVertex (e 2)) with hA
  set B := minkowskiPairing (T.dualVertex (e 3)) (T.dualVertex (e 3)) with hB
  set C := minkowskiPairing (T.dualVertex (e 2)) (T.dualVertex (e 3)) with hC
  have hA0 : A < 0 := T.minkowskiPairing_dualVertex_self_neg _
  have hB0 : B < 0 := T.minkowskiPairing_dualVertex_self_neg _
  obtain ⟨hC0, hABC⟩ := T.dualVertex_pairing_bounds h23
  have hid := T.one_sub_normalGram_sq e
  have hd := neg_pos.2 T.det_normalGram_neg
  set a := √(-A) with ha
  set b := √(-B) with hb
  have ha0 : 0 < a := Real.sqrt_pos.2 (neg_pos.2 hA0)
  have hb0 : 0 < b := Real.sqrt_pos.2 (neg_pos.2 hB0)
  have haA : a ^ 2 = -A := Real.sq_sqrt (neg_pos.2 hA0).le
  have hbB : b ^ 2 = -B := Real.sq_sqrt (neg_pos.2 hB0).le
  have hCab : C = a * b := by
    have h1 : C ^ 2 ≤ A * B := by
      by_contra hlt
      have := mul_pos hd (sub_pos.2 (not_le.1 hlt))
      linarith
    have h2 : C ^ 2 = (a * b) ^ 2 := by rw [mul_pow, haA, hbB]; linarith
    exact (pow_left_inj₀ hC0.le (mul_pos ha0 hb0).le two_ne_zero).1 h2
  have hpair : ∀ z, minkowskiPairing (b • T.dualVertex (e 2) + a • T.dualVertex (e 3)) z =
      b * minkowskiPairing (T.dualVertex (e 2)) z + a * minkowskiPairing (T.dualVertex (e 3)) z :=
    fun z => by simp only [minkowskiPairing_add_left, minkowskiPairing_smul_left]
  have h2 : minkowskiPairing (b • T.dualVertex (e 2) + a • T.dualVertex (e 3))
      (T.dualVertex (e 2)) = 0 := by
    rw [hpair, minkowskiPairing_comm (T.dualVertex (e 3)), ← hA, ← hC, hCab]
    linear_combination b * haA
  have h3 : minkowskiPairing (b • T.dualVertex (e 2) + a • T.dualVertex (e 3))
      (T.dualVertex (e 3)) = 0 := by
    rw [hpair, ← hB, ← hC, hCab]
    linear_combination a * hbB
  refine ⟨b • T.dualVertex (e 2) + a • T.dualVertex (e 3), ?_, ?_, fun s => ⟨?_, ?_⟩⟩
  · rw [hpair, minkowskiPairing_comm (T.dualVertex (e 2)), h2,
      minkowskiPairing_comm (T.dualVertex (e 3)), h3, mul_zero, mul_zero, add_zero]
  · rw [minkowskiPairing_comm, hpair, minkowskiPairing_comm _ T.axis,
      minkowskiPairing_comm _ T.axis]
    exact add_pos (mul_pos hb0 (T.axis_dualVertex_pos _)) (mul_pos ha0 (T.axis_dualVertex_pos _))
  · rw [hpair, T.minkowskiPairing_dualVertex_unitNormal, T.minkowskiPairing_dualVertex_unitNormal]
    positivity
  · rcases eq_or_ne s (e 2) with rfl | hs2
    · exact h2.ge
    rcases eq_or_ne s (e 3) with rfl | hs3
    · exact h3.ge
    rw [hpair]
    exact (add_pos (mul_pos hb0 (T.dualVertex_pairing_bounds hs2.symm).1)
      (mul_pos ha0 (T.dualVertex_pairing_bounds hs3.symm).1)).le

/-- A compact truncated tetrahedron is hyperideal: towards the point at infinity of an edge it would
be unbounded. -/
theorem isHyperideal_of_isCompact_toSet (hT : IsCompact T.toSet) : T.IsHyperideal := by
  intro i j hij
  by_contra hne
  obtain ⟨w, hw, hβ, hpos⟩ := exists_lightlike hij hne
  obtain ⟨C, hC⟩ := hT.bddAbove_image (continuous_toMinkowski_pairing T.axis).continuousOn
  set α := minkowskiPairing T.axis T.axis with hα
  set β := minkowskiPairing T.axis w with hβdef
  have hα0 : 0 < α := T.axis_self_pos
  -- a point far out on the way from the axis to the lightlike vector
  set s := (4 * C ^ 2 + 1) / (2 * β) with hs
  have hs0 : 0 < s := by positivity
  have hsβ : 2 * s * β = 4 * C ^ 2 + 1 := by rw [hs]; field_simp
  set q := α + 2 * s * β with hq
  have hq0 : 0 < q := by positivity
  have hyy : minkowskiPairing (T.axis + s • w) (T.axis + s • w) = q := by
    simp only [minkowskiPairing_add_left, minkowskiPairing_add_right, minkowskiPairing_smul_left,
      minkowskiPairing_smul_right, hw, minkowskiPairing_comm w T.axis, ← hα, ← hβdef, hq]
    ring
  have hay : minkowskiPairing T.axis (T.axis + s • w) = α + s * β := by
    simp only [minkowskiPairing_add_right, minkowskiPairing_smul_right, ← hα, ← hβdef]
  have hy0 : 0 < (T.axis + s • w) 0 := (minkowskiPairing_pos_iff T.axis_self_pos (hyy ▸ hq0)
    T.axis_zero_pos).1 (hay ▸ by positivity)
  have hr : 0 < √q := Real.sqrt_pos.2 hq0
  obtain ⟨p, hp⟩ := exists_toMinkowski_eq (x := (√q)⁻¹ • (T.axis + s • w)) (by
      rw [minkowskiPairing_smul_left, minkowskiPairing_smul_right, hyy, ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt hq0.le, inv_mul_cancel₀ hq0.ne'])
    (by simpa using mul_pos (inv_pos.2 hr) hy0)
  have hax : ∀ t, 0 ≤ minkowskiPairing T.axis (T.unitNormal t) := fun t => by
    simp only [axis, minkowskiPairing_sum_left, minkowskiPairing_smul_left,
      minkowskiPairing_dualVertex_unitNormal]
    exact Finset.sum_nonneg fun r _ => by positivity
  have hmem : p ∈ T.toSet := by
    rw [T.toSet_eq, Set.mem_ofPred_eq, hp]
    refine fun t => ⟨?_, ?_⟩ <;>
      rw [minkowskiPairing_smul_left, minkowskiPairing_add_left, minkowskiPairing_smul_left]
    · exact mul_nonneg (inv_pos.2 hr).le (add_nonneg (hax t) (mul_nonneg hs0.le (hpos t).1))
    · exact mul_nonneg (inv_pos.2 hr).le
        (add_nonneg (T.axis_dualVertex_pos t).le (mul_nonneg hs0.le (hpos t).2))
  have hle := hC (Set.mem_image_of_mem _ hmem)
  simp only [hp, minkowskiPairing_smul_left, minkowskiPairing_comm (T.axis + s • w), hay] at hle
  rw [inv_mul_le_iff₀ hr] at hle
  have hsq := Real.mul_self_sqrt hq0.le
  nlinarith [sq_nonneg (√q - 2 * C)]

/-- **A truncated tetrahedron is compact exactly when it is hyperideal.** -/
theorem isCompact_toSet_iff : IsCompact T.toSet ↔ T.IsHyperideal :=
  ⟨isHyperideal_of_isCompact_toSet, isCompact_toSet_of_isHyperideal⟩

end FurtherTheory
