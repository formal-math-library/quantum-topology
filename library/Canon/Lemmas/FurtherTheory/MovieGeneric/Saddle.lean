import Canon.Lemmas.FurtherTheory.MovieGeneric.Tipped
import Canon.Lemmas.Knot.Cobordism.SaddleStep

/-!
# The model saddle is in generic position

The slice of the model saddle at a time before `1 / 2` is one oval of the horizontal plane, and at
a time after `1 / 2` it is a pair of ovals.  So the time of the saddle is the only exceptional
time, and the model saddle, which is the elementary cobordism of a saddle step, is a link
cobordism in generic position.

## Main results

* `FurtherTheory.MovieGeneric.isGeneric_of_carrier_eq_saddleCarrier`.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.MovieGeneric

open Knot

/-- A link in the horizontal plane is in general position. -/
theorem exists_isProjectionOf_of_flat {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hflat : ∀ i s, L i s 2 = 0) : ∃ D : Diagram.PlaneDiagram n, D.IsProjectionOf L := by
  obtain ⟨D, hD⟩ := exists_isProjectionOf_tipped L hflat (a := 0) (by simp)
  rw [rollMotion.moveLink_zero] at hD
  exact ⟨D, hD⟩

/-- The slice of the saddle at a time before `1 / 2` is an oval. -/
theorem exists_slice_before {t : ℝ} (ht : t < 1 / 2) :
    ∃ (n : ℕ) (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (D : Diagram.PlaneDiagram n), D.IsProjectionOf L ∧
        L.carrier = {x | (x, t) ∈ saddleCarrier} := by
  set ν : ℝ → ℝ := fun q => 1 / 16 * (1 - 16 / 15 * saddleTime t * saddleBump q * (1 - q ^ 2))
    with hν
  have hνs : ContDiff ℝ ∞ ν := by
    have := contDiff_saddleBump
    rw [hν]
    fun_prop
  have hσ := saddleTime_lt ht
  have hνpos : ∀ q, 0 < ν q := fun q => by
    refine mul_pos (by norm_num) ?_
    rcases le_or_gt (q ^ 2) 1 with hq | hq
    · have h1 : saddleBump q * (1 - q ^ 2) ≤ 1 :=
        mul_le_one₀ (saddleBump_le_one q) (by linarith) (by nlinarith [sq_nonneg q])
      nlinarith [saddleTime_nonneg t, mul_le_mul_of_nonneg_left h1 (saddleTime_nonneg t)]
    · rw [saddleBump_of_le_sq (by linarith)]
      norm_num
  have hab : (-2 : ℝ) < 2 := by norm_num
  have hγ : ∀ q, saddleProfile q t = (q - -2) * (2 - q) * ν q := fun q => by
    rw [saddleProfile, hν]
    ring
  let L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
    Link.ofContDiff (fun _ => ovalCurve (-2) 2 ν 1)
      (fun _ => contDiff_ovalCurve hab hνs (fun q _ => hνpos q) 1)
      (fun _ => periodic_ovalCurve _ _ _ _)
      (fun _ => deriv_ovalCurve_ne_zero hab hνs (fun q _ => hνpos q) one_ne_zero)
      (fun i j _ _ h => ⟨Subsingleton.elim i j,
        ovalCurve_injective hab (fun q _ => hνpos q) one_ne_zero h⟩)
  obtain ⟨D, hD⟩ := exists_isProjectionOf_of_flat L fun i s =>
    show ovalCurve (-2) 2 ν 1 s 2 = 0 by simp [ovalCurve]
  refine ⟨1, L, D, hD, Set.ext fun x => ?_⟩
  show x ∈ L.carrier ↔ x 2 = 0 ∧ x 0 ^ 2 = saddleProfile (x 1) t
  have hL : x ∈ L.carrier ↔ ∃ θ, ovalCurve (-2) 2 ν 1 θ = x :=
    ⟨fun h => by
      obtain ⟨i, θ, hθ⟩ := Set.mem_iUnion.1 h
      exact ⟨θ, hθ⟩, fun ⟨θ, hθ⟩ => Set.mem_iUnion.2 ⟨0, θ, hθ⟩⟩
  rw [hL, exists_ovalCurve_eq_iff hab (fun q _ => hνpos q) (by norm_num) x, one_mul, hγ]
  refine ⟨fun ⟨h2, _, h0⟩ => ⟨h2, h0⟩, fun ⟨h2, h0⟩ => ⟨h2, ?_, h0⟩⟩
  have hmul : 0 ≤ (x 1 - -2) * (2 - x 1) :=
    (mul_nonneg_iff_of_pos_right (hνpos (x 1))).1 (h0 ▸ sq_nonneg (x 0))
  constructor <;> nlinarith

/-- The slice of the saddle at a time after `1 / 2` is a pair of ovals. -/
theorem exists_slice_after {t : ℝ} (ht : 1 / 2 < t) :
    ∃ (n : ℕ) (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (D : Diagram.PlaneDiagram n), D.IsProjectionOf L ∧
        L.carrier = {x | (x, t) ∈ saddleCarrier} := by
  set c : ℝ := 16 / 15 * saddleTime t with hc
  set r : ℝ := Real.sqrt (saddleZeroSq t) with hr
  have hσ := saddleTime_gt ht
  have hc1 : 1 < c := by rw [hc]; linarith
  have hr0 : 0 < r := Real.sqrt_pos.2 (saddleZeroSq_pos ht)
  have hr2 : r ^ 2 = saddleZeroSq t := Real.sq_sqrt (saddleZeroSq_pos ht).le
  have hr4 : r ≤ 1 / 4 := by
    nlinarith [saddleZeroSq_le ht]
  have hcr : c * r ^ 2 = c - 1 := by
    rw [hr2, saddleZeroSq, hc]
    field_simp
  set ν : ℝ → ℝ := fun q =>
    (2 + q) / 16 * (c * (q + r) * saddleBump q + (1 - saddleBump q) / (q - r)) with hν
  have hE : ContDiff ℝ ∞ fun q : ℝ => (1 - saddleBump q) / (q - r) := by
    rw [contDiff_iff_contDiffAt]
    intro q₀
    by_cases h : q₀ ^ 2 < 1 / 4
    · have hev : (fun q : ℝ => (1 - saddleBump q) / (q - r)) =ᶠ[𝓝 q₀] fun _ => (0 : ℝ) := by
        have ho : IsOpen {q : ℝ | q ^ 2 < 1 / 4} := isOpen_lt (by fun_prop) continuous_const
        filter_upwards [ho.mem_nhds h] with q hq
        rw [saddleBump_of_sq_le (le_of_lt hq)]
        simp
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hne : q₀ - r ≠ 0 := fun h0 => h (by nlinarith)
      exact (contDiffAt_const.sub contDiff_saddleBump.contDiffAt).div
        (contDiffAt_id.sub contDiffAt_const) hne
  have hνs : ContDiff ℝ ∞ ν := by
    have := contDiff_saddleBump
    rw [hν]
    fun_prop
  have hνpos : ∀ q ∈ Set.Icc r 2, 0 < ν q := fun q hq => by
    have hb0 := saddleBump_nonneg q
    have hb1 := saddleBump_le_one q
    refine mul_pos (by linarith [hq.1]) ?_
    rcases le_or_gt (q ^ 2) (1 / 4) with h | h
    · rw [saddleBump_of_sq_le h, sub_self, zero_div, add_zero, mul_one]
      exact mul_pos (by linarith) (by linarith [hq.1])
    · have hd : 0 < q - r := by nlinarith [hq.1]
      rcases hb0.lt_or_eq with hk | hk
      · exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos (by linarith) (by linarith [hq.1])) hk)
          (div_nonneg (by linarith) hd.le)
      · rw [← hk, mul_zero, zero_add, sub_zero]
        exact one_div_pos.2 hd
  have hab : r < 2 := by linarith
  have hγ : ∀ q, saddleProfile q t = (q - r) * (2 - q) * ν q := fun q => by
    rw [saddleProfile, ← hc, hν]
    by_cases h : q = r
    · subst h
      rw [saddleBump_of_sq_le (by nlinarith)]
      linear_combination (4 - r ^ 2) / 16 * hcr
    · have hd : (1 - saddleBump q) / (q - r) * (q - r) = 1 - saddleBump q :=
        div_mul_cancel₀ _ (sub_ne_zero.2 h)
      linear_combination (-(2 - q) * (2 + q) / 16) * hd +
        ((2 - q) * (2 + q) / 16 * saddleBump q) * hcr
  have hinj : ∀ (i j : Fin 2) (u v : ℝ),
      ovalCurve r 2 ν (saddleSign i) u = ovalCurve r 2 ν (saddleSign j) v →
      i = j ∧ ∃ k : ℤ, u - v = k * (2 * Real.pi) := fun i j u v h => by
    have h1 : saddleSign i * ovalQ r 2 u = saddleSign j * ovalQ r 2 v := by
      have := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) h
      simpa [ovalCurve] using this
    have hu := (ovalQ_mem hab u).1
    have hv := (ovalQ_mem hab v).1
    have hij : i = j := by
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | (simp [saddleSign] at h1; linarith)
    subst hij
    exact ⟨rfl, ovalCurve_injective hab hνpos (saddleSign_ne_zero i) h⟩
  let L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 :=
    Link.ofContDiff (fun i => ovalCurve r 2 ν (saddleSign i))
      (fun i => contDiff_ovalCurve hab hνs hνpos (saddleSign i))
      (fun _ => periodic_ovalCurve _ _ _ _)
      (fun i => deriv_ovalCurve_ne_zero hab hνs hνpos (saddleSign_ne_zero i))
      (fun i j u v h => hinj i j u v h)
  obtain ⟨D, hD⟩ := exists_isProjectionOf_of_flat L fun i s =>
    show ovalCurve r 2 ν (saddleSign i) s 2 = 0 by simp [ovalCurve]
  refine ⟨2, L, D, hD, Set.ext fun x => ?_⟩
  show x ∈ L.carrier ↔ x 2 = 0 ∧ x 0 ^ 2 = saddleProfile (x 1) t
  have heven : ∀ i : Fin 2, saddleProfile (saddleSign i * x 1) t = saddleProfile (x 1) t := by
    intro i
    rcases saddleSign_eq i with h1 | h1
    · rw [h1, one_mul]
    · rw [h1, neg_one_mul, saddleProfile_neg]
  constructor
  · intro hx
    obtain ⟨i, θ, hθ⟩ := Set.mem_iUnion.1 hx
    obtain ⟨h2, -, h0⟩ :=
      (exists_ovalCurve_eq_iff hab hνpos (saddleSign_sq i) x).1 ⟨θ, hθ⟩
    exact ⟨h2, by rw [h0, ← hγ, heven]⟩
  · rintro ⟨h2, h0⟩
    have hge : 0 ≤ saddleProfile (x 1) t := h0 ▸ sq_nonneg (x 0)
    have h4 : x 1 ^ 2 ≤ 4 := by
      by_contra h
      linarith [saddleProfile_neg_of_lt (not_le.1 h) t]
    have hz : r ^ 2 ≤ x 1 ^ 2 := by
      rw [hr2]
      rcases le_or_gt (x 1 ^ 2) 1 with h1 | h1
      · exact not_lt.1 fun h => absurd ((saddleProfile_neg_iff h1 ht).2 h) (not_lt.2 hge)
      · linarith [saddleZeroSq_le ht]
    obtain ⟨i, hi⟩ : ∃ i : Fin 2, saddleSign i * x 1 = |x 1| := by
      rcases abs_cases (x 1) with ⟨h, -⟩ | ⟨h, -⟩
      · exact ⟨0, by simp [saddleSign, h]⟩
      · exact ⟨1, by simp [saddleSign, h]⟩
    obtain ⟨θ, hθ⟩ := (exists_ovalCurve_eq_iff hab hνpos (saddleSign_sq i) x).2
      ⟨h2, by
        rw [hi]
        exact ⟨by nlinarith [sq_abs (x 1), abs_nonneg (x 1)],
          by nlinarith [sq_abs (x 1), abs_nonneg (x 1)]⟩,
        by rw [← hγ, heven]; exact h0⟩
    exact Set.mem_iUnion.2 ⟨i, θ, hθ⟩

/-- A link cobordism with the points of the model saddle is in generic position: the time of the
saddle is its only exceptional time.  Such cobordisms are the elementary cobordisms of saddle
steps by `Knot.isSaddleStep_of_carrier_eq_saddleCarrier`. -/
theorem isGeneric_of_carrier_eq_saddleCarrier {m n : ℕ}
    {A : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    {B : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {E : LinkCobordism A B} (hE : E.carrier = saddleCarrier) : E.IsGeneric := by
  refine (Set.finite_singleton (1 / 2 : ℝ)).subset ?_
  rintro t ⟨-, hbad⟩
  by_contra hne
  refine hbad ?_
  rw [hE]
  exact (lt_or_gt_of_ne hne).elim exists_slice_before exists_slice_after

end FurtherTheory.MovieGeneric
