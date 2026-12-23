/-
Structures tamed by one metric of a segment are tamed by the metrics near it.
-/
import Canon.Lemmas.FloerAnalysis.EN.SurfaceArea
import Canon.Lemmas.FloerAnalysis.EN.Taming
import Canon.Lemmas.Manifold.SegmentMetric

/-!
# Taming is open in the metric

On a compact surface let `g` and `g'` be Hermitian metrics.  Structures of the symmetric product
that depend continuously on a parameter in a compact set and are nearly symmetric for one metric of
the segment from `g` to `g'` are nearly symmetric for all metrics of the segment near it.

## Main results

* `FurtherProofs.FloerNaturality.exists_forall_sum_inner_le`: two metrics are comparable.
* `FurtherProofs.FloerNaturality.eventually_forall_isNearlySymmetricPathFor_segment`: taming is
  open in the metric.
* `FurtherProofs.FloerNaturality.isNearlySymmetricPathFor_segment`: taming is convex.
-/

noncomputable section

open Bundle Set Filter Function HeegaardFloer FloerAnalysis Manifold
open scoped Manifold ContDiff Topology

namespace FurtherProofs.FloerNaturality

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {V : Set (SymmetricProductSpace S d)}

section Comparison

variable [CompactSpace S]
  (g g' : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)

omit [Nonempty S] in
/-- On a compact surface two metrics are comparable, with one constant for all tuples. -/
theorem exists_forall_sum_inner_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : Fin d → S) (v : Fin d → ℂ),
      ∑ k, g'.inner (p k) (v k) (v k) ≤ C * ∑ k, g.inner (p k) (v k) (v k) := by
  have hloc : ∀ p₀ : Fin d → S, ∃ C, 0 < C ∧ ∀ᶠ p in 𝓝 p₀, ∀ v : Fin d → ℂ,
      ∑ k, g'.inner (p k) (v k) (v k) ≤ C * ∑ k, g.inner (p k) (v k) (v k) := by
    intro p₀
    set e := trivializationAt (Fin d → ℂ) (TangentSpace (tupleModel d)) p₀ with he
    have hbase : e.baseSet ∈ 𝓝 p₀ :=
      e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' p₀)
    have hc : ∀ (h : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
        (v : Fin d → ℂ), ContinuousAt (fun b : (Fin d → S) × (Fin d → ℂ) =>
          ∑ k, h.inner (b.1 k) (tupleVector p₀ b.1 b.2 k) (tupleVector p₀ b.1 b.2 k)) (p₀, v) :=
      fun h v => tendsto_finsetSum _ fun k _ => continuousAt_inner_surface h
        (continuousAt_tupleVector_apply p₀ v k) (continuousAt_tupleVector_apply p₀ v k)
    have hs : ∀ (h : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
        (p : Fin d → S) (v : Fin d → ℂ) (c : ℝ),
        ∑ k, h.inner (p k) (tupleVector p₀ p (c • v) k) (tupleVector p₀ p (c • v) k) =
          c ^ 2 * ∑ k, h.inner (p k) (tupleVector p₀ p v k) (tupleVector p₀ p v k) :=
      fun h p v c => by
        rw [map_smul (tupleVector p₀ p), Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => inner_smul_smul h _ c _ _
    refine (exists_eventually_forall_le_mul (x₀ := p₀) hbase (R := univ) (hc g') (hc g)
      (fun v hv => absurd (mem_univ _) hv) (fun x _ v c h => h) (fun p _ v c => hs g' p v c)
      (fun p _ v c => hs g p v c) fun v hv _ => ?_).imp fun C hC => ⟨hC.1, ?_⟩
    · refine sum_inner_self_pos g p₀ fun h0 => hv ?_
      rw [← e.continuousLinearMapAt_symmL (R := ℝ)
        (FiberBundle.mem_baseSet_trivializationAt' p₀) v]
      exact (congrArg _ h0).trans (map_zero _)
    · filter_upwards [hC.2, hbase] with p hp hpe v
      obtain ⟨u, rfl⟩ := exists_tupleVector_eq hpe v
      exact hp u (mem_univ _)
  choose C hC0 hC using hloc
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover _ fun p _ => hC p
  have hsum : 0 ≤ ∑ p ∈ t, C p := Finset.sum_nonneg fun p _ => (hC0 p).le
  refine ⟨∑ p ∈ t, C p + 1, by linarith, fun p v => ?_⟩
  obtain ⟨i, hi, hp⟩ := mem_iUnion₂.1 (ht (mem_univ p))
  have h0 : 0 ≤ ∑ k, g.inner (p k) (v k) (v k) := by
    by_cases hv : v = 0
    · subst hv
      exact (Finset.sum_eq_zero fun k _ => map_zero (g.inner (p k) (0 : ℂ))).ge
    · exact (sum_inner_self_pos g p hv).le
  exact (hp v).trans (mul_le_mul_of_nonneg_right
    ((Finset.single_le_sum (fun j _ => (hC0 j).le) hi).trans (le_add_of_nonneg_right zero_le_one))
    h0)

end Comparison

variable {g g' : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}

omit [Nonempty S] in
/-- The metrics between two Hermitian metrics are Hermitian. -/
theorem isInvariantI_segmentMetric (hg : IsInvariantI g) (hg' : IsInvariantI g')
    (u : Icc (0 : ℝ) 1) : IsInvariantI (segmentMetric g g' u) := fun p v w =>
  congrArg₂ (fun a b : ℝ => (1 - (u : ℝ)) * a + u * b) (hg p v w) (hg' p v w)

omit [Nonempty S] in
/-- The values on tuples of the metrics between two metrics. -/
theorem sum_segmentMetric_inner (u : Icc (0 : ℝ) 1) (p : Fin d → S) (v w : Fin d → ℂ) :
    ∑ k, (segmentMetric g g' u).inner (p k) (v k) (w k) =
      (1 - (u : ℝ)) * ∑ k, g.inner (p k) (v k) (w k) + u * ∑ k, g'.inner (p k) (v k) (w k) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => segmentMetric_inner g g' u (p k) (v k) (w k)

omit [Nonempty S] in
/-- Squares of tangent vectors are not negative. -/
theorem sum_inner_self_nonneg (g : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun p : S => TangentSpace 𝓘(ℝ, ℂ) p) (p : Fin d → S) (v : Fin d → ℂ) :
    0 ≤ ∑ k, g.inner (p k) (v k) (v k) := by
  by_cases hv : v = 0
  · subst hv
    exact (Finset.sum_eq_zero fun k _ => map_zero (g.inner (p k) (0 : ℂ))).ge
  · exact (sum_inner_self_pos g p hv).le

omit [Nonempty S] in
/-- The area of the components of two vectors is at most half the sum of their squares. -/
theorem two_mul_abs_sum_inner_le (hg : IsInvariantI g) (p : Fin d → S) (v w : Fin d → ℂ) :
    2 * |∑ k, g.inner (p k) (Complex.I * v k) (w k)| ≤
      ∑ k, (g.inner (p k) (v k) (v k) + g.inner (p k) (w k) (w k)) := by
  have hexp : ∀ (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (a b : ℂ), (∀ a b, B a b = B b a) →
      B (a + b) (a + b) = B a a + B b b + 2 * B a b ∧
        B (a - b) (a - b) = B a a + B b b - 2 * B a b := fun B a b hs => by
    simp only [map_add, map_sub, add_apply, sub_apply, hs b a]
    constructor <;> ring
  have h1 := sum_inner_self_nonneg g p fun k => Complex.I * v k + w k
  have h2 := sum_inner_self_nonneg g p fun k => Complex.I * v k - w k
  have e1 : ∀ k, g.inner (p k) (Complex.I * v k + w k) (Complex.I * v k + w k) =
      g.inner (p k) (v k) (v k) + g.inner (p k) (w k) (w k) +
        2 * g.inner (p k) (Complex.I * v k) (w k) := fun k =>
    (hexp (g.inner (p k)) _ _ (g.symm (p k))).1.trans (by rw [← hg (p k) (v k) (v k)]; rfl)
  have e2 : ∀ k, g.inner (p k) (Complex.I * v k - w k) (Complex.I * v k - w k) =
      g.inner (p k) (v k) (v k) + g.inner (p k) (w k) (w k) -
        2 * g.inner (p k) (Complex.I * v k) (w k) := fun k =>
    (hexp (g.inner (p k)) _ _ (g.symm (p k))).2.trans (by rw [← hg (p k) (v k) (v k)]; rfl)
  simp only [e1, e2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h1 h2
  rw [Finset.sum_add_distrib]
  rcases abs_cases (∑ k, g.inner (p k) (Complex.I * v k) (w k)) with h | h <;> rw [h.1] <;> linarith

/-- **Taming is convex**: a path that is nearly symmetric for two metrics is so for the metrics
between them. -/
theorem isNearlySymmetricPathFor_segment
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (h : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J)
    (h' : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g' J) (u : Icc (0 : ℝ) 1) :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk V (segmentMetric g g' u) J := by
  refine ⟨h.1, h.2.1, fun s hs p hp v w hv hw => ?_⟩
  have h1 := h.2.2 s hs p hp v w hv hw
  have h2 := h'.2.2 s hs p hp v w hv hw
  refine lt_of_lt_of_eq ?_ (sum_segmentMetric_inner u p (fun k => Complex.I * v k) w).symm
  rcases u.2.2.lt_or_eq with hu | hu
  · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) h1) (mul_nonneg u.2.1 h2.le)
  · rw [hu]
    simpa using h2

/-- **Taming is open in the metric.**  Structures over a compact set of parameters that are nearly
symmetric for one metric between `g` and `g'` are nearly symmetric for the metrics near it. -/
theorem eventually_forall_isNearlySymmetricPathFor_segment [CompactSpace S] (hV : IsOpen V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
    (hg : IsInvariantI g) (hg' : IsInvariantI g') {Λ : Type*} [TopologicalSpace Λ] {K : Set Λ}
    (hK : IsCompact K) {J : Λ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hJc : ContinuousOn (fun a : Λ × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
      (⟨a.2.1, J a.1 a.2.1 a.2.2⟩ :
        TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))) (K ×ˢ univ))
    {u₀ : Icc (0 : ℝ) 1} (h : ∀ l ∈ K,
      IsNearlySymmetricPathFor SymmetricProductSpace.mk V (segmentMetric g g' u₀) fun _ => J l) :
    ∀ᶠ u in 𝓝 u₀, ∀ l ∈ K,
      IsNearlySymmetricPathFor SymmetricProductSpace.mk V (segmentMetric g g' u) fun _ => J l := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨C, hC, hCle⟩ := exists_forall_sum_sq_le_taming_of_isCompact (segmentMetric g g' u₀) hV
    hdiag (isInvariantI_segmentMetric hg hg' u₀) hK hJc (fun l hl => (h l hl).2.1 0 h01)
    fun l hl => (h l hl).2.2 0 h01
  obtain ⟨M, hM, hMle⟩ := exists_forall_sum_inner_le (d := d) (segmentMetric g g' u₀) g
  obtain ⟨M', hM', hMle'⟩ := exists_forall_sum_inner_le (d := d) (segmentMetric g g' u₀) g'
  have hev : ∀ᶠ u : Icc (0 : ℝ) 1 in 𝓝 u₀, |(u : ℝ) - u₀| * ((M + M') * C) < 2 := by
    have hcont : Continuous fun u : Icc (0 : ℝ) 1 => |(u : ℝ) - u₀| * ((M + M') * C) := by fun_prop
    exact hcont.continuousAt.eventually_lt continuousAt_const (by simp)
  filter_upwards [hev] with u hu l hl
  refine ⟨(h l hl).1, (h l hl).2.1, fun s _ p hp v w hv hw => ?_⟩
  have hpos := (h l hl).2.2 0 h01 p hp v w hv hw
  have hinj : Injective p := not_not.1 fun hi => hp (hdiag ⟨p, hi, rfl⟩)
  have hsq := (hCle l hl p hinj v w hw).2
  have h1 := two_mul_abs_sum_inner_le hg p v w
  have h2 := two_mul_abs_sum_inner_le hg' p v w
  rw [Finset.sum_add_distrib] at h1 h2 hsq
  set A := ∑ k, (segmentMetric g g' u₀).inner (p k) (Complex.I * v k) (w k)
  set a := ∑ k, g.inner (p k) (Complex.I * v k) (w k)
  set a' := ∑ k, g'.inner (p k) (Complex.I * v k) (w k)
  have hA : A = (1 - (u₀ : ℝ)) * a + u₀ * a' :=
    sum_segmentMetric_inner u₀ p (fun k => Complex.I * v k) w
  have hgoal : ∑ k, (segmentMetric g g' u).inner (p k) (Complex.I * v k) (w k) =
      A + ((u : ℝ) - u₀) * (a' - a) := by
    refine (sum_segmentMetric_inner u p (fun k => Complex.I * v k) w).trans ?_
    rw [hA]
    ring
  have hdiff : 2 * |a' - a| ≤ (M + M') * C * A := by
    have hreal : ∀ X Y P Q P' Q' : ℝ, P ≤ M * X → Q ≤ M * Y → P' ≤ M' * X → Q' ≤ M' * Y →
        X + Y ≤ C * A → 2 * |a| ≤ P + Q → 2 * |a'| ≤ P' + Q' →
        2 * |a' - a| ≤ (M + M') * C * A := fun X Y P Q P' Q' hP hQ hP' hQ' hXY ha ha' => by
      have := mul_le_mul_of_nonneg_left hXY (add_pos hM hM').le
      linarith [abs_sub a' a]
    exact hreal _ _ _ _ _ _ (hMle p v) (hMle p w) (hMle' p v) (hMle' p w) hsq h1 h2
  rw [hgoal]
  have hlow : -(|(u : ℝ) - u₀| * |a' - a|) ≤ ((u : ℝ) - u₀) * (a' - a) := by
    rw [← abs_mul]
    exact neg_abs_le _
  have hfin : 2 * (|(u : ℝ) - u₀| * |a' - a|) < 2 * A := by
    calc 2 * (|(u : ℝ) - u₀| * |a' - a|) = |(u : ℝ) - u₀| * (2 * |a' - a|) := by ring
      _ ≤ |(u : ℝ) - u₀| * ((M + M') * C * A) := mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
      _ = |(u : ℝ) - u₀| * ((M + M') * C) * A := by ring
      _ < 2 * A := mul_lt_mul_of_pos_right hu hpos
  linarith

end FurtherProofs.FloerNaturality
