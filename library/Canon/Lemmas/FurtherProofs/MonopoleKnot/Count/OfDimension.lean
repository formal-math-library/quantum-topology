/-
Fields with given limits and a given dimension.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Breaks
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.Regular

/-!
# Fields with given limits

The limits of a field on a four-manifold with ends do not change under gauge transformations, and
not if a bounded square-integrable pair is added.  So the monopoles with given limits and a given
dimension are a union of gauge classes.

## Main results

* `FurtherProofs.MonopoleKnot.IsGaugeEquivalent.mem_withLimits`: gauge transforms.
* `FurtherProofs.MonopoleKnot.add_mem_withLimits`: sums.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.isInvariant_ofDimension`: monopoles with given
  limits and a given dimension.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {κ : Type*}

/-- Gauge transforms of smooth pairs are smooth. -/
theorem IsGaugeEquivalent.isSmooth {u v : M → PairSpace} (h : IsGaugeEquivalent T u v)
    (hu : S.pairs.IsSmooth u) : S.pairs.IsSmooth v := by
  obtain ⟨g, hg, h1, rfl⟩ := h
  obtain ⟨h2, h3⟩ := MetricBundle.isSmooth_prod.1 hu
  exact MetricBundle.isSmooth_prod.2 ⟨h2.sub (isSmooth_gaugeForm hg h1),
    S.isParallelPairing_phase.isSmooth (MetricBundle.isSmooth_trivial.2 hg) h3⟩

/-- The terms of a family have no part in the direction of the functions. -/
theorem SpincBundle.Family.term_fst_zero (P : S.Family Λ) (l : Λ) (v : M → PairSpace) (x : M) :
    (P.term l v x).fst 0 = 0 := by
  have h1 (N : S.Neck) (β : ℝ → ℝ) : (N.term β v x).fst 0 = 0 := by
    rw [Neck.term]
    split_ifs
    exacts [mul_zero _, rfl]
  let f : PairSpace →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 4 => ℝ) 0 ∘L WithLp.fstL 2 ℝ _ _
  show f (P.term l v x) = 0
  rw [Family.term, map_add, map_sum]
  refine (congrArg₂ (· + ·) (P.isForm l x).1 (Finset.sum_eq_zero fun m _ => ?_)).trans (add_zero 0)
  exact (map_smul f _ _).trans ((congrArg _ (h1 (P.neckTerm m).toNeck _)).trans (smul_zero _))

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

section Limits

variable {e : κ → S.End} {a : ∀ k, (e k).datum.CriticalClass} {u v w : M → PairSpace}

/-- Gauge transformations do not change limits. -/
theorem IsGaugeEquivalent.mem_withLimits (h : IsGaugeEquivalent T u v) (hu : u ∈ withLimits e a) :
    v ∈ withLimits e a := by
  obtain ⟨v₀, w, R, hv₀, hw, h1⟩ := hu
  have h2 := equivalence_isGaugeEquivalent T
  exact ⟨v₀, w, R, hv₀, h2.trans (h2.symm h) hw, h1⟩

/-- Bounded square-integrable pairs do not change limits. -/
theorem add_mem_withLimits (h : u ∈ withLimits e a) (hu : S.pairs.IsSmooth u)
    (hw : S.pairs.IsSmooth w) (hw2 : MemLp w 2 T.volume) (hb : ∃ C, ∀ x, ‖w x‖ ≤ C) :
    u + w ∈ withLimits e a := by
  obtain ⟨v₀, _, R, hv₀, ⟨g, hg, h1, rfl⟩, hn, h2⟩ := h
  have h3 (x : M) : ‖gauge T g (u + w) x - gauge T g u x‖ = ‖w x‖ := by
    have h4 : gauge T g (u + w) x - gauge T g u x = turnPair (g x) (w x) := by
      refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
      · show (u x).fst + (w x).fst - gaugeForm T g x - ((u x).fst - gaugeForm T g x) = (w x).fst
        abel
      · show phase (g x) ((u x).snd + (w x).snd) - phase (g x) (u x).snd = phase (g x) (w x).snd
        rw [map_add, add_sub_cancel_left]
    rw [h4]
    exact norm_turnPair_apply ⟨g x, mem_sphere_zero_iff_norm.2 (h1 x)⟩ (w x)
  have h4 {v : M → PairSpace} (hv : S.pairs.IsSmooth v) : StronglyMeasurable (gauge T g v) :=
    (IsGaugeEquivalent.isSmooth ⟨g, hg, h1, rfl⟩ hv).stronglyMeasurable
  have h5 : T.IsNear (gauge T g (u + w)) (gauge T g u) :=
    ⟨hw2.of_le ((h4 (hu.add hw)).sub (h4 hu)).aestronglyMeasurable (ae_of_all _ fun x => (h3 x).le),
      hb.imp fun C hC x => (h3 x).trans_le (hC x)⟩
  exact ⟨v₀, _, R, hv₀, ⟨g, hg, h1, rfl⟩, h5.trans hn, h2⟩

end Limits

variable [BoundarylessManifold I M] [T2Space M] {Φ Ψ : Type*} [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] [NormedAddCommGroup Ψ] [NormedSpace ℝ Ψ] {P : S.Family Λ}
  {c : Λ → (M → PairSpace) → Φ} {b : Λ → (M → PairSpace) → Ψ} {N : κ → SliceDatum} {ε : κ → ℝ}

/-- **Gauge transformations** do not change limits, dimensions and the values of conditions. -/
theorem SpincBundle.Ends.isInvariant_ofDimension_of_condition (W : S.Ends N ε)
    (hc : S.theory.IsCondition c) (hb : S.theory.IsCondition b) (x : ∀ k, (N k).CriticalClass)
    (d : ℤ) (O : Set Ψ) :
    (P.problem c).IsInvariant {z | z ∈ W.ofDimension (P.problem c) x d ∧ b z.1 z.2 ∈ O} where
  mem_solutions {z v} hz hv h := by
    have hP := P.isGaugeInvariant_problem hc
    have h1 := (hP.isInvariant (K := univ) fun _ _ _ _ => trivial).mem_solutions
      ⟨hz.1, trivial⟩ hv h
    exact ⟨h1.1, ⟨h.mem_withLimits hz.2.1.1, hP.hasDimension hz.1.isField hv h hz.2.1.2⟩,
      (congrArg (· ∈ O) (hb.eq_of_isGaugeEquivalent z.1 hz.1.isField h)).mp hz.2.2⟩

/-- **Gauge transformations** do not change limits and dimensions. -/
theorem SpincBundle.Ends.isInvariant_ofDimension (W : S.Ends N ε) (hc : S.theory.IsCondition c)
    (x : ∀ k, (N k).CriticalClass) (d : ℤ) (O : Set Λ) :
    (P.problem c).IsInvariant {z | z ∈ W.ofDimension (P.problem c) x d ∧ z.1 ∈ O} :=
  W.isInvariant_ofDimension_of_condition hc (S.theory.isCondition_of_contDiff contDiff_id) x d O

end FurtherProofs.MonopoleKnot
