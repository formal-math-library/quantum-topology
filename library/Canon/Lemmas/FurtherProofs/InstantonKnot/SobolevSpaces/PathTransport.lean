/-
Transport of framings along orientation operators whose times vary.
-/
import Canon.Lemmas.InstantonFloer.TransportCompose
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.Framings

/-!
# Transport along short paths of orientation operators

The terms of an orientation operator depend on two times.  When the times vary continuously the
operators on the weighted Sobolev spaces transport framings.  Borders of smooth sections with compact
support serve for all small weights, so the sign does not depend on the weight.

## Main result

* `FurtherProofs.InstantonKnot.Official.IsSlidingFamily.exists_isTransportSign`: the sign of the
  transport.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold MeasureTheory UniformSpace InstantonWeb
open InstantonFloer.Admissible
open SingularInstanton (Border relSign)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

/-- Sets which are neighbourhoods of the points of the unit interval contain the parts of a fine
subdivision. -/
private theorem exists_subdivision {X : Type*} {F : X → Set ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∃ x, F x ∈ 𝓝[Icc 0 1] t) :
    ∃ (N : ℕ) (r : Fin (N + 2) → ℝ) (x : Fin (N + 1) → X), r 0 = 0 ∧ r (Fin.last (N + 1)) = 1 ∧
      StrictMono r ∧ ∀ i, Icc (r i.castSucc) (r i.succ) ⊆ F (x i) := by
  choose x hx using fun t : Icc (0 : ℝ) 1 => h t t.2
  choose ε hε hball using fun t => Metric.mem_nhdsWithin_iff.1 (hx t)
  obtain ⟨δ, hδ, hcov⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (c := fun t : Icc (0 : ℝ) 1 => Metric.ball (t : ℝ) (ε t)) (fun _ => Metric.isOpen_ball)
    fun t ht => mem_iUnion.2 ⟨⟨t, ht⟩, Metric.mem_ball_self (hε _)⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  have h0 : (0 : ℝ) < N + 1 := by positivity
  have hr (i : Fin (N + 2)) : (i / (N + 1) : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one h0).2 (mod_cast Nat.le_of_lt_succ i.2)⟩
  choose y hy using fun i : Fin (N + 1) => hcov _ (hr i.castSucc)
  refine ⟨N, fun i => i / (N + 1), fun i => x (y i), by simp, by simp [h0.ne'],
    fun i j hij => div_lt_div_of_pos_right (mod_cast hij) h0, fun i t ht =>
      hball _ ⟨hy i ?_, (hr _).1.trans ht.1, ht.2.trans (hr _).2⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.1)]
  refine (sub_le_sub_right ht.2 _).trans_lt ?_
  simpa [← sub_div] using hN

namespace Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {P : BifoldBundle A} [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M] [T2Space M] [Nonempty M]

/-- The manifold carries the Borel sets. -/
private local instance : MeasurableSpace M := borel M

/-- The manifold carries the Borel sets. -/
private local instance : BorelSpace M := ⟨rfl⟩

variable {g : BifoldMetric A} {ho : A.IsOriented} {hA : ∀ i, Convex ℝ (A.domain i)}
  {B : FrameOneForm A} {hB : P.IsConnection B}
  {K : C(EReal × EReal, Completion (SmoothPair (I := I) g ho hA hB) →L[ℝ]
    Completion (SmoothPair (I := I) g ho hA hB))}
  {D : EReal → EReal → FramePairPath A → FramePairPath A}

/-- **Transport along operators whose times vary** carries framings to each other by exactly one sign
for all small weights. -/
theorem IsSlidingFamily.exists_isTransportSign (h : IsSlidingFamily (I := I) g ho hA hB K D)
    {p q : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q)
    {b c : Border (FramePairPath A) (FramePairPath A)} (hb : IsFraming P (D (p 0) (q 0)) b)
    (hc : IsFraming P (D (p 1) (q 1)) c) : ∃ s : ℤ, IsUnit s ∧ ∀ s' : ℤ,
      IsTransportSign P (fun _ x => D (p x) (q x)) (fun _ => b) (fun _ => c) s' ↔ s' = s := by
  obtain ⟨δ, h1, h2⟩ := (h.eventually_realises.and h.eventually_isFraming_iff).exists
  have h3 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ∃ e, {x : ℝ | IsTestBorder P e ∧
      e.IsFraming (D (p x) (q x)) (weightedSections P) (weightedSections P) (testForms A)} ∈
        𝓝[Icc 0 1] t := by
    obtain ⟨e, he⟩ := h.exists_isFraming (p t) (q t)
    obtain ⟨he, he'⟩ := (h.isFraming_iff _ _).1 he
    refine ⟨e, ?_⟩
    filter_upwards [(sobolevRealisation (I := I) g ho hA hB δ).eventually_isFraming
      (Dp := fun x => InstantonFloer.Admissible.extend P δ (D (p x) (q x)))
      (fun x _ => (h1 _ _).2) (fun x _ => (h1 _ _).1)
      (continuous_slidingOperator _ _ _ hp hq).continuousOn ht ((h2 _ _ he).2 he')] with x hx
    exact ⟨he, (h2 _ _ he).1 hx⟩
  obtain ⟨N, r, e, r0, r1, hr, he⟩ := exists_subdivision h3
  have hm (i : Fin (N + 1)) : r i.castSucc ∈ Icc (r i.castSucc) (r i.succ) :=
    left_mem_Icc.2 (hr.monotone (Fin.castSucc_le_succ i))
  have h4 : IsTransportSign P (fun _ x => D (p x) (q x)) (fun _ => b) (fun _ => c)
      (relSign (D (p 0) (q 0)) (weightedSections P) (weightedSections P) (testForms A) b (e 0) *
        (∏ i : Fin N, relSign (D (p (r i.succ.castSucc)) (q (r i.succ.castSucc)))
          (weightedSections P) (weightedSections P) (testForms A) (e i.castSucc) (e i.succ)) *
        relSign (D (p 1) (q 1)) (weightedSections P) (weightedSections P) (testForms A)
          (e (Fin.last N)) c) := by
    filter_upwards [h.eventually_realises, h.eventually_isFraming_iff, h.eventually_relSign_eq]
      with δ h1 h2 h3
    have h5 (i : Fin (N + 1)) (t : ℝ) (ht : t ∈ Icc (r i.castSucc) (r i.succ)) :=
      (h2 (p t) (q t) (he i ht).1).2 (he i ht).2
    refine .of_forall fun _ => ⟨fun t _ => (sobolevRealisation (I := I) g ho hA hB δ).isLinearOn
      (h1 _ _).2, N, r, fun i => classBorder (e i), r0, r1, hr, h5, fun i =>
        (sobolevRealisation (I := I) g ho hA hB δ).continuousOn_solve
          (Dp := fun x => InstantonFloer.Admissible.extend P δ (D (p x) (q x)))
          (fun x _ => (h1 _ _).2) (fun x _ => (h1 _ _).1)
          (continuous_slidingOperator _ _ _ hp hq).continuousOn (h5 i), ?_⟩
    rw [h3 _ _ hb.1 (he 0 (hm 0)).1, h3 _ _ (he _ (hm _)).1 hc.1,
      Finset.prod_congr rfl fun i _ => h3 _ _ (he _ (hm _)).1 (he _ (hm _)).1]
  have h5 {s : ℤ} (h6 : IsTransportSign P (fun _ x => D (p x) (q x)) (fun _ => b) (fun _ => c) s) :
      IsUnit s := by
    obtain ⟨δ, h6, h7, hb, hc⟩ := (h6.and (h.eventually_realises.and (hb.2.and hc.2))).exists
    exact h6.exists.choose_spec.isUnit (T0 := sobolevSubmodule P δ 0)
      (fun t _ => (h7 _ _).2.isLinearMap) hb hc
  refine ⟨_, h5 h4, fun s' => ⟨fun h6 => ?_, fun h6 => h6 ▸ h4⟩⟩
  obtain ⟨δ, ⟨h7, h8⟩, h9⟩ := ((h6.and h4).and h.eventually_realises).exists
  obtain ⟨_, h7, h8⟩ := (h7.and h8).exists
  exact h7.unique (T0 := sobolevSubmodule P δ 0) (fun t _ => (h9 _ _).2.isLinearMap) h8
    (h5 h6).ne_zero (h5 h4).ne_zero

end Official

end FurtherProofs.InstantonKnot
