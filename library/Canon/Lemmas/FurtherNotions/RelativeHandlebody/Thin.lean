/-
Framed tangles have thin ribbons.
-/
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Standard
import Canon.Lemmas.Manifold.CurveCrossings

/-!
# Thin ribbons of framed tangles

The ribbon of a framed tangle consists of the segments along its framing vectors.  If the framing is
the blackboard framing near the ends, all sufficiently thin ribbons are embedded strips in the box.

## Main results

* `FurtherNotions.RelativeHandlebody.exists_isThin`: thin ribbons are embedded strips.
-/

open Set Filter
open scoped ContDiff Topology

namespace FurtherNotions.RelativeHandlebody

section Curves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {γ ν γ' ν' : ℝ → E} {t t' : ℝ}

/-- The strip along a framed curve is immersed near the curve. -/
theorem eventually_strip_immersed [FiniteDimensional ℝ E] (hγ : ContDiff ℝ ∞ γ)
    (hν : ContDiff ℝ ∞ ν) (h0 : deriv γ t ≠ 0) (h : ∀ x : ℝ, ν t ≠ x • deriv γ t) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (0, t), ∀ x : ℝ, deriv γ q.2 + q.1 • deriv ν q.2 ≠ x • ν q.2 := by
  have hγ' : Continuous (deriv γ) := hγ.continuous_deriv (by simp)
  have hν' : Continuous (deriv ν) := hν.continuous_deriv (by simp)
  have hc : Continuous fun q : ℝ × ℝ => ![ν q.2, deriv γ q.2 + q.1 • deriv ν q.2] := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact hν.continuous.comp continuous_snd
    · exact (hγ'.comp continuous_snd).add (continuous_fst.smul (hν'.comp continuous_snd))
  have hli : LinearIndependent ℝ ![ν t, deriv γ t + (0 : ℝ) • deriv ν t] := by
    rw [zero_smul, add_zero, LinearIndependent.pair_symm_iff, LinearIndependent.pair_iff' h0]
    exact fun x => (h x).symm
  filter_upwards [hc.continuousAt.eventually (isOpen_setOfPred_linearIndependent.mem_nhds hli)]
    with q hq x hx
  exact (LinearIndependent.pair_iff' (hq.ne_zero 0)).1 hq x hx.symm

/-- The strip along a framed curve is embedded near every point of the curve. -/
theorem exists_injOn_strip (hγ : ContDiff ℝ ∞ γ) (hν : ContDiff ℝ ∞ ν) (h0 : deriv γ t ≠ 0)
    (h : ∀ x : ℝ, ν t ≠ x • deriv γ t) :
    ∃ U ∈ 𝓝 (0, t), InjOn (fun q : ℝ × ℝ => γ q.2 + q.1 • ν q.2) U := by
  have key : ∀ {f : ℝ → E}, ContDiff ℝ ∞ f → HasStrictFDerivAt (fun q : ℝ × ℝ => f q.2)
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv f t)).comp (.snd ℝ ℝ ℝ)) (0, t) := fun hf =>
    (hf.contDiffAt.hasStrictDerivAt (by simp)).hasStrictFDerivAt.comp (f := Prod.snd) (0, t)
      hasStrictFDerivAt_snd
  have e1 : HasStrictFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (.fst ℝ ℝ ℝ) (0, t) := hasStrictFDerivAt_fst
  refine ((key hγ).add (e1.smul (key hν))).exists_nhds_injOn ?_
  rw [injective_iff_map_eq_zero]
  rintro ⟨x, y⟩ hxy
  have hli : LinearIndependent ℝ ![deriv γ t, ν t] :=
    (LinearIndependent.pair_iff' h0).2 fun x => (h x).symm
  have := LinearIndependent.pair_iff.1 hli y x (by simpa using hxy)
  rw [this.1, this.2]
  rfl

/-- The pieces of the strips along two framed curves near two parameters are disjoint, or the two
curves differ there by a shift of the parameter only, and together the pieces are embedded. -/
theorem eventually_strips_injective (hγ : ContDiff ℝ ∞ γ) (hν : ContDiff ℝ ∞ ν)
    (hγ' : Continuous γ') (hν' : Continuous ν') (h : γ t = γ' t' → deriv γ t ≠ 0 ∧
      (∀ x : ℝ, ν t ≠ x • deriv γ t) ∧ ∃ τ, t' = t + τ ∧ ∀ u, γ' (u + τ) = γ u ∧ ν' (u + τ) = ν u) :
    ∀ᶠ q : (ℝ × ℝ) × ℝ × ℝ in 𝓝 ((0, 0), t, t'),
      γ q.2.1 + q.1.1 • ν q.2.1 = γ' q.2.2 + q.1.2 • ν' q.2.2 →
        (γ q.2.1, ν q.2.1) = (γ' q.2.2, ν' q.2.2) ∧ q.1.1 = q.1.2 := by
  by_cases e : γ t = γ' t'
  · obtain ⟨h0, h1, τ, rfl, hτ⟩ := h e
    obtain ⟨U, hU, hUi⟩ := exists_injOn_strip hγ hν h0 h1
    have c1 : Continuous fun q : (ℝ × ℝ) × ℝ × ℝ => (q.1.1, q.2.1) := by fun_prop
    have c2 : Continuous fun q : (ℝ × ℝ) × ℝ × ℝ => (q.1.2, q.2.2 - τ) := by fun_prop
    filter_upwards [c1.continuousAt.eventually_mem hU,
      c2.continuousAt.eventually_mem (by simpa using hU)] with q hq hq' hqq
    have h2 := hτ (q.2.2 - τ)
    rw [sub_add_cancel] at h2
    rw [h2.1, h2.2] at hqq ⊢
    have h3 := Prod.mk.inj (hUi hq hq' hqq)
    exact ⟨by rw [h3.2], h3.1⟩
  · have c : Continuous fun q : (ℝ × ℝ) × ℝ × ℝ =>
        γ q.2.1 + q.1.1 • ν q.2.1 - (γ' q.2.2 + q.1.2 • ν' q.2.2) := by
      have := hγ.continuous
      have := hν.continuous
      fun_prop
    filter_upwards [c.continuousAt.eventually_ne (y := 0) (by simpa [sub_eq_zero] using e)]
      with q hq hqq
    exact absurd (sub_eq_zero.2 hqq) hq

end Curves

variable {a c : ℕ} {S : FramedTangleB a c}

/-- The components of a tangle, as curves. -/
def strand (S : FramedTangleB a c) : Fin a ⊕ Fin c → ℝ → ℝ × ℝ × ℝ :=
  Sum.elim S.arc S.circle

/-- The framing vectors along the components of a framed tangle. -/
def strandFrame (S : FramedTangleB a c) : Fin a ⊕ Fin c → ℝ → ℝ × ℝ × ℝ :=
  Sum.elim S.arcFrame S.circleFrame

/-- A function of period `1` at the fractional part of a number. -/
theorem apply_fract {α : Type*} {f : ℝ → α} (h : Function.Periodic f 1) (t : ℝ) :
    f (Int.fract t) = f t := by
  have := (h.int_mul ⌊t⌋).sub_eq t
  rwa [mul_one] at this

/-- The framing consists of the framing vectors at the parameters between `0` and `1`. -/
theorem mem_framing_iff {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} :
    q ∈ S.framing ↔ ∃ e, ∃ t ∈ Icc (0 : ℝ) 1, q = (strand S e t, strandFrame S e t) := by
  constructor
  · rintro (⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩)
    · exact ⟨.inl i, t, ht, rfl⟩
    · exact ⟨.inr j, Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩,
        Prod.ext (apply_fract (S.circle_periodic j) t).symm
          (apply_fract (S.circleFrame_periodic j) t).symm⟩
  · rintro ⟨i | j, t, ht, rfl⟩
    · exact Or.inl ⟨i, t, ht, rfl⟩
    · exact Or.inr ⟨j, t, rfl⟩

/-- Two components of a framed tangle meet only where they are one and the same component, and then
their parameters differ by a period. -/
theorem strand_eq {e e' : Fin a ⊕ Fin c} {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ht' : t' ∈ Icc (0 : ℝ) 1) (h : strand S e t = strand S e' t') :
    deriv (strand S e) t ≠ 0 ∧ (∀ x : ℝ, strandFrame S e t ≠ x • deriv (strand S e) t) ∧
      ∃ τ, t' = t + τ ∧ ∀ u, strand S e' (u + τ) = strand S e u ∧
        strandFrame S e' (u + τ) = strandFrame S e u := by
  obtain i | j := e <;> obtain i' | j' := e'
  · obtain ⟨rfl, rfl⟩ := S.arc_injective i i' t ht t' ht' h
    exact ⟨S.arc_deriv_ne_zero i t ht, S.arcFrame_not_tangent i t ht, 0, by simp, by simp⟩
  · exact absurd h (S.arc_ne_circle i j' t ht t')
  · exact absurd h.symm (S.arc_ne_circle i' j t' ht' t)
  · have h1 : S.circle j (Int.fract t) = S.circle j' (Int.fract t') := by
      rw [apply_fract (S.circle_periodic j), apply_fract (S.circle_periodic j')]
      exact h
    obtain ⟨rfl, h2⟩ := S.circle_injective j j' _ ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ _
      ⟨Int.fract_nonneg t', Int.fract_lt_one t'⟩ h1
    obtain ⟨n, hn⟩ := Int.fract_eq_fract.1 h2.symm
    have h3 := (S.circle_periodic j).int_mul n
    have h4 := (S.circleFrame_periodic j).int_mul n
    rw [mul_one] at h3 h4
    exact ⟨S.circle_deriv_ne_zero j t, S.circleFrame_not_tangent j t, n, by linarith,
      fun u => ⟨h3 u, h4 u⟩⟩

/-- The components of a framed tangle are smooth curves. -/
theorem contDiff_strand (e : Fin a ⊕ Fin c) : ContDiff ℝ ∞ (strand S e) := by
  obtain i | j := e
  exacts [S.arc_contDiff i, S.circle_contDiff j]

/-- The framing vectors along a component are smooth. -/
theorem contDiff_strandFrame (e : Fin a ⊕ Fin c) : ContDiff ℝ ∞ (strandFrame S e) := by
  obtain i | j := e
  exacts [S.arcFrame_contDiff i, S.circleFrame_contDiff j]

/-- A point of a component is an end point of the tangle or lies in the open box. -/
theorem strand_mem_openBox (e : Fin a ⊕ Fin c) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    strand S e t ∈ TangleB.openBox S.width S.height ∨
      (∃ i, e = .inl i) ∧ (t = 0 ∨ t = 1) ∧ strand S e t ∈ TangleB.endLines S.width S.height := by
  obtain i | j := e
  · rcases eq_or_lt_of_le ht.1 with rfl | h0
    · exact Or.inr ⟨⟨i, rfl⟩, Or.inl rfl, S.arc_zero_mem i⟩
    rcases eq_or_lt_of_le ht.2 with rfl | h1
    · exact Or.inr ⟨⟨i, rfl⟩, Or.inr rfl, S.arc_one_mem i⟩
    exact Or.inl (S.arc_mem_openBox i t ⟨h0, h1⟩)
  · exact Or.inl (S.circle_mem_openBox j t)

/-- The strip along a framed tangle stays in the box near the tangle. -/
theorem eventually_strip_mem_box (hS : S.HasBlackboardEnds) (e : Fin a ⊕ Fin c) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, t), q.2 ∈ Icc (0 : ℝ) 1 →
      (strand S e q.2 + q.1 • strandFrame S e q.2) ∈
        {p : ℝ × ℝ × ℝ | 0 < p.1 ∧ p.1 < S.width ∧ |p.2.1| < 1 ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ S.height} := by
  have hc : Continuous fun q : ℝ × ℝ => strand S e q.2 + q.1 • strandFrame S e q.2 := by
    have := (contDiff_strand (S := S) e).continuous
    have := (contDiff_strandFrame (S := S) e).continuous
    fun_prop
  have hO : IsOpen {p : ℝ × ℝ × ℝ | 0 < p.1 ∧ p.1 < S.width ∧ |p.2.1| < 1} :=
    (isOpen_lt continuous_const continuous_fst).and ((isOpen_lt continuous_fst continuous_const).and
      (isOpen_lt continuous_snd.fst.abs continuous_const))
  have hO' : IsOpen {p : ℝ × ℝ × ℝ | 0 < p.2.2 ∧ p.2.2 < S.height} :=
    (isOpen_lt continuous_const continuous_snd.snd).and
      (isOpen_lt continuous_snd.snd continuous_const)
  rcases strand_mem_openBox e ht with ⟨h1, h2, h3, h4, h5⟩ | ⟨⟨i, rfl⟩, ht', h1, h2, h3, -⟩
  · filter_upwards [hc.continuousAt.eventually_mem
        (hO.mem_nhds (by simpa [abs_lt] using ⟨h1, h2, h3, h4⟩)),
      hc.continuousAt.eventually_mem (hO'.mem_nhds (by simpa using h5))] with q h h' _
    exact ⟨h.1, h.2.1, h.2.2, h'.1.le, h'.2.le⟩
  · obtain ⟨ε, hε, hb⟩ := hS i
    filter_upwards [continuousAt_snd.eventually_mem (Metric.ball_mem_nhds t hε),
      hc.continuousAt.eventually_mem (hO.mem_nhds (by simpa [h3] using ⟨h1, h2⟩))]
      with q hq h hq'
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hq
    have e1 : strandFrame S (.inl i) q.2 = (0, -1, 0) := hb _ <| by
      rcases ht' with rfl | rfl
      · exact Or.inl ⟨hq'.1, by linarith⟩
      · exact Or.inr ⟨by linarith, hq'.2⟩
    have e2 : (strand S (.inl i) q.2 + q.1 • strandFrame S (.inl i) q.2).2.2 =
        (strand S (.inl i) q.2).2.2 := by
      simp [e1]
    refine ⟨h.1, h.2.1, h.2.2, ?_⟩
    rw [e2]
    rcases strand_mem_openBox (S := S) (.inl i) hq' with h | ⟨-, -, h⟩
    · exact ⟨h.2.2.2.2.1.le, h.2.2.2.2.2.le⟩
    · rcases h.2.2.2 with h | h <;> rw [h]
      exacts [⟨le_rfl, S.height_pos.le⟩, ⟨S.height_pos.le, le_rfl⟩]

/-- **Thin ribbons of framed tangles are embedded strips** in the box, if the framing is the
blackboard framing near the ends. -/
theorem exists_isThin (hS : S.HasBlackboardEnds) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → IsThin ε S := by
  have h1 : ∀ᶠ r : ℝ in 𝓝 0, ∀ e, ∀ t ∈ Icc (0 : ℝ) 1,
      (∀ x : ℝ, deriv (strand S e) t + r • deriv (strandFrame S e) t ≠ x • strandFrame S e t) ∧
      (strand S e t + r • strandFrame S e t) ∈ {p : ℝ × ℝ × ℝ |
        0 < p.1 ∧ p.1 < S.width ∧ |p.2.1| < 1 ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ S.height} := by
    refine eventually_all.2 fun e => ?_
    have key : ∀ᶠ r : ℝ in 𝓝 0, ∀ t ∈ Icc (0 : ℝ) 1, t ∈ Icc (0 : ℝ) 1 →
        (∀ x : ℝ, deriv (strand S e) t + r • deriv (strandFrame S e) t ≠ x • strandFrame S e t) ∧
        (strand S e t + r • strandFrame S e t) ∈ {p : ℝ × ℝ × ℝ |
          0 < p.1 ∧ p.1 < S.width ∧ |p.2.1| < 1 ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ S.height} := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
      obtain ⟨h0, h1, -⟩ := strand_eq (S := S) (e := e) ht ht rfl
      filter_upwards [eventually_strip_immersed (contDiff_strand e) (contDiff_strandFrame e) h0 h1,
        eventually_strip_mem_box hS e ht] with q hq hq' hqt
      exact ⟨hq, hq' hqt⟩
    exact key.mono fun r hr t ht => hr t ht ht
  have h2 : ∀ᶠ r : ℝ × ℝ in 𝓝 (0, 0), ∀ e e', ∀ t ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      strand S e t.1 + r.1 • strandFrame S e t.1 = strand S e' t.2 + r.2 • strandFrame S e' t.2 →
        (strand S e t.1, strandFrame S e t.1) = (strand S e' t.2, strandFrame S e' t.2) ∧
          r.1 = r.2 := by
    refine eventually_all.2 fun e => eventually_all.2 fun e' => ?_
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun t ht => ?_
    exact eventually_strips_injective (contDiff_strand e) (contDiff_strandFrame e)
      (contDiff_strand e').continuous (contDiff_strandFrame e').continuous
      fun h => strand_eq ht.1 ht.2 h
  rw [nhds_prod_eq] at h2
  obtain ⟨V, hV, hV2⟩ := eventually_prod_self_iff'.1 h2
  obtain ⟨ε₀, hε₀, hε₀V⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem hV h1)
  refine ⟨ε₀, hε₀, fun ε hε hεε₀ => ?_⟩
  have hr : ∀ {r : ℝ}, |r| ≤ ε → r ∈ V ∩ _ := fun {r} hr =>
    hε₀V (by simpa using hr.trans hεε₀)
  exact {
    pos := hε
    mem_box := by
      rintro p ⟨q, hq, r, hr', hp⟩
      obtain ⟨e, t, ht, rfl⟩ := mem_framing_iff.1 hq
      have := ((hr hr').2 e t ht).2
      rw [← hp] at this
      exact this
    injective := by
      intro q hq q' hq' r r' h h' hqq
      obtain ⟨e, t, ht, rfl⟩ := mem_framing_iff.1 hq
      obtain ⟨e', t', ht', rfl⟩ := mem_framing_iff.1 hq'
      exact hV2 r (hr h).1 r' (hr h').1 e e' (t, t') ⟨ht, ht'⟩ hqq
    arc_immersed := fun i t ht r h => ((hr h).2 (.inl i) t ht).1
    circle_immersed := by
      intro j t r h x
      have key : ∀ {f : ℝ → ℝ × ℝ × ℝ}, Function.Periodic f 1 → Function.Periodic (deriv f) 1 :=
        fun hf t => by rw [← deriv_comp_add_const, funext hf]
      have := ((hr h).2 (.inr j) (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩).1 x
      simp only [strand, strandFrame, Sum.elim_inr] at this
      rwa [apply_fract (key (S.circle_periodic j)), apply_fract (key (S.circleFrame_periodic j)),
        apply_fract (S.circleFrame_periodic j)] at this }

end FurtherNotions.RelativeHandlebody
