/-
Composites with longer and longer necks, over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Matrix
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.ModelEnds
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.StretchedFamilies

/-!
# Composites with longer and longer necks over orbifolds

A bordism is cut into two parts, and on both of them a metric and a perturbation are given which
are products far out on the ends.  The composite has metrics and perturbations with longer and
longer necks which are the given ones on the parts.

## Main results

* `FurtherProofs.Orbifold.Bordism.IsComposite.exists_isStretching`: **longer and longer necks**.
-/

open scoped Manifold
open Set Filter Manifold

noncomputable section

namespace FurtherProofs.Orbifold

namespace Bordism

open SliceType

variable {𝒮 : Type*} [SliceType 𝒮]

/-- The terms on the ends may begin earlier than they do. -/
private theorem isSlicedAfter_mono {ι κ : Type} {N : ι → 𝒮} {N' : κ → 𝒮} {X : Bordism N N'}
    {m : X.Model} {P : Family m.bundle Unit} {R R' : ℝ}
    (h : P.IsSlicedAfter m.ends 0 R) (hR : R' ≤ R) : P.IsSlicedAfter m.ends 0 R' := fun l => by
  obtain ⟨η, Ω, t, N', J', h1, h2⟩ := h l
  exact ⟨η, Ω, t, N', J', ⟨h1.toIsProductSystem, h1.eq_one,
    fun hx hx' => h1.mem hx (hx'.trans_le hR), h1.exists_eq⟩, h2⟩

variable {ι₁ ι₂ κ₁ κ₂ η η' : Type} {N₁ : ι₁ → 𝒮} {N₂ : ι₂ → 𝒮} {N₁' : κ₁ → 𝒮} {N₂' : κ₂ → 𝒮}
  {K : η → 𝒮} {K' : η' → 𝒮}
  {X : Bordism (Sum.elim N₁ N₂) (Sum.elim N₁' N₂')} {L : Bordism (Sum.elim N₁ K') (Sum.elim N₁' K)}
  {R : Bordism (Sum.elim N₂ K) (Sum.elim N₂' K')}

/-- The metric with a long neck is that of the composite, if this is so on the parts. -/
private theorem metric_eq_one {m : X.Model} {m₁ : L.Model} {m₂ : R.Model} {s : L.Space → ℝ}
    {s' : R.Space → ℝ} {r : ℝ} {Y : LongNeck m₁.frame s m₂.frame s' m.frame r}
    {Q : Family m.bundle (Unit × Unit)} {P' : Family m₁.bundle Unit} {P'' : Family m₂.bundle Unit}
    (h : Y.IsGluedProblem (Q.problem fun _ _ => (0 : Unit × Unit))
      (P'.problem fun _ _ => (0 : Unit)) (P''.problem fun _ _ => (0 : Unit)))
    (h' : P'.metric () = 1) (h'' : P''.metric () = 1) : Q.metric ((), ()) = 1 := by
  have h1 : (Q.metric ((), ())).toFun = (1 : m.frame.Stretch).toFun := by
    funext y
    by_cases hy : Y.time y < r
    · obtain ⟨x, hx, rfl⟩ := Y.left.image_source_eq_target.superset
        (Y.isNeckHalf_left.target_eq.superset hy)
      refine (h.left.metric_eq ((), ()) (Y.isNeckHalf_left.source_eq.subset hx)).trans ?_
      exact congrFun (congrArg MetricFrame.Stretch.toFun h') x
    · obtain ⟨x, hx, rfl⟩ := Y.right.image_source_eq_target.superset
        (Y.isNeckHalf_right.target_eq.superset (show -Y.time y < r by linarith [Y.pos]))
      refine (h.right.metric_eq ((), ()) (Y.isNeckHalf_right.source_eq.subset hx)).trans ?_
      exact congrFun (congrArg MetricFrame.Stretch.toFun h'') x
  generalize Q.metric ((), ()) = G at h1
  cases G
  cases h1
  rfl

/-- **Longer and longer necks** on a composite: the metrics and the perturbations are the given ones
on the parts.  The halves of the necks lie along the parts. -/
theorem IsComposite.exists_isStretching [Finite ι₁] [Finite ι₂] [Finite κ₁] [Finite κ₂] [Finite η]
    [IsEmpty η'] [∀ k, ConnectedSpace (datum (K k)).Slice] [Nonempty L.Space] [Nonempty R.Space]
    {left right c c'}
    (h : X.IsComposite L R left right c c') {m₁ : L.Model} {m₂ : R.Model}
    {P' : Family m₁.bundle Unit} {P'' : Family m₂.bundle Unit} (hP' : P'.IsCylindrical m₁.ends)
    (hP'' : P''.IsCylindrical m₂.ends) (h1' : P'.metric () = 1) (h1'' : P''.metric () = 1)
    {R' R'' : ℝ} (hR' : 0 < R') (hR'' : 0 < R'') (hs₁ : P'.IsSlicedAfter m₁.ends 0 R')
    (hs₂ : P''.IsSlicedAfter m₂.ends 0 R'') :
    ∃ (a : ℝ) (ha : 0 ≤ a) (s : L.Space → ℝ) (s' : R.Space → ℝ) (ρ : ℕ → ℝ) (m : ℕ → X.Model)
      (Y : ∀ n, LongNeck m₁.frame s m₂.frame s' (m n).frame (ρ n))
      (Q : ∀ n, Family (m n).bundle (Unit × Unit)),
      LongNeck.IsStretching atTop Y (m₁.leftEnds.late ha) (m₂.rightEnds.late ha)
        (fun n => (m n).outerEnds.late ha) P' P'' Q (fun _ _ => ()) (fun _ _ => ())
          (fun _ _ _ => ((), ())) ∧
      (∀ n, (Q n).metric ((), ()) = 1 ∧ (Q n).IsCylindrical ((m n).outerEnds.late ha) ∧
        ∃ r > 0, (Q n).IsSlicedAfter (m n).outerEnds 0 r) ∧
      ∀ n, (Y n).HasOuterEnds m₁.leftEnds m₂.rightEnds (m n).outerEnds ∧
        (Y n).LiesAlong m₁.leftEnds m₂.rightEnds left right fun k => c k := by
  -- the time after which both data are products
  obtain ⟨a, ha, hl, hr⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((m₁.isReindexed_leftEnds.isCylindrical hP').eventually.and
      (m₂.isReindexed_rightEnds.isCylindrical hP'').eventually)).exists
  obtain ⟨s₀, hs₀⟩ := m₁.leftEnds.isEndSystem.exists_isEndTime (.inl : η → η ⊕ ι₁ ⊕ κ₁)
  obtain ⟨s₀', hs₀'⟩ := m₂.rightEnds.isEndSystem.exists_isEndTime (.inl : η → η ⊕ ι₂ ⊕ κ₂)
  obtain ⟨s, hs⟩ := (m₁.leftEnds.late ha.le).isEndSystem.exists_isEndTime (.inl : η → η ⊕ ι₁ ⊕ κ₁)
  obtain ⟨s', hs'⟩ := (m₂.rightEnds.late ha.le).isEndSystem.exists_isEndTime
    (.inl : η → η ⊕ ι₂ ⊕ κ₂)
  have key (n : ℕ) : ∃ (m : X.Model) (Y : LongNeck m₁.frame s m₂.frame s' m.frame (n + 2))
      (Q : Family m.bundle (Unit × Unit)),
      (Y.JoinsEnds m.bundle (m₁.leftEnds.late ha.le) (m₂.rightEnds.late ha.le) ∧
        Y.HasOuterEnds (m₁.leftEnds.late ha.le) (m₂.rightEnds.late ha.le) (m.outerEnds.late ha.le) ∧
        Y.IsGluedProblem (Q.problem fun _ _ => (0 : Unit × Unit)) (P'.problem fun _ _ => (0 : Unit))
          (P''.problem fun _ _ => (0 : Unit))) ∧
      (Q.metric ((), ()) = 1 ∧ Q.IsCylindrical (m.outerEnds.late ha.le) ∧
        ∃ r > 0, Q.IsSlicedAfter m.outerEnds 0 r) ∧
      Y.HasOuterEnds m₁.leftEnds m₂.rightEnds m.outerEnds ∧
        Y.LiesAlong m₁.leftEnds m₂.rightEnds left right fun k => c k := by
    have hn : (2 : ℝ) ≤ n + 2 := by linarith [n.cast_nonneg (α := ℝ)]
    obtain ⟨m, Y, hY, hW, hYc⟩ := h.exists_joinsEnds m₁ m₂ hs₀ hs₀' (r := n + 2 + a) (by linarith)
    obtain ⟨Q, h1, h2, h3, -⟩ := hY.exists_family hW hn ha hs hs' hl hr
    exact ⟨m, _, Q, ⟨hY.later _ ha hs hs', hW.later _ _ _ _ _ _, h1⟩, ⟨metric_eq_one h1 h1' h1'',
      h2.isCylindrical, _, lt_min hR' hR'', h3 _
        (m₁.isReindexed_leftEnds.isSlicedAfter (isSlicedAfter_mono hs₁ (min_le_left _ _)))
        (m₂.isReindexed_rightEnds.isSlicedAfter (isSlicedAfter_mono hs₂ (min_le_right _ _)))⟩,
      ⟨hW.apply_left, hW.apply_right⟩,
      fun hx => hYc.left_eq fun k hk => (hx k hk).trans (by linarith),
      fun hx => hYc.right_eq fun k hk => (hx k hk).trans (by linarith),
      fun ht hx => hYc.exists_left_eq ht hx.1, fun ht hx => hYc.exists_right_eq ht hx.1,
      hYc.exists_place.imp fun b hb => ⟨fun q hq t ht => hb.1 q hq t ⟨ht.1, by linarith [ht.2]⟩,
        fun t ht => hb.2 t ⟨ht.1, by linarith [ht.2]⟩⟩⟩
  choose m Y Q hY hQ hY' using key
  exact ⟨a, ha.le, s, s', _, m, Y, Q,
    ⟨tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop, fun n => (hY n).1,
      fun n => (hY n).2.1, fun n => (hY n).2.2, (hl.late ha.le).isCylindrical,
      (hr.late ha.le).isCylindrical, m₁.bundle.theory.isCondition_of_subsingleton _,
      m₂.bundle.theory.isCondition_of_subsingleton _,
      fun n => (m n).bundle.theory.isCondition_of_subsingleton _⟩, hQ, hY'⟩

end Bordism

end FurtherProofs.Orbifold
