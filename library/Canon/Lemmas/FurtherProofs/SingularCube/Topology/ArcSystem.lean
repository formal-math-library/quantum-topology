/-
The arcs of a link between the balls at the crossings, one for each dart.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.Runs

/-!
# The arcs between the balls as sets

Each dart of a marked diagram is an end of one of the arcs of the link between the balls at the
crossings.  The two ends of an arc give the same set, and the sets of different arcs are disjoint.

## Main definition and results

* `FurtherProofs.SingularCube.IsArcSystem`: the arcs between the balls, one for each dart.
* `FurtherProofs.SingularCube.IsMarkedSystem.exists_isArcSystem`: they exist.
* `FurtherProofs.SingularCube.exists_edgeParam`: points on the arcs of a diagram.
-/

open Set Topology Metric Diagram
open scoped Manifold

noncomputable section

namespace FurtherProofs.SingularCube

variable {n : ℕ} {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {P : PD} {o : P.Orientation} {D : PlaneDiagram n} {comp : P.Dart → Fin n}
  {par : P.Dart → ℝ} {φ : P.Crossing → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {turn : P.Crossing → ZMod 4}

/-- The set `R d` is the arc of the link between two balls that has the dart `d` at one of its
ends. -/
structure IsArcSystem (D : PlaneDiagram n)
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (comp : P.Dart → Fin n)
    (φ : P.Crossing → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (turn : P.Crossing → ZMod 4) (R : P.Dart → Set (EuclideanSpace ℝ (Fin 3))) : Prop where
  isCompact : ∀ d, IsCompact (R d)
  isConnected : ∀ d, IsConnected (R d)
  cornerPoint_mem : ∀ d, cornerPoint φ turn d ∈ R d
  apply_edge : ∀ d, R (P.edge d) = R d
  eq_or_eq_edge : ∀ d d', (R d ∩ R d').Nonempty → d' = d ∨ d' = P.edge d
  subset_range : ∀ d, R d ⊆ range (K (comp d))
  notMem_ball : ∀ d, ∀ x ∈ R d, ∀ c, x ∉ φ c '' ball 0 1
  exists_mem : ∀ i t t', (∀ c, K i t ∉ φ c '' ball 0 1) → D i t' ∈ D.crossings → ∃ d, K i t ∈ R d

namespace IsMarkedSystem

variable (h : IsMarkedSystem o D K comp par φ)
include h

/-- A later crossing on the circle of a dart is not before the end of its arc. -/
private theorem le_of_isRun {d d' : P.Dart} {a b a' b' t : ℝ} {m : ℤ}
    (hr : IsRun D K comp par φ turn d a b) (hr' : IsRun D K comp par φ turn d' a' b')
    (hc : comp d = comp d') (ht : t ∈ Icc a b) (ht' : t + m * (2 * Real.pi) ∈ Icc a' b') :
    par d' ≤ par d + m * (2 * Real.pi) := by
  by_contra! hlt
  refine hr.notMem_crossings (par d' - m * (2 * Real.pi))
    ⟨by linarith, by linarith [hr'.par_lt, ht.2, ht'.1]⟩ ?_
  rw [← (D.periodic (comp d)).int_mul m, sub_add_cancel, hc]
  exact h.isMarking.mem_crossings d'

/-- Different arcs do not meet. -/
theorem eq_of_isRun {d d' : P.Dart} (hd : o.out d = true) (hd' : o.out d' = true)
    {a b a' b' t t' : ℝ} (hr : IsRun D K comp par φ turn d a b)
    (hr' : IsRun D K comp par φ turn d' a' b') (ht : t ∈ Icc a b) (ht' : t' ∈ Icc a' b')
    (he : K (comp d) t = K (comp d') t') : d = d' := by
  obtain ⟨hc, m, hm⟩ := K.injective he
  have h1 := h.le_of_isRun (m := -m) hr hr' hc ht (by
    push_cast
    convert ht' using 1
    linarith)
  have h2 := h.le_of_isRun (m := m) hr' hr hc.symm ht' (by convert ht using 1; linarith)
  push_cast at h1
  rcases h.isMarking.eq_or_eq_opp (d := d) (d' := d') ⟨hc, m, by linarith⟩ with h3 | h3
  · exact h3.symm
  · rw [h3, o.out_opp, hd] at hd'
    exact absurd hd' (by decide)

/-- **The arcs between the balls.**  A point of the link after a dart, before the next crossing,
lies on the arc of the dart if it is in no ball. -/
theorem exists_isArcSystem (hturn : IsTurn o K comp par φ turn) :
    ∃ R, IsArcSystem D K comp φ turn R ∧ ∀ d, o.out d = true → ∀ t > par d,
      (∀ u ∈ Ioc (par d) t, D (comp d) u ∉ D.crossings) →
        (∀ c, K (comp d) t ∉ φ c '' ball 0 1) → K (comp d) t ∈ R d := by
  choose! a b hab using fun d (hd : o.out d = true) => h.exists_isRun hturn hd
  let e : P.Dart → P.Dart := fun d => if o.out d then d else P.edge d
  have he : ∀ d, o.out (e d) = true := fun d => by
    cases hd : o.out d <;> simp [e, hd, o.out_edge]
  have he' : ∀ d, e d = d ∨ e d = P.edge d := fun d => by
    cases hd : o.out d <;> simp [e, hd]
  have hedge : ∀ d, e (P.edge d) = e d := fun d => by
    cases hd : o.out d <;> simp [e, hd, o.out_edge, P.edge_edge]
  have hcomp : ∀ d, comp (e d) = comp d := fun d => by
    rcases he' d with h1 | h1 <;> rw [h1]
    exact h.isMarking.comp_edge d
  have hc : ∀ d, Continuous (K (comp (e d))) := fun d => (K.contDiff _).continuous
  have hout : ∀ d, o.out d = true → e d = d := fun d hd => by simp [e, hd]
  refine ⟨fun d => K (comp (e d)) '' Icc (a (e d)) (b (e d)), ⟨fun d => isCompact_Icc.image (hc d),
    fun d => (isConnected_Icc (hab _ (he d)).le).image _ (hc d).continuousOn, fun d => ?_,
    fun d => by rw [hedge], ?_, fun d => ?_, ?_, fun i t t' ht ht' => ?_⟩,
    fun d hd t ht ht' hb => ?_⟩
  · have h1 := hab _ (he d)
    cases hd : o.out d
    · have h2 : e d = P.edge d := by simp [e, hd]
      refine ⟨b (e d), right_mem_Icc.2 h1.le, ?_⟩
      rw [h1.right, h2, P.edge_edge]
    · refine ⟨a (e d), left_mem_Icc.2 h1.le, ?_⟩
      rw [h1.left, hout d hd]
  · rintro d d' ⟨x, ⟨t, ht, rfl⟩, t', ht', hx⟩
    have h1 := h.eq_of_isRun (he d) (he d') (hab _ (he d)) (hab _ (he d')) ht ht' hx.symm
    rcases he' d with h2 | h2 <;> rcases he' d' with h3 | h3 <;> rw [h2, h3] at h1
    · exact Or.inl h1.symm
    · right
      rw [h1, P.edge_edge]
    · exact Or.inr h1.symm
    · exact Or.inl (by rw [← P.edge_edge d', ← h1, P.edge_edge])
  · rw [hcomp]
    exact image_subset_range _ _
  · rintro d _ ⟨t, ht, rfl⟩
    exact (hab _ (he d)).notMem_ball t ht
  · obtain ⟨d, hd, rfl, m, hm⟩ := h.exists_mem_run hturn ht ht'
    refine ⟨d, t + m * (2 * Real.pi), ?_, ?_⟩
    · rw [hout d hd]
      exact hm _ _ (hab d hd)
    · rw [hout d hd, (K.periodic _).int_mul m]
  · exact ⟨t, by rw [hout d hd]; exact (hab d hd).mem_Icc t ht ht' hb, by rw [hout d hd]⟩

end IsMarkedSystem

/-- **Points on the arcs of a diagram.**  On each arc there is a point between its crossings, and on
each component without crossings there is one. -/
theorem exists_edgeParam (hM : P.IsMarking o D comp par)
    (ℓ : Fin P.loops → {i : Fin n // ∀ t, D i t ∉ D.crossings}) :
    ∃ (i : P.mirror.Edge → Fin n) (t : P.mirror.Edge → ℝ), (∀ e, D (i e) (t e) ∉ D.crossings) ∧
      (∀ l, i (Sum.inr l) = ℓ l) ∧ ∀ d, ∃ d', (d' = d ∨ d' = P.edge d) ∧ o.out d' = true ∧
        i (P.mirror.edgeOf d) = comp d' ∧ par d' < t (P.mirror.edgeOf d) ∧
          ∀ u ∈ Ioc (par d') (t (P.mirror.edgeOf d)), D (comp d') u ∉ D.crossings := by
  have key : ∀ d, ∃ (i : Fin n) (t : ℝ), D i t ∉ D.crossings ∧ ∃ d', (d' = d ∨ d' = P.edge d) ∧
      o.out d' = true ∧ i = comp d' ∧ par d' < t ∧
        ∀ u ∈ Ioc (par d') t, D (comp d') u ∉ D.crossings := fun d => by
    obtain ⟨d', hd', ho⟩ : ∃ d', (d' = d ∨ d' = P.edge d) ∧ o.out d' = true := by
      cases ho : o.out d
      · exact ⟨P.edge d, Or.inr rfl, by rw [o.out_edge, ho, Bool.not_false]⟩
      · exact ⟨d, Or.inl rfl, ho⟩
    obtain ⟨δ, hδ, -, hfree⟩ := hM.2.2.2.2.2.1 d' ho
    have h1 : ∀ u ∈ Ioc (par d') (par d' + δ / 2), D (comp d') u ∉ D.crossings := fun u hu => by
      have h2 := hfree (u - par d') ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rwa [add_sub_cancel] at h2
    exact ⟨comp d', par d' + δ / 2, h1 _ ⟨by linarith, le_rfl⟩, d', hd', ho, rfl, by linarith, h1⟩
  choose i t hit d' hd' ho hi ht hfree using key
  refine ⟨Sum.elim (fun q => i q.out) fun l => ℓ l, Sum.elim (fun q => t q.out) fun _ => 0, ?_,
    fun l => rfl, fun d => ?_⟩
  · rintro (q | l)
    exacts [hit _, (ℓ l).2 _]
  · set e := (Quotient.mk P.mirror.edgeSetoid d).out
    refine ⟨d' e, ?_, ho e, hi e, ht e, hfree e⟩
    rcases (Quotient.mk_out (s := P.mirror.edgeSetoid) d : P.mirror.edgeSetoid e d) with h1 | h1
    · exact h1 ▸ hd' e
    · exact (hd' e).symm.imp (fun h2 => h2.trans h1.symm) fun h2 =>
        h2.trans ((congrArg P.edge h1).trans (P.edge_edge e)).symm

end FurtherProofs.SingularCube
