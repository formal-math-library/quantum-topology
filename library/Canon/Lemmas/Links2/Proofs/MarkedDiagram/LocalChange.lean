import Canon.Lemmas.Links2.Proofs.MarkedDiagram.AdaptedDisc
import Canon.Lemmas.Links2.Proofs.MarkedDiagram.Isotopy
import Canon.Lemmas.Links2.Proofs.MarkedDiagram.Windows
import Canon.Lemmas.Links2.Proofs.PlaneDiagram.LocalChange

/-!
# Changes of a marked diagram inside a disc

The moves of marked diagrams of the proofs change a diagram inside the unit disc of a window, which
it meets in arcs of period one (`Canon.MarkedDiagram.IsLocalChange`), the official moves inside the
disc of a chart, which it meets in arcs of period `2π`.  The two kinds of change agree for the discs
which the arcs enter and leave once, up to the choice of one of two opposite marked corners.

## Main results

* `Published2.Links.MarkedDiagram.meetsWindowIn_iff`: a disc that meets a diagram in arcs.
* `Published2.Links.MarkedDiagram.exists_isDiscChange_of_isLocalChange`,
  `Published2.Links.MarkedDiagram.isLocalChange_of_isDiscChange`: the two kinds of change.
-/

open Set Function
open scoped Real Manifold ContDiff

namespace Published2.Links.MarkedDiagram

open Diagram.MarkedDiagram (IsDiscChart disc)
open Diagram.PlaneDiagram (OnArc InArc)
open Published2.Links.PlaneDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold J ∞ F] [T2Space F] {n n' k : ℕ}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {D D' : Diagram.MarkedDiagram J F n}
  {arc : Fin k → Canon.DiagramArc n}

/-- The ends of an arc with periods one and `2π`. -/
theorem two_pi_mul_mem_ends {α : Canon.DiagramArc n} {t : ℝ} :
    2 * π * t ∈ ({arcStart α, arcFinish α} : Set ℝ) ↔ t ∈ ({α.start, α.finish} : Set ℝ) := by
  have h : 2 * π ≠ 0 := by positivity
  simp only [mem_insert_iff, mem_singleton_iff, arcStart, arcFinish, mul_right_inj' h]

/-- **A disc that meets a diagram in arcs**, for the proofs: the closed disc of the chart contains
exactly the closed arcs, which are disjoint and run in the open disc except for their ends. -/
theorem meetsWindowIn_iff (he : IsDiscChart J e) (htar : e.target = univ) :
    (toPeriodOne D).MeetsWindowIn (chartWindow e) arc ↔
      (∀ j u, D j u ∈ disc e ↔
        ∃ κ, OnArc (arc κ).component (arcStart (arc κ)) (arcFinish (arc κ)) j u) ∧
      (∀ a b p, (arc a).Contains p → (arc b).Contains p → a = b) ∧
      IsNeat D e (fun κ => (arc κ).component) (fun κ => arcStart (arc κ))
        fun κ => arcFinish (arc κ) := by
  have hq : ∀ t : ℝ, 2 * π * ((2 * π)⁻¹ * t) = t := mul_inv_cancel_left₀ (by positivity)
  have hall : ∀ {P : ℝ → Prop}, (∀ u, P u) ↔ ∀ t, P (2 * π * t) := fun {P} =>
    ⟨fun h t => h _, fun h u => hq u ▸ h _⟩
  have h1 : (∀ p : Fin n × ℝ, (toPeriodOne D).curve p.1 p.2 ∈ chartWindow e '' Canon.roundDisc 0 1 ↔
      ∃ a, (arc a).Contains p) ↔ ∀ j u, D j u ∈ disc e ↔
        ∃ κ, OnArc (arc κ).component (arcStart (arc κ)) (arcFinish (arc κ)) j u := by
    rw [Prod.forall]
    refine forall_congr' fun j => Iff.trans ?_ hall.symm
    refine forall_congr' fun t => iff_congr ?_ (exists_congr fun a => contains_iff _ _ _)
    rw [mem_chartWindow_roundDisc htar, mem_disc_iff_norm_le he]
    rfl
  refine (and_iff_right (isSurfaceWindow_chartWindow D.finrank_eq_two' he htar)).trans ?_
  refine and_congr h1 Iff.rfl |>.trans (and_congr_right fun hD => and_congr_right fun _ => ?_)
  have hmem : ∀ a, ∀ t ∈ Icc (arc a).start (arc a).finish,
      D (arc a).component (2 * π * t) ∈ e.source ∧ ‖e (D (arc a).component (2 * π * t))‖ ≤ 1 :=
    fun a t ht => (mem_disc_iff_norm_le he).1
      ((hD _ _).2 ⟨a, Diagram.PlaneDiagram.onArc_of_mem (two_pi_mul_mem_Icc.2 ht)⟩)
  have hends : ∀ (a : Fin k), ∀ t ∈ ({(arc a).start, (arc a).finish} : Set ℝ),
      t ∈ Icc (arc a).start (arc a).finish := fun a t ht => by
    rcases ht with rfl | rfl
    exacts [left_mem_Icc.2 (arc a).start_lt.le, right_mem_Icc.2 (arc a).start_lt.le]
  constructor
  · intro h
    refine ⟨fun a => hall.2 fun t ht => (hmem a t (two_pi_mul_mem_Icc.1 ht)).1,
      fun a => hall.2 fun t ht => ?_, fun a => hall.2 fun t ht => ?_,
      fun a => hall.2 fun t ht j u hu => ?_⟩
    · exact ((mem_chartWindow_openRoundDisc htar).1 ((h a).1 t (two_pi_mul_mem_Ioo.1 ht))).2
    · have ht' := two_pi_mul_mem_ends.1 ht
      obtain ⟨hs, hn⟩ := hmem a t (hends a t ht')
      exact hn.antisymm (not_lt.1 fun hlt =>
        ((h a).2 t ht').1 ((mem_chartWindow_openRoundDisc htar).2 ⟨hs, hlt⟩))
    · have h₁ := ((h a).2 t (two_pi_mul_mem_ends.1 ht)).2 (j, (2 * π)⁻¹ * u) (by
        change D (arc a).component (2 * π * t) = D j (2 * π * ((2 * π)⁻¹ * u))
        rw [hq, hu])
      have h₂ := sameParam_iff.1 h₁
      rwa [hq] at h₂
  · intro h a
    refine ⟨fun t ht => (mem_chartWindow_openRoundDisc htar).2
      ⟨(hmem a t (Ioo_subset_Icc_self ht)).1, h.norm_lt a _ (two_pi_mul_mem_Ioo.2 ht)⟩,
      fun t ht => ⟨fun h₁ => ?_, fun q hq' => ?_⟩⟩
    · exact (((mem_chartWindow_openRoundDisc htar).1 h₁).2.trans_eq
        (h.norm_eq a _ (two_pi_mul_mem_ends.2 ht)).symm).false
    · exact sameParam_iff.2 (h.sameParam a _ (two_pi_mul_mem_ends.2 ht) q.1 _ hq')

/-- Renumbering the components of a diagram instead of those of the arcs in its disc. -/
theorem meetsWindowIn_map_iff {G : Diagram.MarkedDiagram J F n'} (σ : Fin n ≃ Fin n')
    {φ : ℝ × ℝ → F} : (toPeriodOne G).MeetsWindowIn φ (fun a => (arc a).map σ) ↔
      (toPeriodOne (G.reindex σ)).MeetsWindowIn φ arc := by
  have hall : ∀ {P : Fin n' × ℝ → Prop}, (∀ p, P p) ↔ ∀ p : Fin n × ℝ, P (σ p.1, p.2) :=
    fun {P} => ⟨fun h p => h _, fun h p => by simpa using h (σ.symm p.1, p.2)⟩
  have hc : ∀ (α : Canon.DiagramArc n) (p : Fin n × ℝ),
      (α.map σ).Contains (σ p.1, p.2) ↔ α.Contains p := fun α p =>
    and_congr_left fun _ => σ.injective.eq_iff
  refine and_congr_right fun _ => and_congr ?_ (and_congr ?_ ?_)
  · exact hall.trans (forall_congr' fun p => iff_congr Iff.rfl (exists_congr fun a => hc _ p))
  · exact forall_congr' fun a => forall_congr' fun b => hall.trans (forall_congr' fun p =>
      imp_congr (hc _ p) (imp_congr (hc _ p) Iff.rfl))
  · refine forall_congr' fun a => and_congr Iff.rfl (forall₂_congr fun t _ => and_congr Iff.rfl ?_)
    exact hall.trans (forall_congr' fun p => imp_congr Iff.rfl
      (and_congr_left fun _ => σ.injective.eq_iff))

omit [IsManifold J ∞ F] [T2Space F] in
/-- The points of the open arcs are the points of the circles in the open disc. -/
theorem IsNeat.exists_inArc_iff {q : ℕ} {comp : Fin q → Fin n} {lo hi : Fin q → ℝ}
    (hN : IsNeat D e comp lo hi) (he : IsDiscChart J e)
    (hD : ∀ j u, D j u ∈ disc e ↔ ∃ κ, OnArc (comp κ) (lo κ) (hi κ) j u) (j : Fin n) (u : ℝ) :
    (∃ κ, InArc (comp κ) (lo κ) (hi κ) j u) ↔ D j u ∈ e.source ∧ ‖e (D j u)‖ < 1 := by
  constructor
  · rintro ⟨κ, hκ⟩
    refine ⟨((mem_disc_iff_norm_le he).1 ((hD j u).2 ⟨κ, hκ.onArc⟩)).1, ?_⟩
    obtain ⟨rfl, m, hm⟩ := hκ
    rw [← (D.periodic (comp κ)).int_mul m u]
    exact hN.norm_lt κ _ hm
  · rintro ⟨hs, hn⟩
    obtain ⟨κ, rfl, m, hm⟩ := (hD j u).1 ((mem_disc_iff_norm_le he).2 ⟨hs, hn.le⟩)
    have hne : ∀ v ∈ ({lo κ, hi κ} : Set ℝ), u + m * (2 * π) ≠ v := by
      rintro v hv rfl
      have := hN.norm_eq κ _ hv
      rw [(D.periodic (comp κ)).int_mul m u] at this
      exact hn.ne this
    exact ⟨κ, rfl, m, lt_of_le_of_ne hm.1 (hne _ (by simp)).symm,
      lt_of_le_of_ne hm.2 (hne _ (by simp))⟩

/-- **A local change of the proofs is an official change in a disc**, up to opposite marked corners:
if two official diagrams, the second with its components renumbered by `σ`, differ in the proofs by
a change in the window of a chart `e`, then the first and a diagram with the curves of the second
and, at every vertex, the same or the opposite marked corner differ officially in the disc of
`e`. -/
theorem exists_isDiscChange_of_isLocalChange (he : IsDiscChart J e) (htar : e.target = univ)
    {G : Diagram.MarkedDiagram J F n'} {σ : Fin n ≃ Fin n'}
    (h : (toPeriodOne D).IsLocalChange (toPeriodOne G) (chartWindow e) σ arc) :
    ∃ X, (G.reindex σ).FlipEquivalent X ∧
      IsDiscChange D X e (fun κ => (arc κ).component) (fun κ => arcStart (arc κ))
        (fun κ => arcFinish (arc κ)) ∧
      IsNeat D e (fun κ => (arc κ).component) (fun κ => arcStart (arc κ))
        (fun κ => arcFinish (arc κ)) ∧
      IsNeat X e (fun κ => (arc κ).component) (fun κ => arcStart (arc κ))
        fun κ => arcFinish (arc κ) := by
  have hq : ∀ t : ℝ, 2 * π * ((2 * π)⁻¹ * t) = t := mul_inv_cancel_left₀ (by positivity)
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  obtain ⟨hD, hdis, hN⟩ := (meetsWindowIn_iff he htar).1 h₁
  obtain ⟨hG, -, hN'⟩ := (meetsWindowIn_iff he htar).1 ((meetsWindowIn_map_iff σ).1 h₂)
  let C : Diagram.MarkedDiagram J F n := G.reindex σ
  let P : F → Prop := fun x => x ∈ e.source ∧ ‖e x‖ < 1
  have hPD := hN.exists_inArc_iff he hD
  have hPC := hN'.exists_inArc_iff he hG
  have hoff : ∀ j u, ¬ P (C j u) → ∀ a, ¬ (arc a).ContainsInterior (j, (2 * π)⁻¹ * u) :=
    fun j u hu a ha => hu ((hPC j u).1 ⟨a, by
      have := (containsInterior_iff _ _ _).1 ha
      rwa [hq] at this⟩)
  have hcur : ∀ j u, ¬ P (C j u) → C j u = D j u := fun j u hu => by
    have := h₃ (j, (2 * π)⁻¹ * u) (hoff j u hu)
    change G (σ j) (2 * π * ((2 * π)⁻¹ * u)) = D j (2 * π * ((2 * π)⁻¹ * u)) at this
    rwa [hq] at this
  have hPP : ∀ j u, P (C j u) ↔ P (D j u) := fun j u => (hPC j u).symm.trans (hPD j u)
  let X : Diagram.MarkedDiagram J F n := withMarks C
    (fun j u => P (C j u) ∧ C.IsAhead j u ∨ ¬ P (C j u) ∧ D.IsAhead j u)
    (fun j u => by rw [C.periodic j u, C.isAhead_periodic, D.isAhead_periodic]) (by
      rintro i s (⟨-, hs⟩ | ⟨hn, hs⟩)
      · exact C.isAhead_crossing hs
      · obtain ⟨j, t, ht, hne⟩ := D.isAhead_crossing hs
        have hn' : ¬ P (C j t) := by
          rw [hPP, ← ht, ← hPP]
          exact hn
        exact ⟨j, t, by rw [hcur i s hn, ht, hcur j t hn'], hne⟩)
  have hX : ∀ j u, X.IsAhead j u ↔ P (C j u) ∧ C.IsAhead j u ∨ ¬ P (C j u) ∧ D.IsAhead j u :=
    fun _ _ => Iff.rfl
  refine ⟨X, flipEquivalent_iff.2 ⟨fun _ _ => rfl, fun i j s t hst hne => ?_⟩,
    ⟨he, fun κ => arcStart_lt _, fun κ => arcFinish_lt _, fun κ μ hne j u hκ hμ => ?_,
      fun j u hu => ?_, hD, hG⟩, hN, ⟨hN'.mem_source, hN'.norm_lt, hN'.norm_eq, hN'.sameParam⟩⟩
  · replace hst : C i s = C j t := hst
    change _ ↔ (C.IsAhead i s ↔ C.IsAhead j t)
    rw [hX, hX, ← hst]
    by_cases hP : P (C i s)
    · simp only [hP, true_and, not_true_eq_false, false_and, or_false]
    · have hP' : ¬ P (C j t) := hst ▸ hP
      have hDst : D i s = D j t := by rw [← hcur i s hP, ← hcur j t hP', hst]
      have := h₄ (i, (2 * π)⁻¹ * s) (j, (2 * π)⁻¹ * t) (hoff i s hP) (hoff j t hP')
      simp only [hP, false_and, not_false_eq_true, true_and, false_or]
      exact (isMarked_toPeriodOne_iff hDst hne).symm.trans (this.symm.trans
        (isMarked_toPeriodOne_iff (D := G) hst fun h => hne ⟨σ.injective h.1, h.2⟩))
  · refine hne (hdis κ μ (j, (2 * π)⁻¹ * u) ?_ ?_)
    · rwa [contains_iff, hq]
    · rwa [contains_iff, hq]
  · have hP : ¬ P (C j u) := fun h => by
      obtain ⟨κ, hκ⟩ := (hPC j u).2 h
      exact hu κ hκ
    refine ⟨hcur j u hP, (hX j u).trans ?_⟩
    simp only [hP, false_and, not_false_eq_true, true_and, false_or]

/-- The arcs of a change in a disc, read with period one. -/
noncomputable def IsDiscChange.arcs {q : ℕ} {comp : Fin q → Fin n} {lo hi : Fin q → ℝ}
    (h : IsDiscChange D D' e comp lo hi) (κ : Fin q) : Canon.DiagramArc n :=
  arcOf (comp κ) (lo κ) (hi κ) (h.lo_lt_hi κ) (h.hi_lt κ)

/-- **An official change in a disc which the arcs enter and leave once is a local change of the
proofs**: if two official diagrams, the second with its components renumbered by `σ`, differ on arcs
in the disc of a chart `e`, which these arcs enter and leave once, then they differ in the proofs by
a change in the window of `e`. -/
theorem isLocalChange_of_isDiscChange (htar : e.target = univ)
    {G : Diagram.MarkedDiagram J F n'} {σ : Fin n ≃ Fin n'} {q : ℕ} {comp : Fin q → Fin n}
    {lo hi : Fin q → ℝ} (h : IsDiscChange D (G.reindex σ) e comp lo hi)
    (hN : IsNeat D e comp lo hi) (hN' : IsNeat (G.reindex σ) e comp lo hi) :
    (toPeriodOne D).IsLocalChange (toPeriodOne G) (chartWindow e) σ h.arcs := by
  have hs : ∀ κ, arcStart (h.arcs κ) = lo κ := fun κ => arcStart_arcOf ..
  have hf : ∀ κ, arcFinish (h.arcs κ) = hi κ := fun κ => arcFinish_arcOf ..
  have hc : ∀ κ, (h.arcs κ).component = comp κ := fun κ => rfl
  have hdis : ∀ a b p, (h.arcs a).Contains p → (h.arcs b).Contains p → a = b := by
    intro a b p ha hb
    by_contra hab
    rw [contains_iff, hs, hf, hc] at ha hb
    exact h.not_onArc a b hab p.1 _ ha hb
  have hoff : ∀ p : Fin n × ℝ, (∀ a, ¬ (h.arcs a).ContainsInterior p) →
      ∀ κ, ¬ InArc (comp κ) (lo κ) (hi κ) p.1 (2 * π * p.2) := fun p hp κ hκ => hp κ (by
    rw [containsInterior_iff, hs, hf]
    exact hκ)
  refine ⟨(meetsWindowIn_iff h.isDiscChart htar).2 ⟨?_, hdis, ?_⟩, (meetsWindowIn_map_iff σ).2
    ((meetsWindowIn_iff h.isDiscChart htar).2 ⟨?_, hdis, ?_⟩), fun p hp => ?_, fun p r hp hr => ?_⟩
  · simp only [hs, hf]
    exact h.mem_disc_iff
  · simp only [hs, hf]
    exact hN
  · simp only [hs, hf]
    exact h.mem_disc_iff'
  · simp only [hs, hf]
    exact hN'
  · exact (h.eq_off _ _ (hoff p hp)).1
  · obtain ⟨h₁, h₂⟩ := h.eq_off _ _ (hoff p hp)
    obtain ⟨h₃, h₄⟩ := h.eq_off _ _ (hoff r hr)
    change G (σ p.1) (2 * π * p.2) = _ at h₁
    change G (σ r.1) (2 * π * r.2) = _ at h₃
    change (G (σ p.1) (2 * π * p.2) = G (σ r.1) (2 * π * r.2) ∧
        ¬ Canon.SameParam (σ p.1, p.2) (σ r.1, r.2)) ∧
      (G.IsAhead (σ p.1) (2 * π * p.2) ↔ G.IsAhead (σ r.1) (2 * π * r.2)) ↔
      (D p.1 (2 * π * p.2) = D r.1 (2 * π * r.2) ∧ ¬ Canon.SameParam p r) ∧
        (D.IsAhead p.1 (2 * π * p.2) ↔ D.IsAhead r.1 (2 * π * r.2))
    rw [h₁, h₃]
    refine and_congr (and_congr Iff.rfl (not_congr ?_)) (iff_congr h₂ h₄)
    exact and_congr_left fun _ => σ.injective.eq_iff

end Published2.Links.MarkedDiagram
