import Canon.Lemmas.Diagram.PlaneMoveRelations
import Canon.Lemmas.Diagram.TriangleSigns
import Canon.Lemmas.Links3.Proofs.DiscMove.SmallerDisc

/-!
# The arcs of a Reidemeister move of plane diagrams

A Reidemeister move of plane diagrams in a round disc changes them on one, two or three arcs.

## Main definitions

* `Published3.Links.DiscMove.MovesArcs`.

## Main results

* `Published3.Links.DiscMove.exists_movesArcs_of_addsKink`, `exists_movesArcs_of_addsBigon`,
  `exists_movesArcs_of_slidesTriangle`.
-/

noncomputable section

open Set Real
open scoped Manifold
open Diagram (PlaneDiagram)
open Diagram.PlaneDiagram (OnArc InArc ChangedInDisc AddsKink AddsBigon SlidesTriangle)

namespace Published3.Links.DiscMove

variable {n : ℕ} {ι : Type*} {E E' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
  {A : ι → Fin n × ℝ × ℝ}

/-- The diagrams `E` and `E'` differ only on the arcs `A`, which are all that the disc contains of
them; each of these arcs passes a crossing of `E'`, and no arc that passes over another one in `E`
passes under it in `E'`. -/
structure MovesArcs (E E' : PlaneDiagram n) (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (A : ι → Fin n × ℝ × ℝ) : Prop where
  /-- The diagrams differ only on the arcs. -/
  changed : ChangedInArcs E E' c r A
  /-- Each arc passes a crossing of the second diagram. -/
  crosses : ∀ κ, ∃ u ∈ Icc (A κ).2.1 (A κ).2.2, E' (A κ).1 u ∈ E'.crossings
  /-- No two arcs change places. -/
  keeps : ∀ μ ν, μ ≠ ν → PassesOver E A μ ν → ¬ PassesOver E' A ν μ

/-- A change in a disc is one on the arcs that the disc contains. -/
theorem changedInArcs_of_changedInDisc {C O : Fin n → ℝ → Prop} (h : ChangedInDisc E E' c r C O)
    (hC : ∀ j u, C j u ↔ ∃ κ, OnArc (A κ).1 (A κ).2.1 (A κ).2.2 j u)
    (hO : ∀ j u, O j u ↔ ∃ κ, InArc (A κ).1 (A κ).2.1 (A κ).2.2 j u)
    (hlt : ∀ κ, (A κ).2.2 < (A κ).2.1 + 2 * π)
    (hne : ∀ κ μ, κ ≠ μ → ∀ u ∈ Icc (A κ).2.1 (A κ).2.2,
      ¬ OnArc (A μ).1 (A μ).2.1 (A μ).2.2 (A κ).1 u) : ChangedInArcs E E' c r A := by
  obtain rfl := funext₂ fun j u => propext (hC j u)
  obtain rfl := funext₂ fun j u => propext (hO j u)
  have hdis : ∀ κ μ j u, OnArc (A κ).1 (A κ).2.1 (A κ).2.2 j u →
      OnArc (A μ).1 (A μ).2.1 (A μ).2.2 j u → κ = μ := by
    rintro κ μ _ u ⟨rfl, k, hk⟩ ⟨e, l, hl⟩
    by_contra hκ
    refine hne κ μ hκ _ hk ⟨e, l - k, ?_⟩
    push_cast
    rwa [show u + k * (2 * π) + (l - k) * (2 * π) = u + l * (2 * π) by ring]
  exact ⟨⟨h.2.1, hlt, hdis⟩, ⟨h.2.2, hlt, hdis⟩, h.1⟩

/-- If each arc that passes a crossing passes crossings at two parameters, the arcs pass crossings
twice. -/
theorem passesTwice_of_exists (h : ∀ κ, (∃ u ∈ Ioo (A κ).2.1 (A κ).2.2, E (A κ).1 u ∈ E.crossings) →
    ∃ v w, v ≠ w ∧ (v ∈ Ioo (A κ).2.1 (A κ).2.2 ∧ E (A κ).1 v ∈ E.crossings) ∧
      w ∈ Ioo (A κ).2.1 (A κ).2.2 ∧ E (A κ).1 w ∈ E.crossings) : PassesTwice E A := by
  intro κ u hu hc
  obtain ⟨v, w, hne, hv, hw⟩ := h κ ⟨u, hu, hc⟩
  by_cases e : u = v
  · exact ⟨w, hw.1, e ▸ hne, hw.2⟩
  · exact ⟨v, hv.1, e, hv.2⟩

/-- The arc of a kink. -/
theorem exists_movesArcs_of_addsKink {i : Fin n} {a b s t : ℝ} (h : AddsKink E E' c r i a b s t) :
    ∃ (q : ℕ) (A : Fin q → Fin n × ℝ × ℝ),
      MovesArcs E E' c r A ∧ PassesTwice E A ∧ PassesTwice E' A := by
  refine ⟨1, fun _ => (i, a, b), ⟨changedInArcs_of_changedInDisc h.1 (fun j u => by simp)
    (fun j u => by simp) (fun _ => h.lt_add_two_pi)
    fun κ μ hne => absurd (Subsingleton.elim κ μ) hne,
    fun κ => ⟨s, h.mem_arcSelfMeet.1, h.apply_mem_crossings⟩,
    fun μ ν hne => absurd (Subsingleton.elim μ ν) hne⟩,
    fun κ u hu hc => absurd hc (h.notMem_crossings_of_mem_closedBall
      ((h.1.2.1.1 i u).2 ⟨rfl, 0, by simpa using Ioo_subset_Icc_self hu⟩)),
    passesTwice_of_exists fun κ _ => ⟨s, t, h.lt.ne, ⟨h.mem_Ioo.1, h.apply_mem_crossings⟩,
      h.mem_Ioo.2, h.apply_eq ▸ h.apply_mem_crossings⟩⟩

/-- An overcrossing is a crossing. -/
theorem PassesOver.exists_mem_crossings {κ μ : ι} (h : PassesOver E A κ μ) :
    ∃ u ∈ Icc (A κ).2.1 (A κ).2.2, E (A κ).1 u ∈ E.crossings := by
  obtain ⟨u, hu, -, -, -, ho⟩ := h
  obtain ⟨j, t, he, hne⟩ := E.isOver_crossing ho
  exact ⟨u, hu, E.mem_crossings he hne⟩

/-- The arcs of a strand pushed over another. -/
theorem exists_movesArcs_of_addsBigon {i j : Fin n} {a b a' b' : ℝ} {p q : ℝ × ℝ}
    (h : AddsBigon E E' c r i j a b a' b' p q) : ∃ (q : ℕ) (A : Fin q → Fin n × ℝ × ℝ),
      MovesArcs E E' c r A ∧ PassesTwice E A ∧ PassesTwice E' A := by
  have hp := h.fst_mem_arcMeet
  have hq := h.snd_mem_arcMeet
  let A : Fin 2 → Fin n × ℝ × ℝ := ![(i, a, b), (j, a', b')]
  have hch := changedInArcs_of_changedInDisc (A := A) h.1
    (fun k u => by simp [A, Fin.exists_fin_succ]) (fun k u => by simp [A, Fin.exists_fin_succ])
    (fun κ => by fin_cases κ; exacts [h.lt_add_two_pi, h.lt_add_two_pi'])
    (fun κ μ hne u hu hu' => by
      obtain ⟨he, k, hk⟩ := hu'
      fin_cases κ <;> fin_cases μ
      · exact hne rfl
      · exact h.not_sameParam hu hk ⟨he, -k, by push_cast; ring⟩
      · exact h.not_sameParam hk hu ⟨he.symm, k, by ring⟩
      · exact hne rfl)
  have hE : ∀ κ, ∀ u ∈ Icc (A κ).2.1 (A κ).2.2, E (A κ).1 u ∉ E.crossings := fun κ u hu =>
    h.notMem_crossings_of_mem_closedBall ((hch.left.meetsDisc.1 _ u).2
      ⟨κ, rfl, 0, by simpa using hu⟩)
  have hpc := h.apply_mem_crossings hp
  have hqc := h.apply_mem_crossings hq
  refine ⟨2, A, ⟨hch, fun κ => ?_, fun μ ν _ hμ => ?_⟩, fun κ u hu hc => absurd hc (hE κ u
    (Ioo_subset_Icc_self hu)), passesTwice_of_exists fun κ _ => ?_⟩
  · fin_cases κ
    exacts [⟨p.1, hp.1, hpc⟩, ⟨p.2, hp.2.1, hp.2.2 ▸ hpc⟩]
  · obtain ⟨u, hu, hc⟩ := hμ.exists_mem_crossings
    exact absurd hc (hE μ u hu)
  · have hpb := h.apply_mem_ball hp
    have hqb := h.apply_mem_ball hq
    fin_cases κ
    · exact ⟨p.1, q.1, h.fst_lt.ne, ⟨(hch.right.mem_ball_iff (κ := 0) hp.1).1 hpb, hpc⟩,
        (hch.right.mem_ball_iff (κ := 0) hq.1).1 hqb, hqc⟩
    · exact ⟨p.2, q.2, h.snd_ne, ⟨(hch.right.mem_ball_iff (κ := 1) hp.2.1).1 (hp.2.2 ▸ hpb),
        hp.2.2 ▸ hpc⟩, (hch.right.mem_ball_iff (κ := 1) hq.2.1).1 (hq.2.2 ▸ hqb), hq.2.2 ▸ hqc⟩

/-- Of two arcs of a triangle only the earlier one passes over the other. -/
theorem lt_of_passesOver {i j k : Fin n} {a b a' b' a'' b'' : ℝ} {x y z x' y' z' : ℝ × ℝ}
    (h : SlidesTriangle E E' c r i j k a b a' b' a'' b'' x y z x' y' z') {μ ν : Fin 3}
    (hne : μ ≠ ν) (ho : PassesOver E (![(i, a, b), (j, a', b'), (k, a'', b'')] :
      Fin 3 → Fin n × ℝ × ℝ) μ ν) : μ < ν := by
  obtain ⟨u, hu, v, hv, he, ho⟩ := ho
  have key : ∀ {l m : Fin n} {α β α' β' u v : ℝ} {w : ℝ × ℝ}, E.arcMeet l α β m α' β' = {w} →
      E.IsOver l w.1 → ¬ Diagram.SameParam l m w.1 w.2 → u ∈ Icc α' β' → v ∈ Icc α β →
      E m u = E l v → ¬ E.IsOver m u := by
    intro l m α β α' β' u v w hw hl hn hu hv he
    have hm : (v, u) ∈ E.arcMeet l α β m α' β' := ⟨hv, hu, he.symm⟩
    rw [hw, mem_singleton_iff] at hm
    subst hm
    exact (E.isOver_xor he.symm hn).1 hl
  have ht := h.2.1
  fin_cases μ <;> fin_cases ν
  exacts [absurd rfl hne, by decide, by decide,
    absurd ho (key ht.2.2.2.2.1 ht.2.2.2.2.2.2.2.1 h.not_sameParam_top_middle hu hv he),
    absurd rfl hne, by decide,
    absurd ho (key ht.2.2.2.2.2.1 ht.2.2.2.2.2.2.2.2.1 h.not_sameParam_top_bottom hu hv he),
    absurd ho (key ht.2.2.2.2.2.2.1 ht.2.2.2.2.2.2.2.2.2 h.not_sameParam_middle_bottom hu hv he),
    absurd rfl hne]

/-- An arc of a triangle passes two crossings. -/
theorem exists_crossings {i j k : Fin n} {a b a' b' a'' b'' : ℝ} {x y z x' y' z' : ℝ × ℝ}
    (h : SlidesTriangle E E' c r i j k a b a' b' a'' b'' x y z x' y' z') (κ : Fin 3) :
    let A : Fin 3 → Fin n × ℝ × ℝ := ![(i, a, b), (j, a', b'), (k, a'', b'')]
    ∃ v w, v ≠ w ∧ (v ∈ Ioo (A κ).2.1 (A κ).2.2 ∧ E (A κ).1 v ∈ E.crossings) ∧
      w ∈ Ioo (A κ).2.1 (A κ).2.2 ∧ E (A κ).1 w ∈ E.crossings := by
  have ht := h.2.1
  have hx := ht.mem_top_middle.2.2
  have hy := ht.mem_top_bottom.2.2
  have hz := ht.mem_middle_bottom.2.2
  have hxc := E.mem_crossings hx h.not_sameParam_top_middle
  have hyc := E.mem_crossings hy h.not_sameParam_top_bottom
  have hzc := E.mem_crossings hz h.not_sameParam_middle_bottom
  obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅, h₆⟩ := h.mem_Ioo
  fin_cases κ
  exacts [⟨x.1, y.1, h.top_ne, ⟨h₁, hxc⟩, h₂, hyc⟩,
    ⟨x.2, z.1, h.middle_ne, ⟨h₃, hx ▸ hxc⟩, h₄, hzc⟩,
    ⟨y.2, z.2, h.bottom_ne, ⟨h₅, hy ▸ hyc⟩, h₆, hz ▸ hzc⟩]

/-- The arcs of a strand moved across a crossing. -/
theorem exists_movesArcs_of_slidesTriangle {i j k : Fin n} {a b a' b' a'' b'' : ℝ}
    {x y z x' y' z' : ℝ × ℝ}
    (h : SlidesTriangle E E' c r i j k a b a' b' a'' b'' x y z x' y' z') :
    ∃ (q : ℕ) (A : Fin q → Fin n × ℝ × ℝ),
      MovesArcs E E' c r A ∧ PassesTwice E A ∧ PassesTwice E' A := by
  obtain ⟨hi, hj, hk⟩ := h.not_onArc
  refine ⟨3, ![(i, a, b), (j, a', b'), (k, a'', b'')], ⟨changedInArcs_of_changedInDisc
    h.changedInDisc (fun l u => by simp [Fin.exists_fin_succ])
    (fun l u => by simp [Fin.exists_fin_succ]) (fun κ => ?_) (fun κ μ hne u hu => ?_), fun κ => ?_,
    fun μ ν hne hμ hν => (lt_of_passesOver h hne hμ).asymm
      (lt_of_passesOver h.reverse hne.symm hν)⟩,
    passesTwice_of_exists fun κ _ => exists_crossings h κ,
    passesTwice_of_exists fun κ _ => exists_crossings h.reverse κ⟩
  · fin_cases κ
    exacts [h.top_lt_add_two_pi, h.middle_lt_add_two_pi,
      Diagram.PlaneDiagram.lt_add_two_pi_of_arcSelfMeet_eq_empty h.2.1.2.2.2.1]
  · fin_cases κ <;> fin_cases μ <;> try exact absurd rfl hne
    exacts [(hi u hu).1, (hi u hu).2, (hj u hu).1, (hj u hu).2, (hk u hu).1, (hk u hu).2]
  · obtain ⟨v, -, -, ⟨hv, hc⟩, -⟩ := exists_crossings h.reverse κ
    exact ⟨v, Ioo_subset_Icc_self hv, hc⟩

end Published3.Links.DiscMove
