/-
The raw code of a Gauss diagram, and its planarity for the Gauss diagrams of plane diagrams.
-/
import Canon.Lemmas.Diagram.Raw.Existence
import Canon.Lemmas.GaussDiagram.ReadOff
import Canon.Lemmas.GaussDiagram.Parity

/-!
# The raw code of a Gauss diagram

Every arrow of a Gauss diagram gives a crossing with four ends of strands.  Their cyclic order is
fixed by the sign of the arrow, and the arcs follow the circles.  For a Gauss diagram of a plane
diagram this raw code is marked on the plane diagram, so it satisfies Euler's formula for the
sphere.

## Main results

* `GaussDiagramB.isMarking_rawCode`: the raw code of a Gauss diagram of a plane diagram is marked
  on it.
* `GaussDiagramB.isPlanar_rawCode`: so this raw code is planar.
-/

open Diagram

noncomputable section

namespace GaussDiagramB

variable {n : ℕ}

/-- Exchanges the two ends of every negative arrow, so that the first passage of a crossing and the
second one form a positive pair; an involution of the arrow ends. -/
def positiveSwap (G : GaussDiagramB n) : Equiv.Perm (Fin G.arrows × Bool) :=
  Function.Involutive.toPerm (fun q => (q.1, if G.sign q.1 = 1 then q.2 else !q.2)) fun q => by
    by_cases h : G.sign q.1 = 1 <;> simp [h]

/-- The raw code of a Gauss diagram: a crossing for each arrow, with the strands in the order that
makes a positive pair, and an arc from each passage to the next one on its circle. -/
def rawCode (G : GaussDiagramB n) : RawPD :=
  RawPD.ofNext (G.positiveSwap.trans (G.next.trans G.positiveSwap))
    (fun c => decide (G.sign c ≠ 1))
    (Finset.univ.filter fun i => (G.circle i).length = 0).card

/-- The orientation of the raw code of a Gauss diagram along its circles. -/
def rawCodeOrientation (G : GaussDiagramB n) : G.rawCode.Orientation :=
  RawPD.ofNextOrientation _ _ _

/-- The raw code of a Gauss diagram of a plane diagram is marked on the plane diagram. -/
theorem isMarking_rawCode {D : PlaneDiagram n} {G : GaussDiagramB n} (hG : D.HasGaussDiagram G) :
    ∃ (comp : G.rawCode.Dart → Fin n) (par : G.rawCode.Dart → ℝ),
      G.rawCode.IsMarking G.rawCodeOrientation D comp par := by
  classical
  obtain ⟨ends, θ, hc, hsort, hθ, harrow, hall⟩ := hG
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hmem : ∀ e i, e ∈ G.circle i ↔ e ∈ ends i := fun e i => by rw [hc i, Cycle.mem_coe_iff]
  choose on hon using G.mem_iff
  have hon' : ∀ e, e ∈ ends (on e) := fun e => (hmem e _).1 ((hon e _).2 rfl)
  have hon_eq : ∀ e i, e ∈ ends i → i = on e := fun e i h => (hon e i).1 ((hmem e i).2 h)
  have hA : ∀ a, (D (on (a, false)) (θ (a, false)) = D (on (a, true)) (θ (a, true)) ∧
      D.IsOver (on (a, false)) (θ (a, false)) ∧ ¬ D.IsOver (on (a, true)) (θ (a, true))) ∧
      (G.sign a = 1 ↔ D.localWrithe (D (on (a, false)) (θ (a, false))) = 1) :=
    fun a => harrow a _ _ (hon' _) (hon' _)
  have hne : ∀ a, ¬ SameParam (on (a, false)) (on (a, true)) (θ (a, false)) (θ (a, true)) :=
    fun a => D.not_sameParam_of_over (hA a).1.2.1 (hA a).1.2.2
  have hdet : ∀ a, G.sign a = 1 ↔ 0 < planeDet (deriv (D (on (a, false))) (θ (a, false)))
      (deriv (D (on (a, true))) (θ (a, true))) := fun a => by
    rw [(hA a).2, D.localWrithe_of_over (hA a).1.1 (hne a) (hA a).1.2.1]
    split_ifs with h <;> simp [h]
  have hval : ∀ a b, D (on (a, b)) (θ (a, b)) = D (on (a, false)) (θ (a, false)) := fun a b => by
    cases b
    · rfl
    · exact (hA a).1.1.symm
  -- every parameter of a crossing is that of an arrow end, up to periods
  have hX : ∀ i s, D i s ∈ D.crossings → ∃ e, SameParam i (on e) s (θ e) := by
    intro i s hs
    obtain ⟨i', j', s', t', h1, h2, h3⟩ := D.mem_crossings_iff.1 hs
    obtain ⟨j, t, hst, hnst⟩ : ∃ j t, D i s = D j t ∧ ¬ SameParam i j s t := by
      by_cases hs' : SameParam i i' s s'
      · exact ⟨j', t', h2.symm, fun h => h3 (hs'.symm.trans h)⟩
      · exact ⟨i', s', h1.symm, hs'⟩
    obtain ⟨s₀, hs₀, hss⟩ := PlaneDiagram.exists_sameParam_mem_Ico i s
    obtain ⟨t₀, ht₀, htt⟩ := PlaneDiagram.exists_sameParam_mem_Ico j t
    have hD₀ : D i s₀ = D j t₀ := by
      rw [← D.apply_eq_of_sameParam hss, ← D.apply_eq_of_sameParam htt, hst]
    have hn₀ : ¬ SameParam i j s₀ t₀ := fun h => hnst (hss.trans (h.trans htt.symm))
    by_cases ho : D.IsOver i s₀
    · obtain ⟨a, ha, -, ea, -⟩ := hall i s₀ j t₀ hs₀.1 hs₀.2 ht₀.1 ht₀.2
        ⟨hD₀, ho, (D.isOver_xor hD₀ hn₀).1 ho⟩
      refine ⟨(a, false), ?_⟩
      rw [← hon_eq _ _ ha, ea]
      exact hss
    · obtain ⟨a, -, ha, -, ea⟩ := hall j t₀ i s₀ ht₀.1 ht₀.2 hs₀.1 hs₀.2
        ⟨hD₀.symm, not_not.1 fun h => ho ((D.isOver_xor hD₀ hn₀).2 h), ho⟩
      refine ⟨(a, true), ?_⟩
      rw [← hon_eq _ _ ha, ea]
      exact hss
  set E := G.positiveSwap
  have hE1 : ∀ q, (E q).1 = q.1 := fun q => rfl
  have hEpos : ∀ c b, G.sign c = 1 → E (c, b) = (c, b) := fun c b h => by
    show (c, if G.sign c = 1 then b else !b) = _
    rw [if_pos h]
  have hEneg : ∀ c b, ¬ G.sign c = 1 → E (c, b) = (c, !b) := fun c b h => by
    show (c, if G.sign c = 1 then b else !b) = _
    rw [if_neg h]
  have hEE : ∀ q, E (E q) = q := fun q => by
    by_cases h : G.sign q.1 = 1
    · rw [show q = (q.1, q.2) from rfl, hEpos _ _ h, hEpos _ _ h]
    · rw [show q = (q.1, q.2) from rfl, hEneg _ _ h, hEneg _ _ h, Bool.not_not]
  let P : Fin G.arrows × ZMod 4 → Fin G.arrows × Bool := fun d => E (d.1, RawPD.dartStrand d.2)
  have e0 : RawPD.dartStrand 0 = false := by decide
  have e1 : RawPD.dartStrand 1 = true := by decide
  have hP1 : ∀ d, (P d).1 = d.1 := fun d => rfl
  have hvalP : ∀ d, D (on (P d)) (θ (P d)) = D (on (d.1, false)) (θ (d.1, false)) := fun d => by
    rw [show P d = ((P d).1, (P d).2) from rfl, hval, hP1]
  refine ⟨fun d => on (P d), fun d => θ (P d), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro (d : Fin G.arrows × ZMod 4)
    show on (E (d.1, RawPD.dartStrand (d.2 + 2))) = on (P d) ∧
      θ (E (d.1, RawPD.dartStrand (d.2 + 2))) = θ (P d)
    rw [RawPD.dartStrand_add_two]
    exact ⟨rfl, rfl⟩
  · intro (c : Fin G.arrows)
    refine ⟨(hvalP (c, 0)).trans (hvalP (c, 1)).symm, ?_⟩
    show ¬ SameParam (on (E (c, RawPD.dartStrand 0))) (on (E (c, RawPD.dartStrand 1)))
      (θ (E (c, RawPD.dartStrand 0))) (θ (E (c, RawPD.dartStrand 1)))
    rw [e0, e1]
    by_cases h : G.sign c = 1
    · rw [hEpos _ _ h, hEpos _ _ h]
      exact hne c
    · rw [hEneg _ _ h, hEneg _ _ h]
      exact fun h' => hne c h'.symm
  · intro (c : Fin G.arrows)
    refine (iff_of_eq (congrArg (· = true) (RawPD.oddOver_ofNext _ _ _ c))).trans ?_
    show decide (G.sign c ≠ 1) = true ↔
      D.IsOver (on (E (c, RawPD.dartStrand 1))) (θ (E (c, RawPD.dartStrand 1)))
    rw [e1, decide_eq_true_iff]
    by_cases h : G.sign c = 1
    · rw [hEpos _ _ h]
      exact iff_of_false (fun h' => h' h) (hA c).1.2.2
    · rw [hEneg _ _ h]
      exact iff_of_true h (hA c).1.2.1
  · intro (c : Fin G.arrows)
    show RawPD.dartLeaves 0 = RawPD.dartLeaves 1 ↔
      0 < planeDet (deriv (D (on (E (c, RawPD.dartStrand 0)))) (θ (E (c, RawPD.dartStrand 0))))
        (deriv (D (on (E (c, RawPD.dartStrand 1)))) (θ (E (c, RawPD.dartStrand 1))))
    rw [e0, e1]
    refine iff_of_true (by decide) ?_
    by_cases h : G.sign c = 1
    · rw [hEpos _ _ h, hEpos _ _ h]
      exact (hdet c).1 h
    · rw [hEneg _ _ h, hEneg _ _ h, planeDet_swap]
      have h0 := D.planeDet_deriv_ne_zero (hA c).1.1 (hne c)
      have h1 := not_lt.1 fun h' => h ((hdet c).2 h')
      simp only [Bool.not_false, Bool.not_true] at *
      linarith [lt_of_le_of_ne h1 h0]
  · show Set.BijOn (fun c : Fin G.arrows => D (on (P (c, 0))) (θ (P (c, 0)))) Set.univ D.crossings
    refine ⟨fun c _ => ?_, fun c _ c' _ h => ?_, fun p hp => ?_⟩
    · show D (on (P (c, 0))) (θ (P (c, 0))) ∈ D.crossings
      rw [hvalP]
      exact D.mem_crossings (hA c).1.1 (hne c)
    · have h' : D (on (P (c, 0))) (θ (P (c, 0))) = D (on (P (c', 0))) (θ (P (c', 0))) := h
      rw [hvalP, hvalP] at h'
      -- of the three parameters over the point two agree, and tails are the overcrossing ones
      rcases D.sameParam_or_sameParam (hA c).1.1 h'.symm (hne c) with h2 | h2
      · obtain ⟨hi, z, hz⟩ := h2
        have hz0 : θ (c', false) = θ (c, false) := by
          have a1 := hθ (c', false)
          have a2 := hθ (c, false)
          have h3 : z = 0 := by
            by_contra hz'
            rcases lt_or_gt_of_ne hz' with hl | hl
            · have : (z : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hl
              nlinarith
            · have : (1 : ℝ) ≤ z := by exact_mod_cast Int.add_one_le_of_lt hl
              nlinarith
          subst h3
          simp only [Int.cast_zero, zero_mul] at hz
          linarith
        have hm : (c', false) ∈ ends (on (c, false)) := hi ▸ hon' (c', false)
        exact (congrArg Prod.fst (eq_of_pairwise_lt_of_eq (hsort _) hm (hon' (c, false)) hz0)).symm
      · exact absurd ((D.over_iff_of_sameParam h2).1 (hA c').1.2.1) (hA c).1.2.2
    · obtain ⟨i, j, s, t, h1, h2, h3⟩ := D.mem_crossings_iff.1 hp
      obtain ⟨e, he⟩ := hX i s (h1 ▸ hp)
      refine ⟨e.1, Set.mem_univ _, ?_⟩
      show D (on (P (e.1, 0))) (θ (P (e.1, 0))) = p
      rw [hvalP, ← hval e.1 e.2, ← h1]
      exact (D.apply_eq_of_sameParam he).symm
  · intro (d : Fin G.arrows × ZMod 4) hd
    have hd' : RawPD.dartLeaves d.2 = true := hd
    obtain ⟨k, hk1, hk2, hk3⟩ :=
      exists_next_window (hsort (on (P d))) (fun e _ => hθ e) (hon' (P d))
    have hnext : G.next (P d) = (ends (on (P d))).next (P d) (hon' (P d)) :=
      G.next_eq_list_next hc (hon' (P d))
    have hedge : P (G.rawCode.edge d) = G.next (P d) := by
      have e : G.rawCode.edge d = RawPD.passageDart
          ((E.trans (G.next.trans E)) (d.1, RawPD.dartStrand d.2)) false := if_pos hd'
      rw [e]
      show E ((RawPD.passageDart _ false).1, RawPD.dartStrand (RawPD.passageDart _ false).2) = _
      rw [RawPD.passage_passageDart]
      exact hEE _
    refine ⟨θ ((ends (on (P d))).next (P d) (hon' (P d))) + k * (2 * Real.pi) - θ (P d),
      by linarith, ?_, fun u hu hcross => ?_⟩
    · show SameParam (on (P (G.rawCode.edge d))) (on (P d)) (θ (P (G.rawCode.edge d))) _
      rw [hedge, hnext]
      exact ⟨(hon_eq _ _ (List.next_mem _ _ _)).symm, -k, by push_cast; ring⟩
    · obtain ⟨e, hi, z, hz⟩ := hX _ _ hcross
      have hi' : on (P d) = on e := hi
      have hem : e ∈ ends (on (P d)) := hi'.symm ▸ hon' e
      exact hk3 e hem z ⟨by linarith [hu.1], by linarith [hu.2]⟩
  · show (Finset.univ.filter fun i => (G.circle i).length = 0).card =
      Nat.card {i : Fin n // ∀ t, D i t ∉ D.crossings}
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [show (G.circle i).length = (ends i).length by rw [hc i]; rfl, List.length_eq_zero_iff]
    constructor
    · intro h t ht
      obtain ⟨e, hi, -⟩ := hX i t ht
      have := hi ▸ hon' e
      rw [h] at this
      exact List.not_mem_nil this
    · intro h
      rcases hl : ends i with _ | ⟨e, l⟩
      · rfl
      · have he := hon_eq e i (by rw [hl]; exact List.mem_cons_self)
        refine absurd ?_ (h (θ e))
        rw [he, ← Prod.mk.eta (p := e), hval]
        exact D.mem_crossings (hA e.1).1.1 (hne e.1)

/-- The raw code of a Gauss diagram of a plane diagram satisfies Euler's formula for the sphere. -/
theorem isPlanar_rawCode {D : PlaneDiagram n} {G : GaussDiagramB n} (hG : D.HasGaussDiagram G) :
    G.rawCode.IsPlanar := by
  obtain ⟨comp, par, h⟩ := isMarking_rawCode hG
  exact h.isPlanar

end GaussDiagramB

end
