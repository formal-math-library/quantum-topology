/-
The crossings of a marked code seen from numbered passages.
-/
import Canon.Diagram.Resolve
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.FloerLinks.GrigsbyNi.Seam.RayArcs

/-!
# The passages of numbered crossings in a marked code

Every passage through a numbered crossing has one outgoing dart, which starts its arc and is
opposite to the dart that ends the arc before.  The crossings of the code are numbered by this,
and the oriented state is given by the turn from the lower to the upper velocity.

## Main results

* `FloerLinks.GrigsbyNi.Seam.IsRayData.exists_passages`.
* `FloerLinks.GrigsbyNi.Seam.smooth_eq_or`: the smoothing of a crossing in terms of directions.
-/

open Diagram Reidemeister

namespace FloerLinks.GrigsbyNi.Seam

variable {k n m : ℕ}

variable {D : PD} {o : D.Orientation}

/-- **The smoothing of a crossing in terms of directions**: along the strands in the oriented
state, where the outgoing end of one strand goes to the incoming end of the other. -/
theorem smooth_eq_or {d e : D.Dart} (hd : o.out d = true) (he : o.out e = true) (h : e.1 = d.1)
    (hne : e ≠ d) (s : D.State) :
    D.smooth s d = if s d.1 = D.orientedState o d.1 then D.opp e else e := by
  obtain ⟨c, i⟩ := d
  obtain ⟨c', j⟩ := e
  obtain rfl : c' = c := h
  have key : ∀ (f : ZMod 4 → Bool) (v sc : Bool) (i j : ZMod 4), (∀ a, f (a + 2) = !f a) →
      f i = true → f j = true → i ≠ j →
      (if (decide (i = 1 ∨ i = 3) == v) = sc then i + 1 else i - 1) =
        if sc = ((f 0 == f 1) == v) then j + 2 else j := by decide
  have hk := key (fun a => o.out (c', a)) (D.oddOver c') (s c') i j (fun a => o.out_opp (c', a))
    hd he fun hij => hne (by rw [hij])
  rw [D.orientedState_apply, PD.smooth, D.isOver_eq]
  simp only [PD.opp]
  rw [← apply_ite (fun a : ZMod 4 => (c', a)), ← apply_ite (fun a : ZMod 4 => (c', a)), hk]

variable {P : PlaneDiagram k} {comp : D.Dart → Fin k} {par : D.Dart → ℝ}
  {loop : Fin D.loops → Fin k} {α : ℝ} {x : Fin n → Fin k × ℝ}
  {pt : Fin m → Bool → Fin k × ℝ}

/-- An arc at a crossing starts at an outgoing dart there. -/
theorem IsArcAt.exists_out (hfree : ∀ l t, P (loop l) t ∉ P.crossings) {y : Fin k × ℝ}
    {a : D.Edge} (h : IsArcAt D o P comp par loop y a) (hy : P y.1 y.2 ∈ P.crossings) :
    ∃ d, o.out d = true ∧ a = D.edgeOf d ∧ SameParam (comp d) y.1 (par d) y.2 := by
  rcases h with ⟨d, hd, rfl, θ, hθ, hs, hf⟩ | ⟨l, hl, -⟩
  · rcases hθ.lt_or_eq with hlt | heq
    · exact absurd (P.apply_eq_of_sameParam hs ▸ hy) (hf θ ⟨hlt, le_rfl⟩)
    · subst heq
      exact ⟨d, hd, rfl, by simpa using hs⟩
  · exact absurd (hl ▸ hy) (hfree l _)

/-- **The passages of a marked code.** -/
theorem IsRayData.exists_passages (h : IsRayData P α x pt) (hm : D.IsMarking o P comp par)
    (hloop : ∀ i, (∀ t, P i t ∉ P.crossings) → ∃ l, loop l = i)
    (hfree : ∀ l t, P (loop l) t ∉ P.crossings) :
    ∃ (π : Fin m ≃ D.Crossing) (out : Fin m → Bool → D.Dart),
      (∀ c b, o.out (out c b) = true ∧ (out c b).1 = π c ∧
        SameParam (comp (out c b)) (pt c b).1 (par (out c b)) (pt c b).2) ∧
      (∀ c b, out c (!b) ≠ out c b) ∧
      (∀ d, o.out d = true → ∃ c b, d = out c b) ∧
      ∀ c, D.orientedState o (π c) = decide (0 <
        planeDet (deriv (P (pt c false).1) (pt c false).2)
          (deriv (P (pt c true).1) (pt c true).2)) := by
  classical
  have hex : ∀ c b, ∃ d, o.out d = true ∧
      SameParam (comp d) (pt c b).1 (par d) (pt c b).2 := fun c b => by
    obtain ⟨a, ha⟩ := exists_isArcAt hm hloop (pt c b).1 (pt c b).2
    obtain ⟨d, hd, -, hs⟩ := ha.exists_out hfree (h.mem_crossings c b)
    exact ⟨d, hd, hs⟩
  choose out hout hpar using hex
  have hcr : ∀ c b, P (comp ((out c b).1, 0)) (par ((out c b).1, 0)) =
      P (pt c true).1 (pt c true).2 := fun c b => by
    rw [← hm.apply_dart_eq, P.apply_eq_of_sameParam (hpar c b), h.apply_eq]
  have hsame : ∀ c b, (out c b).1 = (out c true).1 := fun c b =>
    hm.2.2.2.2.1.injOn (Set.mem_univ _) (Set.mem_univ _) ((hcr c b).trans (hcr c true).symm)
  have hall : ∀ d, o.out d = true → ∃ c b, d = out c b := fun d hd => by
    obtain ⟨c, b, hcb⟩ := h.exists_node (hm.mem_crossings d)
    refine ⟨c, b, ?_⟩
    rcases hm.eq_or_eq_opp (d := out c b) (d' := d) ((hpar c b).trans (samePoint_iff.1 hcb).symm)
      with h1 | h1
    · exact h1
    · rw [h1, o.out_opp, hout] at hd
      exact absurd hd Bool.false_ne_true
  have hbij : Function.Bijective fun c => (out c true).1 := by
    refine ⟨fun c c' he => h.bij.injOn (Set.mem_univ c) (Set.mem_univ c') ?_, fun c' => ?_⟩
    · exact (hcr c true).symm.trans ((congrArg (fun e => P (comp (e, 0)) (par (e, 0))) he).trans
        (hcr c' true))
    · obtain ⟨c, b, hcb⟩ : ∃ c b, (out c b).1 = c' := by
        cases hd : o.out (c', (0 : ZMod 4))
        · obtain ⟨c, b, hcb⟩ := hall (D.opp (c', 0)) (by rw [o.out_opp, hd]; rfl)
          exact ⟨c, b, by rw [← hcb]; rfl⟩
        · obtain ⟨c, b, hcb⟩ := hall (c', 0) hd
          exact ⟨c, b, by rw [← hcb]⟩
      exact ⟨c, (hsame c b).symm.trans hcb⟩
  have hne : ∀ c b, out c (!b) ≠ out c b := fun c b he => by
    have hs := ((hpar c b).symm.trans (he ▸ hpar c (!b)) :)
    cases b
    · exact h.branches c hs.symm
    · exact h.branches c hs
  refine ⟨Equiv.ofBijective _ hbij, out, fun c b => ⟨hout c b, hsame c b, hpar c b⟩, hne, hall,
    fun c => ?_⟩
  set c' := (out c true).1 with hc'
  show D.orientedState o c' = _
  rw [D.orientedState_apply]
  -- the darts `0` and `1` are on the two branches
  have hv := (hm.2.1 c').2
  have hP : P (pt c true).1 (pt c true).2 = P (comp (c', 0)) (par (c', 0)) := (hcr c true).symm
  have hxor := P.isOver_xor (h.shadow c) (h.branches c)
  have hnz := planeDet_ne_zero_of_linearIndependent
    (P.transversal (h.shadow c) (h.branches c))
  have hsgn := hm.2.2.2.1 c'
  have hov := hm.2.2.1 c'
  rcases P.sameParam_or_sameParam (h.shadow c) hP.symm (h.branches c) with h0 | h0 <;>
    rcases P.sameParam_or_sameParam (h.shadow c)
      (hP.trans (hm.2.1 c').1).symm (h.branches c) with h1 | h1
  · exact absurd (h0.trans h1.symm) hv
  · rw [P.deriv_eq_of_sameParam h0, P.deriv_eq_of_sameParam h1] at hsgn
    rw [P.over_iff_of_sameParam h1] at hov
    have hf : D.oddOver c' = false :=
      Bool.eq_false_iff.2 fun e => hxor.1 (h.over c) (hov.1 e)
    rw [hf, beq_false, planeDet_swap]
    rcases lt_or_gt_of_ne hnz with hlt | hgt
    · rw [beq_eq_false_iff_ne.2 fun e => (hsgn.1 e).not_gt hlt]
      simp [hlt]
    · rw [hsgn.2 hgt]
      simp [hgt.le]
  · rw [P.deriv_eq_of_sameParam h0, P.deriv_eq_of_sameParam h1] at hsgn
    rw [P.over_iff_of_sameParam h1] at hov
    rw [hov.2 (h.over c), beq_true, Bool.beq_eq_decide_eq, decide_eq_decide]
    exact hsgn
  · exact absurd (h0.trans h1.symm) hv

end FloerLinks.GrigsbyNi.Seam
