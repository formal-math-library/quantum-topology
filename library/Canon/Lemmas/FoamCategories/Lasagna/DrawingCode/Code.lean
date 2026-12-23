/-
The code of the projection of a link is read off every drawing of the link.
-/
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.FloerLinks.Picture.CrossingSign

/-!
# The code of a drawn link

A diagram drawn on a link and the projection of the link have the same double points, the same
signs, the same arcs and the same components without crossings. So the code of the projection is
read off the diagram, and every drawn link has a code.

* `Supplements.DrawingCode.isCodedBy`: the code of the projection is read off every drawing.
* `Supplements.DrawingCode.exists_code`: every drawn link has a code.
-/

open Set Function GlFoam FoamCat FoamCat.DrawingCode
open Diagram (planeDet PD PlaneDiagram SameParam)
open scoped Manifold ContDiff

noncomputable section

namespace Supplements.DrawingCode

variable {n : ℕ} {D : DrawnDiagram}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {Q : PlaneDiagram n}

/-- Points of the link with one projection are over one point of the plane diagram. -/
theorem apply_eq_iff (hQ : Q.IsProjectionOf L) {i j : Fin n} {s t : ℝ} :
    Q i s = Q j t ↔ planeProj (L i s) = planeProj (L j t) := by
  rw [hQ.1, hQ.1]
  simp only [planeProj, Prod.mk.injEq, Diagram.vertProj]
  constructor
  · intro e
    exact ⟨by simpa using congrFun (congrArg WithLp.ofLp e) 0,
      by simpa using congrFun (congrArg WithLp.ofLp e) 1⟩
  · rintro ⟨e₀, e₁⟩
    rw [e₀, e₁]

/-- Parameters of one point of the link. -/
theorem link_eq_iff {i j : Fin n} {s t : ℝ} : L i s = L j t ↔ SameParam i j s t := by
  refine ⟨L.injective, ?_⟩
  rintro ⟨rfl, k, hk⟩
  rw [show s = t + k * (2 * Real.pi) by linarith]
  exact (L.periodic i).int_mul k _

/-- The double points of the link are over the crossings of its projection. -/
theorem mem_crossings_iff (hQ : Q.IsProjectionOf L) {i : Fin n} {t : ℝ} :
    Q i t ∈ Q.crossings ↔ IsDouble L (L i t) := by
  constructor
  · rintro ⟨i₁, i₂, s₁, s₂, h₁, h₂, hne⟩
    refine ⟨mem_iUnion.2 ⟨i, t, rfl⟩, ?_⟩
    by_cases e : L i₁ s₁ = L i t
    · exact ⟨L i₂ s₂, mem_iUnion.2 ⟨i₂, s₂, rfl⟩,
        fun e' => hne (link_eq_iff.1 (e.trans e'.symm)), (apply_eq_iff hQ).1 h₂⟩
    · exact ⟨L i₁ s₁, mem_iUnion.2 ⟨i₁, s₁, rfl⟩, e, (apply_eq_iff hQ).1 h₁⟩
  · rintro ⟨-, y, hy, hne, e⟩
    obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hy
    exact ⟨j, i, s, t, (apply_eq_iff hQ).2 e, rfl, fun h => hne (link_eq_iff.2 h)⟩

section marking

variable {P : PD} {o : P.Orientation} {comp : P.Dart → Fin n} {par : P.Dart → ℝ}
  (hQ : Q.IsProjectionOf L) (hm : P.IsMarking o Q comp par)

variable (L comp par) in
/-- The point of the link at which a dart of the code sits. -/
def dartPoint (d : P.Dart) : EuclideanSpace ℝ (Fin 3) := L (comp d) (par d)

include hm

/-- Opposite darts sit at one point. -/
theorem dartPoint_opp (d : P.Dart) : dartPoint L comp par (P.opp d) = dartPoint L comp par d := by
  rw [dartPoint, dartPoint, hm.comp_opp, hm.par_opp]

include hQ

/-- Darts that follow each other around a crossing sit at two points over one point of the plane. -/
theorem dartPoint_rot (d : P.Dart) : dartPoint L comp par (P.rot d) ≠ dartPoint L comp par d ∧
    planeProj (dartPoint L comp par (P.rot d)) = planeProj (dartPoint L comp par d) := by
  obtain ⟨c, i⟩ := d
  have h₀ : dartPoint L comp par (c, 1) ≠ dartPoint L comp par (c, 0) ∧
      planeProj (dartPoint L comp par (c, 1)) = planeProj (dartPoint L comp par (c, 0)) :=
    ⟨fun e => hm.not_sameParam c (link_eq_iff.1 e.symm), ((apply_eq_iff hQ).1 (hm.apply_eq c)).symm⟩
  have h₂ : dartPoint L comp par (c, 2) = dartPoint L comp par (c, 0) := dartPoint_opp hm (c, 0)
  have h₃ : dartPoint L comp par (c, 3) = dartPoint L comp par (c, 1) := dartPoint_opp hm (c, 1)
  have key : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases key i with rfl | rfl | rfl | rfl
  · exact h₀
  · change dartPoint L comp par (c, 2) ≠ _ ∧ planeProj (dartPoint L comp par (c, 2)) = _
    rw [h₂]
    exact ⟨h₀.1.symm, h₀.2.symm⟩
  · change dartPoint L comp par (c, 3) ≠ _ ∧ planeProj (dartPoint L comp par (c, 3)) = _
    rwa [h₂, h₃]
  · change dartPoint L comp par (c, 0) ≠ _ ∧ planeProj (dartPoint L comp par (c, 0)) = _
    rw [h₃]
    exact ⟨h₀.1.symm, h₀.2.symm⟩

/-- Darts sit at double points. -/
theorem isDouble_dartPoint (d : P.Dart) : IsDouble L (dartPoint L comp par d) :=
  ⟨mem_iUnion.2 ⟨_, _, rfl⟩, _, mem_iUnion.2 ⟨comp (P.rot d), par (P.rot d), rfl⟩,
    (dartPoint_rot hQ hm d).1, (dartPoint_rot hQ hm d).2⟩

/-- The link leads from a dart that goes out to the other end of its arc. -/
theorem isNextDouble_edge {d : P.Dart} (hd : o.out d = true) :
    IsNextDouble L (dartPoint L comp par d) (dartPoint L comp par (P.edge d)) := by
  obtain ⟨δ, hδ, hs, hno⟩ := hm.2.2.2.2.2.1 d hd
  refine ⟨comp d, par d, δ, hδ, rfl, (link_eq_iff.2 hs).symm, isDouble_dartPoint hQ hm _,
    fun r hr hr' => hno (r - par d) ⟨by linarith [hr.1], by linarith [hr.2]⟩ ?_⟩
  rw [add_sub_cancel]
  exact (mem_crossings_iff hQ).2 hr'

/-- A dart lies on the overcrossing strand when its point is the higher one. -/
theorem isOver_iff (d : P.Dart) : P.isOver d = true ↔
    dartPoint L comp par (P.rot d) 2 < dartPoint L comp par d 2 := by
  obtain ⟨c, i⟩ := d
  have e := hm.apply_eq c
  have ne := hm.not_sameParam c
  have h₂ : dartPoint L comp par (c, 2) = dartPoint L comp par (c, 0) := dartPoint_opp hm (c, 0)
  have h₃ : dartPoint L comp par (c, 3) = dartPoint L comp par (c, 1) := dartPoint_opp hm (c, 1)
  have o₁ : P.isOver (c, 1) = true ↔
      dartPoint L comp par (c, 0) 2 < dartPoint L comp par (c, 1) 2 :=
    (hm.oddOver_iff c).trans (hQ.2 _ _ _ _ e.symm fun h => ne h.symm)
  have r₀ : P.isOver (c, 1) = !P.isOver (c, 0) := P.isOver_rot c 0
  have r₁ : P.isOver (c, 2) = !P.isOver (c, 1) := P.isOver_rot c 1
  have r₂ : P.isOver (c, 3) = !P.isOver (c, 2) := P.isOver_rot c 2
  have o₀ : P.isOver (c, 0) = true ↔
      dartPoint L comp par (c, 1) 2 < dartPoint L comp par (c, 0) 2 := by
    refine Iff.trans ?_ (hQ.2 _ _ _ _ e ne)
    rw [Q.isOver_xor e ne, ← hm.oddOver_iff c, PD.oddOver, r₀]
    simp
  have key : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases key i with rfl | rfl | rfl | rfl
  · exact o₀
  · change _ ↔ dartPoint L comp par (c, 2) 2 < _
    rwa [h₂]
  · change _ ↔ dartPoint L comp par (c, 3) 2 < _
    rw [h₂, h₃, ← o₀, r₁, r₀, Bool.not_not]
  · change _ ↔ dartPoint L comp par (c, 0) 2 < _
    rw [h₃, ← o₁, r₂, r₁, Bool.not_not]

omit hQ in
/-- The velocities at two darts that come in, one after the other, are a positive basis. -/
theorem planeDet_pos {c : P.Crossing} {a : ZMod 4} (h₀ : o.out (c, a) = false)
    (h₁ : o.out (c, a + 1) = false) :
    0 < planeDet (deriv (Q (comp (c, a))) (par (c, a)))
      (deriv (Q (comp (c, a + 1))) (par (c, a + 1))) := by
  have c₂ : comp (c, 2) = comp (c, 0) := hm.comp_opp (c, 0)
  have c₃ : comp (c, 3) = comp (c, 1) := hm.comp_opp (c, 1)
  have p₂ : par (c, 2) = par (c, 0) := hm.par_opp (c, 0)
  have p₃ : par (c, 3) = par (c, 1) := hm.par_opp (c, 1)
  have o₂ : o.out (c, 2) = !o.out (c, 0) := o.out_opp (c, 0)
  have o₃ : o.out (c, 3) = !o.out (c, 1) := o.out_opp (c, 1)
  have hout := hm.out_eq_iff c
  have hne := Q.planeDet_deriv_ne_zero (hm.apply_eq c) (hm.not_sameParam c)
  have key : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases key a with rfl | rfl | rfl | rfl
  · exact hout.1 (h₀.trans h₁.symm)
  · change o.out (c, 2) = false at h₁
    change 0 < planeDet _ (deriv (Q (comp (c, 2))) (par (c, 2)))
    rw [c₂, p₂, Diagram.planeDet_swap, neg_pos]
    refine lt_of_le_of_ne (not_lt.1 fun h => ?_) hne
    rw [← hout, h₀] at h
    simp [o₂, h] at h₁
  · change o.out (c, 3) = false at h₁
    change 0 < planeDet _ (deriv (Q (comp (c, 3))) (par (c, 3)))
    rw [c₂, p₂, c₃, p₃, ← hout]
    rw [o₂] at h₀
    rw [o₃] at h₁
    simpa using h₀.trans h₁.symm
  · change o.out (c, 0) = false at h₁
    change 0 < planeDet _ (deriv (Q (comp (c, 0))) (par (c, 0)))
    rw [c₃, p₃, Diagram.planeDet_swap, neg_pos]
    refine lt_of_le_of_ne (not_lt.1 fun h => ?_) hne
    rw [← hout, h₁] at h
    simp [o₃, ← h] at h₀

end marking

/-- Two darts that follow each other come in. -/
theorem exists_incoming {P : PD} (o : P.Orientation) (c : P.Crossing) :
    ∃ a : ZMod 4, o.out (c, a) = false ∧ o.out (c, a + 1) = false := by
  have h₂ : o.out (c, 2) = !o.out (c, 0) := o.out_opp (c, 0)
  have h₃ : o.out (c, 3) = !o.out (c, 1) := o.out_opp (c, 1)
  rcases e₀ : o.out (c, 0) with - | - <;> rcases e₁ : o.out (c, 1) with - | - <;>
    rw [e₀] at h₂ <;> rw [e₁] at h₃
  · exact ⟨0, e₀, e₁⟩
  · exact ⟨3, h₃, e₀⟩
  · exact ⟨1, e₁, h₂⟩
  · exact ⟨2, h₂, h₃⟩

/-- The directions of the two strands of a crossing, the one from the lower left first, are a
positive basis. -/
theorem det2_strand_pos (c : Fin D.numCrossings) :
    0 < det2 (D.head (D.strand (c, true)) - D.tail (D.strand (c, true)))
      (D.head (D.strand (c, false)) - D.tail (D.strand (c, false))) := by
  rcases D.strands c with ⟨hp, hl, hr⟩ | ⟨hp, hl, hr⟩ <;>
    simp only [DrawnDiagram.strand, cond_true, cond_false, hl, hr]
  · exact hp
  · have hne := (D.crosses c).1
    have := lt_of_le_of_ne (not_lt.1 hp) hne
    simp only [det2] at this ⊢
    linarith

/-- **The code of the projection of a link is read off every drawing of the link.** -/
theorem isCodedBy {P : PD} {o : P.Orientation} (hd : Draws D L h) (hQ : Q.IsProjectionOf L)
    (hP : P.Presents o Q) : D.IsCodedBy P o := by
  obtain ⟨comp, par, hm⟩ := hP
  obtain ⟨comp', u, H⟩ := exists_isTracing hd
  choose s hs using fun d => H.exists_eq_strandPoint (isDouble_dartPoint hQ hm d)
  choose k hk using exists_incoming o
  -- the crossings
  have hcross : ∀ {x y : Fin D.numCrossings × Bool},
      planeProj (H.strandPoint x) = planeProj (H.strandPoint y) → x.1 = y.1 := by
    intro x y e
    obtain ⟨p, hp, -⟩ := Placement.exists_crossPoint x.1
    obtain ⟨q, hq, -⟩ := Placement.exists_crossPoint y.1
    rw [H.planeProj_strandPoint x hp, H.planeProj_strandPoint y hq] at e
    exact Placement.crossPoint_injective hp (h.injective e ▸ hq)
  have hrot : ∀ d, (s (P.rot d)).1 = (s d).1 := fun d => hcross (by
    rw [hs, hs]
    exact (dartPoint_rot hQ hm d).2)
  have hfst : ∀ c i, (s (c, i)).1 = (s (c, 0)).1 := fun c i => by
    have h₁ := hrot (c, 0)
    have h₂ := (hrot (c, 1)).trans h₁
    have h₃ := (hrot (c, 2)).trans h₂
    have key : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    rcases key i with rfl | rfl | rfl | rfl
    exacts [rfl, h₁, h₂, h₃]
  have hσ : Bijective fun c : P.Crossing => (s (c, 0)).1 := by
    constructor
    · intro c c' e
      replace e : (s (c, 0)).1 = (s (c', 0)).1 := e
      obtain ⟨p, hp, -⟩ := Placement.exists_crossPoint (s (c, 0)).1
      refine hm.bijOn.injOn (mem_univ c) (mem_univ c') ((apply_eq_iff hQ).2 ?_)
      change planeProj (dartPoint L comp par (c, 0)) = planeProj (dartPoint L comp par (c', 0))
      rw [← hs, ← hs, H.planeProj_strandPoint _ hp, H.planeProj_strandPoint _ (e ▸ hp)]
    · intro c
      obtain ⟨c', -, e⟩ := hm.bijOn.surjOn
        ((mem_crossings_iff hQ).2 (H.isDouble_strandPoint (c, true)))
      refine ⟨c', (hcross ?_ : _ = (c, true).1)⟩
      rw [hs]
      exact (apply_eq_iff hQ).1 e
  -- the strand from the lower left
  have hstrand : ∀ c, s (c, k c) = ((s (c, 0)).1, true) ∧
      s (c, k c + 1) = ((s (c, 0)).1, false) := by
    intro c
    obtain ⟨l, hl⟩ : ∃ l, s (c, k c) = ((s (c, 0)).1, l) :=
      ⟨(s (c, k c)).2, Prod.ext (hfst c _) rfl⟩
    have hl' : s (c, k c + 1) = ((s (c, 0)).1, !l) := by
      refine Prod.ext (hfst c _) ((Bool.eq_not).2 fun e => (dartPoint_rot hQ hm (c, k c)).1 ?_)
      rw [← hs, ← hs]
      exact congrArg _ (Prod.ext (hrot _) (e.trans (congrArg Prod.snd hl).symm))
    have hderiv : ∀ {d x}, s d = x →
        deriv (Q (comp' (D.strand x))) (u (D.strand x) (H.crossParam x)) =
          deriv (Q (comp d)) (par d) := fun {d x} e =>
      Q.deriv_eq_of_sameParam (link_eq_iff.1 (e ▸ hs d))
    have hpos := (FloerLinks.Picture.det2_pos_iff_planeDet H hQ (s (c, 0)).1 l).2 (by
      rw [hderiv hl, hderiv hl']
      exact planeDet_pos hm (hk c).1 (hk c).2)
    cases l
    · have := det2_strand_pos (s (c, 0)).1
      simp only [det2, Bool.not_false] at this hpos
      linarith
    · exact ⟨hl, hl'⟩
  -- the darts that come in
  have hs' : ∀ c l, s (c, k c + bif l then 0 else 1) = ((s (c, 0)).1, l) := by
    rintro c (- | -)
    · exact (hstrand c).2
    · rw [cond_true, add_zero]
      exact (hstrand c).1
  have hin : ∀ (d : P.Dart) c l, o.out d = false → s d = ((s (c, 0)).1, l) →
      d = (c, k c + bif l then 0 else 1) := by
    rintro ⟨c', i⟩ c l hd hsd
    obtain rfl : c' = c := hσ.1 ((hfst c' i).symm.trans (congrArg Prod.fst hsd :))
    have o₂ : o.out (c', k c' + 2) = true := by
      rw [show (c', k c' + 2) = P.opp (c', k c') from rfl, o.out_opp, (hk c').1]
      rfl
    have o₃ : o.out (c', k c' + 3) = true := by
      rw [show (c', k c' + 3) = P.opp (c', k c' + 1) from Prod.ext rfl (add_assoc _ 1 2).symm,
        o.out_opp, (hk c').2]
      rfl
    have key : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    obtain ⟨j, rfl⟩ : ∃ j, i = k c' + j := ⟨i - k c', by abel⟩
    rcases key j with rfl | rfl | rfl | rfl
    · have := hs' c' true
      rw [cond_true, hsd] at this
      cases l
      · simp at this
      · rfl
    · have := hs' c' false
      rw [cond_false, hsd] at this
      cases l
      · rfl
      · simp at this
    · rw [o₂] at hd
      cases hd
    · rw [o₃] at hd
      cases hd
  refine ⟨Equiv.ofBijective _ hσ, k, hk, fun c => ?_, fun c c' l l' harc => ?_, ?_⟩
  · rw [isOver_iff hQ hm]
    change dartPoint L comp par (c, k c + 1) 2 < _ ↔ D.IsPositive (s (c, 0)).1
    rw [← hs, ← hs, (hstrand c).1, (hstrand c).2]
    rcases D.strands (s (c, 0)).1 with ⟨hp, hl, hr⟩ | ⟨hp, hl, hr⟩
    · exact iff_of_true (H.strandPoint_lt _ (l := true) (l' := false) hl hr) hp
    · exact iff_of_false (not_lt.2 (H.strandPoint_lt _ (l := false) (l' := true) hr hl).le) hp
  · replace harc : D.ArcTo (D.strand ((s (c, 0)).1, l)) (D.strand ((s (c', 0)).1, l')) := harc
    have harc := D.strand_injective ((D.arcTo_iff _ _).1 harc)
    have hd : P.opp (c, k c + bif l then 0 else 1) = (c, k c + bif l then 2 else 3) :=
      Prod.ext rfl (by cases l; exacts [add_assoc _ 1 2, congrArg (· + 2) (add_zero _)])
    have hout : o.out (c, k c + bif l then 2 else 3) = true := by
      rw [← hd, o.out_opp]
      cases l
      · exact congrArg not (hk c).2
      · rw [cond_true, add_zero, (hk c).1]
        rfl
    have hnext := isNextDouble_edge hQ hm hout
    rw [← hd, dartPoint_opp hm, ← hs, hs'] at hnext
    refine hin _ c' l' ((o.out_edge _).trans (congrArg not hout)) (H.strandPoint_injective ?_)
    rw [hs, harc, ← hd]
    exact hnext.unique (H.isNextDouble_arcEnd _)
  · obtain ⟨e⟩ := H.nonempty_plainLoop_equiv
    rw [hm.loops_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr ((Equiv.subtypeEquivRight fun i => forall_congr' fun t =>
      not_congr (mem_crossings_iff hQ)).trans e.symm)

/-- **Every drawn link has a code**: an oriented code that is a diagram of the link and is read off
the drawn diagram. -/
theorem exists_code (X : DrawnLink) :
    ∃ (P : PD) (o : P.Orientation), P.IsDiagramOf o X.link ∧ X.diagram.IsCodedBy P o := by
  obtain ⟨Q, hQ⟩ := X.draws.2.1
  obtain ⟨P, o, hP⟩ := PD.exists_presents Q
  exact ⟨P, o, hP.isDiagramOf hQ, isCodedBy X.draws hQ hP⟩

end Supplements.DrawingCode
