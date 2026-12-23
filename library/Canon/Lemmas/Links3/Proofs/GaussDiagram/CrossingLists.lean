import Canon.Bridge.Proofs.Diagram.Projection
import Canon.Bridge.Proofs.Virtual.PlaneDiagram
import Canon.Lemmas.GaussDiagram.PlaneChange
import Canon.Lemmas.Links3.Proofs.GaussDiagram.CircularOrder
import Canon.Lemmas.Links3.Proofs.Knot.LinkBasic
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Labels

/-!
# Gauss diagrams and lists of the crossings of a link

The proofs about moving links list the crossings of a projection by the parameters of their upper
and lower branches (`Canon.Link.IsCrossingList`), for links whose components have period one. An
official Gauss diagram of the projection (`Diagram.PlaneDiagram.HasGaussDiagram`) has one arrow for
each crossing. Here the two descriptions of the crossings are matched.

## Main results

* `Published3.Links.IsGaussDiagramOf`: a Gauss diagram of a link of period one.
* `Published3.Links.exists_isReading`: the arrows of a Gauss diagram are the crossings of each list.
-/

noncomputable section

open scoped Manifold
open Real GaussDiagramB

namespace Published3.Links

/-- The Gauss diagram `G` is one of the vertical projection of the link `M` of period one. -/
def IsGaussDiagramOf (M : Canon.Link) (G : GaussDiagramB M.numComponents) : Prop :=
  ∃ D : Diagram.PlaneDiagram M.numComponents,
    D.IsProjectionOf (Knot.Link.ofPeriodOne M (Equiv.refl _)) ∧ D.HasGaussDiagram G

/-- A link in general position has a Gauss diagram. -/
theorem exists_isGaussDiagramOf {M : Canon.Link} (hM : M.IsGeneric) :
    ∃ G, IsGaussDiagramOf M G := by
  have hM' : (Knot.Link.ofPeriodOne M (Equiv.refl _)).toPeriodOne = M :=
    Knot.Link.toPeriodOne_ofPeriodOne M
  obtain ⟨D, hD⟩ := Diagram.exists_isProjectionOf_of_isGeneric_toPeriodOne (hM'.symm ▸ hM)
  obtain ⟨G, ends, θ, h⟩ := D.exists_gaussDiagram fun i s _ _ => D.localWrithe (D i s) = 1
  exact ⟨G, D, hD, ends, θ, h⟩

/-- Only links in general position have Gauss diagrams. -/
theorem IsGaussDiagramOf.isGeneric {M : Canon.Link} {G : GaussDiagramB M.numComponents}
    (h : IsGaussDiagramOf M G) : M.IsGeneric := by
  have hM : (Knot.Link.ofPeriodOne M (Equiv.refl _)).toPeriodOne = M :=
    Knot.Link.toPeriodOne_ofPeriodOne M
  obtain ⟨D, hD, -⟩ := h
  exact hM ▸ hD.isGeneric_toPeriodOne

/-- The arrows of `G` are the crossings listed by `P`, matched by `e`: the end of an arrow lies on
the circle of its branch, the ends follow each other like the parameters, and the signs agree. -/
structure IsReading (M : Canon.Link) (G : GaussDiagramB M.numComponents) {C : Type*}
    (P : C × Bool → Fin M.numComponents × ℝ) (e : Fin G.arrows ≃ C) : Prop where
  mem_circle : ∀ x i, x ∈ G.circle i ↔ (P (e x.1, !x.2)).1 = i
  isRound : ∀ i, IsRound (fun x => (P (e x.1, !x.2)).2) (G.circle i)
  sign : ∀ a, G.sign a = 1 ↔ 0 < Canon.Link.planeCross
    (deriv (M.shadow (P (e a, true)).1) (P (e a, true)).2)
    (deriv (M.shadow (P (e a, false)).1) (P (e a, false)).2)

/-- The arrows of a Gauss diagram of the projection of an official link list the crossings of its
form of period one. -/
theorem exists_isReading_toPeriodOne {n : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {D : Diagram.PlaneDiagram n} (hD : D.IsProjectionOf L) {G : GaussDiagramB n}
    (hG : D.HasGaussDiagram G) : ∃ P : Fin G.arrows × Bool → Fin n × ℝ,
      L.toPeriodOne.IsCrossingList P ∧ IsReading L.toPeriodOne G P (Equiv.refl _) := by
  obtain ⟨ends, θ, hc, hsort, hθ, harr, hsurj⟩ := hG
  beta_reduce at harr hsurj
  have hπ : 0 < 2 * π := by positivity
  choose comp hcomp using G.mem_iff
  have hmem (e : Fin G.arrows × Bool) (i : Fin n) : e ∈ ends i ↔ i = comp e := by
    rw [← hcomp, hc i, Cycle.mem_coe_iff]
  have hA (a : Fin G.arrows) := harr a _ _ ((hmem _ _).2 rfl) ((hmem _ _).2 rfl)
  have hne (a : Fin G.arrows) : ¬ Diagram.SameParam (comp (a, false)) (comp (a, true))
      (θ (a, false)) (θ (a, true)) := D.not_sameParam_of_over (hA a).1.2.1 (hA a).1.2.2
  have hsh (p q : Fin n × ℝ) : L.toPeriodOne.shadow p.1 p.2 = L.toPeriodOne.shadow q.1 q.2 ↔
      D p.1 (2 * π * p.2) = D q.1 (2 * π * q.2) := by
    rw [hD.1, hD.1]
    refine ⟨fun h => ?_, fun h => Prod.ext (congrArg (fun v => v 0) h) (congrArg (fun v => v 1) h)⟩
    ext k
    fin_cases k
    exacts [congrArg Prod.fst h, congrArg Prod.snd h]
  have hcancel (t : ℝ) : 2 * π * (t / (2 * π)) = t := mul_div_cancel₀ t hπ.ne'
  have hI (e : Fin G.arrows × Bool) : 0 ≤ θ e / (2 * π) ∧ θ e / (2 * π) < 1 :=
    ⟨div_nonneg (hθ e).1 hπ.le, (div_lt_one hπ).2 (hθ e).2⟩
  let P (x : Fin G.arrows × Bool) : Fin n × ℝ := (comp (x.1, !x.2), θ (x.1, !x.2) / (2 * π))
  refine ⟨P, ⟨fun c => ?_, fun c => ?_, fun x y h => ?_, fun p q h hz => ?_⟩,
    ⟨fun x i => ?_, fun i => ?_, fun a => ?_⟩⟩
  · refine (hsh (P (c, true)) (P (c, false))).2 ?_
    simpa [P, hcancel] using (hA c).1.1
  · have := (hD.2 _ _ _ _ (hA c).1.1 (hne c)).1 (hA c).1.2.1
    simpa [P, hcancel] using this
  · obtain ⟨h1, k, hk⟩ := h
    simp only [P] at h1 hk
    have hk0 : k = 0 := by
      have h2 : (k : ℝ) < 1 := by linarith [(hI (y.1, !y.2)).2, (hI (x.1, !x.2)).1]
      have h3 : (-1 : ℝ) < k := by linarith [(hI (y.1, !y.2)).1, (hI (x.1, !x.2)).2]
      norm_cast at h2 h3
      omega
    rw [hk0, Int.cast_zero, add_zero, div_left_inj' hπ.ne'] at hk
    have h4 := eq_of_pairwise_lt_of_eq (hsort _) ((hmem _ _).2 rfl) ((hmem _ _).2 h1) hk.symm
    exact Prod.ext (Prod.mk.inj h4).1 (Bool.not_inj (Prod.mk.inj h4).2)
  · have hpq := (hsh p q).1 h
    have hnp : ¬ Diagram.SameParam p.1 q.1 (2 * π * p.2) (2 * π * q.2) := fun ⟨h1, k, hk⟩ => by
      have h2 : p.2 - q.2 = k := mul_left_cancel₀ hπ.ne' (by linear_combination hk)
      exact hz.ne (congrArg (fun v => v 2) (L.toPeriodOne.curve_eq_of_sameParam (p := p) (q := q)
        ⟨h1, -k, by push_cast; linarith⟩))
    have ho := (hD.2 _ _ _ _ hpq hnp).2 hz
    obtain ⟨a, h1, h2, h3, h4⟩ := Diagram.PlaneDiagram.exists_arrow_of_cross hsurj hpq ho
      ((D.isOver_xor hpq hnp).1 ho)
    have key (e : Fin G.arrows × Bool) (r : Fin n × ℝ) (he : e ∈ ends r.1)
        (hr : θ e = Diagram.circleRep (2 * π * r.2)) :
        Canon.SameParam (comp e, θ e / (2 * π)) r := by
      obtain ⟨k, hk⟩ := Diagram.exists_circleRep_eq (2 * π * r.2)
      refine ⟨((hmem _ _).1 he).symm, -k, ?_⟩
      rw [hr, hk]
      field_simp
      push_cast
      ring
    exact ⟨a, key _ p h1 h3, key _ q h2 h4⟩
  · simpa [P] using (hcomp x i).trans eq_comm
  · refine ⟨ends i, 0, hc i, (hsort i).imp fun {x y} h => ?_⟩
    have := div_lt_div_of_pos_right h hπ
    simpa [P] using ⟨this, by linarith [(hI x).1, (hI y).2]⟩
  · have hturn : Reidemeister.turn (fun i => L i) (comp (a, false), θ (a, false))
        (comp (a, true), θ (a, true)) =
          Diagram.planeDet (deriv (D (comp (a, false))) (θ (a, false)))
            (deriv (D (comp (a, true))) (θ (a, true))) := by
      unfold Reidemeister.turn Diagram.planeDet
      simp only [(hD.deriv_apply _ _).1, (hD.deriv_apply _ _).2]
    have hcr := L.planeCross_shadow_toPeriodOne (P (a, true)) (P (a, false))
    simp only [P, Knot.Link.turnParam, hcancel, Bool.not_true, Bool.not_false, hturn] at hcr
    have hw : D.localWrithe (D (comp (a, false)) (θ (a, false))) = 1 ↔
        0 < Diagram.planeDet (deriv (D (comp (a, false))) (θ (a, false)))
          (deriv (D (comp (a, true))) (θ (a, true))) := by
      rw [D.localWrithe_of_over (hA a).1.1 (hne a) (hA a).1.2.1]
      split_ifs with h <;> simp [h]
    exact (hA a).2.trans (hw.trans ((iff_of_eq (congrArg (0 < ·) hcr)).trans
      (mul_pos_iff_of_pos_left (by positivity))).symm)

/-- The arrows of a Gauss diagram of a link list its crossings. -/
theorem exists_isReading_refl {M : Canon.Link} {G : GaussDiagramB M.numComponents}
    (h : IsGaussDiagramOf M G) : ∃ P : Fin G.arrows × Bool → Fin M.numComponents × ℝ,
      M.IsCrossingList P ∧ IsReading M G P (Equiv.refl _) := by
  obtain ⟨⟨n, L⟩, rfl⟩ := LinkBasic.link_agreement.1.2 M
  obtain ⟨D, hD, hG⟩ := h
  exact exists_isReading_toPeriodOne (n := n) (L := L) (Knot.Link.ofPeriodOne_toPeriodOne L ▸ hD) hG

/-- The parameters of the crossings may be moved by whole turns. -/
theorem isCrossingList_of_sameParam {M : Canon.Link} {C : Type*}
    {P P' : C × Bool → Fin M.numComponents × ℝ} (hP : M.IsCrossingList P)
    (h : ∀ x, Canon.SameParam (P x) (P' x)) : M.IsCrossingList P' where
  shadow_eq c := by
    rw [M.shadow_eq_of_sameParam (h _), M.shadow_eq_of_sameParam (h _), hP.shadow_eq]
  height_lt c := by
    rw [M.curve_eq_of_sameParam (h _), M.curve_eq_of_sameParam (h _)]
    exact hP.height_lt c
  eq_of_sameParam x y hxy := hP.eq_of_sameParam x y ((h x).trans (hxy.trans (h y).symm))
  exists_of_meet p q hpq hz := by
    obtain ⟨c, h1, h2⟩ := hP.exists_of_meet p q hpq hz
    exact ⟨c, (h _).symm.trans h1, (h _).symm.trans h2⟩

/-- The parameters of the crossings may be moved by whole turns, and the crossings renamed. -/
theorem IsReading.of_sameParam {M : Canon.Link} {G : GaussDiagramB M.numComponents} {C C' : Type*}
    {P : C × Bool → Fin M.numComponents × ℝ} {P' : C' × Bool → Fin M.numComponents × ℝ}
    {e : Fin G.arrows ≃ C} (hr : IsReading M G P e) {e' : C ≃ C'}
    (he : ∀ x, Canon.SameParam (P x) (P' (Prod.map e' id x))) : IsReading M G P' (e.trans e') := by
  refine ⟨fun x i => ?_, fun i => ?_, fun a => ?_⟩
  · exact (hr.mem_circle x i).trans (iff_of_eq (congrArg (· = i) (he (e x.1, !x.2)).1))
  · choose k hk using fun x => (he x).2
    exact (hr.isRound i).congr_add_int (k := fun x => k (e x.1, !x.2)) fun x => hk (e x.1, !x.2)
  · exact (hr.sign a).trans (iff_of_eq (congrArg₂ (fun u v => 0 < Canon.Link.planeCross u v)
      (M.deriv_shadow_eq_of_sameParam (he (e a, true))).symm
      (M.deriv_shadow_eq_of_sameParam (he (e a, false))).symm))

/-- **A Gauss diagram of a link and every list of its crossings fit together.** -/
theorem exists_isReading {M : Canon.Link} {G : GaussDiagramB M.numComponents}
    (h : IsGaussDiagramOf M G) {C : Type*} {P : C × Bool → Fin M.numComponents × ℝ}
    (hP : M.IsCrossingList P) : ∃ e : Fin G.arrows ≃ C, IsReading M G P e := by
  obtain ⟨P₀, hP₀, hr⟩ := exists_isReading_refl h
  obtain ⟨e, he⟩ := hP₀.exists_equiv hP
  exact ⟨_, hr.of_sameParam he⟩

end Published3.Links

end
