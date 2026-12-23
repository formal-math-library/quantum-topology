import Canon.Lemmas.SharedLemmasB.Proofs.PlaneDiagram.Khovanov
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Diagram.PlaneLift

/-!
# The picture of a plane diagram and its crossings

A plane diagram of a link is written in the library in three ways: as `Diagram.PlaneDiagram n`, with
`n` plane curves of period `2π`; as `Canon.PlaneDiagram`, with plane curves of period one whose
number is a field; and as `Khovanov.PlaneDiagram`, with space curves of period one whose heights
tell which branch is over.  The first two are in bijection by the change of parameter `t ↦ 2πt`,
`SharedLemmasB.PlaneDiagram.equivPeriodOne`.  Forgetting the heights,
`SharedLemmasB.PlaneDiagram.ofSpaceCurves`, leads from the third to the second; every diagram of the
second kind is reached.

Along these translations the points of the plane that a diagram covers, its crossings, connected
diagrams and trivial diagrams are the same.

## Main results

* `Published.Links.PlaneDiagram.crossings_eq`: the crossings agree.
* `Published.Links.PlaneDiagram.isConnected_iff`: connected diagrams agree.
* `Published.Links.PlaneDiagram.isTrivial_iff`: trivial diagrams agree.
* `Published.Links.PlaneDiagram.ofSpaceCurves_surjective`, `image_eq`: every diagram is drawn by
  space curves, and the pictures agree.
-/

noncomputable section

open Set Real
open scoped ContDiff
open SharedLemmasB.PlaneDiagram (coordPair equivPeriodOne ofPeriodOne ofSpaceCurves toPeriodOne)

namespace Published.Links.PlaneDiagram

/-! ### Curves of period one and of period `2π` -/

/-- **The crossings agree.**  The crossings `Canon.PlaneDiagram.crossings` of a diagram with curves
of period one are the crossings `Diagram.PlaneDiagram.crossings` of the same diagram with curves of
period `2π`, every point of the plane being written as the pair of its coordinates. -/
theorem crossings_eq (D : Σ n, Diagram.PlaneDiagram n) :
    (equivPeriodOne D).crossings = coordPair '' D.2.crossings :=
  SharedLemmasB.PlaneDiagram.crossings_toPeriodOne D.2

/-- The crossings agree, read from the diagram of period one. -/
theorem crossings_ofPeriodOne (D : Canon.PlaneDiagram) :
    (ofPeriodOne D).crossings = coordPair ⁻¹' D.crossings := by
  have h := crossings_eq (equivPeriodOne.symm D)
  rw [Equiv.apply_symm_apply] at h
  rw [h]
  exact (preimage_image_eq _ coordPair.injective).symm

/-- **Connected diagrams agree.**  A diagram with curves of period one is connected in the sense of
`Canon.PlaneDiagram.IsConnected` exactly when the same diagram with curves of period `2π` is
connected in the sense of `Diagram.PlaneDiagram.IsConnected`. -/
theorem isConnected_iff (D : Σ n, Diagram.PlaneDiagram n) :
    (equivPeriodOne D).IsConnected ↔ D.2.IsConnected :=
  SharedLemmasB.PlaneDiagram.isConnected_toPeriodOne_iff D.2

/-- **Trivial diagrams agree.**  The diagrams that are trivial in the sense of
`Canon.PlaneDiagram.IsTrivial` are the knot diagrams that are trivial in the sense of
`Diagram.PlaneDiagram.IsTrivial`, written with period one. -/
theorem isTrivial_iff (D : Canon.PlaneDiagram) :
    D.IsTrivial ↔ ∃ K : Diagram.PlaneDiagram 1, K.IsTrivial ∧ equivPeriodOne ⟨1, K⟩ = D := by
  obtain ⟨⟨n, D⟩, rfl⟩ := equivPeriodOne.surjective D
  constructor
  · rintro ⟨hn, h⟩
    obtain rfl : n = 1 := hn
    exact ⟨D, image_eq_empty.1 ((crossings_eq ⟨1, D⟩).symm.trans h), rfl⟩
  · rintro ⟨K, hK, h⟩
    rw [← h]
    exact ⟨rfl, (crossings_eq ⟨1, K⟩).trans (image_eq_empty.2 hK)⟩

/-- For a knot diagram the two conditions `Canon.PlaneDiagram.IsTrivial` and
`Diagram.PlaneDiagram.IsTrivial` are the same. -/
theorem isTrivial_knot_iff (K : Diagram.PlaneDiagram 1) :
    (equivPeriodOne ⟨1, K⟩).IsTrivial ↔ K.IsTrivial :=
  ⟨fun h => image_eq_empty.1 ((crossings_eq ⟨1, K⟩).symm.trans h.2),
    fun h => ⟨rfl, (crossings_eq ⟨1, K⟩).trans (image_eq_empty.2 h)⟩⟩

/-! ### Plane curves and space curves -/

/-- **Every diagram is drawn by space curves.**  A plane diagram with curves of period one is
obtained from a diagram `Khovanov.PlaneDiagram` by forgetting the heights. -/
theorem ofSpaceCurves_surjective : Function.Surjective ofSpaceCurves := by
  intro D
  obtain ⟨h, hh, hper, hval⟩ := (ofPeriodOne D).exists_height
  have hp : 2 * π ≠ 0 := by positivity
  have hc (t : ℝ) : 2 * π * t / (2 * π) = t := mul_div_cancel_left₀ t hp
  have hsame {p q : Fin D.numComponents × ℝ} :
      Diagram.SameParam p.1 q.1 (2 * π * p.2) (2 * π * q.2) ↔ Canon.SameParam p q := by
    rw [← SharedLemmasB.PlaneDiagram.sameParam_div_iff, hc, hc]
  have hcross {p q : Fin D.numComponents × ℝ} (he : D.curve p.1 p.2 = D.curve q.1 q.2)
      (hpq : ¬ Canon.SameParam p q) :
      (D.IsOver p.1 p.2 → h p.1 (2 * π * p.2) = 1) ∧
        (¬ D.IsOver p.1 p.2 → h p.1 (2 * π * p.2) = 0) := by
    have hv := hval p.1 (2 * π * p.2) ⟨q.1, 2 * π * q.2, ?_, fun h' => hpq (hsame.1 h')⟩
    · simpa only [ofPeriodOne, hc] using hv
    · change coordPair.symm (D.curve p.1 (2 * π * p.2 / (2 * π))) =
        coordPair.symm (D.curve q.1 (2 * π * q.2 / (2 * π)))
      rw [hc, hc, he]
  have hlt {p q : Fin D.numComponents × ℝ} (he : D.curve p.1 p.2 = D.curve q.1 q.2)
      (hpq : ¬ Canon.SameParam p q) :
      D.IsOver p.1 p.2 ↔ h q.1 (2 * π * q.2) < h p.1 (2 * π * p.2) := by
    have hqp : ¬ Canon.SameParam q p := fun h' => hpq h'.symm
    have hx := D.over_iff p q he hpq
    by_cases ho : D.IsOver p.1 p.2
    · rw [(hcross he hpq).1 ho, (hcross he.symm hqp).2 (hx.1 ho)]
      exact iff_of_true ho zero_lt_one
    · rw [(hcross he hpq).2 ho, (hcross he.symm hqp).1 (not_not.1 fun h' => ho (hx.2 h'))]
      exact iff_of_false ho zero_le_one.not_gt
  have heq {p q : Fin D.numComponents × ℝ} :
      ((D.curve p.1 p.2, h p.1 (2 * π * p.2)) : (ℝ × ℝ) × ℝ) =
        (D.curve q.1 q.2, h q.1 (2 * π * q.2)) ↔ Canon.SameParam p q := by
    constructor
    · intro h'
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj h'
      by_contra hpq
      have h₃ := hlt h₁ hpq
      have h₄ := hlt h₁.symm fun h' => hpq h'.symm
      rw [h₂] at h₃ h₄
      exact lt_irrefl _ (h₃.1 ((D.over_iff p q h₁ hpq).2 fun h' => lt_irrefl _ (h₄.1 h')))
    · obtain ⟨i, s⟩ := p
      obtain ⟨j, t⟩ := q
      rintro ⟨rfl : i = j, k, hk : t = s + k⟩
      have h₁ : D.curve i t = D.curve i s := by
        rw [hk]
        simpa using (D.periodic i).int_mul k s
      have h₂ : h i (2 * π * t) = h i (2 * π * s) := by
        rw [hk, mul_add, mul_comm (2 * π) (k : ℝ)]
        exact (hper i).int_mul k _
      exact Prod.ext h₁.symm h₂.symm
  let K : Khovanov.PlaneDiagram :=
    { n := D.numComponents
      toFun := fun i t => (D.curve i t, h i (2 * π * t))
      smooth := fun i => (D.smooth i).prodMk ((hh i).comp (by fun_prop))
      periodic := fun i t => heq (p := (i, t + 1)) (q := (i, t)) |>.2 ⟨rfl, -1, by simp⟩
      eq := fun i j s t h' => heq (p := (i, s)) (q := (j, t)) |>.1 h'
      deriv_ne_zero := D.deriv_ne_zero
      no_triple := fun i j k s t u h₁ h₂ => by
        have h₃ := D.no_triple (i, s) (j, t) (k, u) h₁ h₂
        rwa [← heq, ← heq, ← heq] at h₃
      transverse := fun i j s t h₁ h₂ => D.transverse (i, s) (j, t) h₁ fun h' => h₂ (heq.2 h')
      finite := by
        refine ((ofPeriodOne D).finite_crossings.image coordPair).subset ?_
        rw [crossings_ofPeriodOne, image_preimage_eq _ coordPair.surjective]
        rintro x ⟨i, j, s, t, hs, ht, hst⟩
        exact ⟨(i, s), (j, t), hs, ht, fun h' => hst (heq.2 h')⟩ }
  have hover (i : Fin D.numComponents) (s : ℝ) :
      (∃ j t, K.IsCrossing (K.toFun i s).1 i s j t) ↔ D.IsOver i s := by
    constructor
    · rintro ⟨j, t, -, hj, hlt'⟩
      exact (hlt (p := (i, s)) (q := (j, t)) hj.symm fun h' =>
        hlt'.ne (congrArg Prod.snd (heq.2 h')).symm).2 hlt'
    · intro ho
      obtain ⟨q, hq, hne⟩ := D.over_double (i, s) ho
      exact ⟨q.1, q.2, rfl, hq.symm, (hlt hq hne).1 ho⟩
  refine ⟨K, ?_⟩
  obtain ⟨n, curve, IsOver, _⟩ := D
  simp only [ofSpaceCurves]
  congr 1
  funext i s
  exact propext (hover i s)

/-- **The pictures agree.**  The points of the plane `Canon.PlaneDiagram.image` that a diagram
covers are those of `Khovanov.PlaneDiagram.image` for every family of space curves that draws the
diagram. -/
theorem image_eq {D : Canon.PlaneDiagram} {K : Khovanov.PlaneDiagram} (h : ofSpaceCurves K = D) :
    D.image = K.image := by
  rw [← h, SharedLemmasB.PlaneDiagram.image_ofSpaceCurves]

/-- The crossings `Canon.PlaneDiagram.crossings` of a diagram are the crossings
`Khovanov.PlaneDiagram.crossings` of every family of space curves that draws it. -/
theorem crossings_eq_of_spaceCurves {D : Canon.PlaneDiagram} {K : Khovanov.PlaneDiagram}
    (h : ofSpaceCurves K = D) : D.crossings = K.crossings := by
  rw [← h, SharedLemmasB.PlaneDiagram.crossings_ofSpaceCurves]

/-- The picture `Canon.PlaneDiagram.image` in terms of curves of period `2π`: it is the union of
the curves, every point of the plane being written as the pair of its coordinates. -/
theorem image_eq_iUnion (D : Σ n, Diagram.PlaneDiagram n) :
    (equivPeriodOne D).image = coordPair '' ⋃ i, range (D.2 i) :=
  SharedLemmasB.PlaneDiagram.image_toPeriodOne D.2

end Published.Links.PlaneDiagram
