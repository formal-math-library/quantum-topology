import Canon.Diagram.Marked
import Canon.Lemmas.Diagram.MarkedCurves
import Canon.Other.Proofs.Knot.Surface.MarkedDiagram

/-!
# Marked diagrams with one marked corner and with two

A diagram of a link on a surface is written in the library in two ways. In
`Diagram.MarkedDiagram` the components have period `2π` and one of the four corners is marked at
every vertex. In `Canon.MarkedDiagram` the components have period one and a pair of opposite
corners is marked at every vertex. A corner and the opposite corner stand for the same crossing, so
the second kind of diagram is the first kind with the choice between opposite corners forgotten.
The Tait numbers of the components are the same.

## Main results

* `Published.Links.MarkedDiagram.markedDiagramEquiv`: the diagrams of the second kind are in
  bijection with the diagrams of the first kind up to the choice between opposite corners.
* `Published.Links.MarkedDiagram.taitNumber_markedDiagramEquiv`: the Tait numbers agree.
* `Published.Links.MarkedDiagram.figureEight_ne_and_markPair_eq`: two different diagrams of the
  first kind that give the same diagram of the second kind.
-/

noncomputable section

open scoped Manifold ContDiff
open Real Set

namespace Published.Links.MarkedDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {n : ℕ}

/-- Two parameters of period one are the same point of a circle exactly when the corresponding
parameters of period `2π` are. -/
theorem sameParam_two_pi_mul_iff {p q : Fin n × ℝ} :
    Diagram.SameParam p.1 q.1 (2 * π * p.2) (2 * π * q.2) ↔ Canon.SameParam p q := by
  refine and_congr_right fun _ => ⟨fun ⟨k, hk⟩ => ⟨-k, ?_⟩, fun ⟨k, hk⟩ => ⟨-k, ?_⟩⟩
  · refine mul_left_cancel₀ two_pi_pos.ne' ?_
    push_cast
    linear_combination -hk
  · push_cast
    linear_combination (-(2 * π)) * hk

/-- The velocity of a curve on a surface after the change of parameter `t ↦ c t`. -/
theorem mfderiv_comp_const_mul {γ : ℝ → F} (hγ : ContMDiff 𝓘(ℝ, ℝ) J ∞ γ) (c t : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ) J (fun s => γ (c * s)) t (1 : ℝ) : E) =
      c • (mfderiv 𝓘(ℝ, ℝ) J γ (c * t) (1 : ℝ) : E) := by
  have h : HasMFDerivAt 𝓘(ℝ, ℝ) J (fun s => γ (c * s)) t
      ((mfderiv 𝓘(ℝ, ℝ) J γ (c * t)).comp (c • ContinuousLinearMap.id ℝ ℝ)) :=
    ((hγ.mdifferentiable (by simp)) (c * t)).hasMFDerivAt.comp t
      ((hasFDerivAt_id t).const_mul c).hasMFDerivAt
  rw [h.mfderiv]
  exact (mfderiv 𝓘(ℝ, ℝ) J γ (c * t)).map_smul c (1 : ℝ)

/-- A component of a marked diagram passes through the same point at equal parameters. -/
theorem apply_eq_of_sameParam (D : Diagram.MarkedDiagram J F n) {p q : Fin n × ℝ}
    (h : Canon.SameParam p q) : D p.1 (2 * π * p.2) = D q.1 (2 * π * q.2) := by
  obtain ⟨h₁, k, hk⟩ := h
  rw [← h₁, hk, mul_add, mul_comm (2 * π) (k : ℝ)]
  exact ((D.periodic p.1).int_mul k _).symm

/-- The marks of a marked diagram are the same at equal parameters. -/
theorem isAhead_iff_of_sameParam (D : Diagram.MarkedDiagram J F n) {p q : Fin n × ℝ}
    (h : Canon.SameParam p q) :
    D.IsAhead p.1 (2 * π * p.2) ↔ D.IsAhead q.1 (2 * π * q.2) := by
  obtain ⟨h₁, k, hk⟩ := h
  have hp : Function.Periodic (D.IsAhead p.1) (2 * π) := fun t => propext (D.isAhead_periodic p.1 t)
  rw [← h₁, hk, mul_add, mul_comm (2 * π) (k : ℝ)]
  exact iff_of_eq (hp.int_mul k _).symm

/-- The diagram with a pair of opposite corners marked at every vertex that a diagram with one
marked corner gives: the marked corner and the opposite one are marked, and the parameter is changed
by `t ↦ 2πt`. The corner spanned by the velocities of the two branches belongs to this pair exactly
when the marked corner is bounded by two half-branches ahead or by two half-branches behind. -/
def markPair [IsManifold J ∞ F] [T2Space F] (D : Diagram.MarkedDiagram J F n) :
    Canon.MarkedDiagram J F where
  numComponents := n
  curve i t := D i (2 * π * t)
  IsMarked p q := (D p.1 (2 * π * p.2) = D q.1 (2 * π * q.2) ∧ ¬Canon.SameParam p q) ∧
    (D.IsAhead p.1 (2 * π * p.2) ↔ D.IsAhead q.1 (2 * π * q.2))
  finrank_eq := D.finrank_eq_two'
  smooth i := (D.contMDiff i).comp (contDiff_const.mul contDiff_id).contMDiff
  periodic i t := by
    simp only [mul_add, mul_one]
    exact D.periodic i _
  velocity_ne_zero i t := by
    refine (mfderiv_comp_const_mul (D.contMDiff i) _ _).trans_ne (smul_ne_zero two_pi_pos.ne' ?_)
    exact fun h => D.mfderiv_ne_zero' i _ (ContinuousLinearMap.ext_ring h)
  isInteriorPoint i t := D.interior' i _
  no_triple p q r h₁ h₂ := by
    simp only [← sameParam_two_pi_mul_iff]
    rcases D.no_triple h₁ (h₁.symm.trans h₂) with h | h | h
    · exact .inl h
    · exact .inr (.inr h)
    · exact .inr (.inl h)
  transverse p q h hne := by
    have h' := D.transversal h (sameParam_two_pi_mul_iff.not.2 hne)
    have key : ∀ (a : ℝ) (r : Fin n × ℝ),
        (a * (2 * π)) • (mfderiv 𝓘(ℝ, ℝ) J (D r.1) (2 * π * r.2) (1 : ℝ) : E) =
          a • (Canon.curveVelocity J (fun t => D r.1 (2 * π * t)) r.2 : E) := fun a r =>
      (mul_smul _ _ _).trans (congrArg (a • ·) (mfderiv_comp_const_mul (D.contMDiff r.1) _ _).symm)
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    obtain ⟨ha, hb⟩ := LinearIndependent.pair_iff.1 h' (a * (2 * π)) (b * (2 * π))
      ((congrArg₂ (fun x y : E => x + y) (key a p) (key b q)).trans hab)
    exact ⟨(mul_eq_zero.1 ha).resolve_right two_pi_pos.ne',
      (mul_eq_zero.1 hb).resolve_right two_pi_pos.ne'⟩
  marked_symm p q := fun ⟨⟨h, hne⟩, hm⟩ => ⟨⟨h.symm, fun h' => hne h'.symm⟩, hm.symm⟩
  marked_congr p q p' q' hp hq := fun ⟨⟨h, hne⟩, hm⟩ => by
    refine ⟨⟨?_, fun h' => hne (hp.trans (h'.trans hq.symm))⟩, ?_⟩
    · rw [← apply_eq_of_sameParam D hp, ← apply_eq_of_sameParam D hq, h]
    · rw [← isAhead_iff_of_sameParam D hp, ← isAhead_iff_of_sameParam D hq]
      exact hm
  marked_double p q h := h.1

/-- Diagrams with a pair of opposite corners marked at every vertex are equal exactly when they have
the same curves and the same marks. -/
theorem eq_iff_heq [IsManifold J ∞ F] [T2Space F] {M M' : Canon.MarkedDiagram J F} :
    M = M' ↔ M.numComponents = M'.numComponents ∧ HEq M.curve M'.curve ∧
      HEq M.IsMarked M'.IsMarked := by
  refine ⟨fun h => h ▸ ⟨rfl, HEq.rfl, HEq.rfl⟩, fun ⟨hn, hc, hm⟩ => ?_⟩
  cases M
  cases M'
  cases hn
  cases hc
  cases hm
  rfl

variable (J F n) in
/-- Two diagrams with one marked corner at every vertex are related if they have the same curves
and if at every vertex they mark the same corner or opposite corners: their marks at the two
parameters of a vertex are both the same or both different. -/
def oppositeSetoid : Setoid (Diagram.MarkedDiagram J F n) where
  r D D' := (∀ i t, D i t = D' i t) ∧ ∀ i j s t, D i s = D j t → ¬Diagram.SameParam i j s t →
    ((D.IsAhead i s ↔ D'.IsAhead i s) ↔ (D.IsAhead j t ↔ D'.IsAhead j t))
  iseqv := by
    refine ⟨fun D => ⟨fun _ _ => rfl, fun i j s t _ _ => by simp⟩, fun {D D'} h =>
      ⟨fun i t => (h.1 i t).symm, fun i j s t hst hne => ?_⟩, fun {D₁ D₂ D₃} h h' =>
      ⟨fun i t => (h.1 i t).trans (h'.1 i t), fun i j s t hst hne => ?_⟩⟩
    · rw [← h.1, ← h.1] at hst
      have := h.2 i j s t hst hne
      grind
    · have h₁ := h.2 i j s t hst hne
      rw [h.1, h.1] at hst
      have h₂ := h'.2 i j s t hst hne
      grind

/-- Two diagrams with one marked corner at every vertex give the same diagram with a marked pair of
opposite corners exactly when they have the same curves and mark at every vertex the same corner or
opposite corners. -/
theorem markPair_eq_iff [IsManifold J ∞ F] [T2Space F] {D D' : Diagram.MarkedDiagram J F n} :
    markPair D = markPair D' ↔ oppositeSetoid J F n D D' := by
  have hp : ∀ t : ℝ, 2 * π * ((2 * π)⁻¹ * t) = t := mul_inv_cancel_left₀ two_pi_pos.ne'
  refine ⟨fun h => ?_, fun h => eq_iff_heq.2 ⟨rfl, heq_of_eq ?_, heq_of_eq ?_⟩⟩
  · obtain ⟨-, hc, hm⟩ := eq_iff_heq.1 h
    have hD : ∀ i t, D i t = D' i t := fun i t => by
      simpa only [markPair, hp] using congrFun₂ (eq_of_heq hc) i ((2 * π)⁻¹ * t)
    refine ⟨hD, fun i j s t hst hne => ?_⟩
    have := congrFun₂ (eq_of_heq hm) (i, (2 * π)⁻¹ * s) (j, (2 * π)⁻¹ * t)
    simp only [markPair, hp, ← sameParam_two_pi_mul_iff, ← hD, hst, hne, eq_iff_iff] at this
    grind
  · exact funext₂ fun i t => h.1 i _
  · refine funext₂ fun p q => propext ?_
    simp only [markPair, ← h.1]
    refine and_congr_right fun hpq => ?_
    have := h.2 _ _ _ _ hpq.1 (sameParam_two_pi_mul_iff.not.2 hpq.2)
    grind

/-- The parameter `p` comes before the parameter `q`: its component does, or the components are the
same and the representative of `p` in the unit interval does. -/
def Before {m : ℕ} (p q : Fin m × ℝ) : Prop :=
  p.1 < q.1 ∨ p.1 = q.1 ∧ Int.fract p.2 < Int.fract q.2

/-- Which of two points comes before does not depend on their parameters. -/
theorem before_congr {m : ℕ} {p p' q q' : Fin m × ℝ} (hp : Canon.SameParam p p')
    (hq : Canon.SameParam q q') : Before p q ↔ Before p' q' := by
  obtain ⟨h₁, k, hk⟩ := hp
  obtain ⟨h₂, l, hl⟩ := hq
  simp only [Before, ← h₁, ← h₂, hk, hl, Int.fract_add_intCast]

/-- Of two different points exactly one comes before the other. -/
theorem before_iff_not_before {m : ℕ} {p q : Fin m × ℝ} (h : ¬Canon.SameParam p q) :
    Before p q ↔ ¬Before q p := by
  rcases lt_trichotomy p.1 q.1 with h₁ | h₁ | h₁
  · simp [Before, h₁, h₁.not_gt, h₁.ne']
  · have : Int.fract p.2 ≠ Int.fract q.2 := fun h' => h ⟨h₁, by
      obtain ⟨k, hk⟩ := Int.fract_eq_fract.1 h'
      exact ⟨-k, by push_cast; linear_combination -hk⟩⟩
    simp [Before, h₁, this.le_iff_lt]
  · simp [Before, h₁, h₁.not_gt, h₁.ne']

/-- Two parameters of period `2π` are the same point of a circle exactly when the corresponding
parameters of period one are. -/
theorem sameParam_inv_mul_iff {i j : Fin n} {s t : ℝ} :
    Canon.SameParam (i, (2 * π)⁻¹ * s) (j, (2 * π)⁻¹ * t) ↔ Diagram.SameParam i j s t := by
  rw [← sameParam_two_pi_mul_iff]
  simp only [mul_inv_cancel_left₀ two_pi_pos.ne']

section

variable [IsManifold J ∞ F] [T2Space F] (M : Canon.MarkedDiagram J F)

/-- The half-branch ahead of the parameter `p` is chosen at a vertex with a marked pair of opposite
corners: at the point of the vertex that comes first it always is, and at the other point it is if
the corner between the two half-branches ahead belongs to the pair. -/
def IsChosen (p : Fin M.numComponents × ℝ) : Prop :=
  ∃ q, M.IsDouble p q ∧ (Before p q ∨ M.IsMarked p q)

variable {M} {p p' q : Fin M.numComponents × ℝ}

/-- A component passes through the same point at equal parameters. -/
theorem curve_eq_of_sameParam (h : Canon.SameParam p p') :
    M.curve p.1 p.2 = M.curve p'.1 p'.2 := by
  obtain ⟨h₁, k, hk⟩ := h
  rw [← h₁, hk]
  simpa using ((M.periodic p.1).int_mul k p.2).symm

/-- The choice of a half-branch from the two parameters of a vertex. -/
theorem isChosen_iff (h : M.IsDouble p q) : IsChosen M p ↔ Before p q ∨ M.IsMarked p q := by
  refine ⟨fun ⟨r, hr, hp⟩ => ?_, fun hp => ⟨q, h, hp⟩⟩
  have hrq : Canon.SameParam r q := by
    rcases M.no_triple p r q hr.1 h.1 with h' | h' | h'
    exacts [(hr.2 h').elim, (h.2 h').elim, h']
  exact hp.imp (before_congr ⟨rfl, 0, by simp⟩ hrq).1
    (M.marked_congr _ _ _ _ ⟨rfl, 0, by simp⟩ hrq)

/-- The choice of a half-branch is the same at equal parameters. -/
theorem isChosen_congr (h : Canon.SameParam p p') : IsChosen M p ↔ IsChosen M p' := by
  suffices h' : ∀ p p' : Fin M.numComponents × ℝ, Canon.SameParam p p' → IsChosen M p →
      IsChosen M p' from ⟨h' p p' h, h' p' p h.symm⟩
  rintro p p' h ⟨q, hq, hp⟩
  exact ⟨q, ⟨(curve_eq_of_sameParam h).symm.trans hq.1, fun h' => hq.2 (h.trans h')⟩,
    hp.imp (before_congr h ⟨rfl, 0, by simp⟩).1 (M.marked_congr _ _ _ _ h ⟨rfl, 0, by simp⟩)⟩

/-- The corner between the two half-branches ahead of a vertex is marked exactly when both or none
of them are chosen. -/
theorem isChosen_iff_isChosen (h : M.IsDouble p q) :
    (IsChosen M p ↔ IsChosen M q) ↔ M.IsMarked p q := by
  have hm : M.IsMarked q p ↔ M.IsMarked p q := ⟨M.marked_symm _ _, M.marked_symm _ _⟩
  rw [isChosen_iff h, isChosen_iff ⟨h.1.symm, fun h' => h.2 h'.symm⟩, before_iff_not_before h.2, hm]
  tauto

end

/-- A diagram with one marked corner at every vertex that gives a prescribed diagram with a marked
pair of opposite corners: of the two corners of the pair the one is taken that is bounded by the
half-branch ahead of the vertex on the branch that comes first. -/
def markCorner [IsManifold J ∞ F] [T2Space F] (M : Canon.MarkedDiagram J F) :
    Diagram.MarkedDiagram J F M.numComponents where
  toFun i t := M.curve i ((2 * π)⁻¹ * t)
  finrank_eq_two' := M.finrank_eq
  contMDiff' i := (M.smooth i).comp (contDiff_const.mul contDiff_id).contMDiff
  periodic' i t := by
    simp only [mul_add, inv_mul_cancel₀ two_pi_pos.ne']
    exact M.periodic i _
  interior' i t := M.isInteriorPoint i _
  mfderiv_ne_zero' i t h := by
    have h' := mfderiv_comp_const_mul (M.smooth i) (2 * π)⁻¹ t
    rw [h] at h'
    exact smul_ne_zero (inv_ne_zero two_pi_pos.ne') (M.velocity_ne_zero i _) h'.symm
  transversal' i j s t h hne := by
    have h' := M.transverse (i, (2 * π)⁻¹ * s) (j, (2 * π)⁻¹ * t) h
      (sameParam_inv_mul_iff.not.2 hne)
    have key : ∀ (a : ℝ) (i : Fin M.numComponents) (t : ℝ),
        (a * (2 * π)⁻¹) • (Canon.curveVelocity J (M.curve i) ((2 * π)⁻¹ * t) : E) =
          a • (mfderiv 𝓘(ℝ, ℝ) J (fun t => M.curve i ((2 * π)⁻¹ * t)) t (1 : ℝ) : E) :=
      fun a i t => (mul_smul _ _ _).trans
        (congrArg (a • ·) (mfderiv_comp_const_mul (M.smooth i) _ _).symm)
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    obtain ⟨ha, hb⟩ := LinearIndependent.pair_iff.1 h' (a * (2 * π)⁻¹) (b * (2 * π)⁻¹)
      ((congrArg₂ (fun x y : E => x + y) (key a i s) (key b j t)).trans hab)
    exact ⟨(mul_eq_zero.1 ha).resolve_right (inv_ne_zero two_pi_pos.ne'),
      (mul_eq_zero.1 hb).resolve_right (inv_ne_zero two_pi_pos.ne')⟩
  no_triple' i j k s t u h h' := by
    simp only [← sameParam_inv_mul_iff]
    rcases M.no_triple (i, (2 * π)⁻¹ * s) (j, (2 * π)⁻¹ * t) (k, (2 * π)⁻¹ * u) h (h.trans h')
      with h₁ | h₁ | h₁
    · exact .inl h₁
    · exact .inr (.inr h₁)
    · exact .inr (.inl h₁)
  IsAhead i s := IsChosen M (i, (2 * π)⁻¹ * s)
  isAhead_periodic' i t := isChosen_congr <| by
    rw [sameParam_inv_mul_iff]
    exact ⟨rfl, 1, by simp⟩
  isAhead_crossing' i s h := by
    obtain ⟨⟨j, t⟩, ⟨h, hne⟩, -⟩ := h
    refine ⟨j, 2 * π * t, ?_, ?_⟩
    · rwa [inv_mul_cancel_left₀ two_pi_pos.ne']
    · rwa [← sameParam_inv_mul_iff, inv_mul_cancel_left₀ two_pi_pos.ne']

/-- Every diagram with a marked pair of opposite corners at every vertex comes from one with one
marked corner. -/
theorem markPair_markCorner [IsManifold J ∞ F] [T2Space F] (M : Canon.MarkedDiagram J F) :
    markPair (markCorner M) = M := by
  have hp : ∀ t : ℝ, (2 * π)⁻¹ * (2 * π * t) = t := inv_mul_cancel_left₀ two_pi_pos.ne'
  refine eq_iff_heq.2 ⟨rfl, heq_of_eq (funext₂ fun i t => ?_),
    heq_of_eq (funext₂ fun p q => propext ?_)⟩
  · exact congrArg (M.curve i) (hp t)
  · simp only [markPair, markCorner, hp]
    exact ⟨fun h => (isChosen_iff_isChosen h.1).1 h.2, fun h =>
      ⟨M.marked_double p q h, (isChosen_iff_isChosen (M.marked_double p q h)).2 h⟩⟩

variable (J F) in
/-- **Marked diagrams.** On a smooth Hausdorff surface the diagrams `Canon.MarkedDiagram`, with a
marked pair of opposite corners at every vertex and components of period one, are the diagrams
`Diagram.MarkedDiagram`, with one marked corner at every vertex and components of period `2π`, up to
the choice between opposite corners: the change of parameter `t ↦ 2πt` and marking the opposite
corner as well give a bijection from the classes of the latter to the former. -/
def markedDiagramEquiv [IsManifold J ∞ F] [T2Space F] :
    (Σ n : ℕ, Quotient (oppositeSetoid J F n)) ≃ Canon.MarkedDiagram J F where
  toFun D := D.2.lift markPair fun _ _ h => markPair_eq_iff.2 h
  invFun M := ⟨M.numComponents, ⟦markCorner M⟧⟩
  left_inv D := by
    obtain ⟨n, D⟩ := D
    induction D using Quotient.inductionOn with
    | h D => exact Sigma.ext rfl (heq_of_eq (Quotient.sound (markPair_eq_iff.1
        (markPair_markCorner _))))
  right_inv := markPair_markCorner

/-- The bijection `markedDiagramEquiv` keeps the number of components. -/
theorem numComponents_markedDiagramEquiv [IsManifold J ∞ F] [T2Space F]
    (D : Diagram.MarkedDiagram J F n) :
    (markedDiagramEquiv J F ⟨n, ⟦D⟧⟩).numComponents = n := rfl

/-- The bijection `markedDiagramEquiv` runs every component at `2π` times the speed. -/
theorem markedDiagramEquiv_curve [IsManifold J ∞ F] [T2Space F] (D : Diagram.MarkedDiagram J F n)
    (i : Fin n) (t : ℝ) : (markedDiagramEquiv J F ⟨n, ⟦D⟧⟩).curve i t = D i (2 * π * t) := rfl

/-- The bijection `markedDiagramEquiv` keeps the marked corners: at a vertex, the corner spanned by
the velocities of the two branches or the opposite corner is the marked one exactly when it is
bounded by two half-branches ahead or by two half-branches behind. -/
theorem isMarked_markedDiagramEquiv_iff [IsManifold J ∞ F] [T2Space F]
    (D : Diagram.MarkedDiagram J F n) {i j : Fin n} {s t : ℝ}
    (h : D i (2 * π * s) = D j (2 * π * t)) (hne : ¬Canon.SameParam (i, s) (j, t)) :
    (markedDiagramEquiv J F ⟨n, ⟦D⟧⟩).IsMarked (i, s) (j, t) ↔
      (D.IsAhead i (2 * π * s) ↔ D.IsAhead j (2 * π * t)) := and_iff_right ⟨h, hne⟩

/-- Parameters in the unit interval are the same point of a circle only if they are equal. -/
theorem eq_of_sameParam {i : Fin n} {s t : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1)
    (h : Canon.SameParam (i, s) (i, t)) : s = t := by
  obtain ⟨-, k, hk⟩ := h
  have hf : Int.fract t = Int.fract s := by
    rw [show t = s + k from hk, Int.fract_add_intCast]
  rwa [Int.fract_eq_self.2 hs, Int.fract_eq_self.2 ht, eq_comm] at hf

/-- A vertex of a marked diagram is passed exactly twice: a third parameter of it is the same point
of a circle as one of the first two. -/
theorem sameParam_or_sameParam (D : Diagram.MarkedDiagram J F n) {i j k : Fin n} {s t u : ℝ}
    (h : D i s = D j t) (hne : ¬Diagram.SameParam i j s t) (hu : D k u = D i s) :
    Diagram.SameParam k i u s ∨ Diagram.SameParam k j u t := by
  rcases D.no_triple hu h with h' | h' | h'
  exacts [.inl h', (hne h').elim, .inr h']

open Classical in
/-- The sign of a vertex of one component in terms of the marks at its two parameters. -/
theorem selfSign_eq_ite (D : Diagram.MarkedDiagram J F n) {i : Fin n} {s t : ℝ} (h : D i s = D i t)
    (hne : ¬Diagram.SameParam i i s t) :
    D.selfSign i (D i s) = if (D.IsAhead i s ↔ D.IsAhead i t) then 1 else -1 := by
  have hm : ∀ {u v : ℝ}, Diagram.SameParam i i u v → (D.IsAhead i u ↔ D.IsAhead i v) :=
    fun {u v} huv => by
      have := isAhead_iff_of_sameParam D (sameParam_inv_mul_iff.2 huv)
      simpa only [mul_inv_cancel_left₀ two_pi_pos.ne'] using this
  have key : (∃ s' t', D i s' = D i s ∧ D i t' = D i s ∧ ¬Diagram.SameParam i i s' t' ∧
      (D.IsAhead i s' ↔ D.IsAhead i t')) ↔ (D.IsAhead i s ↔ D.IsAhead i t) := by
    refine ⟨fun ⟨s', t', hs, ht, hne', h'⟩ => ?_, fun h' => ⟨s, t, rfl, h.symm, hne, h'⟩⟩
    rcases sameParam_or_sameParam D h hne hs with h₁ | h₁ <;>
      rcases sameParam_or_sameParam D h hne ht with h₂ | h₂ <;> rw [hm h₁, hm h₂] at h'
    · exact (hne' (sameParam_inv_mul_iff.1 ((sameParam_inv_mul_iff.2 h₁).trans
        (sameParam_inv_mul_iff.2 h₂).symm))).elim
    · exact h'
    · exact h'.symm
    · exact (hne' (sameParam_inv_mul_iff.1 ((sameParam_inv_mul_iff.2 h₁).trans
        (sameParam_inv_mul_iff.2 h₂).symm))).elim
  rw [Diagram.MarkedDiagram.selfSign]
  refine if_congr key rfl (if_pos ⟨s, t, rfl, h.symm, hne⟩)

/-- **Tait numbers.** The Tait number `Canon.MarkedDiagram.taitNumber` is the Tait number
`Diagram.MarkedDiagram.tait`: the bijection `markedDiagramEquiv` of the two kinds of diagram keeps
the Tait number of every component. -/
theorem taitNumber_markedDiagramEquiv [IsManifold J ∞ F] [T2Space F]
    (D : Diagram.MarkedDiagram J F n) (i : Fin n) :
    (markedDiagramEquiv J F ⟨n, ⟦D⟧⟩).taitNumber i = D.tait i := by
  change (markPair D).taitNumber i = D.tait i
  classical
  have hmem : ∀ {s t : ℝ}, 0 ≤ s → s < t → t < 1 → s ∈ Ico (0 : ℝ) 1 ∧ t ∈ Ico (0 : ℝ) 1 :=
    fun hs hst ht => ⟨⟨hs, hst.trans ht⟩, hs.trans hst.le, ht⟩
  have hne : ∀ {s t : ℝ}, 0 ≤ s → s < t → t < 1 →
      ¬Diagram.SameParam i i (2 * π * s) (2 * π * t) := fun hs hst ht h =>
    hst.ne (eq_of_sameParam (hmem hs hst ht).1 (hmem hs hst ht).2 (sameParam_two_pi_mul_iff.1 h))
  have hval : ∀ {s t : ℝ}, 0 ≤ s → s < t → t < 1 → D i (2 * π * s) = D i (2 * π * t) →
      (if (markPair D).IsMarked (i, s) (i, t) then (1 : ℤ) else -1) =
        D.selfSign i (D i (2 * π * s)) := fun {s t} hs hst ht h => by
    rw [selfSign_eq_ite D h (hne hs hst ht)]
    refine if_congr (and_iff_right ⟨h, ?_⟩) rfl rfl
    exact sameParam_two_pi_mul_iff.not.1 (hne hs hst ht)
  rw [Diagram.MarkedDiagram.tait, ← finsum_mem_support]
  refine finsum_mem_eq_of_bijOn (fun st => D i (2 * π * st.1)) ⟨?_, ?_, ?_⟩ ?_
  · rintro ⟨s, t⟩ ⟨hs, hst, ht, h⟩
    rw [Function.mem_support, ← hval hs hst ht h]
    split_ifs <;> simp
  · rintro ⟨s, t⟩ ⟨hs, hst, ht, h⟩ ⟨s', t'⟩ ⟨hs', hst', ht', h'⟩ hss
    have key : ∀ u ∈ Ico (0 : ℝ) 1, D i (2 * π * u) = D i (2 * π * s) → u = s ∨ u = t :=
      fun u hu hus => (sameParam_or_sameParam D h (hne hs hst ht) hus).imp
        (fun h' => eq_of_sameParam hu (hmem hs hst ht).1 (sameParam_two_pi_mul_iff.1 h'))
        (fun h' => eq_of_sameParam hu (hmem hs hst ht).2 (sameParam_two_pi_mul_iff.1 h'))
    have hs₁ := key s' (hmem hs' hst' ht').1 hss.symm
    have ht₁ := key t' (hmem hs' hst' ht').2 (h'.symm.trans hss.symm)
    dsimp only at hst hst'
    grind
  · intro x hx
    obtain ⟨s, t, hs, ht, hst⟩ : ∃ s t, D i s = x ∧ D i t = x ∧ ¬Diagram.SameParam i i s t := by
      by_contra! h
      refine hx ?_
      rw [Diagram.MarkedDiagram.selfSign, if_neg, if_neg]
      · exact fun ⟨s, t, hs, ht, hst⟩ => hst (h s t hs ht)
      · exact fun ⟨s, t, hs, ht, hst, _⟩ => hst (h s t hs ht)
    have key : ∀ u, D i (2 * π * Int.fract ((2 * π)⁻¹ * u)) = D i u := fun u => by
      have := apply_eq_of_sameParam D (p := (i, (2 * π)⁻¹ * u))
        (q := (i, Int.fract ((2 * π)⁻¹ * u))) ⟨rfl, -⌊(2 * π)⁻¹ * u⌋, by
          rw [Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor]⟩
      rw [← this, mul_inv_cancel_left₀ two_pi_pos.ne']
    rcases lt_trichotomy (Int.fract ((2 * π)⁻¹ * s)) (Int.fract ((2 * π)⁻¹ * t)) with h | h | h
    · exact ⟨(_, _), ⟨Int.fract_nonneg _, h, Int.fract_lt_one _,
        (key s).trans (hs.trans (ht.symm.trans (key t).symm))⟩, (key s).trans hs⟩
    · obtain ⟨k, hk⟩ := Int.fract_eq_fract.1 h
      refine (hst (sameParam_inv_mul_iff.1 ⟨rfl, -k, ?_⟩)).elim
      rw [Int.cast_neg, ← hk]
      ring
    · exact ⟨(_, _), ⟨Int.fract_nonneg _, h, Int.fract_lt_one _,
        (key t).trans (ht.trans (hs.symm.trans (key s).symm))⟩, (key t).trans ht⟩
  · rintro ⟨s, t⟩ ⟨hs, hst, ht, h⟩
    exact hval hs hst ht h

/-- The figure-eight curve with one corner of its vertex marked: the corner between the two
half-branches ahead if `b` is true, and the opposite corner otherwise. -/
def figureEight (b : Bool) :
    Diagram.MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1 where
  toFun _ := Diagram.eightCurve
  finrank_eq_two' := by simp
  contMDiff' _ := Diagram.contDiff_eightCurve.contMDiff
  periodic' _ := Diagram.periodic_eightCurve
  interior' _ _ := BoundarylessManifold.isInteriorPoint
  mfderiv_ne_zero' _ t := Diagram.mfderiv_curve_ne_zero (Diagram.deriv_eightCurve_ne_zero t)
  transversal' i j s t h hne :=
    Diagram.linearIndependent_mfderiv_curve (Diagram.eightCurve_transversal_fin i j s t h hne)
  no_triple' := Diagram.eightCurve_no_triple_fin
  IsAhead _ s := sin s = 0 ∧ b = true
  isAhead_periodic' _ t := by rw [sin_add_two_pi]
  isAhead_crossing' i _ h := Diagram.eightCurve_vertex_fin i h.1

/-- Two different diagrams with one marked corner at every vertex can give the same diagram with a
marked pair of opposite corners: this happens to the two diagrams `figureEight`. -/
theorem figureEight_ne_and_markPair_eq :
    figureEight true ≠ figureEight false ∧
      markPair (figureEight true) = markPair (figureEight false) := by
  refine ⟨fun h => ?_, markPair_eq_iff.2 ⟨fun _ _ => rfl, fun i j s t hst hne => ?_⟩⟩
  · have : (figureEight true).IsAhead 0 0 := ⟨sin_zero, rfl⟩
    rw [h] at this
    exact Bool.false_ne_true this.2
  · obtain ⟨hs, ht, -⟩ := Diagram.eightCurve_eq_of_not_sameParam (Subsingleton.elim i j) hst hne
    simp [figureEight, hs, ht]

end Published.Links.MarkedDiagram
