/-
Discs of links over the common part of two knots.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.Copies
import Canon.Lemmas.FurtherProofs.KnotContact.Point.Feet

/-!
# Discs of links over the common part of two knots

If two knots agree over an open part of space, then a chord of the link of the first knot and a
point with its ends there is a chord of the link of the second knot and the point, and a disc of
the first link with its boundary there is a disc of the second one.  If the second knot avoids the
point, then types and degrees of chords agree, and so do regularity and signs of discs.

## Main definitions

* `KnotContact.LinkChord.carry`, `KnotContact.LinkDisc.carry`: chords and discs over the common
  part as those of the other link.

## Main results

* `KnotContact.LinkDisc.dimension_carry`, `KnotContact.LinkDisc.hasSign_carry`
-/

open Filter Topology

noncomputable section

namespace KnotContact

variable {U : Set Space} {K K' : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}

/-- The chord has its ends over `U`. -/
def LinkChord.IsOver (c : LinkChord K p) (U : Set Space) : Prop :=
  c.start.1 ∈ U ∧ c.finish.1 ∈ U

/-- A chord with its ends over `U` as a chord of the other link. -/
def LinkChord.carry (h : AgreesOver U K K') (c : LinkChord K p) (hc : c.IsOver U) :
    LinkChord K' p where
  start := c.start
  length := c.length
  length_pos := c.length_pos
  start_mem := c.start_mem.imp (fun hx => h.mem_unitConormal hx hc.1) id
  finish_mem := c.finish_mem.imp (fun hx => h.mem_unitConormal hx hc.2) id

namespace AgreesOver

variable (h : AgreesOver U K K')
include h

/-- The frames of the cones over the links agree. -/
theorem linkFrame_eq {x : Phase} (hx : x ∈ conormalCone K ∨ x.1 = p) (hU : x.1 ∈ U) :
    linkFrame K' p x = linkFrame K p x := by
  unfold linkFrame
  split_ifs with h1
  · rfl
  · exact h.coneFrame_eq (hx.resolve_right h1) hU

/-- A point of the first link over `U` is on the second torus if it is on the first one. -/
theorem mem_unitConormal_iff (hp : ∀ s, K' 0 s ≠ p) {x : Phase}
    (hx : x ∈ unitConormal K ∪ unitFibre p) (hU : x.1 ∈ U) :
    x ∈ unitConormal K' ↔ x ∈ unitConormal K :=
  ⟨fun ⟨s, hs, _⟩ => hx.resolve_right fun h1 => hp s (hs.trans h1.1),
    fun h1 => h.mem_unitConormal h1 hU⟩

end AgreesOver

namespace LinkChord

theorem carry_inj (h : AgreesOver U K K') {c c' : LinkChord K p} (hc : c.IsOver U)
    (hc' : c'.IsOver U) : c.carry h hc = c'.carry h hc' ↔ c = c' :=
  ⟨fun e => LinkChord.ext (congrArg (·.start) e) (congrArg (·.length) e), fun e => by subst e; rfl⟩

variable (h : AgreesOver U K K') (hp : ∀ s, K' 0 s ≠ p) (c : LinkChord K p) (hc : c.IsOver U)
include hp

theorem isPure_carry : (c.carry h hc).IsPure ↔ c.IsPure :=
  and_congr (h.mem_unitConormal_iff hp c.start_mem hc.1)
    (h.mem_unitConormal_iff hp c.finish_mem hc.2)

theorem isToKnot_carry : (c.carry h hc).IsToKnot ↔ c.IsToKnot :=
  and_congr_right' (h.mem_unitConormal_iff hp c.finish_mem hc.2)

theorem isFromKnot_carry : (c.carry h hc).IsFromKnot ↔ c.IsFromKnot :=
  and_congr_left' (h.mem_unitConormal_iff hp c.start_mem hc.1)

/-- The degrees agree. -/
theorem degree_carry : (c.carry h hc).degree = c.degree := by
  have key {x : Phase} (hx : x ∈ unitConormal K) (hU : x.1 ∈ U) :
      footHessian K' p x.1 = footHessian K p x.1 := by
    obtain ⟨s, hs, -⟩ := hx
    obtain ⟨h1, h2⟩ := h.deriv_parameter_eq ⟨s, hs⟩ hU
    simp only [footHessian, h1, h2]
  unfold degree
  by_cases h1 : c.IsPure
  · rw [dif_pos h1, dif_pos ((isPure_carry h hp c hc).2 h1)]
    exact (c.toReebChord h1).degree_carry h hc
  rw [dif_neg h1, dif_neg ((isPure_carry h hp c hc).not.2 h1)]
  by_cases h2 : c.IsFromKnot
  · rw [if_pos h2, if_pos ((isFromKnot_carry h hp c hc).2 h2), ← key h2.1 hc.1]
    rfl
  · have h3 := (c.isPure_or.resolve_left h1).resolve_right h2
    rw [if_neg h2, if_neg ((isFromKnot_carry h hp c hc).not.2 h2), ← key h3.2 hc.2]
    rfl

/-- The ends of the operators at the two chords agree. -/
private theorem end_carry : (c.carry h hc).degree = c.degree ∧
    linkCondition K' p J (c.carry h hc).start = linkCondition K p J c.start ∧
      linkCondition K' p J (c.carry h hc).finish = linkCondition K p J c.finish := by
  have key {x : Phase} (hx : x ∈ unitConormal K ∪ unitFibre p) (hU : x.1 ∈ U) :
      linkCondition K' p J x = linkCondition K p J x :=
    congrArg (complexFrame J x).inverse.comp
      (h.linkFrame_eq (hx.imp FurtherNotions.ConormalCone.mem_of_mem_unitConormal fun hx => hx.1) hU)
  exact ⟨degree_carry h hp c hc, key c.start_mem hc.1, key c.finish_mem hc.2⟩

theorem isCapping_carry (C : EndOperator) :
    IsCapping J (c.carry h hc) C ↔ IsCapping J c C := by
  obtain ⟨h1, h2, h3⟩ := end_carry (J := J) h hp c hc
  unfold IsCapping capIndex
  rw [h1, h2, h3]
  rfl

theorem isCocapping_carry (C : EndOperator) :
    IsCocapping J (c.carry h hc) C ↔ IsCocapping J c C := by
  obtain ⟨h1, h2, h3⟩ := end_carry (J := J) h hp c hc
  unfold IsCocapping cocapIndex
  rw [h1, h2, h3]
  rfl

theorem areCoherent_carry (C C' : EndOperator) :
    AreCoherent J (c.carry h hc) C C' ↔ AreCoherent J c C C' := by
  obtain ⟨-, h2, h3⟩ := end_carry (J := J) h hp c hc
  unfold AreCoherent
  rw [h2, h3]
  rfl

end LinkChord

namespace LinkDisc

/-- The boundary of the disc lies over `U`, with the ends of its chords. -/
structure IsOver (D : LinkDisc K p J) (U : Set Space) : Prop where
  top : D.top.IsOver U
  chord : ∀ i, (D.chord i).IsOver U
  boundary : ∀ s : ℝ, (∀ i, s ≠ D.puncture i) → (D.toFun s).1 ∈ U

variable (h : AgreesOver U K K') (hp : ∀ s, K' 0 s ≠ p) (D : LinkDisc K p J) (hD : D.IsOver U)

/-- A disc with its boundary over `U` as a disc of the other link. -/
def carry : LinkDisc K' p J where
  arity := D.arity
  puncture := D.puncture
  puncture_strictMono := D.puncture_strictMono
  isPositive := D.isPositive
  toFun := D.toFun
  top := D.top.carry h hD.top
  chord i := (D.chord i).carry h (hD.chord i)
  shape := D.shape.imp_right fun ⟨h1, i, hi, hi', h2, h3⟩ =>
    ⟨⟨h1.1, h.mem_unitConormal h1.2 hD.top.2⟩, i, hi, hi',
      ⟨h.mem_unitConormal h2.1 (hD.chord i).1, h2.2⟩, fun j hj =>
        ⟨(h3 j hj).1, h.mem_unitConormal (h3 j hj).2.1 (hD.chord j).1,
          h.mem_unitConormal (h3 j hj).2.2 (hD.chord j).2⟩⟩
  contDiffOn := D.contDiffOn
  fibre_ne_zero := D.fibre_ne_zero
  holomorphic := D.holomorphic
  boundary s hs := (D.boundary s hs).imp (fun hx => h.mem_conormalCone hx (hD.boundary s hs)) id
  asymptotic_top := D.asymptotic_top
  asymptotic := D.asymptotic
  cylindrical := D.cylindrical

theorem isOver_carry : (D.carry h hD).IsOver U :=
  ⟨hD.top, hD.chord, hD.boundary⟩

/-- Equal discs are carried to equal ones. -/
theorem isSame_carry (E : LinkDisc K p J) (hE : E.IsOver U) :
    (D.carry h hD).IsSame (E.carry h hE) ↔ D.IsSame E := by
  simp only [IsSame, carry, LinkChord.carry_inj]

include hp in
theorem isProductShape_carry : (D.carry h hD).IsProductShape ↔ D.IsProductShape := by
  simp only [IsProductShape, carry, LinkChord.isToKnot_carry h hp, LinkChord.isFromKnot_carry h hp]

include hp in
theorem dimension_carry : (D.carry h hD).dimension = D.dimension := by
  simp only [dimension, carry, LinkChord.degree_carry h hp]
  rfl

include h hD in
/-- The frames along the boundary agree. -/
private theorem linkFrame_eq (s : ℝ) (hs : ∀ i, s ≠ D.puncture i) :
    linkFrame K' p (D.toFun s) = linkFrame K p (D.toFun s) :=
  h.linkFrame_eq ((D.boundary s hs).imp_right fun hx => hx.1) (hD.boundary s hs)

include h hD in
/-- The signs of the linearised equations agree. -/
private theorem hasSign_linkTarget_iff (top : EndOperator) (E : Fin D.arity → EndOperator)
    (σ : ℤˣ) :
    (linkTarget K' p J).HasSign D.puncture D.toFun (D.top.radial J)
        ((linkTarget K' p J).symmetryFields D.puncture D.toFun) top E σ ↔
      (linkTarget K p J).HasSign D.puncture D.toFun (D.top.radial J)
        ((linkTarget K p J).symmetryFields D.puncture D.toFun) top E σ := by
  have key (T : FramedTarget) (B : Phase → (Fin 3 → ℝ) →L[ℝ] Phase) :
      ({ T with boundary := B } : FramedTarget).symmetryFields D.puncture D.toFun =
        T.symmetryFields D.puncture D.toFun := rfl
  change ({ linkTarget K p J with boundary := linkFrame K' p } : FramedTarget).HasSign _ _ _
    (({ linkTarget K p J with boundary := linkFrame K' p } : FramedTarget).symmetryFields _ _) _ _ _
      ↔ _
  rw [key]
  exact FramedTarget.hasSign_congr_boundary (T := linkTarget K p J) (D.linkFrame_eq h hD) _
    D.puncture_strictMono.injective _ _ _ σ

include hp in
/-- **The two discs have the same sign**, if the operators at their chords agree. -/
theorem hasSign_carry {cap cocap : LinkChord K p → EndOperator}
    {cap' cocap' : LinkChord K' p → EndOperator}
    (hcap : ∀ c (hc : c.IsOver U), cap' (c.carry h hc) = cap c ∧ cocap' (c.carry h hc) = cocap c)
    (σ : ℤˣ) : (D.carry h hD).HasSign cap' cocap' σ ↔ D.HasSign cap cocap σ := by
  have h1 : (D.carry h hD).insertedAt cap' cocap' = D.insertedAt cap cocap := by
    funext i
    have h2 := hcap _ (hD.chord i)
    simp only [insertedAt, carry, h2]
  have h2 : cap' (D.carry h hD).top = cap D.top := (hcap _ hD.top).1
  have h3 : (D.carry h hD).HasCappingOperators cap' cocap' ↔ D.HasCappingOperators cap cocap := by
    unfold HasCappingOperators
    rw [h2]
    refine and_congr (LinkChord.isCapping_carry h hp _ hD.top _) (forall_congr' fun i => ?_)
    have h4 : cap' ((D.carry h hD).chord i) = cap (D.chord i) := (hcap _ (hD.chord i)).1
    have h5 : cocap' ((D.carry h hD).chord i) = cocap (D.chord i) := (hcap _ (hD.chord i)).2
    rw [h4, h5]
    exact and_congr (LinkChord.isCapping_carry h hp _ (hD.chord i) _) (imp_congr_right fun _ =>
      and_congr (LinkChord.isCocapping_carry h hp _ (hD.chord i) _)
        (LinkChord.areCoherent_carry h hp _ (hD.chord i) _ _))
  rw [hasSign_iff, hasSign_iff, h1, h2, h3]
  exact and_congr_right' (D.hasSign_linkTarget_iff h hD _ _ σ)

end LinkDisc

end KnotContact

end
