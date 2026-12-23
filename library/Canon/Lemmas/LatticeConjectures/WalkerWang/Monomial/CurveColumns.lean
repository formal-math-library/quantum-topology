import Canon.Lemmas.LatticeConjectures.WalkerWang.Monomial.States
import Canon.Lemmas.LatticeConjectures.WalkerWang.Monomial.StepColumns
import Canon.Lemmas.LatticeConjectures.WalkerWang.Monomial.Pass
import Canon.Lemmas.LatticeConjectures.WalkerWang.Monomial.Slide

/-!
# The steps along a curve on lifted labels

On the states of the vertices of a curve and the two junctions every step of the string of
`B_p^s` has one outcome, and so has a walk of the end: its phase times the ratio of the weights.

## Main results

* `LatticeConjectures.PointedLift.junctionArms_waiting`: on the first edge the two junctions
  agree.
* `LatticeConjectures.PointedLift.isColumn_stepMatrix_walk`: the product of the steps of a walk.
-/

-- the states and pairs of junctions need a larger search for instances
set_option synthInstance.maxSize 1024

namespace LatticeConjectures.PointedLift

open FusionTheory CombinatorialMapB

universe u

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {B : T.Braiding}
  {A : Type*} [AddCommGroup A] (K : PointedLift B A)
  {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} [DecidableEq V] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} (b : {dir : E → D // Γ.IsBranching dir}) (s : A) {e₀ : E}

omit [DecidableEq V] in
/-- At a position on the first edge the labels near its two ends agree. -/
theorem eq_of_fitsAt {ℓ : D → A} {d : D} {side : Bool} (hd : Γ.edge d = e₀)
    (h : FitsAt Γ b.1 s e₀ ℓ (d, side)) : ℓ (Γ.flip d) = ℓ d := by
  have h0 := h d
  simp only [hd, if_true, sub_self, edgeDefect, flow, Γ.edge_flip_apply] at h0
  by_cases ho : b.1 e₀ = d
  · have : ¬ b.1 e₀ = Γ.flip d := fun e => Γ.flip_ne d (e.symm.trans ho)
    rw [if_pos ho, if_neg this, add_neg_eq_zero] at h0
    exact h0.symm
  · have : b.1 e₀ = Γ.flip d := hd ▸ IsBranching.dir_edge_eq_flip b.2 (hd.symm ▸ ho)
    rw [if_neg ho, if_pos this, neg_add_eq_zero] at h0
    exact h0.symm

omit [DecidableEq V] in
/-- On the middle of the first edge the moving junction has the arms of the waiting one. -/
theorem junctionArms_waiting {ℓ : D → A} {d : D} {side : Bool} (hd : Γ.edge d = e₀)
    (h : FitsAt Γ b.1 s e₀ ℓ (d, side)) :
    junctionArms Γ b.1 d (leftSide Γ b.1 d) s (ℓ d) =
      (s, waitingArm b.1 s e₀ ℓ (d, leftSide Γ b.1 d)) := by
  have h0 := eq_of_fitsAt b s hd h
  simp only [junctionArms, leftSide, waitingArm, hd]
  by_cases ho : b.1 e₀ = d
  · simp [ho]
  · have : b.1 e₀ = Γ.flip d := hd ▸ IsBranching.dir_edge_eq_flip b.2 (hd.symm ▸ ho)
    simp [this, Γ.flip_ne d, (Γ.flip_ne d).symm, h0]

variable {P : Type*} (L : PlaquetteCurves Γ P) (p : P)
  (root : L.plaquetteVertices p → D)

/-- On the middle of the first edge both junctions are the waiting one and their weights cancel. -/
theorem walkIndex_waiting {ℓ : D → A} {d : D} {side : Bool} (hd : Γ.edge d = e₀)
    (h : FitsAt Γ b.1 s e₀ ℓ (d, side)) :
    K.walkIndex Γ b.1 s root e₀ ℓ (d, leftSide Γ b.1 d) =
        (fun i => K.vertexState Γ b.1 ℓ (root i),
          (K.state s (waitingArm b.1 s e₀ ℓ (d, leftSide Γ b.1 d)),
            K.state s (waitingArm b.1 s e₀ ℓ (d, leftSide Γ b.1 d)))) ∧
      K.walkWeight Γ b.1 s root e₀ ℓ (d, leftSide Γ b.1 d) =
        ∏ i, K.vertexWeight Γ b.1 ℓ (root i) := by
  have ha := junctionArms_waiting b s hd h
  simp only [walkIndex, walkWeight, junctionState, junctionWeight, ha, div_self', mul_one,
    and_self]

/-- The labels fit the end and balance at the vertices of the curve. -/
def FitsCurve (e₀ : E) (ℓ : D → A) (q : D × Bool) : Prop :=
  FitsAt Γ b.1 s e₀ ℓ q ∧ ∀ i, IsBalancedAt Γ b.1 ℓ (root i)

variable {b s L p root} (hΓ : Γ.IsTrivalent)
  (hroot : ∀ i, Γ.vert (root i) = i.1 ∧ Γ.IsRoot b.1 (root i))
include hroot hΓ

/-- **The product of the steps of a walk along a curve.** From labels that fit the end and balance
at the vertices of the curve, a walk whose slides are at these vertices goes to labels of the
same kind, and the column of the product of its steps has one entry: the phase of the walk times
the ratio of the weights. -/
theorem isColumn_stepMatrix_walk {S : E → Prop} {q q' : D × Bool} {l : List (LoopStep D)}
    (h : IsWalk Γ b.1 e₀ S q l q')
    (hl : ∀ d, Sum.inl (Sum.inl d) ∈ l → Γ.vert d ∈ L.plaquetteVertices p)
    {ℓ : D → A} (hℓ : FitsCurve b s L p root e₀ ℓ q) (he₀ : Γ.edge (b.1 e₀) = e₀) :
    FitsCurve b s L p root e₀ (labelsAfter Γ b.1 s l ℓ) q' ∧
      IsColumn ((l.map (L.stepMatrix T B b p (K.proj s))).reverse.prod)
        (K.walkIndex Γ b.1 s root e₀ ℓ q)
        (K.walkIndex Γ b.1 s root e₀ (labelsAfter Γ b.1 s l ℓ) q')
        ((K.walkPhase Γ b.1 s l ℓ * (K.walkWeight Γ b.1 s root e₀ (labelsAfter Γ b.1 s l ℓ) q' /
          K.walkWeight Γ b.1 s root e₀ ℓ q) : Circle) : ℂ) := by
  refine K.isColumn_walk Γ b.1 s (L.stepMatrix T B b p (K.proj s))
    (K.walkIndex Γ b.1 s root e₀) (K.walkWeight Γ b.1 s root e₀) (FitsCurve b s L p root e₀)
    (P := fun a => ∀ d, a = Sum.inl (Sum.inl d) → Γ.vert d ∈ L.plaquetteVertices p)
    ?_ ?_ ?_ ?_ ?_ h (fun a ha d e => hl d (e ▸ ha)) hℓ
  · intro ℓ d hP hI
    have hm := hP d rfl
    have hv : Γ.vert d = Γ.vert (root ⟨_, hm⟩) := (hroot ⟨_, hm⟩).1.symm
    have hinj : Function.Injective fun i => Γ.vert (root i) := fun i j e =>
      Subtype.ext (((hroot i).1.symm.trans e).trans (hroot j).1)
    refine ⟨⟨hI.1.slide Γ b.1 s, fun i => ?_⟩, fun Z => ?_⟩
    · by_cases hi : Γ.vert (root i) = Γ.vert d
      · exact isBalancedAt_slideLabels Γ b hΓ (hroot i).2 hi s (hI.2 i)
      · have hne : ∀ d', Γ.vert d' = Γ.vert (root i) → slideLabels Γ b.1 s d ℓ d' = ℓ d' :=
          fun d' hd' => slideLabels_of_vert_ne Γ b.1 s (hd' ▸ hi) ℓ
        have := hI.2 i
        unfold IsBalancedAt at this ⊢
        rwa [hne _ rfl, hne _ (vert_firstLeg Γ b.1 _), hne _ (vert_secondLeg Γ b.1 _)]
    · rw [← (K.isColumn_slide Γ b.1 s hinj ⟨_, hm⟩ hv he₀ ℓ (fun z =>
        K.slideMatrix_apply_state Γ b hΓ (hroot ⟨_, hm⟩).2 hv.symm s (hI.2 ⟨_, hm⟩) z)) Z]
      simp only [PlaquetteCurves.stepMatrix, Matrix.of_apply, dif_pos hm]
  · intro ℓ d top back _ hI
    refine ⟨hI, fun Z => ?_⟩
    refine K.isColumn_swing Γ b.1 s (root := root) (e₀ := e₀) ℓ
      (K.swingPhase Γ b.1 d top back s (ℓ d))
      (Z := T.crossMatrix B Γ b (K.proj s) d top back) (fun z => ?_) Z
    rw [K.crossMatrix_junctionState Γ b d top back s (ℓ d) z, mul_div_assoc]
  · intro ℓ q top _ _
    have h' := isColumn_stepMatrix_turn L T B b p (K.proj s) top (K.walkIndex Γ b.1 s root e₀ ℓ q)
    rw [K.turn_scalar top s (K.topologicalSpin_proj s)] at h'
    exact h'
  · intro ℓ d he hI
    refine ⟨⟨fun d' => ?_, hI.2⟩, K.walkIndex_middle Γ b.1 s b.2 he hI.1⟩
    have := hI.1 d'
    simpa only [Γ.edge_flip_apply] using this
  · intro ℓ d above hd _ hI
    have hd' : Γ.edge (Γ.flip d) = e₀ := (Γ.edge_flip_apply d).trans hd
    have hI' : FitsAt Γ b.1 s e₀ ℓ (Γ.flip d, leftSide Γ b.1 (Γ.flip d)) := fun d' => by
      simpa only [Γ.edge_flip_apply] using hI.1 d'
    refine ⟨⟨hI', hI.2⟩, ?_⟩
    obtain ⟨i₁, w₁⟩ := K.walkIndex_waiting b s L p root hd hI.1
    obtain ⟨i₂, w₂⟩ := K.walkIndex_waiting b s L p root hd' hI'
    rw [i₁, i₂, w₁, w₂, div_self', mul_one]
    refine isColumn_stepMatrix_pass L T B b p (K.proj s) _ ?_
    by_cases hdown : b.1 e₀ = Γ.flip d
    · have e2 : waitingArm b.1 s e₀ ℓ (d, leftSide Γ b.1 d) =
          s + waitingArm b.1 s e₀ ℓ (Γ.flip d, leftSide Γ b.1 (Γ.flip d)) := by
        simp [waitingArm, hdown, (Γ.flip_ne d).symm]
      rw [decide_eq_true hdown, e2]
      exact fun Z => K.passMatrix_apply_down s _ above Z
    · have ho : b.1 e₀ = d := by
        rcases (Γ.edge_eq_iff d (b.1 e₀)).1 (hd.trans he₀.symm) with e | e
        exacts [e, absurd e hdown]
      have e2 : waitingArm b.1 s e₀ ℓ (Γ.flip d, leftSide Γ b.1 (Γ.flip d)) =
          s + waitingArm b.1 s e₀ ℓ (d, leftSide Γ b.1 d) := by
        simp [waitingArm, ho, Γ.flip_ne d]
      rw [decide_eq_false hdown, e2]
      exact fun Z => K.passMatrix_apply_up s _ above Z

end LatticeConjectures.PointedLift
