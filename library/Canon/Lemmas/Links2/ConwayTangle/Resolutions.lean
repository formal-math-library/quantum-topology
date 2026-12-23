/-
The curves of the resolutions of tangle diagrams with four ends.
-/
import Canon.Diagram.Rational
import Canon.Lemmas.Diagram.Erase
import Canon.Lemmas.Diagram.RationalTangleJones
import Canon.Lemmas.Diagram.TangleSumCycle
import Canon.Lemmas.Tangle.MatchingPlanar
import Canon.Lemmas.Tangle.OutsideCircles
import Canon.Lemmas.Tangle.ResolveSemantics

/-!
# The resolutions of tangle diagrams with four ends

A resolution of a tangle diagram with four ends joins the ends in one of two ways and has a number
of closed curves.  This file computes both for a diagram with one crossing more, for the sum of two
diagrams, and for the link diagrams that close a tangle diagram up.

## Main results

* `Published2.Links.ConwayTangle.partner_eq_closePair`: the two ways to join the ends.
* `Published2.Links.ConwayTangle.partner_addCrossing`: one crossing more.
* `Published2.Links.ConwayTangle.partner_tangleSum`: the sum of two diagrams.
* `Published2.Links.ConwayTangle.numCircles_closeUp`: the closures.
-/

namespace Published2.Links.ConwayTangle

open Diagram TangleB TangleB.PD
open Diagram.RationalJones (closePair circles nextClosing extraCircles smoothAt)

/-! ### The two ways to join the ends -/

/-- The curves of a resolution join the ends as one of the two tangles without crossings does. -/
theorem partner_eq_closePair (T : PD 2 2) (s : T.State) :
    T.partner s = closePair true ∨ T.partner s = closePair false := by
  have h : ∀ τ : Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2, TemperleyLiebB.IsDiagram τ →
      τ = closePair true ∨ τ = closePair false := by
    decide +kernel
  exact h _ (TangleB.PD.partner_isDiagram T s)

/-- The two pairings are different. -/
theorem closePair_injective : Function.Injective closePair := by decide

/-- Two pairings of the four ends form two circles if they are equal, and one circle otherwise. -/
theorem numCircles_closePair (t b : Bool) :
    StateCircles.numCircles (closePair t) (closePair b) = if t = b then 2 else 1 := by
  cases t <;> cases b
  · exact RationalJones.numCircles_eq_of_labels _ _ (Sum.elim id id) Sum.inl 2 (by decide)
      (by decide) (by decide) (by decide)
  · exact RationalJones.numCircles_eq_of_labels _ _ (fun _ => 0) (fun _ => endNW) 2 (by decide)
      (by decide) (by decide) (by decide)
  · exact RationalJones.numCircles_eq_of_labels _ _ (fun _ => 0) (fun _ => endNW) 2 (by decide)
      (by decide) (by decide) (by decide)
  · exact RationalJones.numCircles_eq_of_labels _ _ (Sum.elim (fun _ => 0) fun _ => 1)
      (fun i => if i = 0 then endSW else endNW) 2 (by decide) (by decide) (by decide) (by decide)

/-- Closing a resolution up adds two circles if the closing arcs join the ends as its curves do,
and one circle otherwise. -/
theorem circles_eq (T : PD 2 2) (s : T.State) {t : Bool} (ht : T.partner s = closePair t)
    (b : Bool) : circles T s b = T.numCircles s + if t = b then 2 else 1 := by
  have hinv : ∀ b e, closePair b (closePair b e) = e := by decide
  have hne : ∀ b e, closePair b e ≠ e := by decide
  have h := T.toRaw.numCircles_add_numCircles s (Function.Involutive.toPerm (closePair b) (hinv b))
    (hinv b) (hne b)
  rw [← numCircles_closePair, ← ht]
  exact (Nat.add_comm _ _).trans h.symm

/-! ### One crossing more -/

/-- How a resolution of a diagram with a twist added, on the right for `h = true` and on top for
`h = false`, joins the ends, and how many circles it has. -/
theorem partner_addCrossing (T : PD 2 2) {κ : ZMod 4 → ZMod 4}
    {hκ : ∀ i, κ (κ i) = i} {hκ' : ∀ i, κ i ≠ i} {b₁ b₂ : Fin 2 ⊕ Fin 2} {i₁ i₂ : ZMod 4}
    (hb : b₁ ≠ b₂) (hi : i₁ ≠ i₂) (hκi : κ i₁ ≠ i₂) {pos : Bool} {hP} (h : Bool)
    (hloc : ∀ γ b, RationalJones.IsLocalContraction κ b₁ b₂ i₁ i₂ γ b (nextClosing h γ b)
      (extraCircles h γ b)) (s : T.State) (β t : Bool) (ht : T.partner s = closePair t) :
    (addCrossing T κ hκ hκ' b₁ b₂ i₁ i₂ pos hP).partner (Fin.snoc (α := fun _ => Bool) s β) =
        closePair (if (pos == β) = h then t else !h) ∧
      (addCrossing T κ hκ hκ' b₁ b₂ i₁ i₂ pos hP).numCircles
          (Fin.snoc (α := fun _ => Bool) s β) =
        T.numCircles s + if (pos == β) ≠ h ∧ t = !h then 1 else 0 := by
  set D := addCrossing T κ hκ hκ' b₁ b₂ i₁ i₂ pos hP
  obtain ⟨t', ht'⟩ : ∃ t', D.partner (Fin.snoc (α := fun _ => Bool) s β) = closePair t' :=
    (partner_eq_closePair D _).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
  have e : ∀ b, D.numCircles (Fin.snoc (α := fun _ => Bool) s β) + (if t' = b then 2 else 1) =
      (T.numCircles s + if t = nextClosing h (pos == β) b then 2 else 1) +
        extraCircles h (pos == β) b := fun b => by
    rw [← circles_eq D _ ht', ← circles_eq T s ht]
    exact RationalJones.circles_addCrossing T hκ hκ' hb hi hκi s β b _ _ (hloc _ _)
  have e1 := e true
  have e2 := e false
  rw [ht']
  generalize (pos == β) = γ at *
  generalize D.numCircles (Fin.snoc (α := fun _ => Bool) s β) = c at *
  generalize T.numCircles s = c' at *
  revert e1 e2
  clear e ht ht'
  cases t <;> cases t' <;> cases h <;> cases γ <;> simp [nextClosing, extraCircles] <;> omega

/-! ### Closures -/

/-- The circles of two systems side by side. -/
theorem numCircles_sumMap {H P : Type*} [Finite H] [Finite P] (α τ : H → H) (κ μ : P → P) :
    StateCircles.numCircles (Sum.map α κ) (Sum.map τ μ) =
      StateCircles.numCircles α τ + StateCircles.numCircles κ μ := by
  unfold StateCircles.numCircles
  rw [← Nat.card_sum]
  refine Nat.card_congr ⟨Quotient.lift (Sum.map (Quotient.mk _) (Quotient.mk _)) ?_,
    Sum.elim (Quotient.map' Sum.inl ?_) (Quotient.map' Sum.inr ?_), ?_, ?_⟩
  · intro a b h
    have h' : StateCircles.circleSetoid (Sum.map α κ) (Sum.map τ μ) ≤ Setoid.ker
        (Sum.map (Quotient.mk (StateCircles.circleSetoid α τ))
          (Quotient.mk (StateCircles.circleSetoid κ μ))) := by
      refine StateCircles.circleSetoid_le ?_ ?_ <;> rintro (x | x)
      · exact congrArg Sum.inl (Quotient.sound (StateCircles.circleSetoid_left α τ x))
      · exact congrArg Sum.inr (Quotient.sound (StateCircles.circleSetoid_left κ μ x))
      · exact congrArg Sum.inl (Quotient.sound (StateCircles.circleSetoid_right α τ x))
      · exact congrArg Sum.inr (Quotient.sound (StateCircles.circleSetoid_right κ μ x))
    exact h' h
  · intro a b h
    exact StateCircles.Contraction.rel_map (fun x => StateCircles.circleSetoid_left _ _ (Sum.inl x))
      (fun x => StateCircles.circleSetoid_right _ _ (Sum.inl x)) h
  · intro a b h
    exact StateCircles.Contraction.rel_map (fun x => StateCircles.circleSetoid_left _ _ (Sum.inr x))
      (fun x => StateCircles.circleSetoid_right _ _ (Sum.inr x)) h
  · rintro ⟨x | x⟩ <;> rfl
  · rintro (x | x) <;> induction x using Quotient.inductionOn' <;> rfl

/-- The circles of a resolution of a link diagram obtained from a tangle diagram by joining the ends
in pairs. -/
theorem numCircles_closeUp (T : PD 2 2) {e₁ e₁' e₂ e₂' : Fin 2 ⊕ Fin 2}
    (h : [e₁, e₁', e₂, e₂'].Nodup)
    (hadj : boundaryEquiv 2 2 e₁' ≠ boundaryEquiv 2 2 e₁ + 2) {b : Bool}
    (h₁ : closePair b e₁ = e₁') (h₂ : closePair b e₂ = e₂') (s : T.State) :
    (closeUp T e₁ e₁' e₂ e₂' h hadj).numCircles s = circles T s b := by
  set N := closeUp T e₁ e₁' e₂ e₂' h hadj
  have hc : ∀ b e, closePair b (closePair b e) = e := by decide
  have hcov := end_mem_of_nodup e₁ e₁' e₂ e₂' h
  obtain ⟨⟨h11, h12, h12'⟩, ⟨h1'2, h1'2'⟩, h22⟩ :
      (e₁ ≠ e₁' ∧ e₁ ≠ e₂ ∧ e₁ ≠ e₂') ∧ (e₁' ≠ e₂ ∧ e₁' ≠ e₂') ∧ e₂ ≠ e₂' := by
    simpa using h
  set E₁ := detach T.edge (Sum.inr e₁) (Sum.inr e₁')
  have i1 : ∀ x, E₁ (E₁ x) = x := detach_detach T.edge_edge _ _
  have n1 : ∀ x, E₁ x ≠ x := detach_ne T.edge_ne _ _
  set E₂ := detach E₁ (Sum.inr e₂) (Sum.inr e₂') with hE₂
  have i2 : ∀ x, E₂ (E₂ x) = x := detach_detach i1 _ _
  set τ : T.Dart → T.Dart := Sum.map (N.smooth s) (closePair b) with hτ
  have iτ : ∀ x, τ (τ x) = x := by
    rintro (x | x)
    exacts [congrArg Sum.inl (N.smooth_involutive s x), congrArg Sum.inr (hc b x)]
  have c1 := StateCircles.numCircles_detach T.edge_edge T.edge_ne iτ (a := Sum.inr e₁)
    (b := Sum.inr e₁') (by simpa using h11) (congrArg Sum.inr h₁)
  have c2 := StateCircles.numCircles_detach i1 n1 iτ (a := Sum.inr e₂)
    (b := Sum.inr e₂') (by simpa using h22) (congrArg Sum.inr h₂)
  have hE : E₂ = Sum.map N.edge (closePair b) := by
    funext x
    rcases x with x | e
    · exact detach_detach_inl T h x
    · have a2 : E₂ (Sum.inr e₂) = Sum.inr e₂' := detach_left i1 n1 (by simpa using h22)
      have a1 : E₂ (Sum.inr e₁) = Sum.inr e₁' :=
        detach_of_pair i1 (detach_left T.edge_edge T.edge_ne (by simpa using h11))
          (by simpa using h12) (by simpa using h1'2) (by simpa using h12') (by simpa using h1'2')
      change E₂ (Sum.inr e) = Sum.inr (closePair b e)
      rcases hcov e with rfl | rfl | rfl | rfl
      · rw [a1, h₁]
      · rw [← a1, i2, ← h₁, hc]
      · rw [a2, h₂]
      · rw [← a2, i2, ← h₂, hc]
  have c3 : StateCircles.numCircles E₂ τ = StateCircles.numCircles N.edge (N.smooth s) + 2 :=
    (congrArg (fun E => StateCircles.numCircles E τ) hE).trans
      ((numCircles_sumMap N.edge (N.smooth s) _ _).trans
        (congrArg (_ + ·) ((numCircles_closePair b b).trans (if_pos rfl))))
  have hl : N.loops = T.loops + (if T.edge (Sum.inr e₁) = Sum.inr e₁' then 1 else 0) +
    if E₁ (Sum.inr e₂) = Sum.inr e₂' then 1 else 0 := rfl
  have key : StateCircles.numCircles N.edge (N.smooth s) + N.loops =
      StateCircles.numCircles T.edge τ + T.loops := by
    change StateCircles.numCircles E₂ τ = StateCircles.numCircles E₁ τ + _ at c2
    change StateCircles.numCircles E₁ τ = _ at c1
    rw [hl]
    split_ifs at c1 c2 ⊢ <;> omega
  exact (PD.numCircles_eq N s).trans key

/-! ### The sum of two diagrams -/

/-- The joins of a sum and of its closure, between the ends of the left and of the right summand. -/
def outer (b : Bool) : (Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2) → (Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2)
  | Sum.inl p => if p = endNE then Sum.inr endNW else if p = endSE then Sum.inr endSW else
      if b then Sum.inr (closePair true p) else Sum.inl (closePair false p)
  | Sum.inr p => if p = endNW then Sum.inl endNE else if p = endSW then Sum.inl endSE else
      if b then Sum.inl (closePair true p) else Sum.inr (closePair false p)

/-- The joins pair the ends. -/
theorem outer_outer : ∀ b p, outer b (outer b p) = p := by decide

/-- No end is joined to itself. -/
theorem outer_ne : ∀ b p, outer b p ≠ p := by decide

/-- The circles of two resolved summands. -/
theorem numCircles_outer (t u b : Bool) :
    StateCircles.numCircles (Sum.map (closePair t) (closePair u)) (outer b) =
      (if (t && u) = b then 2 else 1) + if t = false ∧ u = false then 1 else 0 := by
  have one : ∀ (h : ∀ z, Sum.inl endNW ∈ RationalJones.reach
      (Sum.map (closePair t) (closePair u)) (outer b) 7 z),
      StateCircles.numCircles (Sum.map (closePair t) (closePair u)) (outer b) = 1 := fun h =>
    RationalJones.numCircles_eq_of_labels _ _ (fun _ => 0) (fun _ => Sum.inl endNW) 7 (by decide)
      (by simp) (by simp) h
  cases t <;> cases u <;> cases b
  · exact RationalJones.numCircles_eq_of_labels _ _
      (fun p => if p = Sum.inl endNW ∨ p = Sum.inl endSW then (0 : Fin 3) else
        if p = Sum.inr endNE ∨ p = Sum.inr endSE then 1 else 2)
      ![Sum.inl endNW, Sum.inr endNE, Sum.inl endNE] 4 (by decide)
      (by decide) (by decide) (by decide +kernel)
  · exact RationalJones.numCircles_eq_of_labels _ _
      (fun p => if p = Sum.inl endNW ∨ p = Sum.inl endSW ∨ p = Sum.inr endNE ∨ p = Sum.inr endSE
        then (0 : Fin 2) else 1)
      ![Sum.inl endNW, Sum.inl endNE] 4 (by decide)
      (by decide) (by decide) (by decide +kernel)
  · exact RationalJones.numCircles_eq_of_labels _ _
      (fun p => if p = Sum.inl endNW ∨ p = Sum.inl endSW then (0 : Fin 2) else 1)
      ![Sum.inl endNW, Sum.inl endNE] 7 (by decide)
      (by decide) (by decide) (by decide +kernel)
  · exact one (by decide +kernel)
  · exact RationalJones.numCircles_eq_of_labels _ _
      (fun p => if p = Sum.inr endNE ∨ p = Sum.inr endSE then (0 : Fin 2) else 1)
      ![Sum.inr endNE, Sum.inl endNE] 7 (by decide)
      (by decide) (by decide) (by decide +kernel)
  · exact one (by decide +kernel)
  · exact one (by decide +kernel)
  · exact RationalJones.numCircles_eq_of_labels _ _
      (Sum.elim (Sum.elim (fun _ => (0 : Fin 2)) fun _ => 1) (Sum.elim (fun _ => 0) fun _ => 1))
      ![Sum.inl endSW, Sum.inl endNE] 4 (by decide)
      (by decide) (by decide) (by decide +kernel)


/-- The arcs of the resolutions of two summands and the joins between their ends. -/
def joined (S T : PD 2 2) (s : S.State) (s' : T.State) (b : Bool) :
    S.Dart ⊕ T.Dart → S.Dart ⊕ T.Dart
  | Sum.inl (Sum.inl x) => Sum.inl (Sum.inl (S.toRaw.smooth s x))
  | Sum.inl (Sum.inr p) => Sum.map Sum.inr Sum.inr (outer b (Sum.inl p))
  | Sum.inr (Sum.inl x) => Sum.inr (Sum.inl (T.toRaw.smooth s' x))
  | Sum.inr (Sum.inr p) => Sum.map Sum.inr Sum.inr (outer b (Sum.inr p))

/-- Two summands side by side, with their ends joined, have the circles of their resolutions and
those that the joins form with the curves between the ends. -/
theorem numCircles_joined (S T : PD 2 2) (s : S.State) (s' : T.State) (b : Bool) :
    StateCircles.numCircles (Sum.map S.edge T.edge) (joined S T s s' b) + S.loops + T.loops =
      S.numCircles s + T.numCircles s' +
        StateCircles.numCircles (Sum.map (S.partner s) (T.partner s')) (outer b) := by
  let Γ : (Fin 2 ⊕ Fin 2) ⊕ T.Dart → (Fin 2 ⊕ Fin 2) ⊕ T.Dart
    | Sum.inl p => Sum.map id Sum.inr (outer b (Sum.inl p))
    | Sum.inr (Sum.inl x) => Sum.inr (Sum.inl (T.toRaw.smooth s' x))
    | Sum.inr (Sum.inr p) => Sum.map id Sum.inr (outer b (Sum.inr p))
  have hΓ' : ∀ p : (Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2),
      Γ (Sum.map id Sum.inr p) = Sum.map id Sum.inr (outer b p) := by
    rintro (p | p) <;> rfl
  have hΓ : ∀ w, Γ (Γ w) = w := by
    rintro (p | x | p)
    · exact (hΓ' _).trans (congrArg _ (outer_outer b _))
    · exact congrArg (fun x => Sum.inr (Sum.inl x)) (T.toRaw.smooth_involutive s' x)
    · exact (hΓ' _).trans (congrArg _ (outer_outer b _))
  have hinj : Function.Injective (Sum.map id Sum.inr :
      (Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2) → (Fin 2 ⊕ Fin 2) ⊕ T.Dart) :=
    Function.Injective.sumMap Function.injective_id Sum.inr_injective
  have hΓf : ∀ w, Γ w ≠ w := by
    rintro (p | x | p) h
    · exact outer_ne b _ (hinj h)
    · exact T.toRaw.smooth_ne_self s' x (Sum.inl_injective (Sum.inr_injective h))
    · exact outer_ne b _ (hinj h)
  have h1 := S.toRaw.numCircles_add_numCircles_outside s T.edge_edge T.edge_ne hΓ hΓf
  let Γ₂ : (Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2) → (Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2) :=
    fun w => (outer b w.swap).swap
  have h2 := T.toRaw.numCircles_add_numCircles_outside s' (S.toRaw.partner_partner s)
    (S.toRaw.partner_ne s) (Γ := Γ₂) (fun w => by simp [Γ₂, outer_outer]) (fun w h => by
      refine outer_ne b w.swap ?_
      rw [← Sum.swap_swap (outer b w.swap)]
      exact congrArg Sum.swap h)
  have e1 : StateCircles.numCircles (S.toRaw.outsideEdge T.edge) (Sum.map (S.toRaw.smooth s) Γ) =
      StateCircles.numCircles (Sum.map S.edge T.edge) (joined S T s s' b) := by
    refine StateCircles.Contraction.numCircles_congr _ _ _ _ (Equiv.sumAssoc _ _ _) ?_ ?_
    · rintro ((x | p) | y) <;> rfl
    · rintro ((x | p) | (x | p))
      · rfl
      · show Equiv.sumAssoc _ _ _ (Sum.map Sum.inr Sum.inr (outer b (Sum.inl p))) =
          Sum.inr (Sum.map id Sum.inr (outer b (Sum.inl p)))
        generalize outer b (Sum.inl p) = q
        rcases q with q | q <;> rfl
      · rfl
      · show Equiv.sumAssoc _ _ _ (Sum.map Sum.inr Sum.inr (outer b (Sum.inr p))) =
          Sum.inr (Sum.map id Sum.inr (outer b (Sum.inr p)))
        generalize outer b (Sum.inr p) = q
        rcases q with q | q <;> rfl
  have e2 : StateCircles.numCircles (T.toRaw.outsideEdge (S.partner s))
        (Sum.map (T.toRaw.smooth s') Γ₂) =
      StateCircles.numCircles (Sum.map (S.partner s) T.edge) Γ := by
    refine StateCircles.Contraction.numCircles_congr _ _ _ _
      ((Equiv.sumComm _ _).trans (Equiv.sumAssoc _ _ _)) ?_ ?_
    · rintro (p | x | p) <;> rfl
    · rintro (p | x | p)
      · show Equiv.sumAssoc _ _ _ (Sum.swap (Sum.map id Sum.inr (outer b (Sum.inl p)))) =
          Sum.inr (outer b (Sum.inl p)).swap
        generalize outer b (Sum.inl p) = q
        rcases q with q | q <;> rfl
      · rfl
      · show Equiv.sumAssoc _ _ _ (Sum.swap (Sum.map id Sum.inr (outer b (Sum.inr p)))) =
          Sum.inr (outer b (Sum.inr p)).swap
        generalize outer b (Sum.inr p) = q
        rcases q with q | q <;> rfl
  have e3 : StateCircles.numCircles (Sum.map (T.partner s') (S.partner s)) Γ₂ =
      StateCircles.numCircles (Sum.map (S.partner s) (T.partner s')) (outer b) :=
    StateCircles.Contraction.numCircles_congr _ _ _ _ (Equiv.sumComm _ _)
      (by rintro (p | p) <;> rfl) (by rintro (p | p) <;> rfl)
  have h1' : S.numCircles s + StateCircles.numCircles (Sum.map (S.partner s) T.edge) Γ =
      S.loops + StateCircles.numCircles (S.toRaw.outsideEdge T.edge)
        (Sum.map (S.toRaw.smooth s) Γ) := h1
  have h2' : T.numCircles s' + StateCircles.numCircles (Sum.map (T.partner s') (S.partner s)) Γ₂ =
      T.loops + StateCircles.numCircles (T.toRaw.outsideEdge (S.partner s))
        (Sum.map (T.toRaw.smooth s') Γ₂) := h2
  omega


/-- The arcs and joins form a pairing. -/
theorem joined_involutive (S T : PD 2 2) (s : S.State) (s' : T.State) (b : Bool) (w) :
    joined S T s s' b (joined S T s s' b w) = w := by
  have h : ∀ p : (Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2),
      joined S T s s' b (Sum.map Sum.inr Sum.inr p) = Sum.map Sum.inr Sum.inr (outer b p) := by
    rintro (p | p) <;> rfl
  rcases w with (x | p) | (x | p)
  · exact congrArg (fun x => Sum.inl (Sum.inl x)) (S.toRaw.smooth_involutive s x)
  · exact (h _).trans (congrArg _ (outer_outer b _))
  · exact congrArg (fun x => Sum.inr (Sum.inl x)) (T.toRaw.smooth_involutive s' x)
  · exact (h _).trans (congrArg _ (outer_outer b _))

/-- The four ends that a sum joins. -/
def inner (S T : PD 2 2) : Fin 2 ⊕ Fin 2 → S.Dart ⊕ T.Dart :=
  Sum.elim ![Sum.inl (Sum.inr endSE), Sum.inr (Sum.inr endSW)]
    ![Sum.inl (Sum.inr endNE), Sum.inr (Sum.inr endNW)]

/-- The points of a sum and the four ends that it joins are all the points of the summands. -/
theorem bijective_sumIncl (S T : PD 2 2) :
    Function.Bijective (Sum.elim (sumIncl S.numCrossings T.numCrossings) (inner S T)) := by
  constructor
  · refine (sumIncl_injective _ _).sumElim ?_ ?_
    · rintro (i | i) (j | j) h <;> fin_cases i <;> fin_cases j <;> simp [inner] at h ⊢
    · rintro d p h
      refine sumIncl_ne _ _ d ?_
      rw [h]
      rcases p with i | i <;> fin_cases i <;> simp [inner]
  · intro y
    by_cases hy : y = Sum.inl (Sum.inr endNE) ∨ y = Sum.inr (Sum.inr endNW) ∨
      y = Sum.inl (Sum.inr endSE) ∨ y = Sum.inr (Sum.inr endSW)
    · rcases hy with rfl | rfl | rfl | rfl
      exacts [⟨Sum.inr (Sum.inr 0), rfl⟩, ⟨Sum.inr (Sum.inr 1), rfl⟩, ⟨Sum.inr (Sum.inl 0), rfl⟩,
        ⟨Sum.inr (Sum.inl 1), rfl⟩]
    · obtain ⟨x, rfl⟩ := exists_sumIncl _ _ y hy
      exact ⟨Sum.inl x, rfl⟩

/-- The arcs of a resolution at one crossing. -/
theorem smoothAt_eq {n : ℕ} (v s : Fin n → Bool) (c : Fin n) (i : ZMod 4) :
    smoothAt v s (c, i) =
      (c, if (decide (i = 1 ∨ i = 3) == v c) = s c then i + 1 else i - 1) := by
  by_cases h : (decide (i = 1 ∨ i = 3) == v c) = s c
  · rw [if_pos h]
    exact if_pos h
  · rw [if_neg h]
    exact if_neg h

/-- The circles of a resolution of a closed-up sum. -/
theorem circles_tangleSum (S T : PD 2 2) (s : S.State) (s' : T.State) (b : Bool) :
    circles (tangleSum S T) (Fin.append s s') b =
      StateCircles.numCircles (Sum.map S.edge T.edge) (joined S T s s' b) + S.loops + T.loops := by
  obtain ⟨he, hl⟩ := tangleSum_eq_cutPairs S T
  set N := tangleSum S T
  have h2 : ∀ x, Sum.map S.edge T.edge (Sum.map S.edge T.edge x) = x := by
    rintro (x | x) <;> simp [S.edge_edge, T.edge_edge]
  have h : ∀ x, Sum.map S.edge T.edge x ≠ x := by
    rintro (x | x) <;> simp [S.edge_ne, T.edge_ne]
  have c1 := StateCircles.numCircles_detach h2 h (joined_involutive S T s s' b)
    (a := Sum.inl (Sum.inr endNE)) (b := Sum.inr (Sum.inr endNW)) (by simp) rfl
  set E := detach (Sum.map S.edge T.edge) (Sum.inl (Sum.inr endNE)) (Sum.inr (Sum.inr endNW))
  have i1 : ∀ x, E (E x) = x := detach_detach h2 _ _
  have n1 : ∀ x, E x ≠ x := detach_ne h _ _
  have c2 := StateCircles.numCircles_detach i1 n1 (joined_involutive S T s s' b)
    (a := Sum.inl (Sum.inr endSE)) (b := Sum.inr (Sum.inr endSW)) (by simp) rfl
  set C := detach E (Sum.inl (Sum.inr endSE)) (Sum.inr (Sum.inr endSW))
  have c3 : StateCircles.numCircles C (joined S T s s' b) =
      StateCircles.numCircles (Sum.map N.edge (closePair true))
        (Sum.map (Sum.map (smoothAt N.oddOver (Fin.append s s')) (closePair b)) (closePair true)) := by
    refine StateCircles.Contraction.numCircles_congr _ _ _ _
      (Equiv.ofBijective _ (bijective_sumIncl S T)) ?_ ?_
    · rintro (d | p)
      · exact (he d).symm
      · have a1 : C (Sum.inl (Sum.inr endSE)) = Sum.inr (Sum.inr endSW) :=
          detach_left i1 n1 (by simp)
        have a2 : C (Sum.inr (Sum.inr endSW)) = Sum.inl (Sum.inr endSE) :=
          detach_right n1 (by simp)
        have a3 : C (Sum.inl (Sum.inr endNE)) = Sum.inr (Sum.inr endNW) :=
          detach_of_pair i1 (detach_left h2 h (by simp)) (by simp) (by simp) (by simp) (by simp)
        have a4 : C (Sum.inr (Sum.inr endNW)) = Sum.inl (Sum.inr endNE) :=
          detach_of_pair i1 (detach_right h (by simp)) (by simp) (by simp) (by simp) (by simp)
        rcases p with i | i <;> fin_cases i
        exacts [a1.symm, a2.symm, a3.symm, a4.symm]
    · rintro ((⟨c, i⟩ | p) | p)
      · show sumIncl _ _ (Sum.inl (smoothAt N.oddOver (Fin.append s s') (c, i))) =
          joined S T s s' b (sumIncl _ _ (Sum.inl (c, i)))
        have hl : ∀ k j, sumIncl S.numCrossings T.numCrossings (Sum.inl (Fin.castAdd _ k, j)) =
            Sum.inl (Sum.inl (k, j)) := fun k j => by simp [sumIncl]
        have hr : ∀ k j, sumIncl S.numCrossings T.numCrossings (Sum.inl (Fin.natAdd _ k, j)) =
            Sum.inr (Sum.inl (k, j)) := fun k j => by simp [sumIncl]
        let v : Fin (S.numCrossings + T.numCrossings) → Bool := N.oddOver
        induction c using Fin.addCases with
        | left k =>
          have ho : v (Fin.castAdd T.numCrossings k) = S.oddOver k := by
            simp [v, N, tangleSum]
          have e := smoothAt_eq v (Fin.append s s') (Fin.castAdd T.numCrossings k) i
          rw [ho, Fin.append_left] at e
          rw [hl]
          exact (congrArg (fun x => sumIncl _ _ (Sum.inl x)) e).trans ((hl _ _).trans
            (congrArg (fun x => Sum.inl (Sum.inl x)) (smoothAt_eq S.oddOver s k i).symm))
        | right k =>
          have ho : v (Fin.natAdd S.numCrossings k) = T.oddOver k := by
            simp [v, N, tangleSum]
          have e := smoothAt_eq v (Fin.append s s') (Fin.natAdd S.numCrossings k) i
          rw [ho, Fin.append_right] at e
          rw [hr]
          exact (congrArg (fun x => sumIncl _ _ (Sum.inl x)) e).trans ((hr _ _).trans
            (congrArg (fun x => Sum.inr (Sum.inl x)) (smoothAt_eq T.oddOver s' k i).symm))
      · rcases p with i | i <;> fin_cases i <;> cases b <;> rfl
      · rcases p with i | i <;> fin_cases i <;> rfl
  have c4 : StateCircles.numCircles (Sum.map N.edge (closePair true))
        (Sum.map (Sum.map (smoothAt N.oddOver (Fin.append s s')) (closePair b)) (closePair true)) =
      StateCircles.numCircles N.edge
        (Sum.map (smoothAt N.oddOver (Fin.append s s')) (closePair b)) + 2 :=
    (numCircles_sumMap _ _ _ _).trans
      (congrArg (_ + ·) ((numCircles_closePair true true).trans (if_pos rfl)))
  have hk : cutCount (Sum.map S.edge T.edge) (joinPairs S.numCrossings T.numCrossings) =
      (if Sum.map S.edge T.edge (Sum.inl (Sum.inr endNE)) = Sum.inr (Sum.inr endNW) then 1 else 0) +
      ((if E (Sum.inl (Sum.inr endSE)) = Sum.inr (Sum.inr endSW) then 1 else 0) + 0) := rfl
  show StateCircles.numCircles N.edge
        (Sum.map (smoothAt N.oddOver (Fin.append s s')) (closePair b)) + N.loops = _
  rw [hl, hk]
  split_ifs at c1 c2 ⊢ <;> omega


/-- How a resolution of a sum joins the ends, and its circles. -/
theorem partner_tangleSum (S T : PD 2 2) (s : S.State) (s' : T.State) {t u : Bool}
    (ht : S.partner s = closePair t) (hu : T.partner s' = closePair u) :
    (tangleSum S T).partner (Fin.append s s') = closePair (t && u) ∧
      (tangleSum S T).numCircles (Fin.append s s') =
        S.numCircles s + T.numCircles s' + if t = false ∧ u = false then 1 else 0 := by
  obtain ⟨v, hv⟩ : ∃ v, (tangleSum S T).partner (Fin.append s s') = closePair v :=
    (partner_eq_closePair _ _).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
  have e : ∀ b, (tangleSum S T).numCircles (Fin.append s s') + (if v = b then 2 else 1) =
      S.numCircles s + T.numCircles s' +
        ((if (t && u) = b then 2 else 1) + if t = false ∧ u = false then 1 else 0) := fun b => by
    rw [← circles_eq _ _ hv, circles_tangleSum, numCircles_joined, ht, hu, numCircles_outer]
  have e1 := e true
  have e2 := e false
  rw [hv]
  generalize (tangleSum S T).numCircles (Fin.append s s') = c at *
  revert e1 e2
  clear e hv ht hu
  cases t <;> cases u <;> cases v <;> simp <;> omega

end Published2.Links.ConwayTangle
