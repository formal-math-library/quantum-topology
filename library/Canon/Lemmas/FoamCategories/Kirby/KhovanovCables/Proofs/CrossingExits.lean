/-
Places right after crossings.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.StrandParameters

/-!
# Exits of crossings

Each strand leaves a crossing of a framed tangle diagram at one place.  On the plane diagram off
which the diagram is read this is the place right after a parameter of the crossing.

## Main definitions

* `FoamCat.IsExit`: the places right after crossings.
-/

noncomputable section

open Diagram Diagram.Layered

namespace FoamCat

variable {r : ℕ} {T : FramedTangle r [] []} {D : PlaneDiagram r} {δ : ℝ}
  (S : StrandParameters T D δ)

/-- The component `i` leaves a crossing, passed at the parameter `a`, at the place `P`. -/
def IsExit (i : Fin r) (a : ℝ) (P : ℕ × ℕ) : Prop :=
  ∃ (j : ℕ) (p q : List (TangleStrand r)) (x y : TangleStrand r) (o : Bool),
    T.layers[j]? = some (p, .inr (.inr (.inr (x, y, o))), q) ∧
      (x.1 = some i ∧ a = (S.cross j).1 ∧
          P = (if x.2 then (j + 1, p.length + 1) else (j, p.length)) ∨
        y.1 = some i ∧ a = (S.cross j).2 ∧
          P = if y.2 then (j + 1, p.length) else (j, p.length + 1))

variable {S} {i : Fin r} {a a' : ℝ} {P P' : ℕ × ℕ}

/-- The parameter of an exit is that of a crossing, and the place is right after it. -/
theorem IsExit.isCrossingParam (h : IsExit S i a P) :
    (∃ i' b, D.IsCrossingParam i i' a b) ∧ IsBeside D δ i a (S.place P) true := by
  obtain ⟨j, p, q, x, y, o, hl, h⟩ := h
  obtain ⟨k, k', hk, hk', hcr, -, -, b1, b2, b3, b4⟩ := S.crossing j _ _ _ _ _ hl
  rcases h with ⟨hi, rfl, rfl⟩ | ⟨hi, rfl, rfl⟩
  · obtain rfl : k = i := Option.some_injective _ (hk.symm.trans hi)
    refine ⟨⟨k', _, hcr⟩, ?_⟩
    split_ifs with hx
    · rwa [hx] at b2
    · rwa [Bool.eq_false_of_not_eq_true hx] at b1
  · obtain rfl : k' = i := Option.some_injective _ (hk'.symm.trans hi)
    refine ⟨⟨k, _, hcr.symm⟩, ?_⟩
    split_ifs with hy
    · rwa [hy] at b4
    · rwa [Bool.eq_false_of_not_eq_true hy] at b3

/-- An exit lies above the crossing on a strand that runs upwards and below it on one that runs
downwards. -/
theorem IsExit.exists_layer (h : IsExit S i a P) :
    ∃ up, (levelWord [] T.layers P.1)[P.2]? = some (some i, up) ∧
      ∃ (j : ℕ) (p q : List (TangleStrand r)) (x y : TangleStrand r) (o : Bool),
        T.layers[j]? = some (p, .inr (.inr (.inr (x, y, o))), q) ∧ P.1 = (if up then j + 1 else j) ∧
          (P.2 = p.length ∨ P.2 = p.length + 1) := by
  obtain ⟨j, p, q, ⟨x, up⟩, ⟨y, up'⟩, o, hl, h⟩ := h
  have e1 : levelWord [] T.layers j = p ++ [(x, up), (y, up')] ++ q :=
    (levelWord_eq T.isPath).1 j _ hl
  have e2 : levelWord [] T.layers (j + 1) = p ++ [(y, up'), (x, up)] ++ q := by
    rw [levelWord, hl]
    rfl
  rcases h with ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩
  · refine ⟨up, ?_, j, p, q, _, _, o, hl, ?_, ?_⟩ <;> cases up <;> simp [e1, e2]
  · refine ⟨up', ?_, j, p, q, _, _, o, hl, ?_, ?_⟩ <;> cases up' <;> simp [e1, e2]

/-- A strand that leaves the layer `j` and a crossing leaves the crossing of this layer. -/
theorem IsExit.exists_cross {j s : ℕ} {up : Bool} (h : IsExit S i a (j + up.toNat, s))
    (hs : (levelWord [] T.layers (j + up.toNat))[s]? = some (some i, up)) {l : TangleLayer r}
    (hl : T.layers[j]? = some l) : ∃ x y o, l.2.1 = .inr (.inr (.inr (x, y, o))) ∧
      (s = l.1.length ∨ s = l.1.length + 1) := by
  obtain ⟨up', hs', j', p, q, x, y, o, hl', hj, h'⟩ := h.exists_layer
  obtain rfl : up = up' := by simpa using congrArg (Option.map Prod.snd) (hs.symm.trans hs')
  obtain rfl : j = j' := by
    cases up
    · simpa using hj
    · simpa using hj
  obtain rfl := Option.some_injective _ (hl.symm.trans hl')
  exact ⟨x, y, o, rfl, h'⟩

/-- **The exit after a parameter is one place.** -/
theorem IsExit.eq (h : IsExit S i a P) (h' : IsExit S i a' P') (ha : SameParam i i a a') :
    P = P' := by
  obtain ⟨j, p, q, x, y, o, hl, h⟩ := h
  obtain ⟨j', p', q', x', y', o', hl', h'⟩ := h'
  obtain ⟨k, k₁, hk, hk₁, hcr, -⟩ := S.crossing j _ _ _ _ _ hl
  obtain ⟨k', k₁', hk', hk₁', hcr', -⟩ := S.crossing j' _ _ _ _ _ hl'
  have hD : D i a = D i a' := by
    obtain ⟨-, u, hu⟩ := ha
    rw [show a = a' + u * (2 * Real.pi) by linarith]
    exact (D.periodic i).int_mul u a'
  have e1 : D k (S.cross j).1 = D i a := by
    rcases h with ⟨hi, rfl, -⟩ | ⟨hi, rfl, -⟩
    · rw [Option.some_injective _ (hk.symm.trans hi)]
    · rw [hcr.1, Option.some_injective _ (hk₁.symm.trans hi)]
  have e2 : D k' (S.cross j').1 = D i a' := by
    rcases h' with ⟨hi, rfl, -⟩ | ⟨hi, rfl, -⟩
    · rw [Option.some_injective _ (hk'.symm.trans hi)]
    · rw [hcr'.1, Option.some_injective _ (hk₁'.symm.trans hi)]
  obtain rfl : j = j' := (S.existsUnique _ _ _ _ hcr).unique ⟨p, x, y, o, q, k, hl, hk, rfl⟩
    ⟨p', x', y', o', q', k', hl', hk', by rw [e2, ← hD, e1]⟩
  have hll := Option.some_injective _ (hl.symm.trans hl')
  simp only [Prod.mk.injEq, Sum.inr.injEq] at hll
  obtain ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl⟩ := hll
  rcases h with ⟨hi, rfl, rfl⟩ | ⟨hi, rfl, rfl⟩ <;>
    rcases h' with ⟨hi', rfl, rfl⟩ | ⟨hi', rfl, rfl⟩
  · rfl
  · obtain rfl : k = i := Option.some_injective _ (hk.symm.trans hi)
    obtain rfl : k₁ = k := Option.some_injective _ (hk₁.symm.trans hi')
    exact absurd ha hcr.2
  · obtain rfl : k₁ = i := Option.some_injective _ (hk₁.symm.trans hi)
    obtain rfl : k = k₁ := Option.some_injective _ (hk.symm.trans hi')
    exact absurd ha.symm hcr.2
  · rfl

end FoamCat

end
