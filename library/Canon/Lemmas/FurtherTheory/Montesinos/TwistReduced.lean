/-
Twist regions of reduced Montesinos diagrams.
-/
import Canon.Lemmas.Diagram.Montesinos.Alternation
import Canon.Lemmas.FurtherTheory.Montesinos.BandLabels
import Canon.Lemmas.FurtherTheory.Montesinos.RowLabels
import Canon.Lemmas.FurtherTheory.TwistReduced

/-!
# Twist regions of reduced Montesinos diagrams

All crossings of a band lie on one side of it, so a reduced Montesinos diagram whose slopes have
absolute value below one is twist reduced.  For greater slopes this fails, as the outer horizontal
bands of two tangles may lie on different sides.  If all slopes are positive, the crossings of every
two-edge loop of the all-`A` state graph still lie in one twist region: they lie between the regions
on their left and on their right, so only the vertical bands matter.

## Main results

* `FurtherTheory.IsReducedMontesinos.isTwistReduced`
* `FurtherTheory.IsReducedMontesinos.twoEdgeLoopsInTwistRegions`
-/

namespace Diagram.PD.IsIsoVia

variable {D D' : PD} {e : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4}

/-- A relabelling carries the boundary walks of the regions to those of the regions. -/
theorem nextCorner_dartEquiv (h : D.IsIsoVia D' e r) (d : D.Dart) :
    D'.nextCorner (h.dartEquiv d) = h.dartEquiv (D.nextCorner d) := by
  rw [nextCorner_apply, nextCorner_apply, h.edge_dartEquiv, h.rot_dartEquiv]

/-- Corners of one region after a relabelling were corners of one region before. -/
theorem sameCycle_of_dartEquiv (h : D.IsIsoVia D' e r) {d d' : D.Dart}
    (hd : D'.nextCorner.SameCycle (h.dartEquiv d) (h.dartEquiv d')) :
    D.nextCorner.SameCycle d d' := by
  obtain ⟨k, -, hk⟩ := hd.exists_pow_eq'
  refine ⟨k, h.dartEquiv.injective ?_⟩
  rw [← hk, zpow_natCast]
  clear hk hd
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← h.nextCorner_dartEquiv,
      ih]

/-- A relabelling carries twist regions to twist regions. -/
theorem sameTwistRegion (h : D.IsIsoVia D' e r) {c c' : D.Crossing} (hc : D.SameTwistRegion c c') :
    D'.SameTwistRegion (e c) (e c') := by
  induction hc with
  | rel c c' hc =>
    obtain ⟨d, rfl, rfl, hd⟩ := hc
    exact .rel _ _ ⟨h.dartEquiv d, rfl, by rw [h.nextCorner_dartEquiv]; rfl,
      by rw [h.nextCorner_dartEquiv, h.nextCorner_dartEquiv, hd]⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- If crossings with a common pair of opposite regions, the first of which lies at a dart of the
kind `Q`, are in one twist region, the same holds after a relabelling. -/
theorem sameTwistRegion_of_opposite (h : D.IsIsoVia D' e r) {Q : Bool → Prop}
    (hD : ∀ d d', D.nextCorner.SameCycle d d' → D.nextCorner.SameCycle (D.opp d) (D.opp d') →
      Q (D.isOver d) → D.SameTwistRegion d.1 d'.1) {d d' : D'.Dart}
    (h₁ : D'.nextCorner.SameCycle d d') (h₂ : D'.nextCorner.SameCycle (D'.opp d) (D'.opp d'))
    (hQ : Q (D'.isOver d)) : D'.SameTwistRegion d.1 d'.1 := by
  obtain ⟨d, rfl⟩ := h.dartEquiv.surjective d
  obtain ⟨d', rfl⟩ := h.dartEquiv.surjective d'
  rw [h.opp_dartEquiv, h.opp_dartEquiv] at h₂
  rw [h.isOver_dartEquiv] at hQ
  exact h.sameTwistRegion (hD d d' (h.sameCycle_of_dartEquiv h₁) (h.sameCycle_of_dartEquiv h₂) hQ)

end Diagram.PD.IsIsoVia

namespace FurtherTheory

open Diagram Diagram.Montesinos Montesinos
open Sum (inl inr)

variable {S : Set (ZMod 4)} {P : PD} {r : List ℚ}

/-- A crossing added to a tangle whose crossings all have the sign `pos`. -/
theorem oddOver_sideTwist {T : TangleB.PD 2 2} {pos : Bool} (h : ∀ c, T.oddOver c = pos) :
    ∀ s c, (sideTwist pos T s).oddOver c = pos := by
  have key : ∀ c : Fin (T.numCrossings + 1),
      (if h : c.val < T.numCrossings then T.oddOver ⟨c.val, h⟩ else pos) = pos := fun c => by
    split
    exacts [h _, rfl]
  intro s c
  match s with
  | 0 | 1 | 2 | 3 => exact key c

/-- The strands on top in a tangle of bands of one sign. -/
theorem oddOver_bandDrawing {pos : Bool} : ∀ {h : Bool} {l : List (ℕ × ℕ)} (c),
    (bandDrawing pos h l).oddOver c = pos
  | true, [], c => c.elim0
  | false, [], c => c.elim0
  | h, b :: l, c => by
    have key : ∀ s n (T : TangleB.PD 2 2), (∀ c, T.oddOver c = pos) →
        ∀ c, ((fun X => sideTwist pos X s)^[n] T).oddOver c = pos := fun s n T hT => by
      induction n with
      | zero => exact hT
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact oddOver_sideTwist ih _
    revert c
    rw [bandDrawing_cons]
    exact key _ _ _ (key _ _ _ oddOver_bandDrawing)

/-- The tangle diagram of a slope that is not an integer. -/
theorem exists_isStrung {q : ℚ} {l : List (ℕ × ℕ)} (h : IsConstantSignBands q l) (hq : q.den ≠ 1)
    (hS : ∀ i ∈ S, i + 2 ∈ S) (hl : IsOneSided S true l) (pos : Bool) :
    (∃ γ u, IsStrung S (bandDrawing pos true l) γ u) ∧
      (|q| < 1 → IsSpread S (bandDrawing pos true l) 0) := by
  obtain ⟨b₀, l', rfl, hl', ht, h2, h0⟩ := shape_of_isConstantSignBands h hq
  obtain ⟨⟨hr, hr'⟩, hs⟩ := isReady_bandDrawing (pos := pos) hS hl' ht hl.2
  have hs := hs fun b hb => h2 b hb
  rw [bandDrawing_cons]
  rcases Nat.eq_zero_or_pos (b₀.1 + b₀.2) with hb | hb
  · obtain ⟨h₁, h₂⟩ : b₀.1 = 0 ∧ b₀.2 = 0 := by omega
    rw [h₁, h₂]
    exact ⟨hs.imp fun γ => .imp fun u => And.left, fun _ => hs⟩
  · exact ⟨(hr.band hS hr' hl.1 hb).imp fun γ => .imp fun u => And.left, fun hq => by
      have := h0 hq
      omega⟩

/-- The tangles of a Montesinos drawing. -/
theorem exists_mem_of_mem_zipWith {α β γ : Type*} {R : α → β → Prop} {f : α → β → γ} {r : List α}
    {bs : List β} (h : List.Forall₂ R r bs) :
    ∀ x ∈ List.zipWith f r bs, ∃ a ∈ r, ∃ b, R a b ∧ x = f a b := by
  induction h with
  | nil => simp
  | @cons a b r bs hab _ ih =>
    rw [List.zipWith_cons_cons, List.forall_mem_cons]
    exact ⟨⟨a, List.mem_cons_self, b, hab, rfl⟩, fun x hx => (ih x hx).imp fun a' h' =>
      ⟨List.mem_cons_of_mem _ h'.1, h'.2⟩⟩

/-- The closed row of the tangles of a reduced Montesinos diagram. -/
theorem exists_isClosedRow_of_bands (h : IsReducedMontesinos P r)
    (hS : ∀ i ∈ S, i + 2 ∈ S) {bs : List (List (ℕ × ℕ))}
    (hbs : List.Forall₂ (fun q l => IsConstantSignBands q l ∧ IsOneSided S true l) r bs) :
    ∃ (n : ℕ) (X : Fin (n + 1) → TangleB.PD 2 2)
      (ρ : ∀ k, Fin (X k).numCrossings → (montesinosDrawing r bs).Crossing), 2 ≤ n ∧
        IsClosedRow (montesinosDrawing r bs) X ρ ∧
        ∀ k, ∃ q ∈ r, IsLinked (X k) ∧ (∃ γ u, IsStrung S (X k) γ u) ∧
          (|q| < 1 → IsSpread S (X k) 0) ∧ ∀ c, (X k).oddOver c = decide (0 < q) := by
  have h3 := h.three_le_length
  have hden := h.den_ne_one
  obtain ⟨N, X, hX⟩ : ∃ (N : ℕ) (X : Fin N → TangleB.PD 2 2),
      List.zipWith (fun q l => bandDrawing (decide (0 < q)) true l) r bs = List.ofFn X :=
    ⟨_, _, (List.ofFn_get _).symm⟩
  have hN := congrArg List.length hX
  rw [List.length_zipWith, ← hbs.length_eq, min_self, List.length_ofFn] at hN
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have key : ∀ k, ∃ q ∈ r, IsLinked (X k) ∧ (∃ γ u, IsStrung S (X k) γ u) ∧
      (|q| < 1 → IsSpread S (X k) 0) ∧ ∀ c, (X k).oddOver c = decide (0 < q) := fun k => by
    obtain ⟨q, hq, l, ⟨hl, hl'⟩, hk⟩ := exists_mem_of_mem_zipWith hbs (X k)
      (hX ▸ List.mem_ofFn.2 ⟨k, rfl⟩)
    obtain ⟨h₁, h₂⟩ := exists_isStrung hl (hden q hq) hS hl' (decide (0 < q))
    rw [hk]
    exact ⟨q, hq, isLinked_bandDrawing hl (hden q hq) _, h₁, h₂, oddOver_bandDrawing⟩
  have hρ := Montesinos.exists_isClosedRow X fun k => (key k).choose_spec.2.1
  rw [← hX] at hρ
  obtain ⟨ρ, hρ⟩ := hρ
  exact ⟨n, X, ρ, by omega, hρ, key⟩

/-- Bands with all crossings on one side, whichever regions matter. -/
theorem isOneSided_of_forall : ∀ {h : Bool} {l : List (ℕ × ℕ)}, (∀ b ∈ l, b.1 = 0 ∨ b.2 = 0) →
    IsOneSided S h l
  | _, [], _ => trivial
  | _, _ :: _, hl => ⟨fun _ => (List.forall_mem_cons.1 hl).1,
      isOneSided_of_forall (List.forall_mem_cons.1 hl).2⟩

/-- **Reduced Montesinos diagrams are twist reduced** if the slopes have absolute value below one. -/
theorem IsReducedMontesinos.isTwistReduced (h : IsReducedMontesinos P r)
    (hr : ∀ q ∈ r, |q| < 1) : IsTwistReduced P := by
  obtain ⟨bs, hbs, hiso⟩ := h.exists_bands
  obtain ⟨n, X, ρ, hn, hρ, hX⟩ := exists_isClosedRow_of_bands (S := Set.univ) (bs := bs) h
    (fun _ _ => trivial) (hbs.imp fun q l h => ⟨h.1, isOneSided_of_forall h.2⟩)
  obtain ⟨e, rot, hvia⟩ := (PD.iso_iff _ _).1 hiso
  choose q hq hlink _ hspread _ using hX
  choose γ u hγ hfar using fun k => hspread k (hr _ (hq k))
  refine isTwistReduced_iff.2 fun c c' ⟨i, j, h₁, h₂⟩ =>
    hvia.sameTwistRegion_of_opposite (Q := fun _ => True) ?_ h₁ h₂ trivial
  rintro ⟨c, i⟩ ⟨c', j⟩ h₁ h₂ -
  obtain ⟨⟨k, c⟩, rfl⟩ := hρ.bijective.2 c
  obtain ⟨⟨k', c'⟩, rfl⟩ := hρ.bijective.2 c'
  refine (sameTwistRegion_or hρ hlink hγ hn trivial h₁ h₂).resolve_right ?_
  rintro (⟨e₁, e₂⟩ | ⟨e₁, e₂⟩)
  · exact hfar k c i e₁ e₂
  · refine hfar k c (i + 2) e₂ ?_
    rwa [(by decide : ∀ i : ZMod 4, i + 2 + 2 = i) i]

/-- **In a reduced Montesinos diagram of positive slopes** every two-edge loop of the all-`A` state
graph lies in one twist region. -/
theorem IsReducedMontesinos.twoEdgeLoopsInTwistRegions (h : IsReducedMontesinos P r)
    (hr : ∀ q ∈ r, 0 < q) : P.TwoEdgeLoopsInTwistRegions := by
  have halt := h.isAlternating_iff.2 (.inl hr)
  obtain ⟨bs, hbs, hiso⟩ := h.exists_bands
  obtain ⟨n, X, ρ, hn, hρ, hX⟩ := exists_isClosedRow_of_bands (S := {i | i = 1 ∨ i = 3})
    (bs := bs) h (by decide) (hbs.imp fun q l h => ⟨h.1, isOneSided_of_forall h.2⟩)
  obtain ⟨e, rot, hvia⟩ := (PD.iso_iff _ _).1 hiso
  choose q hq hlink hstrung _ hodd using hX
  choose γ u hγ using hstrung
  intro c c' v w hc hc'
  obtain ⟨i, j, hi, h₁, h₂⟩ := exists_sameCycle_of_isLink halt hc hc'
  refine hvia.sameTwistRegion_of_opposite (Q := fun b => b = true) ?_ h₁ h₂ hi
  rintro ⟨c, i⟩ ⟨c', j⟩ h₁ h₂ hi
  obtain ⟨⟨k, c⟩, rfl⟩ := hρ.bijective.2 c
  obtain ⟨⟨k', c'⟩, rfl⟩ := hρ.bijective.2 c'
  rw [PD.isOver_eq, hρ.oddOver, hodd, decide_eq_true (hr _ (hq k)), beq_true,
    decide_eq_true_eq] at hi
  refine (sameTwistRegion_or hρ hlink hγ hn hi h₁ h₂).resolve_right ?_
  have key : ∀ i a : ZMod 4, (i = 1 ∨ i = 3) → (a = i ∨ a = i + 2) → a ≠ 0 ∧ a ≠ 2 := by decide
  rintro (⟨e, -⟩ | ⟨e, -⟩)
  exacts [(key i 0 hi ((hγ k).parity c i _ e)).1 rfl, (key i 2 hi ((hγ k).parity c i _ e)).2 rfl]

end FurtherTheory
