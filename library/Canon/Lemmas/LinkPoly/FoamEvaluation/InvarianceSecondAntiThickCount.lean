/-
Numbers of colourings of an antiparallel bigon with both crossings thick.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondAntiCount

/-!
# Counting colourings of two thick edges at an antiparallel bigon

If the two sides of the bigon carry different pigments, both thick edges have these two; otherwise
the strands outside go straight on and the crossings can be smoothed.  The first kind comes from
the web pulled straight with different pigments on its two strands, the second from the web
without the circle with a pigment for the circle that differs from both strands; both kinds
overlap in the colourings whose two strands agree.  So there are as many as colourings of the
web pulled straight and `N - 2` times those of the web without the circle.

* `GlFoam.DrawnDiagram.IsAntiBigon.card_straightened_colourings`: those with the same thick edges.
* `GlFoam.DrawnDiagram.IsAntiBigon.card_straight_colourings`: those with strands going straight on.
* `GlFoam.DrawnDiagram.IsAntiBigon.card_colourings_thick`: their number.
* `GlFoam.DrawnDiagram.IsAntiBigon.card_colourings_sum`: the numbers at the four local states.
-/

namespace GlFoam

namespace DrawnDiagram

open Finset (univ)

variable {D : DrawnDiagram} {N : ℕ} {r : D.State}

/-- The number of pigments outside a set of at most two. -/
theorem card_pigments_avoiding (s t : Fin N) :
    (univ.filter fun a : Fin N => a ≠ s ∧ a ≠ t).card = if s = t then N - 1 else N - 2 := by
  classical
  rw [show (univ.filter fun a : Fin N => a ≠ s ∧ a ≠ t) = ({s, t} : Finset (Fin N))ᶜ by
    ext a; simp, Finset.card_compl, Fintype.card_fin]
  split_ifs with e
  · simp [e]
  · rw [Finset.card_pair e]

namespace IsAntiBigon

variable {A B : Fin D.numCrossings} {l : Bool} (h : D.IsAntiBigon A B l)
include h

section Thick

variable (hD : ∀ e, D.colour e = 1) (hA : D.rung r A = 1) (hB : D.rung r B = 1)
  {κ : D.Piece → Finset (Fin N)} (hκ : D.IsPieceColouring (D.pieceThickness r) κ)
include hD hA hB hκ

/-- **Two kinds.**  Unless the strand at the negative crossing goes straight on, both thick edges
have the pigments of the two sides. -/
theorem middle_eq_of_not_straight (hns : ¬ D.IsStraightAt A κ) :
    κ (.inr (A, 2)) = κ (.inr (B, 2)) := by
  have h3 : ∀ c, c = A ∨ c = B → D.pieceThickness r (.inr (c, 3)) = 0 := fun c hc => by
    have hr : D.rung r c = 1 := by rcases hc with rfl | rfl <;> assumption
    simp [pieceThickness, ladderLabel, leftColour, rightColour, hD, hr]
  have hT := D.isThinning_pieceThickness r
  -- the two sides
  set u := κ (.inr (A, bigonExit l)) with hu
  set w := κ (.inr (A, bigonEntry l)) with hw
  have hu' : κ (.inr (B, bigonEntry l)) = u := hκ.arc_colour hT hD h.arc_negative
  have hw' : κ (.inr (B, bigonExit l)) = w := (hκ.arc_colour hT hD h.arc_positive).symm
  have sub : ∀ c, c = A ∨ c = B →
      κ (.inr (c, bigonEntry l)) ∪ κ (.inr (c, bigonExit l)) ⊆ κ (.inr (c, 2)) := fun c hc => by
    obtain ⟨-, -, -, -, e, e'⟩ := hκ.disjoint (h3 c hc)
    refine Finset.union_subset ?_ ?_
    · rw [e]
      cases l
      exacts [Finset.subset_union_right, Finset.subset_union_left]
    · rw [e']
      cases l
      exacts [Finset.subset_union_left, Finset.subset_union_right]
  have hne : u ≠ w := fun e => hns (by
    obtain ⟨d₁, d₂, -, -, s₁, s₂⟩ := hκ.disjoint (h3 A (.inl rfl))
    cases l
    · exact e.symm
    · simp only [hu, hw, bigonEntry, bigonExit, cond_true] at e
      show κ (.inr (A, 1)) = κ (.inr (A, 6))
      rw [← Finset.union_sdiff_cancel_left d₁, ← s₁, s₂, ← e,
        Finset.union_sdiff_cancel_right d₂])
  have hcard : ∀ c, c = A ∨ c = B → (κ (.inr (c, 2))).card = 2 := fun c hc => by
    have hr : D.rung r c = 1 := by rcases hc with rfl | rfl <;> assumption
    rw [hκ.card]
    simp [pieceThickness, ladderLabel, leftColour, rightColour, hD, hr]
  obtain ⟨x, hx⟩ := Finset.card_eq_one.1
    ((hκ.card (.inr (A, bigonExit l))).trans (pieceThickness_exit_entry hD r A l).1)
  obtain ⟨y, hy⟩ := Finset.card_eq_one.1
    ((hκ.card (.inr (A, bigonEntry l))).trans (pieceThickness_exit_entry hD r A l).2)
  have two : (w ∪ u).card = 2 := by
    rw [show u = {x} from hx, show w = {y} from hy, ← Finset.insert_eq,
      Finset.card_pair fun e => hne (by rw [show u = {x} from hx, show w = {y} from hy, e])]
  have eA := Finset.eq_of_subset_of_card_le (sub A (.inl rfl)) (by rw [hcard A (.inl rfl), two])
  have eB := sub B (.inr rfl)
  rw [hu', hw', Finset.union_comm] at eB
  rw [← eA, Finset.eq_of_subset_of_card_le eB (by rw [hcard B (.inr rfl), two])]

end Thick

open Classical in
/-- **The colourings with the same thick edges.**  They come from colourings of the web pulled
straight: one for each with different pigments on the strands, `N - 1` for each with one. -/
theorem card_straightened_colourings (hD : ∀ e, D.colour e = 1) (hA : D.rung r A = 1)
    (hB : D.rung r B = 1) {Γ : PlaneWeb} {left : Bool}
    (hs : IsCycleStep Γ (D.resolution r) 2 (D.bigonLoop l true A B) left) :
    ∃ k ≤ (Γ.colourings N).card,
      ((((D.resolution r).colourings N).filter fun γ =>
          D.pieceColour r γ (.inr (A, 2)) = D.pieceColour r γ (.inr (B, 2)) ∧
            D.pieceColour r γ (.inr (A, bigonEntry !l)) =
              D.pieceColour r γ (.inr (B, bigonEntry !l))).card = k * (N - 1)) ∧
      ((((D.resolution r).colourings N).filter fun γ =>
          D.pieceColour r γ (.inr (A, 2)) = D.pieceColour r γ (.inr (B, 2)) ∧
            D.pieceColour r γ (.inr (A, bigonEntry !l)) ≠
              D.pieceColour r γ (.inr (B, bigonEntry !l))).card =
        (Γ.colourings N).card - k) := by
  have strands : ∀ v : {γ // γ ∈ Γ.colourings N}, ∃ a b : Fin N,
      (∀ c : Colouring N hs.foam, (hs.slab 1).bottomPigments c = v.1 →
        D.pieceColour r ((hs.slab 1).topPigments c) (.inr (A, bigonEntry !l)) = {a} ∧
        D.pieceColour r ((hs.slab 1).topPigments c) (.inr (B, bigonEntry !l)) = {b}) ∧
      ∀ S : Finset (Fin N), S.card = 2 → a ∈ S → b ∈ S → ∃ c : Colouring N hs.foam,
        (hs.slab 1).bottomPigments c = v.1 ∧ c.1 hs.membraneFacet = S := by
    intro v
    obtain ⟨a, b, hab, hex⟩ := h.exists_thick_of_bottom hD hA hB hs 1 (isColouring_of_mem v.2)
    refine ⟨a, b, fun c hc => ⟨(hab c hc).1, ?_⟩, hex⟩
    obtain ⟨a', b', -, -, p₂, q₁, -⟩ := h.thick_colouring hD hA hB hs 1 c
    rw [p₂]
    exact q₁.symm.trans (hab c hc).2
  choose α β hstrand hex using strands
  -- the colourings over a colouring of the web pulled straight
  let fits := fun v => univ.filter fun e => e ≠ α v ∧ (α v ≠ β v → e = β v)
  let T := univ.sigma fits
  have memb : ∀ p ∈ T, ∃ c : Colouring N hs.foam, (hs.slab 1).bottomPigments c = p.1.1 ∧
      c.1 hs.membraneFacet = {α p.1, p.2} := fun p hp => by
    obtain ⟨he, hb⟩ := (Finset.mem_filter.1 (Finset.mem_sigma.1 hp).2).2
    refine hex p.1 _ (Finset.card_pair (Ne.symm he)) (by simp) ?_
    by_cases e : α p.1 = β p.1
    · simp [e]
    · simp [hb e]
  choose C hCb hCS using memb
  let F := fun p hp => (hs.slab 1).topPigments (C p hp)
  have hmid : ∀ c : Colouring N hs.foam,
      D.pieceColour r ((hs.slab 1).topPigments c) (.inr (A, 2)) =
        D.pieceColour r ((hs.slab 1).topPigments c) (.inr (B, 2)) := fun c => by
    obtain ⟨a, b, -, -, -, -, m₁, m₂, -⟩ := h.thick_colouring hD hA hB hs 1 c
    rw [← m₁, ← m₂]
  have inj : ∀ p₁ h₁ p₂ h₂, F p₁ h₁ = F p₂ h₂ → p₁ = p₂ := by
    rintro ⟨v₁, e₁⟩ h₁ ⟨v₂, e₂⟩ h₂ e
    obtain ⟨a, b, -, -, -, -, m₁, -⟩ := h.thick_colouring hD hA hB hs 1 (C _ h₁)
    obtain ⟨a', b', -, -, -, -, m₂, -⟩ := h.thick_colouring hD hA hB hs 1 (C _ h₂)
    have hS : (C _ h₁).1 hs.membraneFacet = (C _ h₂).1 hs.membraneFacet := by
      rw [m₁, m₂]
      exact congrArg (fun γ => D.pieceColour r γ (.inr (A, 2))) e
    have hv : v₁ = v₂ := Subtype.ext ((hCb _ h₁).symm.trans
      ((exchanged_colouring_unique ((hs.isPigmentStep 1 (C _ h₁)).rev) (by
        rw [show (hs.slab 1).topPigments (C _ h₁) = (hs.slab 1).topPigments (C _ h₂) from e, hS]
        exact (hs.isPigmentStep 1 (C _ h₂)).rev)).trans (hCb _ h₂)))
    subst hv
    rw [hCS _ h₁, hCS _ h₂] at hS
    have hmem : e₁ ∈ ({α v₁, e₂} : Finset (Fin N)) := hS ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rw [hmem.resolve_left (Finset.mem_filter.1 (Finset.mem_sigma.1 h₁).2).2.1]
  have count : ∀ (P : Prop → Prop),
      (((D.resolution r).colourings N).filter fun γ =>
        D.pieceColour r γ (.inr (A, 2)) = D.pieceColour r γ (.inr (B, 2)) ∧
          P (D.pieceColour r γ (.inr (A, bigonEntry !l)) =
            D.pieceColour r γ (.inr (B, bigonEntry !l)))).card =
        ∑ v ∈ univ.filter fun v => P (α v = β v), (fits v).card := by
    intro P
    rw [← Finset.card_sigma]
    have out : ∀ p hp, (D.pieceColour r (F p hp) (.inr (A, bigonEntry !l)) =
        D.pieceColour r (F p hp) (.inr (B, bigonEntry !l))) = (α p.1 = β p.1) := fun p hp => by
      obtain ⟨e₁, e₂⟩ := hstrand p.1 (C p hp) (hCb p hp)
      rw [e₁, e₂, Finset.singleton_inj]
    refine (Finset.card_bij (fun p hp => F p (Finset.mem_sigma.2 ⟨Finset.mem_univ _,
      (Finset.mem_sigma.1 hp).2⟩)) (fun p hp => Finset.mem_filter.2
        ⟨mem_of_isColouring ((hs.slab 1).isColouring_topPigments _), hmid _,
          Eq.mpr (congrArg P (out p _)) (Finset.mem_filter.1 (Finset.mem_sigma.1 hp).1).2⟩)
      (fun p₁ _ p₂ _ e => inj _ _ _ _ e) fun γ hγ => ?_).symm
    obtain ⟨hγm, hγA, hγP⟩ := Finset.mem_filter.1 hγ
    obtain ⟨c, hc⟩ := h.exists_thick_of_top hD hA hB hs 1 (isColouring_of_mem hγm) hγA
    let v : {γ // γ ∈ Γ.colourings N} :=
      ⟨(hs.slab 1).bottomPigments c, mem_of_isColouring ((hs.slab 1).isColouring_bottomPigments c)⟩
    obtain ⟨e₁, e₂⟩ := hstrand v c rfl
    obtain ⟨a, b, p₁, -, p₂, -, -, -, ha, hb, -⟩ := h.thick_colouring hD hA hB hs 1 c
    rw [show a = α v from Finset.singleton_injective (p₁.symm.trans e₁)] at ha
    rw [show b = β v from Finset.singleton_injective (p₂.symm.trans e₂)] at hb
    obtain ⟨e, he, hS⟩ : ∃ e, e ≠ α v ∧ c.1 hs.membraneFacet = {α v, e} := by
      obtain ⟨x, y, hxy, hS⟩ := Finset.card_eq_two.1 (hs.card_membrane c)
      rw [hS, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with e | e
      · exact ⟨y, e ▸ hxy.symm, e ▸ hS⟩
      · exact ⟨x, e ▸ hxy, e ▸ hS.trans (Finset.pair_comm x y)⟩
    have hfit : e ∈ fits v := Finset.mem_filter.2 ⟨Finset.mem_univ _, he, fun hne => by
      rw [hS, Finset.mem_insert, Finset.mem_singleton] at hb
      exact (hb.resolve_left (Ne.symm hne)).symm⟩
    have hP : P (α v = β v) := by
      rw [← hc] at hγP
      simp only [e₁, e₂, Finset.singleton_inj] at hγP
      exact hγP
    refine ⟨⟨v, e⟩, Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hP⟩, hfit⟩, ?_⟩
    rw [← hc]
    exact congrArg (hs.slab 1).topPigments
      (hs.colouring_eq_of_bottom 1 (hCb ⟨v, e⟩ _) ((hCS ⟨v, e⟩ _).trans hS.symm))
  have same : ∀ v, α v = β v → (fits v).card = N - 1 := fun v e => by
    rw [show fits v = univ.erase (α v) by ext; simp [fits, e], Finset.card_erase_of_mem (by simp),
      Finset.card_univ, Fintype.card_fin]
  have diff : ∀ v, α v ≠ β v → (fits v).card = 1 := fun v e => by
    rw [Finset.card_eq_one]
    refine ⟨β v, Finset.ext fun x => ?_⟩
    simp only [fits, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hx => hx.2 e, fun hx => ⟨hx ▸ Ne.symm e, fun _ => hx⟩⟩
  refine ⟨(univ.filter fun v => α v = β v).card,
    (Finset.card_filter_le _ _).trans (by simp), ?_, ?_⟩
  · have e := (count fun p => p).trans
      (Finset.sum_congr rfl fun v hv => same v ((@Finset.mem_filter _ _ (_) _ _).1 hv).2)
    rw [Finset.sum_const, smul_eq_mul] at e
    convert e
  · have e := (count fun p => ¬ p).trans
      (Finset.sum_congr rfl fun v hv => diff v ((@Finset.mem_filter _ _ (_) _ _).1 hv).2)
    rw [Finset.sum_const, smul_eq_mul, mul_one] at e
    have key := Finset.card_filter_add_card_filter_not (s := univ) fun v => α v = β v
    simp only [Finset.card_univ, Fintype.card_coe] at key
    convert e using 1
    · convert rfl
    refine Nat.sub_eq_of_eq_add' ?_
    convert key.symm

open Classical in
/-- **The colourings with strands going straight on.**  They come from colourings of the web
without the circle with a pigment for the circle that differs from both strands. -/
theorem card_straight_colourings (hD : ∀ e, D.colour e = 1) (hN : 0 < N) {r₀ r₁ r₂ : D.State}
    (hA₀ : (r₀ A : ℕ) = 0) (hB₀ : (r₀ B : ℕ) = 0) (h₁ : ∀ d, d ≠ B → r₁ d = r₀ d)
    (hB₁ : (r₁ B : ℕ) = 1) (h₂ : ∀ d, d ≠ A → r₂ d = r₁ d) (hA₂ : (r₂ A : ℕ) = 1)
    {W : PlaneWeb} {left : Bool}
    (h0 : IsCycleStep W (D.resolution r₀) 1 (D.bigonLoop l false A B) left) :
    ∃ k ≤ (W.colourings N).card,
      ((((D.resolution r₂).colourings N).filter fun γ =>
          D.IsStraightAt A (D.pieceColour r₂ γ) ∧
            D.pieceColour r₂ γ (.inr (A, bigonEntry !l)) =
              D.pieceColour r₂ γ (.inr (B, bigonEntry !l))).card = k * (N - 1)) ∧
      ((((D.resolution r₂).colourings N).filter fun γ =>
          D.IsStraightAt A (D.pieceColour r₂ γ) ∧
            D.pieceColour r₂ γ (.inr (A, bigonEntry !l)) ≠
              D.pieceColour r₂ γ (.inr (B, bigonEntry !l))).card =
        ((W.colourings N).card - k) * (N - 2)) := by
  have hA0 : D.rung r₀ A = 0 := by simp [rung, leftColour, rightColour, hD, hA₀]
  have hB0 : D.rung r₀ B = 0 := by simp [rung, leftColour, rightColour, hD, hB₀]
  have hA₁ : (r₁ A : ℕ) = 0 := by rw [h₁ A h.ne, hA₀]
  obtain ⟨E, -, circle, strand, outer⟩ := h.exists_circle_numbering hD hA0 hB0 h0 1 hN
  obtain ⟨eB, heB⟩ := exists_thick (N := N) hD h₁ hB₀ hB₁ fun κ hκ =>
    straight_of_digon hD hB₁ hκ hA₁ h.arc_positive h.arc_negative
  obtain ⟨eA, heA⟩ := exists_thick_straight (N := N) hD h₂ hA₁ hA₂
  -- pieces untouched by a change
  have keep : ∀ {s s' : D.State} {c : Fin D.numCrossings} {a : Fin N}
      {κ κ' : D.Piece → Finset (Fin N)},
      D.IsPigmentChange a (D.pieceThickness s) (D.pieceThickness s') κ κ' → ∀ i : Fin 8,
        (i = 0 ∨ i = 1 ∨ i = 6 ∨ i = 7) → κ' (.inr (c, i)) = κ (.inr (c, i)) := by
    intro s s' c a κ κ' hch i hi
    have e := pieceThickness_exit_entry hD (D := D)
    refine hch.eq_of_eq ?_
    rcases hi with rfl | rfl | rfl | rfl
    exacts [(e s' c true).2.trans (e s c true).2.symm, (e s' c false).2.trans (e s c false).2.symm,
      (e s' c false).1.trans (e s c false).1.symm, (e s' c true).1.trans (e s c true).1.symm]
  have lower : ∀ (k : Bool) (i : Fin 8), i = bigonEntry k → i = 0 ∨ i = 1 ∨ i = 6 ∨ i = 7 := by
    rintro (_ | _) i rfl <;> simp [bigonEntry]
  have parted : ∀ (x : Fin D.numCrossings) p, x = A ∨ x = B →
      ((colouringsEquiv D N r₀ (E p)).1 (.inr (x, 0)) ≠
        (colouringsEquiv D N r₀ (E p)).1 (.inr (x, 1)) ↔ p.2 ≠ strand x p.1) := by
    intro x p hx
    have e₁ : D.pieceColour r₀ (E p).1 (.inr (x, bigonEntry l)) = {p.2} :=
      circle p _ (by rcases hx with rfl | rfl <;> simp [bigonPieces, bigonSide])
    have e₂ := outer x p
    show D.pieceColour r₀ (E p).1 _ ≠ D.pieceColour r₀ (E p).1 _ ↔ _
    cases l <;> simp only [bigonEntry, Bool.not_true, Bool.not_false, cond_true, cond_false]
      at e₁ e₂ <;> simp [e₁, e₂, eq_comm]
  let Dom := univ.filter fun p : {γ // γ ∈ W.colourings N} × Fin N =>
    p.2 ≠ strand A p.1 ∧ p.2 ≠ strand B p.1
  have toTop : ∀ p ∈ Dom, ∃ γ : {γ // γ ∈ (D.resolution r₂).colourings N},
      D.IsStraightAt A (D.pieceColour r₂ γ.1) ∧
      ∀ x, D.pieceColour r₂ γ.1 (.inr (x, bigonEntry !l)) = {strand x p.1} ∧
        ∃ κ₁ : {κ // D.IsPieceColouring (N := N) (D.pieceThickness r₁) κ},
          (∃ a, D.IsPigmentChange a (D.pieceThickness r₀) (D.pieceThickness r₁)
            (colouringsEquiv D N r₀ (E p)).1 κ₁.1) ∧
          ∃ a, D.IsPigmentChange a (D.pieceThickness r₁) (D.pieceThickness r₂) κ₁.1
            (D.pieceColour r₂ γ.1) := by
    intro p hp
    obtain ⟨-, hpA, hpB⟩ := Finset.mem_filter.1 hp
    obtain ⟨a, ha⟩ := (heB (colouringsEquiv D N r₀ (E p)) _).2
      ⟨(parted B p (.inr rfl)).2 hpB, rfl⟩
    set κ₁ := eB ⟨colouringsEquiv D N r₀ (E p), (parted B p (.inr rfl)).2 hpB⟩
    have hκ₁ : κ₁.1 (.inr (A, 0)) ≠ κ₁.1 (.inr (A, 1)) := by
      rw [keep ha 0 (by simp), keep ha 1 (by simp)]
      exact (parted A p (.inl rfl)).2 hpA
    obtain ⟨b, hb⟩ := (heA κ₁ _).2 ⟨hκ₁, rfl⟩
    refine ⟨(colouringsEquiv D N r₂).symm (eA ⟨κ₁, hκ₁⟩).1, ?_⟩
    have e : D.pieceColour r₂ ((colouringsEquiv D N r₂).symm (eA ⟨κ₁, hκ₁⟩).1).1 =
        (eA ⟨κ₁, hκ₁⟩).1.1 :=
      congrArg Subtype.val ((colouringsEquiv D N r₂).apply_symm_apply _)
    rw [e]
    refine ⟨(eA ⟨κ₁, hκ₁⟩).2, fun x => ⟨?_, κ₁, ⟨a, ha⟩, b, hb⟩⟩
    rw [keep hb _ (lower _ _ rfl), keep ha _ (lower _ _ rfl)]
    exact outer x p
  choose G hGs hG using toTop
  have count : ∀ (P : Prop → Prop),
      (((D.resolution r₂).colourings N).filter fun γ =>
        D.IsStraightAt A (D.pieceColour r₂ γ) ∧
          P (D.pieceColour r₂ γ (.inr (A, bigonEntry !l)) =
            D.pieceColour r₂ γ (.inr (B, bigonEntry !l)))).card =
        ∑ g ∈ univ.filter fun g => P (strand A g = strand B g),
          (univ.filter fun a => a ≠ strand A g ∧ a ≠ strand B g).card := by
    intro P
    rw [← Finset.card_sigma]
    refine (Finset.card_bij (s := (univ.filter fun g => P (strand A g = strand B g)).sigma
      fun g => univ.filter fun a => a ≠ strand A g ∧ a ≠ strand B g)
      (fun s hs => (G (s.1, s.2) (Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (Finset.mem_filter.1 (Finset.mem_sigma.1 hs).2).2⟩)).1) (fun s hs => ?_) ?_ ?_).symm
    · refine Finset.mem_filter.2 ⟨(G _ _).2, hGs _ _, ?_⟩
      rw [(hG _ _ A).1, (hG _ _ B).1]
      simpa using (Finset.mem_filter.1 (Finset.mem_sigma.1 hs).1).2
    · rintro ⟨g, a⟩ hs ⟨g', a'⟩ hs' e
      have m := fun (s : Σ _ : {γ // γ ∈ W.colourings N}, Fin N)
          (hs : (s.1, s.2) ∈ Dom) => hG (s.1, s.2) hs A
      obtain ⟨-, κ₁, ⟨b, hb⟩, c, hc'⟩ := m ⟨g, a⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (Finset.mem_filter.1 (Finset.mem_sigma.1 hs).2).2⟩)
      obtain ⟨-, κ₁', ⟨b', hb'⟩, c', hc''⟩ := m ⟨g', a'⟩ (Finset.mem_filter.2
        ⟨Finset.mem_univ _, (Finset.mem_filter.1 (Finset.mem_sigma.1 hs').2).2⟩)
      rw [← Subtype.ext e] at hc''
      have hκ : κ₁ = κ₁' := by
        obtain ⟨h₁', e₁⟩ := (heA κ₁ ⟨colouringsEquiv D N r₂ _, hGs _ _⟩).1 ⟨c, hc'⟩
        obtain ⟨h₂', e₂⟩ := (heA κ₁' ⟨colouringsEquiv D N r₂ _, hGs _ _⟩).1 ⟨c', hc''⟩
        exact congrArg Subtype.val (eA.injective (e₁.trans e₂.symm))
      subst hκ
      obtain ⟨h₁', e₁⟩ := (heB (colouringsEquiv D N r₀ (E (g, a))) κ₁).1 ⟨b, hb⟩
      obtain ⟨h₂', e₂⟩ := (heB (colouringsEquiv D N r₀ (E (g', a'))) κ₁).1 ⟨b', hb'⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (E.injective ((colouringsEquiv D N r₀).injective
        (congrArg Subtype.val (eB.injective (e₁.trans e₂.symm)))))
      rfl
    · intro γ hγ
      obtain ⟨hm, hst, hP⟩ := Finset.mem_filter.1 hγ
      obtain ⟨⟨κ₁, hκ₁⟩, hA'⟩ := eA.surjective ⟨colouringsEquiv D N r₂ ⟨γ, hm⟩, hst⟩
      obtain ⟨⟨κ₀, hκ₀⟩, hB'⟩ := eB.surjective κ₁
      obtain ⟨p, hp⟩ : ∃ p, colouringsEquiv D N r₀ (E p) = κ₀ :=
        ⟨E.symm ((colouringsEquiv D N r₀).symm κ₀), by simp⟩
      obtain ⟨a, ha⟩ := (heB κ₀ κ₁).2 ⟨hκ₀, hB'⟩
      obtain ⟨b, hb⟩ := (heA κ₁ _).2 ⟨hκ₁, hA'⟩
      have hpA : p.2 ≠ strand A p.1 := (parted A p (.inl rfl)).1 (by
        rw [hp, ← keep ha 0 (by simp), ← keep ha 1 (by simp)]
        exact hκ₁)
      have hpB : p.2 ≠ strand B p.1 := (parted B p (.inr rfl)).1 (hp ▸ hκ₀)
      have hdom : (p.1, p.2) ∈ Dom := Finset.mem_filter.2 ⟨Finset.mem_univ _, hpA, hpB⟩
      obtain ⟨-, κ₁', ⟨a', ha'⟩, b', hb'⟩ := hG _ hdom A
      obtain ⟨h₁', e₁⟩ := (heB (colouringsEquiv D N r₀ (E (p.1, p.2))) κ₁').1 ⟨a', ha'⟩
      have hκ : κ₁' = κ₁ := e₁.symm.trans ((congrArg eB (Subtype.ext hp)).trans hB')
      subst hκ
      obtain ⟨h₂', e₂⟩ := (heA κ₁' ⟨colouringsEquiv D N r₂ (G _ hdom), hGs _ hdom⟩).1 ⟨b', hb'⟩
      have hG' : G _ hdom = ⟨γ, hm⟩ := (colouringsEquiv D N r₂).injective
        (congrArg Subtype.val (e₂.symm.trans hA'))
      refine ⟨⟨p.1, p.2⟩, Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hpA, hpB⟩⟩, congrArg Subtype.val hG'⟩
      have eA' := (hG _ hdom A).1
      have eB' := (hG _ hdom B).1
      rw [hG'] at eA' eB'
      simpa [eA', eB'] using hP
  refine ⟨(univ.filter fun g => strand A g = strand B g).card,
    (Finset.card_filter_le _ _).trans (by simp), ?_, ?_⟩
  · have e := (count fun p => p).trans (Finset.sum_congr rfl fun g hg =>
      (card_pigments_avoiding _ _).trans (if_pos ((@Finset.mem_filter _ _ (_) _ _).1 hg).2))
    rw [Finset.sum_const, smul_eq_mul] at e
    convert e
  · have e := (count fun p => ¬ p).trans (Finset.sum_congr rfl fun g hg =>
      (card_pigments_avoiding _ _).trans (if_neg ((@Finset.mem_filter _ _ (_) _ _).1 hg).2))
    rw [Finset.sum_const, smul_eq_mul] at e
    have key := Finset.card_filter_add_card_filter_not (s := univ) fun g => strand A g = strand B g
    simp only [Finset.card_univ, Fintype.card_coe] at key
    convert e using 1
    · convert rfl
    congr 1
    refine Nat.sub_eq_of_eq_add' ?_
    convert key.symm

section States

variable (hD : ∀ e, D.colour e = 1) (hN : 2 ≤ N) {r₀ r₁ r₂ : D.State}
  (hA₀ : (r₀ A : ℕ) = 0) (hB₀ : (r₀ B : ℕ) = 0) (h₁ : ∀ d, d ≠ B → r₁ d = r₀ d)
  (hB₁ : (r₁ B : ℕ) = 1) (h₂ : ∀ d, d ≠ A → r₂ d = r₁ d) (hA₂ : (r₂ A : ℕ) = 1)
  {W V : PlaneWeb} {left left' : Bool}
  (h0 : IsCycleStep W (D.resolution r₀) 1 (D.bigonLoop l false A B) left)
  (hs : IsCycleStep V (D.resolution r₂) 2 (D.bigonLoop l true A B) left')
include hD hN hA₀ hB₀ h₁ hB₁ h₂ hA₂ h0 hs

open Classical in
/-- **The number of colourings with both crossings thick.** -/
theorem card_colourings_thick :
    ((D.resolution r₂).colourings N).card =
      (V.colourings N).card + (W.colourings N).card * (N - 2) := by
  have hB₂ : (r₂ B : ℕ) = 1 := by rw [h₂ B h.ne.symm, hB₁]
  have hA : D.rung r₂ A = 1 := by simp [rung, leftColour, rightColour, hD, hA₂]
  have hB : D.rung r₂ B = 1 := by simp [rung, leftColour, rightColour, hD, hB₂]
  obtain ⟨k', hk', e₁, e₂⟩ := h.card_straightened_colourings (N := N) hD hA hB hs
  obtain ⟨k, hk, f₁, f₂⟩ :=
    h.card_straight_colourings (N := N) hD (by omega) hA₀ hB₀ h₁ hB₁ h₂ hA₂ h0
  set S := (D.resolution r₂).colourings N
  let out : (Fin (D.resolution r₂).numEdges → Finset (Fin N)) → Prop := fun γ =>
    D.pieceColour r₂ γ (.inr (A, bigonEntry !l)) = D.pieceColour r₂ γ (.inr (B, bigonEntry !l))
  let mid : (Fin (D.resolution r₂).numEdges → Finset (Fin N)) → Prop := fun γ =>
    D.pieceColour r₂ γ (.inr (A, 2)) = D.pieceColour r₂ γ (.inr (B, 2))
  let str : (Fin (D.resolution r₂).numEdges → Finset (Fin N)) → Prop := fun γ =>
    D.IsStraightAt A (D.pieceColour r₂ γ)
  -- where the two strands agree the kinds are the same
  have cover : ∀ γ ∈ S, str γ ∨ mid γ := fun γ hγ => or_iff_not_imp_left.2 fun hn =>
    h.middle_eq_of_not_straight hD hA hB
      (isPieceColouring_of_isColouring (isColouring_of_mem hγ)) hn
  have both : ∀ γ ∈ S, str γ ∧ mid γ ↔ out γ := by
    intro γ hγ
    have hκ := isPieceColouring_of_isColouring (isColouring_of_mem hγ)
    have straight : mid γ → (str γ ↔ out γ) := fun hm => by
      obtain ⟨c, rfl⟩ := h.exists_thick_of_top hD hA hB hs 1 (isColouring_of_mem hγ) hm
      obtain ⟨a, b, p₁, -, p₂, q₁, -⟩ := h.thick_colouring hD hA hB hs 1 c
      obtain ⟨d₁, d₂, -, -, s₁, s₂⟩ := hκ.disjoint (c := A)
        (by simp [pieceThickness, ladderLabel, leftColour, rightColour, hD, hA])
      simp only [str, out, IsStraightAt, p₁, p₂]
      rw [← q₁]
      cases l
      · simp only [bigonEntry, bigonExit, Bool.not_false, cond_true] at p₁ q₁ ⊢
        rw [← p₁]
        constructor <;> intro e
        · rw [← Finset.union_sdiff_cancel_right d₁, ← s₁, s₂, e,
            Finset.union_sdiff_cancel_left d₂]
        · rw [← Finset.union_sdiff_cancel_left d₁, ← s₁, s₂, e,
            Finset.union_sdiff_cancel_right d₂]
      · simp only [bigonEntry, bigonExit, Bool.not_true, cond_false] at p₁ q₁ ⊢
        rw [← p₁]
    refine ⟨fun ⟨hs', hm⟩ => (straight hm).1 hs', fun ho => ?_⟩
    by_cases hn : str γ
    · refine ⟨hn, ?_⟩
      obtain ⟨-, -, -, -, e', -⟩ := hκ.disjoint (c := B)
        (by simp [pieceThickness, ladderLabel, leftColour, rightColour, hD, hB])
      obtain ⟨d₁, d₂, -, -, s₁, s₂⟩ := hκ.disjoint (c := A)
        (by simp [pieceThickness, ladderLabel, leftColour, rightColour, hD, hA])
      have hT := D.isThinning_pieceThickness r₂
      have side := hκ.arc_colour hT hD h.arc_negative
      have pass : D.pieceColour r₂ γ (.inr (A, bigonEntry l)) =
          D.pieceColour r₂ γ (.inr (A, bigonExit l)) := by
        cases l
        · exact hn
        · simp only [bigonEntry, bigonExit, cond_true]
          rw [← Finset.union_sdiff_cancel_right d₁, ← s₁, s₂, show D.pieceColour r₂ γ _ = _ from hn,
            Finset.union_sdiff_cancel_left d₂]
      rw [← side] at pass
      simp only [mid, s₁, e']
      cases l <;> simp only [out, bigonEntry, Bool.not_true, Bool.not_false, cond_true,
        cond_false] at ho pass ⊢ <;> rw [ho, pass]
    · exact ⟨(straight ((cover γ hγ).resolve_left hn)).2 ho, (cover γ hγ).resolve_left hn⟩
  have hagree : (S.filter fun γ => str γ ∧ out γ) = S.filter fun γ => mid γ ∧ out γ :=
    Finset.filter_congr fun γ hγ => ⟨fun hh => ⟨((both γ hγ).2 hh.2).2, hh.2⟩,
      fun hh => ⟨((both γ hγ).2 hh.2).1, hh.2⟩⟩
  have hkk : k = k' := Nat.eq_of_mul_eq_mul_right (by omega : 0 < N - 1)
    (f₁.symm.trans ((congrArg Finset.card hagree).trans e₁))
  have split : S.card = ((S.filter fun γ => str γ ∧ out γ).card +
      (S.filter fun γ => str γ ∧ ¬ out γ).card) + (S.filter fun γ => mid γ ∧ ¬ out γ).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun γ _ hh hh' => hh'.2 hh.2),
      ← Finset.card_union_of_disjoint ?_]
    · congr 1
      ext γ
      simp only [Finset.mem_union, Finset.mem_filter]
      refine ⟨fun hγ => ?_, fun hh => by tauto⟩
      rcases cover γ hγ with hh | hh
      · tauto
      · by_cases ho : out γ
        exacts [.inl (.inl ⟨hγ, ((both γ hγ).2 ho).1, ho⟩), .inr ⟨hγ, hh, ho⟩]
    · rw [Finset.disjoint_left]
      intro γ hh hh'
      simp only [Finset.mem_union, Finset.mem_filter] at hh hh'
      rcases hh with ⟨hγ, hs', ho⟩ | ⟨hγ, hs', ho⟩
      · exact hh'.2.2 ho
      · exact ho ((both γ hγ).1 ⟨hs', hh'.2.1⟩)
  rw [split, show (S.filter fun γ => str γ ∧ out γ).card = k * (N - 1) from f₁,
    show (S.filter fun γ => str γ ∧ ¬ out γ).card = _ from f₂,
    show (S.filter fun γ => mid γ ∧ ¬ out γ).card = _ from e₂, ← hkk, Nat.sub_mul,
    show N - 1 = (N - 2) + 1 by omega, mul_add, mul_one]
  have := Nat.mul_le_mul_right (N - 2) hk
  omega

open Classical in
/-- **The numbers of colourings at the four local states.**  Those with both crossings smoothed or
both thick are those with exactly one thick and those of the web pulled straight. -/
theorem card_colourings_sum {r₁' : D.State} (h₁' : ∀ d, d ≠ A → r₁' d = r₀ d)
    (hA₁' : (r₁' A : ℕ) = 1) :
    ((D.resolution r₀).colourings N).card + ((D.resolution r₂).colourings N).card =
      ((D.resolution r₁).colourings N).card + ((D.resolution r₁').colourings N).card +
        (V.colourings N).card := by
  have hA : D.rung r₀ A = 0 := by simp [rung, leftColour, rightColour, hD, hA₀]
  have hB : D.rung r₀ B = 0 := by simp [rung, leftColour, rightColour, hD, hB₀]
  rw [h.card_colourings_circle hD hA hB h0 1,
    h.card_colourings_thick hD hN hA₀ hB₀ h₁ hB₁ h₂ hA₂ h0 hs,
    h.card_colourings_digon hD hA hB h0 1 (.inr ⟨rfl, rfl⟩) h₁ hB₁,
    h.card_colourings_digon hD hA hB h0 1 (.inl ⟨rfl, rfl⟩) h₁' hA₁',
    show N - 1 = (N - 2) + 1 by omega, show N = (N - 2) + 2 by omega]
  simp only [Nat.add_sub_cancel]
  ring

end States

end IsAntiBigon

end DrawnDiagram

end GlFoam
