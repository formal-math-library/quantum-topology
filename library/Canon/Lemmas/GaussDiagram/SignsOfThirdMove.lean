/-
Third Reidemeister moves on Gauss diagrams whose arrows have given signs: together with the other
moves, those of any one choice of signs join all diagrams of a virtual link.
-/
import Canon.Lemmas.GaussDiagram.ThirdMove

/-!
# Third moves with given signs

The third Reidemeister move on Gauss diagrams has eight versions, one for each choice of the signs
of its three arrows.  Together with the second move each of them gives all the others, so virtual
links may be defined with any of them.

## Main definitions

* `GaussDiagramB.IsThirdMoveWithSigns`: third moves on arrows with given signs.
* `GaussDiagramB.IsExchange`: a third move that singles out one of its arrows.

## Main results

* `GaussDiagramB.IsExchange.eqvGen`: two second moves change the sign of the arrow singled out.
* `GaussDiagramB.virtualEquiv_iff_eqvGen_signs`: **any version of the third move is enough.**
-/

namespace GaussDiagramB

open VirtualEquiv

variable {n : ℕ} {D D' : GaussDiagramB n}

/-- A **third Reidemeister move on arrows whose signs belong to `S`**: `a` runs from the top to the
middle strand, `b` from the top to the bottom strand, `c` from the middle to the bottom strand. -/
def IsThirdMoveWithSigns (S : Set (ℤˣ × ℤˣ × ℤˣ)) (D D' : GaussDiagramB n) : Prop :=
  ∃ (a b c : Fin D.arrows) (o : ℤˣ) (σ : Fin D.arrows ≃ Fin D'.arrows),
    (D.sign a, D.sign b, D.sign c) ∈ S ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      D.Follows (o * D.sign a * D.sign c) (tail a) (tail b) ∧
      D.Follows (o * D.sign a * D.sign b) (head a) (tail c) ∧
      D.Follows o (head b) (head c) ∧
      (∀ i, D'.circle i = (D.circle i).map (Prod.map σ id ∘ triangleSwap a b c)) ∧
      ∀ x, D'.sign (σ x) = D.sign x

/-- The third moves are those on arrows of any signs. -/
theorem isThirdMoveWithSigns_univ : IsThirdMoveWithSigns Set.univ D D' ↔ IsOmega3Move D D' := by
  simp only [IsThirdMoveWithSigns, IsOmega3Move, Set.mem_univ, true_and]

/-- The arrows `x`, `y` and `z` form a triangle, and `D'` is `D` with the ends of its sides
exchanged: the end `β` of `x` stands next to the tail of `z`, the end `γ` of `y` next to its head,
and the other two ends next to each other, in the orders `d`, `e` and `f`. -/
structure IsExchange (D D' : GaussDiagramB n) (x y z : Fin D.arrows) (β γ : Bool) (d e f : ℤˣ) :
    Prop where
  ne : x ≠ y ∧ z ≠ x ∧ z ≠ y
  tail : D.Follows d (x, β) (z, false)
  head : D.Follows e (y, γ) (z, true)
  other : D.Follows f (x, !β) (y, !γ)
  exchange : ∃ (σ : Fin D.arrows ≃ Fin D'.arrows) (π : Equiv.Perm (Fin D.arrows × Bool)),
    IsTripleSwap π (x, β) (z, false) (y, γ) (z, true) (x, !β) (y, !γ) ∧
      (∀ i, D'.circle i = (D.circle i).map (Prod.map σ id ∘ π)) ∧ ∀ u, D'.sign (σ u) = D.sign u

section Swaps

variable {α : Type*} {π π' : Equiv.Perm α} {p₁ q₁ p₂ q₂ p₃ q₃ : α}

/-- Three disjoint pairs can be exchanged. -/
theorem exists_isTripleSwap [DecidableEq α] (h : [p₁, q₁, p₂, q₂, p₃, q₃].Nodup) :
    ∃ π, IsTripleSwap π p₁ q₁ p₂ q₂ p₃ q₃ := by
  refine ⟨Equiv.swap p₁ q₁ * Equiv.swap p₂ q₂ * Equiv.swap p₃ q₃, ?_⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  constructor <;> simp [Equiv.swap_apply_def] <;> grind

/-- The exchange of three pairs is unique. -/
theorem IsTripleSwap.eq (h : IsTripleSwap π p₁ q₁ p₂ q₂ p₃ q₃)
    (h' : IsTripleSwap π' p₁ q₁ p₂ q₂ p₃ q₃) : π = π' := by
  ext e
  by_cases he : e ∈ [p₁, q₁, p₂, q₂, p₃, q₃]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [h.apply_p₁.trans h'.apply_p₁.symm, h.apply_q₁.trans h'.apply_q₁.symm,
      h.apply_p₂.trans h'.apply_p₂.symm, h.apply_q₂.trans h'.apply_q₂.symm,
      h.apply_p₃.trans h'.apply_p₃.symm, h.apply_q₃.trans h'.apply_q₃.symm]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at he
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := he
    rw [h.apply_of_ne e h1 h2 h3 h4 h5 h6, h'.apply_of_ne e h1 h2 h3 h4 h5 h6]

end Swaps

/-- **An exchange is a composite of second moves and an exchange in which one arrow has the
opposite sign.** -/
theorem IsExchange.eqvGen {R : GaussDiagramB n → GaussDiagramB n → Prop}
    (hiso : ∀ A B : GaussDiagramB n, A.Iso B → R A B)
    (hmove : ∀ A B : GaussDiagramB n, IsOmega2Move A B → R A B)
    {x y z : Fin D.arrows} {β γ : Bool} {d e f : ℤˣ} (h : IsExchange D D' x y z β γ d e f)
    (H : ∀ (A B : GaussDiagramB n) (x' y' z' : Fin A.arrows), A.sign x' = D.sign x →
      A.sign y' = D.sign y → A.sign z' = -D.sign z → IsExchange A B x' y' z' β γ (-d) (-e) f →
      Relation.EqvGen R A B) : Relation.EqvGen R D D' := by
  obtain ⟨hxy, hzx, hzy⟩ := h.ne
  obtain ⟨σ, π, hπ, hc, hs⟩ := h.exchange
  have h0 := castAdd_two_ne_natAdd (m := D.arrows)
  obtain ⟨π₁, hπ₁⟩ : ∃ π₁ : Equiv.Perm (Fin (D.arrows + 2) × Bool),
      IsTripleSwap π₁ (Fin.castAdd 2 x, β) (Fin.natAdd D.arrows 0, false)
      (Fin.castAdd 2 y, γ) (Fin.natAdd D.arrows 0, true) (Fin.castAdd 2 x, !β)
      (Fin.castAdd 2 y, !γ) := by
    refine exists_isTripleSwap ?_
    have h1 : (Fin.castAdd 2 x) ≠ Fin.castAdd 2 y := fun h => hxy (Fin.castAdd_injective _ _ h)
    simp [h0, (h0 _ _).symm, h1, h1.symm]
  refine (Relation.EqvGen.is_equivalence R).eqvGen_iff.1
    (eqvGen_of_addPair (fun A B h => .rel _ _ (hiso A B h)) (fun A B h => .rel _ _ (hmove A B h))
      z d e hxy hzx hzy hπ₁ hπ h.tail h.head ?_ (iso_swapEnds π σ hc hs))
  refine H _ _ (Fin.castAdd 2 x) (Fin.castAdd 2 y) (Fin.natAdd D.arrows 0)
    (D.addPairSign_castAdd z x) (D.addPairSign_castAdd z y) (D.addPairSign_zero z) ?_
  have hx : ∀ b b', ((x, b) : Fin D.arrows × Bool) ≠ (y, b') :=
    fun b b' h => hxy (congrArg Prod.fst h)
  have hb : ∀ (u : Fin D.arrows) b, ((u, !b) : Fin D.arrows × Bool) ≠ (u, b) :=
    fun u b h => by simp at h
  exact
    { ne := ⟨fun h => hxy (Fin.castAdd_injective _ _ h), (h0 _ _).symm, (h0 _ _).symm⟩
      tail := D.addPair_follows_left z β γ d e hxy
      head := D.addPair_follows_right z β γ d e hxy
      other := D.addPair_follows_of_follows z d e hxy (hx _ _) (hb _ _) (hx _ _) (hx _ _).symm
        (hb _ _) h.other
      exchange := ⟨Equiv.refl _, π₁, hπ₁, fun i => D.addPairSwap_circle z β γ d e hxy π₁ i,
        fun _ => rfl⟩ }

/-- Of two neighbours each comes before the other in one of the two directions. -/
theorem follows_neg {d : ℤˣ} {x y : Fin D.arrows × Bool} :
    D.Follows (-d) x y ↔ D.Follows d y x :=
  ⟨fun h => neg_neg d ▸ h.neg_symm, Follows.neg_symm⟩

variable {S : Set (ℤˣ × ℤˣ × ℤˣ)}

/-- A third move is an exchange that singles out the arrow between the middle and the bottom
strand. -/
theorem isThirdMoveWithSigns_iff_isExchange_c :
    IsThirdMoveWithSigns S D D' ↔ ∃ (a b c : Fin D.arrows) (o : ℤˣ),
      (D.sign a, D.sign b, D.sign c) ∈ S ∧ IsExchange D D' a b c true true
        (o * D.sign a * D.sign b) o (o * D.sign a * D.sign c) := by
  constructor
  · rintro ⟨a, b, c, o, σ, hS, hab, hac, hbc, hT, hM, hB, hc, hs⟩
    exact ⟨a, b, c, o, hS, ⟨hab, hac.symm, hbc.symm⟩, hM, hB, hT, σ, _,
      (isTripleSwap_triangleSwap hab hac hbc).rotate, hc, hs⟩
  · rintro ⟨a, b, c, o, hS, ⟨hab, hac, hbc⟩, hM, hB, hT, σ, π, hπ, hc, hs⟩
    refine ⟨a, b, c, o, σ, hS, hab, hac.symm, hbc.symm, hT, hM, hB, ?_, hs⟩
    rwa [(isTripleSwap_triangleSwap hab hac.symm hbc.symm).rotate.eq hπ]

/-- A third move is an exchange that singles out the arrow between the top and the middle
strand. -/
theorem isThirdMoveWithSigns_iff_isExchange_a :
    IsThirdMoveWithSigns S D D' ↔ ∃ (a b c : Fin D.arrows) (o : ℤˣ),
      (D.sign a, D.sign b, D.sign c) ∈ S ∧ IsExchange D D' b c a false false
        (-(o * D.sign a * D.sign c)) (-(o * D.sign a * D.sign b)) o := by
  constructor
  · rintro ⟨a, b, c, o, σ, hS, hab, hac, hbc, hT, hM, hB, hc, hs⟩
    exact ⟨a, b, c, o, hS, ⟨hbc, hab, hac⟩, hT.neg_symm, hM.neg_symm, hB, σ, _,
      (isTripleSwap_triangleSwap hab hac hbc).swap₁.swap₂, hc, hs⟩
  · rintro ⟨a, b, c, o, hS, ⟨hbc, hab, hac⟩, hT, hM, hB, σ, π, hπ, hc, hs⟩
    refine ⟨a, b, c, o, σ, hS, hab, hac, hbc, follows_neg.1 hT, follows_neg.1 hM, hB, ?_,
      hs⟩
    rwa [(isTripleSwap_triangleSwap hab hac hbc).swap₁.swap₂.eq hπ]

/-- A third move is an exchange that singles out the arrow between the top and the bottom
strand. -/
theorem isThirdMoveWithSigns_iff_isExchange_b :
    IsThirdMoveWithSigns S D D' ↔ ∃ (a b c : Fin D.arrows) (o : ℤˣ),
      (D.sign a, D.sign b, D.sign c) ∈ S ∧ IsExchange D D' a c b false true
        (o * D.sign a * D.sign c) (-o) (o * D.sign a * D.sign b) := by
  constructor
  · rintro ⟨a, b, c, o, σ, hS, hab, hac, hbc, hT, hM, hB, hc, hs⟩
    exact ⟨a, b, c, o, hS, ⟨hac, hab.symm, hbc⟩, hT, hB.neg_symm, hM, σ, _,
      (isTripleSwap_triangleSwap hab hac hbc).swap₂₃.swap₂, hc, hs⟩
  · rintro ⟨a, b, c, o, hS, ⟨hac, hab, hbc⟩, hT, hB, hM, σ, π, hπ, hc, hs⟩
    refine ⟨a, b, c, o, σ, hS, hab.symm, hac, hbc, hT, hM, follows_neg.1 hB, ?_, hs⟩
    rwa [(isTripleSwap_triangleSwap hab.symm hac hbc).swap₂₃.swap₂.eq hπ]

/-- **Any version of the third move is enough**: the moves of the first two kinds, together with
the third moves on arrows of given signs, join the same Gauss diagrams as all moves. -/
theorem virtualEquiv_iff_eqvGen_signs (hS : S.Nonempty) :
    D.VirtualEquiv D' ↔ Relation.EqvGen (fun A B : GaussDiagramB n =>
      A.Iso B ∨ IsOmega1Move A B ∨ IsOmega2Move A B ∨ IsThirdMoveWithSigns S A B) D D' := by
  set R : GaussDiagramB n → GaussDiagramB n → Prop := fun A B =>
    A.Iso B ∨ IsOmega1Move A B ∨ IsOmega2Move A B ∨ IsThirdMoveWithSigns S A B with hR
  have hiso : ∀ A B : GaussDiagramB n, A.Iso B → R A B := fun A B h => .inl h
  have hmove : ∀ A B : GaussDiagramB n, IsOmega2Move A B → R A B :=
    fun A B h => .inr (.inr (.inl h))
  -- the third moves on arrows of the signs `p`, `q` and `r` are chains of moves of `R`
  let P (p q r : ℤˣ) : Prop :=
    ∀ A B : GaussDiagramB n, IsThirdMoveWithSigns {(p, q, r)} A B → Relation.EqvGen R A B
  have ha : ∀ {p q r}, P p q r → P (-p) q r := by
    intro p q r h A B hAB
    obtain ⟨a, b, c, o, hs, hE⟩ := isThirdMoveWithSigns_iff_isExchange_a.1 hAB
    simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hs
    refine hE.eqvGen hiso hmove fun A' B' b' c' a' hb hc ha hE' => h A' B'
      (isThirdMoveWithSigns_iff_isExchange_a.2 ⟨a', b', c', o, ?_, ?_⟩)
    · simp [ha, hb, hc, hs]
    · simpa [ha, hb, hc, hs] using hE'
  have hb : ∀ {p q r}, P p q r → P p (-q) r := by
    intro p q r h A B hAB
    obtain ⟨a, b, c, o, hs, hE⟩ := isThirdMoveWithSigns_iff_isExchange_b.1 hAB
    simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hs
    refine hE.eqvGen hiso hmove fun A' B' a' c' b' ha hc hb hE' => h A' B'
      (isThirdMoveWithSigns_iff_isExchange_b.2 ⟨a', b', c', -o, ?_, ?_⟩)
    · simp [ha, hb, hc, hs]
    · simpa [ha, hb, hc, hs] using hE'
  have hc : ∀ {p q r}, P p q r → P p q (-r) := by
    intro p q r h A B hAB
    obtain ⟨a, b, c, o, hs, hE⟩ := isThirdMoveWithSigns_iff_isExchange_c.1 hAB
    simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hs
    refine hE.eqvGen hiso hmove fun A' B' a' b' c' ha hb hc hE' => h A' B'
      (isThirdMoveWithSigns_iff_isExchange_c.2 ⟨a', b', c', -o, ?_, ?_⟩)
    · simp [ha, hb, hc, hs]
    · simpa [ha, hb, hc, hs] using hE'
  have hP : ∀ p q r, P p q r := by
    obtain ⟨⟨p₀, q₀, r₀⟩, h₀⟩ := hS
    have hP₀ : P p₀ q₀ r₀ := fun A B ⟨a, b, c, o, σ, hs, h⟩ =>
      .rel _ _ (.inr (.inr (.inr ⟨a, b, c, o, σ, Set.mem_singleton_iff.1 hs ▸ h₀, h⟩)))
    intro p q r
    have h1 : P p q₀ r₀ := (eq_or_ne p p₀).elim (fun h => h ▸ hP₀) fun h =>
      Int.units_ne_iff_eq_neg.1 h ▸ ha hP₀
    have h2 : P p q r₀ := (eq_or_ne q q₀).elim (fun h => h ▸ h1) fun h =>
      Int.units_ne_iff_eq_neg.1 h ▸ hb h1
    exact (eq_or_ne r r₀).elim (fun h => h ▸ h2) fun h => Int.units_ne_iff_eq_neg.1 h ▸ hc h2
  constructor
  · refine fun h => (Relation.EqvGen.is_equivalence R).eqvGen_iff.1 (h.mono fun A B hAB => ?_)
    rcases hAB with h | h | h | ⟨a, b, c, o, σ, h⟩
    exacts [.rel _ _ (.inl h), .rel _ _ (.inr (.inl h)), .rel _ _ (hmove A B h),
      hP _ _ _ A B ⟨a, b, c, o, σ, rfl, h⟩]
  · refine fun h => h.mono fun A B hAB => ?_
    rcases hAB with h | h | h | ⟨a, b, c, o, σ, -, h⟩
    exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h)), .inr (.inr (.inr ⟨a, b, c, o, σ, h⟩))]

end GaussDiagramB
