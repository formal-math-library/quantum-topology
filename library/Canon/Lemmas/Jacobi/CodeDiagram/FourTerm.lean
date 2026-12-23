import Canon.Lemmas.Jacobi.CodeDiagram.Pairing

/-!
# The four-term relation among the diagrams of Gauss codes on several circles

The classes of the Jacobi diagrams of the four Gauss codes of a four-term relation among chord
diagrams on `n` circles add up to zero with the signs `+ - + -`
(`Jacobi.of_codeTangle_fourTerm`): the relation follows from two STU relations and one
antisymmetry relation.

The four diagrams are diagrams of one pairing of one set of legs, listed in four ways along the
circles. The legs are the places of the family of words without the moving foot, together with
one more leg, the moving foot (`none`); it stands just before or just after the place `x₁`, or
just before or just after the place `x₂`, where `x₁` and `x₂` are the two feet of a chord.
-/

noncomputable section

namespace Jacobi

open ChordDiagram TangleDiagram

/-! ### Diagrams of a pairing on several sites -/

section pairingFamily

variable {S L : Type} [Fintype L] [DecidableEq L] {τ : L → L} (hτ : Function.Involutive τ)
  (hτ' : ∀ x, τ x ≠ x)

/-- STU for two neighbouring legs `p`, `q` of a diagram of a pairing on several sites: the
diagram, minus the diagram with `p` and `q` exchanged, is the diagram with `p` and `q` merged. -/
theorem of_pairingFamily_sub (k : Type*) [CommRing k] (κ : S → SiteKind) {s₀ : S}
    (hκ : κ s₀ = SiteKind.interval ∨ κ s₀ = SiteKind.circle) (l₁ l₂ : List L) {p q : L}
    (hpq : p ≠ q) {ls ls' : S → List L} (hls : ls s₀ = l₁ ++ p :: q :: l₂)
    (hls' : ∀ s, ls' s = (ls s).map (Equiv.swap p q))
    (hnd : ∀ s, (ls s).Nodup) (hdj : ∀ s t, s ≠ t → (ls s).Disjoint (ls t))
    (hcov : ∀ x, ∃ s, x ∈ ls s) (hnd' : ∀ s, (ls' s).Nodup)
    (hdj' : ∀ s t, s ≠ t → (ls' s).Disjoint (ls' t)) (hcov' : ∀ x, ∃ s, x ∈ ls' s) :
    TangleSpace.of k κ (pairingFamily τ hτ hτ' ls hnd hdj hcov)
      - TangleSpace.of k κ (pairingFamily τ hτ hτ' ls' hnd' hdj' hcov')
      = TangleSpace.of k κ ((pairingFamily τ hτ hτ' ls hnd hdj hcov).fuse p q hpq) := by
  obtain rfl : ls' = fun s => (ls s).map (Equiv.swap p q) := funext hls'
  rw [TangleSpace.of_stu (k := k) (κ := κ) (pairingFamily τ hτ hτ' ls hnd hdj hcov) (s := s₀)
    (l₁ := l₁) (l₂ := l₂) (p := p) (q := q) hpq hκ hls]
  rfl

/-- The two diagrams with a trivalent vertex that arise from the four-term relation on several
sites: the moving leg `m` merged with the first end `x₁` of a chord, and merged with its second
end `x₂`, differ by the cyclic order at the vertex. The lists of legs `ls₁` (with `m` next to
`x₁`) and `ls₃` (with `m` next to `x₂`) are compared after `x₁`, respectively `x₂`, is removed:
the first is the second with `m` renamed `x₂` and `x₁` renamed `m`. -/
theorem pairingFamily_fuse_iso (κ : S → SiteKind) (ls₁ ls₃ : S → List L) (m x₁ x₂ : L)
    (hx : τ x₁ = x₂) (h₁ : m ≠ x₁) (h₃ : m ≠ x₂)
    (hnd₁ : ∀ s, (ls₁ s).Nodup) (hdj₁ : ∀ s t, s ≠ t → (ls₁ s).Disjoint (ls₁ t))
    (hcov₁ : ∀ x, ∃ s, x ∈ ls₁ s) (hnd₃ : ∀ s, (ls₃ s).Nodup)
    (hdj₃ : ∀ s t, s ≠ t → (ls₃ s).Disjoint (ls₃ t)) (hcov₃ : ∀ x, ∃ s, x ∈ ls₃ s)
    (hlegs : ∀ s, (ls₁ s).filter (· ≠ x₁)
      = ((ls₃ s).filter (· ≠ x₂)).map (Equiv.swap x₁ m * Equiv.swap m x₂ : Equiv.Perm L)) :
    Iso κ ((pairingFamily τ hτ hτ' ls₃ hnd₃ hdj₃ hcov₃).fuse m x₂ h₃)
      (((pairingFamily τ hτ hτ' ls₁ hnd₁ hdj₁ hcov₁).fuse m x₁ h₁).swapSlots none 0 1) := by
  have h12 : x₁ ≠ x₂ := fun e => hτ' x₁ (hx.trans e.symm)
  have hx' : τ x₂ = x₁ := by rw [← hx, hτ]
  set σ : Equiv.Perm L := Equiv.swap x₁ m * Equiv.swap m x₂ with hσ
  have hσ1 : σ x₁ = m := by
    rw [hσ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (Ne.symm h₁) h12,
      Equiv.swap_apply_left]
  have hσm : σ m = x₂ := by
    rw [hσ, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (Ne.symm h12) (Ne.symm h₃)]
  have hσ2 : σ x₂ = x₁ := by
    rw [hσ, Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_right]
  have hσo : ∀ l, l ≠ x₁ → l ≠ x₂ → l ≠ m → σ l = l := by
    intro l a b c
    rw [hσ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne c b,
      Equiv.swap_apply_of_ne_of_ne a c]
  let g : {l : L // l ≠ x₂} ≃ {l : L // l ≠ x₁} :=
    σ.subtypeEquiv fun a => by rw [← hσ2, σ.injective.ne_iff]
  -- the pairings of the two diagrams, as functions on the half-edges
  obtain ⟨P, hP⟩ : ∃ P : HalfEdge (Option (Fin 0)) {l : L // l ≠ x₁} →
      HalfEdge (Option (Fin 0)) {l : L // l ≠ x₁}, ∀ z, P z =
        ((pairingFamily τ hτ hτ' ls₁ hnd₁ hdj₁ hcov₁).fuse m x₁ h₁).graph.pair z :=
    ⟨_, fun _ => rfl⟩
  let sw : Equiv.Perm (HalfEdge (Option (Fin 0)) {l : L // l ≠ x₁}) :=
    Equiv.swap (Sum.inl (none, 0)) (Sum.inl (none, 1))
  have hE : ∀ w, (((pairingFamily τ hτ hτ' ls₁ hnd₁ hdj₁ hcov₁).fuse m x₁
      h₁).swapSlots none 0 1).graph.pair w = sw (P (sw w)) := fun w => congrArg sw (hP _).symm
  have hPemb : ∀ l : L, P (Diagram.fuseEquiv (V := Fin 0) m x₁ h₁ (Sum.inl (Sum.inr l)))
      = Diagram.fuseEquiv (V := Fin 0) m x₁ h₁ (Sum.inl (Sum.inr (τ l))) := fun l =>
    (hP _).trans (fuse_pair_emb (pairingFamily τ hτ hτ' ls₁ hnd₁ hdj₁ hcov₁) h₁ (Sum.inr l))
  have hP0 : P (Sum.inl (none, 0)) = Sum.inr ⟨m, h₁⟩ :=
    (hP _).trans (fuse_pair_none_zero (pairingFamily τ hτ hτ' ls₁ hnd₁ hdj₁ hcov₁) h₁)
  have hPleg : P (Sum.inr ⟨m, h₁⟩) = Sum.inl (none, 0) :=
    (hP _).trans (fuse_pair_leg (pairingFamily τ hτ hτ' ls₁ hnd₁ hdj₁ hcov₁) h₁)
  have hsw0 : sw (Sum.inl (none, 0)) = Sum.inl (none, 1) := Equiv.swap_apply_left _ _
  have hsw1 : sw (Sum.inl (none, 1)) = Sum.inl (none, 0) := Equiv.swap_apply_right _ _
  have hsw2 : sw (Sum.inl (none, 2)) = Sum.inl (none, 2) :=
    Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  have hswr : ∀ z, sw (Sum.inr z) = Sum.inr z := fun z =>
    Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  have hsw : ∀ z, sw (sw z) = z := fun z => Equiv.swap_apply_self _ _ z
  have hP1 : P (Sum.inl (none, 1)) = Sum.inr ⟨x₂, Ne.symm h12⟩ := by
    have h := hPemb x₁
    rwa [Diagram.fuseEquiv_inl_inr_right, hx,
      Diagram.fuseEquiv_inl_inr_of_ne _ _ _ (Ne.symm h12) (Ne.symm h₃)] at h
  -- the half-edges of the first diagram inside the second
  obtain ⟨Θ, hΘdef⟩ : ∃ Θ : L → HalfEdge (Option (Fin 0)) {l : L // l ≠ x₁}, ∀ l, Θ l =
      halfEdgeEquiv (Equiv.refl (Option (Fin 0))) g
        (Diagram.fuseEquiv (V := Fin 0) m x₂ h₃ (Sum.inl (Sum.inr l))) := ⟨_, fun _ => rfl⟩
  have hΘ : ∀ l : L, l ≠ x₁ → l ≠ x₂ →
      Θ l = sw (Diagram.fuseEquiv (V := Fin 0) m x₁ h₁ (Sum.inl (Sum.inr l))) := by
    intro l hl1 hl2
    rw [hΘdef]
    by_cases hlm : l = m
    · rw [hlm, Diagram.fuseEquiv_inl_inr_left, Diagram.fuseEquiv_inl_inr_left, hsw2]
      rfl
    · rw [Diagram.fuseEquiv_inl_inr_of_ne _ _ _ hl2 hlm,
        Diagram.fuseEquiv_inl_inr_of_ne _ _ _ hl1 hlm, hswr]
      exact congrArg Sum.inr (Subtype.ext (hσo l hl1 hl2 hlm))
  have hΘ2 : Θ x₂ = Sum.inl (none, 1) := by
    rw [hΘdef, Diagram.fuseEquiv_inl_inr_right]
    rfl
  have hΘ1 : Θ x₁ = Sum.inr ⟨m, h₁⟩ := by
    rw [hΘdef, Diagram.fuseEquiv_inl_inr_of_ne _ _ _ h12 (Ne.symm h₁)]
    exact congrArg Sum.inr (Subtype.ext hσ1)
  have key : ∀ l : L, sw (P (sw (Θ l))) = Θ (τ l) := by
    intro l
    by_cases hl2 : l = x₂
    · rw [hl2, hx', hΘ2, hΘ1, hsw1, hP0, hswr]
    · by_cases hl1 : l = x₁
      · rw [hl1, hx, hΘ2, hΘ1, hswr, hPleg, hsw0]
      · have ht1 : τ l ≠ x₁ := fun e => hl2 (by rw [← hτ l, e, hx])
        have ht2 : τ l ≠ x₂ := fun e => hl1 (by rw [← hτ l, e, hx'])
        rw [hΘ l hl1 hl2, hΘ (τ l) ht1 ht2, hsw, hPemb]
  refine Iso.of_fuse (κ := κ) (pairingFamily τ hτ hτ' ls₃ hnd₃ hdj₃ hcov₃) h₃
    (E := ((pairingFamily τ hτ hτ' ls₁ hnd₁ hdj₁ hcov₁).fuse m x₁ h₁).swapSlots none 0 1)
    (Equiv.refl (Option (Fin 0))) g ?_ ?_ ?_
  · rintro (⟨v, _⟩ | (l : L))
    · exact v.elim0
    · exact (hE _).trans (((congrArg (fun z => sw (P (sw z))) (hΘdef l).symm).trans (key l)).trans
        (hΘdef (τ l)))
  · refine (hE _).trans ?_
    change sw (P (sw (Sum.inl (none, 0)))) = Sum.inr (g ⟨m, h₃⟩)
    rw [hsw0, hP1, hswr]
    exact congrArg Sum.inr (Subtype.ext hσm.symm)
  · intro s
    refine SiteKind.SameLegs.of_eq _ ?_
    apply List.map_injective_iff.mpr Subtype.val_injective
    change ((ls₁ s).filterMap fun l =>
        if h : l ≠ x₁ then some (⟨l, h⟩ : {l : L // l ≠ x₁}) else none).map Subtype.val
      = (((ls₃ s).filterMap fun l =>
        if h : l ≠ x₂ then some (⟨l, h⟩ : {l : L // l ≠ x₂}) else none).map g).map Subtype.val
    have hg : (Subtype.val ∘ g : {l : L // l ≠ x₂} → L) = σ ∘ Subtype.val := rfl
    rw [List.map_map, hg, ← List.map_map, map_val_filterMap_ne, map_val_filterMap_ne]
    exact hlegs s

end pairingFamily


/-! ### Legs with the same name -/

section namePartner

variable {L : Type}

open Classical in
/-- The other leg with the same name as the leg `y`, for a naming `c` of the legs by letters: a
leg different from `y` with that name, and `y` itself when there is none. When every name is
carried by exactly two legs there is exactly one such leg. -/
def namePartner (c : L → ℕ) (y : L) : L :=
  if h : ∃ z, z ≠ y ∧ c z = c y then h.choose else y

variable [Fintype L] [DecidableEq L] {c : L → ℕ}

/-- When every name is carried by exactly two legs, the partner of a leg is the other leg with
its name. -/
theorem namePartner_spec (hc : ∀ y, (Finset.univ.filter fun z => c z = c y).card = 2) (y z : L) :
    namePartner c y = z ↔ z ≠ y ∧ c z = c y := by
  obtain ⟨u, v, huv, hfib⟩ := Finset.card_eq_two.mp (hc y)
  have hmem : ∀ t, c t = c y ↔ t = u ∨ t = v := by
    intro t
    have := congrArg (fun s => t ∈ s) hfib
    simpa using this
  have hp := (hmem y).mp rfl
  have hex : ∃ q, q ≠ y ∧ c q = c y := by
    rcases hp with rfl | rfl
    · exact ⟨v, Ne.symm huv, (hmem v).mpr (Or.inr rfl)⟩
    · exact ⟨u, huv, (hmem u).mpr (Or.inl rfl)⟩
  have hy : namePartner c y ≠ y ∧ c (namePartner c y) = c y := by
    unfold namePartner
    rw [dif_pos hex]
    exact hex.choose_spec
  constructor
  · rintro rfl
    exact hy
  · rintro ⟨hq, hq'⟩
    have h1 := (hmem z).mp hq'
    have h2 := (hmem _).mp hy.2
    rcases hp with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;>
      first
        | exact h2
        | exact absurd rfl hq
        | exact absurd h2 hy.1

/-- The partner of a leg is another leg. -/
theorem namePartner_ne (hc : ∀ y, (Finset.univ.filter fun z => c z = c y).card = 2) (y : L) :
    namePartner c y ≠ y :=
  ((namePartner_spec hc y _).mp rfl).1

/-- The partner of a leg has the same name. -/
theorem apply_namePartner (hc : ∀ y, (Finset.univ.filter fun z => c z = c y).card = 2) (y : L) :
    c (namePartner c y) = c y :=
  ((namePartner_spec hc y _).mp rfl).2

/-- The partner of the partner of a leg is the leg. -/
theorem namePartner_involutive (hc : ∀ y, (Finset.univ.filter fun z => c z = c y).card = 2) :
    Function.Involutive (namePartner c) := by
  intro y
  have h1 := (namePartner_spec hc y _).mp rfl
  exact (namePartner_spec hc _ y).mpr ⟨h1.1.symm, h1.2.symm⟩

end namePartner

/-! ### The places of a family of words and one moving leg -/

variable {n : ℕ}

section movingLegs

/-- Putting an element into a list after its first `l₁.length` elements. -/
private theorem insertIdx_length_append {α : Type*} (l₁ l₂ : List α) (a : α) :
    (l₁ ++ l₂).insertIdx l₁.length a = l₁ ++ a :: l₂ := by
  induction l₁ with
  | nil => simp
  | cons x s ih => simp [ih]

/-- The name of a leg, for a family of words `w` and one more leg, the moving leg `none`: the
moving leg carries the letter `b`, and the place `p` of the family carries its letter. -/
def movingLetter (w : Fin n → List ℕ) (b : ℕ) : Option (Σ c : Fin n, Fin (w c).length) → ℕ
  | none => b
  | some p => placeLetter w p

/-- The legs met along the circles when the moving leg `none` stands on the circle `c₀` just
before the place `j` of the word `w c₀`: on every other circle the places of its word, in
order. -/
def movingLegs (w : Fin n → List ℕ) (c₀ : Fin n) (j : ℕ) :
    Fin n → List (Option (Σ c : Fin n, Fin (w c).length)) :=
  Function.update (fun c => (codePlaces w c).map some) c₀
    (((codePlaces w c₀).map some).insertIdx j none)

/-- The names of the legs along the circles spell the family of words with the letter `b` put
into the word `w c₀` before the place `j`. -/
theorem map_movingLetter_movingLegs (w : Fin n → List ℕ) (c₀ : Fin n) (j b : ℕ) :
    (fun s => (movingLegs w c₀ j s).map (movingLetter w b)) = insertAt w c₀ j b := by
  funext s
  unfold movingLegs insertAt
  by_cases hs : s = c₀
  · subst hs
    rw [Function.update_self, Function.update_self, List.map_insertIdx, List.map_map]
    exact congrArg (fun l => l.insertIdx j b) (map_placeLetter_codePlaces w s)
  · rw [Function.update_of_ne hs, Function.update_of_ne hs, List.map_map]
    exact map_placeLetter_codePlaces w s

/-- A circle has as many places as its word has letters. -/
theorem length_map_some_codePlaces (w : Fin n → List ℕ) (c : Fin n) :
    ((codePlaces w c).map some).length = (w c).length := by
  simp [codePlaces]

/-- The legs on the circle `s`: the moving leg when `s` is its circle, and the places of the
word `w s`. -/
theorem mem_movingLegs {w : Fin n → List ℕ} {c₀ : Fin n} {j : ℕ} (hj : j ≤ (w c₀).length)
    {s : Fin n} {y : Option (Σ c : Fin n, Fin (w c).length)} :
    y ∈ movingLegs w c₀ j s ↔ (y = none ∧ s = c₀) ∨ ∃ p, p.1 = s ∧ y = some p := by
  unfold movingLegs
  by_cases hs : s = c₀
  · subst hs
    rw [Function.update_self,
      List.mem_insertIdx (le_of_le_of_eq hj (length_map_some_codePlaces w s).symm), List.mem_map]
    constructor
    · rintro (rfl | ⟨p, hp, rfl⟩)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨p, mem_codePlaces.mp hp, rfl⟩
    · rintro (⟨rfl, -⟩ | ⟨p, hp, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨p, mem_codePlaces.mpr hp, rfl⟩
  · rw [Function.update_of_ne hs, List.mem_map]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact Or.inr ⟨p, mem_codePlaces.mp hp, rfl⟩
    · rintro (⟨-, h⟩ | ⟨p, hp, rfl⟩)
      · exact absurd h hs
      · exact ⟨p, mem_codePlaces.mpr hp, rfl⟩

/-- No leg is met twice along a circle. -/
theorem movingLegs_nodup {w : Fin n → List ℕ} {c₀ : Fin n} {j : ℕ} (hj : j ≤ (w c₀).length)
    (s : Fin n) : (movingLegs w c₀ j s).Nodup := by
  have hbase : ∀ c, ((codePlaces w c).map some).Nodup := fun c =>
    (codePlaces_nodup w c).map (Option.some_injective _)
  unfold movingLegs
  by_cases hs : s = c₀
  · subst hs
    rw [Function.update_self]
    exact (List.perm_insertIdx none _
      (le_of_le_of_eq hj (length_map_some_codePlaces w s).symm)).nodup_iff.mpr
      (List.nodup_cons.mpr ⟨by simp, hbase s⟩)
  · rw [Function.update_of_ne hs]
    exact hbase s

/-- No leg lies on two circles. -/
theorem movingLegs_disjoint {w : Fin n → List ℕ} {c₀ : Fin n} {j : ℕ} (hj : j ≤ (w c₀).length)
    (s t : Fin n) (hst : s ≠ t) : (movingLegs w c₀ j s).Disjoint (movingLegs w c₀ j t) := by
  intro y hs ht
  rcases (mem_movingLegs hj).mp hs with ⟨rfl, rfl⟩ | ⟨p, rfl, rfl⟩ <;>
    rcases (mem_movingLegs hj).mp ht with ⟨h, rfl⟩ | ⟨q, rfl, h⟩
  · exact hst rfl
  · exact absurd h.symm (Option.some_ne_none q)
  · exact absurd h (Option.some_ne_none p)
  · exact hst (congrArg Sigma.fst (Option.some.inj h))

/-- Every leg lies on a circle. -/
theorem movingLegs_cover {w : Fin n → List ℕ} {c₀ : Fin n} {j : ℕ} (hj : j ≤ (w c₀).length)
    (y : Option (Σ c : Fin n, Fin (w c).length)) : ∃ s, y ∈ movingLegs w c₀ j s := by
  rcases y with _ | p
  · exact ⟨c₀, (mem_movingLegs hj).mpr (Or.inl ⟨rfl, rfl⟩)⟩
  · exact ⟨p.1, (mem_movingLegs hj).mpr (Or.inr ⟨p, rfl, rfl⟩)⟩

/-- The places of the circle `c₀`, cut at the place `i`, and the two lists of legs of the circle
`c₀` with the moving leg just before and just after that place. -/
theorem exists_movingLegs_eq (w : Fin n → List ℕ) (c₀ : Fin n) (i : ℕ) (hi : i < (w c₀).length) :
    ∃ l₁ l₂ : List (Option (Σ c : Fin n, Fin (w c).length)),
      (∀ y ∈ l₁, y ≠ none ∧ y ≠ some ⟨c₀, ⟨i, hi⟩⟩) ∧
      (∀ y ∈ l₂, y ≠ none ∧ y ≠ some ⟨c₀, ⟨i, hi⟩⟩) ∧
      (codePlaces w c₀).map some = l₁ ++ some ⟨c₀, ⟨i, hi⟩⟩ :: l₂ ∧
      movingLegs w c₀ i c₀ = l₁ ++ none :: some ⟨c₀, ⟨i, hi⟩⟩ :: l₂ ∧
      movingLegs w c₀ (i + 1) c₀ = l₁ ++ some ⟨c₀, ⟨i, hi⟩⟩ :: none :: l₂ := by
  have hi' : i < ((codePlaces w c₀).map some).length :=
    lt_of_lt_of_eq hi (length_map_some_codePlaces w c₀).symm
  have hget : ((codePlaces w c₀).map some)[i] = some ⟨c₀, ⟨i, hi⟩⟩ := by
    simp [codePlaces]
  have hbase : (codePlaces w c₀).map some
      = ((codePlaces w c₀).map some).take i
        ++ some ⟨c₀, ⟨i, hi⟩⟩ :: ((codePlaces w c₀).map some).drop (i + 1) := by
    rw [← hget, ← List.drop_eq_getElem_cons hi', List.take_append_drop]
  have hlen : (((codePlaces w c₀).map some).take i).length = i := by
    rw [List.length_take]
    omega
  obtain ⟨l₁, hl₁⟩ : ∃ l₁, l₁ = ((codePlaces w c₀).map some).take i := ⟨_, rfl⟩
  obtain ⟨l₂, hl₂⟩ : ∃ l₂, l₂ = ((codePlaces w c₀).map some).drop (i + 1) := ⟨_, rfl⟩
  rw [← hl₁, ← hl₂] at hbase
  rw [← hl₁] at hlen
  have hnd : (l₁ ++ some ⟨c₀, ⟨i, hi⟩⟩ :: l₂).Nodup :=
    hbase ▸ (codePlaces_nodup w c₀).map (Option.some_injective _)
  have hx : (some ⟨c₀, ⟨i, hi⟩⟩ : Option (Σ c : Fin n, Fin (w c).length)) ∉ l₁ ++ l₂ :=
    (List.nodup_cons.mp (List.nodup_middle.mp hnd)).1
  have hsome : ∀ y ∈ l₁ ++ l₂, y ≠ none := by
    intro y hy
    have hy' : y ∈ (codePlaces w c₀).map some := by
      rw [hbase]
      rcases List.mem_append.mp hy with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hy'
    exact Option.some_ne_none p
  refine ⟨l₁, l₂, fun y hy => ⟨hsome y (List.mem_append_left _ hy), fun e => hx ?_⟩,
    fun y hy => ⟨hsome y (List.mem_append_right _ hy), fun e => hx ?_⟩, hbase, ?_, ?_⟩
  · exact e ▸ List.mem_append_left _ hy
  · exact e ▸ List.mem_append_right _ hy
  · have h := insertIdx_length_append l₁ (some ⟨c₀, ⟨i, hi⟩⟩ :: l₂) none
    rw [hlen, ← hbase] at h
    unfold movingLegs
    rw [Function.update_self]
    exact h
  · have h := insertIdx_length_append (l₁ ++ [some ⟨c₀, ⟨i, hi⟩⟩]) l₂ none
    rw [List.length_append, List.length_singleton, hlen, List.append_assoc, List.append_assoc,
      List.singleton_append, List.singleton_append, ← hbase] at h
    unfold movingLegs
    rw [Function.update_self]
    exact h

/-- Moving the moving leg from just before a place to just after it exchanges the two legs in
every list. -/
theorem movingLegs_succ (w : Fin n → List ℕ) (c₀ : Fin n) (i : ℕ) (hi : i < (w c₀).length)
    (s : Fin n) :
    movingLegs w c₀ (i + 1) s
      = (movingLegs w c₀ i s).map (Equiv.swap none (some ⟨c₀, ⟨i, hi⟩⟩)) := by
  have hfix : ∀ y : Option (Σ c : Fin n, Fin (w c).length), y ≠ none → y ≠ some ⟨c₀, ⟨i, hi⟩⟩ →
      Equiv.swap none (some ⟨c₀, ⟨i, hi⟩⟩) y = y := fun y h1 h2 =>
    Equiv.swap_apply_of_ne_of_ne h1 h2
  by_cases hs : s = c₀
  · subst hs
    obtain ⟨l₁, l₂, h1, h2, -, hb, ha⟩ := exists_movingLegs_eq w s i hi
    rw [ha, hb, List.map_append, List.map_cons, List.map_cons, Equiv.swap_apply_left,
      Equiv.swap_apply_right, List.map_congr_left fun y hy => hfix y (h1 y hy).1 (h1 y hy).2,
      List.map_congr_left fun y hy => hfix y (h2 y hy).1 (h2 y hy).2, List.map_id', List.map_id']
  · unfold movingLegs
    rw [Function.update_of_ne hs, Function.update_of_ne hs]
    refine ((List.map_congr_left fun y hy => ?_).trans (List.map_id' _)).symm
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
    exact hfix _ (Option.some_ne_none p) fun e =>
      hs ((mem_codePlaces.mp hp).symm.trans (congrArg Sigma.fst (Option.some.inj e)))

/-- The legs along the circles with the moving leg just before the place `x`, once the leg `x`
is removed: the places of the words with `x` replaced by the moving leg. -/
theorem filter_movingLegs (w : Fin n → List ℕ) (c₀ : Fin n) (i : ℕ) (hi : i < (w c₀).length)
    (s : Fin n) :
    (movingLegs w c₀ i s).filter (· ≠ some ⟨c₀, ⟨i, hi⟩⟩)
      = ((codePlaces w s).map some).map
        fun y => if y = some ⟨c₀, ⟨i, hi⟩⟩ then none else y := by
  have hfix : ∀ l : List (Option (Σ c : Fin n, Fin (w c).length)),
      (∀ y ∈ l, y ≠ some ⟨c₀, ⟨i, hi⟩⟩) →
      l.map (fun y => if y = some ⟨c₀, ⟨i, hi⟩⟩ then none else y) = l := fun l hl =>
    (List.map_congr_left fun y hy => if_neg (hl y hy)).trans (List.map_id' l)
  by_cases hs : s = c₀
  · subst hs
    obtain ⟨l₁, l₂, h1, h2, hbase, hb, -⟩ := exists_movingLegs_eq w s i hi
    have e : l₁ ++ none :: some ⟨s, ⟨i, hi⟩⟩ :: l₂ = (l₁ ++ [none]) ++ some ⟨s, ⟨i, hi⟩⟩ :: l₂ := by
      simp
    rw [hb, hbase, e, filter_ne_append_cons, List.map_append, List.map_cons, if_pos rfl,
      hfix l₁ fun y hy => (h1 y hy).2, hfix l₂ fun y hy => (h2 y hy).2, List.append_assoc,
      List.singleton_append]
    · simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨fun h => (h1 _ h).2 rfl, Option.some_ne_none _⟩
    · exact fun h => (h2 _ h).2 rfl
  · have hne : ∀ y ∈ (codePlaces w s).map some, y ≠ some ⟨c₀, ⟨i, hi⟩⟩ := by
      intro y hy e
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
      exact hs ((mem_codePlaces.mp hp).symm.trans (congrArg Sigma.fst (Option.some.inj e)))
    unfold movingLegs
    rw [Function.update_of_ne hs, hfix _ hne]
    exact List.filter_eq_self.mpr fun y hy => by simpa using hne y hy

/-- The number of legs that carry a given letter: its number of occurrences in the family of
words, and one more for the letter of the moving leg. -/
theorem card_filter_movingLetter (w : Fin n → List ℕ) (b a : ℕ) :
    (Finset.univ.filter fun z : Option (Σ c : Fin n, Fin (w c).length) =>
      movingLetter w b z = a).card = (∑ c, (w c).count a) + if a = b then 1 else 0 := by
  rw [← card_filter_placeLetter, Finset.card_filter, Finset.card_filter, Fintype.sum_option,
    add_comm]
  congr 1
  exact if_congr eq_comm rfl rfl

/-- When the family of words with the letter `b` put in is a Gauss code, every name is carried by
exactly two legs. -/
theorem card_filter_movingLetter_eq_two {w : Fin n → List ℕ} {c₀ : Fin n} {j b : ℕ}
    (hj : j ≤ (w c₀).length) (h : IsCode (insertAt w c₀ j b))
    (y : Option (Σ c : Fin n, Fin (w c).length)) :
    (Finset.univ.filter fun z : Option (Σ c : Fin n, Fin (w c).length) =>
      movingLetter w b z = movingLetter w b y).card = 2 := by
  rw [card_filter_movingLetter, ← count_flat, ← count_flat_insertAt w c₀ hj]
  refine isCode_iff_flat.mp h _ ((mem_flat_insertAt w c₀ hj b _).mpr ?_)
  rcases y with _ | p
  · exact Or.inl rfl
  · exact Or.inr (mem_flat.mpr ⟨p.1, List.get_mem _ _⟩)

/-- The diagram of the Gauss code with the letter `b` put into the word `w c₀` before the place
`j` is the diagram of any pairing of the places and the moving leg that respects the names, with
the moving leg on the circle `c₀` before the place `j`. -/
theorem of_codeTangle_insertAt (k : Type*) [CommRing k] {w : Fin n → List ℕ} {b : ℕ}
    {τ : Option (Σ c : Fin n, Fin (w c).length) → Option (Σ c : Fin n, Fin (w c).length)}
    (hτ : Function.Involutive τ) (hτ' : ∀ y, τ y ≠ y)
    (hc : ∀ y, movingLetter w b (τ y) = movingLetter w b y) (c₀ : Fin n) {j : ℕ}
    (hj : j ≤ (w c₀).length) (h : IsCode (insertAt w c₀ j b)) (κ : Fin n → SiteKind) :
    TangleSpace.of k κ (codeTangle (insertAt w c₀ j b) h)
      = TangleSpace.of k κ (pairingFamily τ hτ hτ' (movingLegs w c₀ j) (movingLegs_nodup hj)
        (movingLegs_disjoint hj) (movingLegs_cover hj)) := by
  have hword := map_movingLetter_movingLegs w c₀ j b
  have h' : IsCode fun s => (movingLegs w c₀ j s).map (movingLetter w b) := by
    rw [hword]
    exact h
  rw [codeTangle_congr hword.symm h h']
  exact TangleSpace.of_iso (pairingFamily_iso_codeTangle hτ hτ' _ _ _ _ (movingLetter w b) hc h' κ)

end movingLegs

/-- The four-term relation among the classes of the diagrams of Gauss codes on `n` circles: it
follows from two STU relations and one antisymmetry relation. -/
theorem of_codeTangle_fourTerm (k : Type*) [CommRing k] (w : Fin n → List ℕ) (a b : ℕ)
    (c₁ c₂ : Fin n) (i₁ i₂ : ℕ)
    (h₁ : IsCode (insertAt w c₁ i₁ b)) (h₂ : IsCode (insertAfter w c₁ i₁ b))
    (h₃ : IsCode (insertAt w c₂ i₂ b)) (h₄ : IsCode (insertAfter w c₂ i₂ b))
    (ha₁ : (w c₁)[i₁]? = some a) (ha₂ : (w c₂)[i₂]? = some a) (hne : (c₁, i₁) ≠ (c₂, i₂)) :
    TangleSpace.of k (fun _ : Fin n => SiteKind.circle) (codeTangle _ h₁)
      - TangleSpace.of k _ (codeTangle _ h₂) + TangleSpace.of k _ (codeTangle _ h₃)
      - TangleSpace.of k _ (codeTangle _ h₄) = 0 := by
  obtain ⟨hi₁, hw₁⟩ := List.getElem?_eq_some_iff.mp ha₁
  obtain ⟨hi₂, hw₂⟩ := List.getElem?_eq_some_iff.mp ha₂
  have h12 : (⟨c₁, ⟨i₁, hi₁⟩⟩ : Σ c : Fin n, Fin (w c).length) ≠ ⟨c₂, ⟨i₂, hi₂⟩⟩ := by
    intro e
    obtain ⟨rfl, e'⟩ := Sigma.mk.inj_iff.mp e
    exact hne (by rw [Fin.mk.inj (eq_of_heq e')])
  -- the pairing of the legs: the places of `w` and the moving leg
  have hcard := card_filter_movingLetter_eq_two hi₁.le h₁
  have hτ := namePartner_involutive hcard
  have hτ' := namePartner_ne hcard
  have hc := apply_namePartner hcard
  have hx : namePartner (movingLetter w b) (some ⟨c₁, ⟨i₁, hi₁⟩⟩) = some ⟨c₂, ⟨i₂, hi₂⟩⟩ :=
    (namePartner_spec hcard _ _).mpr
      ⟨fun e => h12 (Option.some.inj e).symm, (hw₂ : (w c₂)[i₂] = a).trans hw₁.symm⟩
  have hm₁ : (none : Option (Σ c : Fin n, Fin (w c).length)) ≠ some ⟨c₁, ⟨i₁, hi₁⟩⟩ :=
    (Option.some_ne_none _).symm
  have hm₂ : (none : Option (Σ c : Fin n, Fin (w c).length)) ≠ some ⟨c₂, ⟨i₂, hi₂⟩⟩ :=
    (Option.some_ne_none _).symm
  -- the four diagrams as diagrams of this pairing
  have t₁ := of_codeTangle_insertAt k hτ hτ' hc c₁ hi₁.le h₁ (fun _ : Fin n => SiteKind.circle)
  have t₂ := of_codeTangle_insertAt k hτ hτ' hc c₁ (Nat.succ_le_of_lt hi₁) h₂
    (fun _ : Fin n => SiteKind.circle)
  have t₃ := of_codeTangle_insertAt k hτ hτ' hc c₂ hi₂.le h₃ (fun _ : Fin n => SiteKind.circle)
  have t₄ := of_codeTangle_insertAt k hτ hτ' hc c₂ (Nat.succ_le_of_lt hi₂) h₄
    (fun _ : Fin n => SiteKind.circle)
  -- two STU relations
  obtain ⟨l₁, l₂, -, -, -, hb₁, -⟩ := exists_movingLegs_eq w c₁ i₁ hi₁
  obtain ⟨l₃, l₄, -, -, -, hb₂, -⟩ := exists_movingLegs_eq w c₂ i₂ hi₂
  have s₁ := of_pairingFamily_sub hτ hτ' k (fun _ : Fin n => SiteKind.circle) (s₀ := c₁)
    (Or.inr rfl) l₁ l₂ hm₁ hb₁ (movingLegs_succ w c₁ i₁ hi₁) (movingLegs_nodup hi₁.le)
    (movingLegs_disjoint hi₁.le) (movingLegs_cover hi₁.le)
    (movingLegs_nodup (Nat.succ_le_of_lt hi₁)) (movingLegs_disjoint (Nat.succ_le_of_lt hi₁))
    (movingLegs_cover (Nat.succ_le_of_lt hi₁))
  have s₃ := of_pairingFamily_sub hτ hτ' k (fun _ : Fin n => SiteKind.circle) (s₀ := c₂)
    (Or.inr rfl) l₃ l₄ hm₂ hb₂ (movingLegs_succ w c₂ i₂ hi₂) (movingLegs_nodup hi₂.le)
    (movingLegs_disjoint hi₂.le) (movingLegs_cover hi₂.le)
    (movingLegs_nodup (Nat.succ_le_of_lt hi₂)) (movingLegs_disjoint (Nat.succ_le_of_lt hi₂))
    (movingLegs_cover (Nat.succ_le_of_lt hi₂))
  -- one antisymmetry relation
  have hlegs : ∀ s, (movingLegs w c₁ i₁ s).filter (· ≠ some ⟨c₁, ⟨i₁, hi₁⟩⟩)
      = ((movingLegs w c₂ i₂ s).filter (· ≠ some ⟨c₂, ⟨i₂, hi₂⟩⟩)).map
        (Equiv.swap (some ⟨c₁, ⟨i₁, hi₁⟩⟩) none * Equiv.swap none (some ⟨c₂, ⟨i₂, hi₂⟩⟩) :
          Equiv.Perm (Option (Σ c : Fin n, Fin (w c).length))) := by
    intro s
    rw [filter_movingLegs, filter_movingLegs, List.map_map, List.map_map, List.map_map]
    refine List.map_congr_left fun p _ => ?_
    change (if some p = some ⟨c₁, ⟨i₁, hi₁⟩⟩ then none else some p)
      = (Equiv.swap (some ⟨c₁, ⟨i₁, hi₁⟩⟩) none * Equiv.swap none (some ⟨c₂, ⟨i₂, hi₂⟩⟩) :
          Equiv.Perm (Option (Σ c : Fin n, Fin (w c).length)))
        (if some p = some ⟨c₂, ⟨i₂, hi₂⟩⟩ then none else some p)
    by_cases hp₂ : p = ⟨c₂, ⟨i₂, hi₂⟩⟩
    · subst hp₂
      rw [if_pos rfl, if_neg fun e => h12 (Option.some.inj e).symm,
        Equiv.Perm.mul_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne (fun e => h12 (Option.some.inj e).symm)
          (Option.some_ne_none _)]
    · have hp₂' : (some p : Option (Σ c : Fin n, Fin (w c).length)) ≠ some ⟨c₂, ⟨i₂, hi₂⟩⟩ :=
        fun e => hp₂ (Option.some.inj e)
      by_cases hp₁ : p = ⟨c₁, ⟨i₁, hi₁⟩⟩
      · subst hp₁
        rw [if_pos rfl, if_neg hp₂', Equiv.Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne (Option.some_ne_none _) hp₂', Equiv.swap_apply_left]
      · have hp₁' : (some p : Option (Σ c : Fin n, Fin (w c).length)) ≠ some ⟨c₁, ⟨i₁, hi₁⟩⟩ :=
          fun e => hp₁ (Option.some.inj e)
        rw [if_neg hp₁', if_neg hp₂', Equiv.Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne (Option.some_ne_none _) hp₂',
          Equiv.swap_apply_of_ne_of_ne hp₁' (Option.some_ne_none _)]
  have s := TangleSpace.of_iso (k := k)
    (pairingFamily_fuse_iso hτ hτ' (fun _ : Fin n => SiteKind.circle) (movingLegs w c₁ i₁)
      (movingLegs w c₂ i₂) none (some ⟨c₁, ⟨i₁, hi₁⟩⟩) (some ⟨c₂, ⟨i₂, hi₂⟩⟩) hx hm₁ hm₂
      (movingLegs_nodup hi₁.le) (movingLegs_disjoint hi₁.le) (movingLegs_cover hi₁.le)
      (movingLegs_nodup hi₂.le) (movingLegs_disjoint hi₂.le) (movingLegs_cover hi₂.le) hlegs)
  have s' := s.symm.trans (TangleSpace.of_swapSlots (k := k)
    (κ := fun _ : Fin n => SiteKind.circle)
    ((pairingFamily (namePartner (movingLetter w b)) hτ hτ' (movingLegs w c₁ i₁)
      (movingLegs_nodup hi₁.le) (movingLegs_disjoint hi₁.le) (movingLegs_cover hi₁.le)).fuse none
        (some ⟨c₁, ⟨i₁, hi₁⟩⟩) hm₁) none (i := 0) (j := 1) (by decide))
  rw [t₁, t₂, t₃, t₄, add_sub_assoc, s₁, s₃, s', add_neg_cancel]

end Jacobi

end
