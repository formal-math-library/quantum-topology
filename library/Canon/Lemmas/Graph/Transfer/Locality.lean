import Canon.Lemmas.Graph.Transfer.Operator

/-!
# Locality of the letters of a word

A word of letters over a row of sites (`Graph.Transfer.Letter`) that only names a few sites acts
on the partitions of the whole row as it acts on the partitions of those few sites. Precisely,
let `j : τ → σ` place the local sites `τ` among the sites `σ`, and let `ρ` be a partition of
`σ` that relates no two different local sites. A partition `lam` of the local sites is placed as
`Setoid.map lam j ⊔ ρ`, and `Graph.Transfer.placeOp j ρ` is the linear map that this gives on the
combinations of partitions. Then the operator of a local word, moved along `j`, commutes with
`placeOp j ρ`, as long as every site that the word detaches is alone in `ρ`
(`Graph.Transfer.wordOp_placeOp`).

The partitions that occur as states of a code have one block `G` and singletons elsewhere
(`Graph.Transfer.blockSetoid`). Such a partition is a placed local partition of the same kind,
the rest carrying the block of the other sites together with one local site `g` of the block
(`Graph.Transfer.blockSetoid_eq_map_sup`). The rest relates no two different local sites, and
every local site other than `g` is alone in it (`Graph.Transfer.eq_of_blockSetoid_insert`,
`Graph.Transfer.isAlone_blockSetoid_insert`), so the locality of words applies to every local
word that never detaches `g`.
-/

namespace Graph

namespace Transfer

open Finsupp

variable {σ τ ι K : Type*}

/-! ### Merging two blocks is a join with the relation of one pair -/

/-- The finest equivalence relation that relates `i` and `j`. -/
def pairSetoid (i j : σ) : Setoid σ where
  r a b := a = b ∨ (a = i ∧ b = j) ∨ (a = j ∧ b = i)
  iseqv := by
    refine ⟨fun a => Or.inl rfl, ?_, ?_⟩
    · rintro a b (h | h | h)
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr ⟨h.2, h.1⟩)
      · exact Or.inr (Or.inl ⟨h.2, h.1⟩)
    · rintro a b e (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (rfl | ⟨h1, rfl⟩ | ⟨h1, rfl⟩) <;> simp_all

/-- Merging the blocks of two sites is the join with the relation of the pair. -/
theorem merge_eq_sup_pairSetoid (P : Setoid σ) (i j : σ) : merge P i j = P ⊔ pairSetoid i j := by
  refine le_antisymm ?_ (sup_le (fun a b h => Or.inl h) ?_)
  · rintro a b (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact (le_sup_left : P ≤ P ⊔ pairSetoid i j) h
    · exact Setoid.trans' _ ((le_sup_left : P ≤ P ⊔ pairSetoid i j) h1)
        (Setoid.trans' _ ((le_sup_right : pairSetoid i j ≤ P ⊔ pairSetoid i j)
          (Or.inr (Or.inl ⟨rfl, rfl⟩))) ((le_sup_left : P ≤ P ⊔ pairSetoid i j) h2))
    · exact Setoid.trans' _ ((le_sup_left : P ≤ P ⊔ pairSetoid i j) h1)
        (Setoid.trans' _ ((le_sup_right : pairSetoid i j ≤ P ⊔ pairSetoid i j)
          (Or.inr (Or.inr ⟨rfl, rfl⟩))) ((le_sup_left : P ≤ P ⊔ pairSetoid i j) h2))
  · rintro a b (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl (P.refl' _)
    · exact Or.inr (Or.inl ⟨P.refl' _, P.refl' _⟩)
    · exact Or.inr (Or.inr ⟨P.refl' _, P.refl' _⟩)

/-! ### Detaching a site commutes with a join that does not touch it -/

/-- Detaching a site is monotone in the partition. -/
theorem detach_mono {P Q : Setoid σ} (h : P ≤ Q) (i : σ) : detach P i ≤ detach Q i := by
  rintro a b (rfl | ⟨h1, h2, h3⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨h1, h2, h h3⟩

/-- Two sites related in the join of `P` with a partition `ρ` in which `i` is alone: if both
differ from `i` they are related in the join of `detach P i` with `ρ`, and if one of them is `i`
the other is so related to a site of the block of `i` in `P`. -/
private theorem sup_apply_aux {P ρ : Setoid σ} {i : σ} (hi : IsAlone ρ i) {x y : σ}
    (h : (P ⊔ ρ) x y) :
    (x ≠ i → y ≠ i → (detach P i ⊔ ρ) x y) ∧
      (x = i → y ≠ i → ∃ u, u ≠ i ∧ P i u ∧ (detach P i ⊔ ρ) u y) ∧
      (x ≠ i → y = i → ∃ u, u ≠ i ∧ P i u ∧ (detach P i ⊔ ρ) x u) := by
  rw [Setoid.sup_def] at h
  have h' : Relation.EqvGen (fun x y => P x y ∨ ρ x y) x y := h
  clear h
  have hl : detach P i ≤ detach P i ⊔ ρ := le_sup_left
  have hr : ρ ≤ detach P i ⊔ ρ := le_sup_right
  induction h' with
  | rel x y hxy =>
    rcases hxy with hxy | hxy
    · refine ⟨fun hx hy => hl (Or.inr ⟨hx, hy, hxy⟩), fun hx hy => ?_, fun hx hy => ?_⟩
      · subst hx
        exact ⟨y, hy, hxy, Setoid.refl' _ _⟩
      · subst hy
        exact ⟨x, hx, P.symm' hxy, Setoid.refl' _ _⟩
    · refine ⟨fun _ _ => hr hxy, fun hx hy => ?_, fun hx hy => ?_⟩
      · subst hx
        exact absurd (hi _ (ρ.symm' hxy)) hy
      · subst hy
        exact absurd (hi _ hxy) hx
  | refl x =>
    exact ⟨fun _ _ => Setoid.refl' _ _, fun hx hy => absurd hx hy, fun hx hy => absurd hy hx⟩
  | symm x y _ ih =>
    refine ⟨fun hy hx => Setoid.symm' _ (ih.1 hx hy), fun hy hx => ?_, fun hy hx => ?_⟩
    · obtain ⟨u, hu, hiu, hxu⟩ := ih.2.2 hx hy
      exact ⟨u, hu, hiu, Setoid.symm' _ hxu⟩
    · obtain ⟨u, hu, hiu, huy⟩ := ih.2.1 hx hy
      exact ⟨u, hu, hiu, Setoid.symm' _ huy⟩
  | trans x y z _ _ ih1 ih2 =>
    by_cases hy : y = i
    · refine ⟨fun hx hz => ?_, fun _ hz => ih2.2.1 hy hz, fun hx _ => ih1.2.2 hx hy⟩
      obtain ⟨u, hu, hiu, hxu⟩ := ih1.2.2 hx hy
      obtain ⟨u', hu', hiu', hu'z⟩ := ih2.2.1 hy hz
      exact Setoid.trans' _ hxu (Setoid.trans' _
        (hl (Or.inr ⟨hu, hu', P.trans' (P.symm' hiu) hiu'⟩)) hu'z)
    · refine ⟨fun hx hz => Setoid.trans' _ (ih1.1 hx hy) (ih2.1 hy hz), fun hx hz => ?_,
        fun hx hz => ?_⟩
      · obtain ⟨u, hu, hiu, huy⟩ := ih1.2.1 hx hy
        exact ⟨u, hu, hiu, Setoid.trans' _ huy (ih2.1 hy hz)⟩
      · obtain ⟨u, hu, hiu, hyu⟩ := ih2.2.2 hy hz
        exact ⟨u, hu, hiu, Setoid.trans' _ (ih1.1 hx hy) hyu⟩

/-- Detaching a site commutes with the join with a partition in which the site is alone. -/
theorem detach_sup {P ρ : Setoid σ} {i : σ} (hi : IsAlone ρ i) :
    detach (P ⊔ ρ) i = detach P i ⊔ ρ := by
  refine le_antisymm ?_ (sup_le (detach_mono le_sup_left i) ?_)
  · rintro x y (rfl | ⟨hx, hy, hxy⟩)
    · exact Setoid.refl' _ _
    · exact (sup_apply_aux hi hxy).1 hx hy
  · intro x y hxy
    by_cases h : x = y
    · exact Or.inl h
    · refine Or.inr ⟨fun hx => h ?_, fun hy => h ?_, (le_sup_right : ρ ≤ P ⊔ ρ) hxy⟩
      · subst hx
        exact (hi _ (ρ.symm' hxy)).symm
      · subst hy
        exact hi _ hxy

/-- A site is alone in the join with a partition in which it is alone exactly when it is alone
in the other partition. -/
theorem isAlone_sup_iff {P ρ : Setoid σ} {i : σ} (hi : IsAlone ρ i) :
    IsAlone (P ⊔ ρ) i ↔ IsAlone P i := by
  constructor
  · exact fun h a ha => h a ((le_sup_left : P ≤ P ⊔ ρ) ha)
  · intro h a ha
    by_contra hai
    obtain ⟨u, hu, hiu, -⟩ := (sup_apply_aux hi ha).2.2 hai rfl
    exact hu (h u (P.symm' hiu))

/-! ### A partition of a few sites placed among the other sites -/

section Place

variable {j : τ → σ}

/-- The placed partition lies under a partition exactly when the local partition lies under the
induced one. -/
theorem _root_.Setoid.map_le_iff_le_comap {lam : Setoid τ} {P : Setoid σ} :
    Setoid.map lam j ≤ P ↔ lam ≤ Setoid.comap j P := by
  constructor
  · exact fun h => le_trans Setoid.le_comap_map fun _ _ hab => h hab
  · intro h
    refine Setoid.eqvGen_le ?_
    rintro _ _ ⟨a, b, hab, rfl, rfl⟩
    exact h hab

/-- Placing commutes with joins. -/
theorem _root_.Setoid.map_sup (lam mu : Setoid τ) (j : τ → σ) :
    Setoid.map (lam ⊔ mu) j = Setoid.map lam j ⊔ Setoid.map mu j := by
  refine le_antisymm (Setoid.map_le_iff_le_comap.2 (sup_le ?_ ?_)) (sup_le ?_ ?_)
  · exact Setoid.map_le_iff_le_comap.1 le_sup_left
  · exact Setoid.map_le_iff_le_comap.1 le_sup_right
  · exact Setoid.map_le_iff_le_comap.2
      (le_trans le_sup_left (Setoid.map_le_iff_le_comap.1 le_rfl))
  · exact Setoid.map_le_iff_le_comap.2
      (le_trans le_sup_right (Setoid.map_le_iff_le_comap.1 le_rfl))

/-- The relation of a pair, placed, is the relation of the placed pair. -/
theorem map_pairSetoid (l l' : τ) (j : τ → σ) :
    Setoid.map (pairSetoid l l') j = pairSetoid (j l) (j l') := by
  refine le_antisymm (Setoid.map_le_iff_le_comap.2 ?_) ?_
  · rintro a b (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · rintro x y (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Setoid.refl' _ _
    · exact Relation.EqvGen.rel _ _ ⟨l, l', Or.inr (Or.inl ⟨rfl, rfl⟩), rfl, rfl⟩
    · exact Relation.EqvGen.rel _ _ ⟨l', l, Or.inr (Or.inr ⟨rfl, rfl⟩), rfl, rfl⟩

/-- Merging two local sites, seen among the other sites. -/
theorem merge_map_sup (lam : Setoid τ) (l l' : τ) (j : τ → σ) (ρ : Setoid σ) :
    merge (Setoid.map lam j ⊔ ρ) (j l) (j l') = Setoid.map (merge lam l l') j ⊔ ρ := by
  rw [merge_eq_sup_pairSetoid, merge_eq_sup_pairSetoid, Setoid.map_sup, map_pairSetoid,
    sup_right_comm]

/-- Two sites are related by a partition placed along an injective map when they are equal or
are the places of two related local sites. -/
theorem _root_.Setoid.map_apply_of_injective (hj : Function.Injective j) {lam : Setoid τ}
    {x y : σ} :
    Setoid.map lam j x y ↔ x = y ∨ ∃ l l', lam l l' ∧ j l = x ∧ j l' = y := by
  rw [Setoid.coe_map_of_ker_le lam j (Setoid.ker_eq_bot_iff.2 hj ▸ bot_le)]
  constructor
  · rintro (h | h)
    · exact Or.inr h
    · exact Or.inl h
  · rintro (h | h)
    · exact Or.inr h
    · exact Or.inl h

/-- A placed partition, joined with a partition that relates no two different local sites,
induces the local partition on the local sites. -/
theorem _root_.Setoid.comap_map_sup {lam : Setoid τ} {ρ : Setoid σ}
    (hρ : ∀ l l', ρ (j l) (j l') → l = l') :
    Setoid.comap j (Setoid.map lam j ⊔ ρ) = lam := by
  refine le_antisymm ?_ (le_trans Setoid.le_comap_map fun _ _ h => (le_sup_left :
    Setoid.map lam j ≤ Setoid.map lam j ⊔ ρ) h)
  -- the relation `x ρ y`, or `x ρ j l`, `l lam l'`, `j l' ρ y`
  let T : Setoid σ :=
    { r := fun x y => ρ x y ∨ ∃ l l', lam l l' ∧ ρ x (j l) ∧ ρ (j l') y
      iseqv := by
        refine ⟨fun x => Or.inl (ρ.refl' x), ?_, ?_⟩
        · rintro x y (h | ⟨l, l', h1, h2, h3⟩)
          · exact Or.inl (ρ.symm' h)
          · exact Or.inr ⟨l', l, lam.symm' h1, ρ.symm' h3, ρ.symm' h2⟩
        · rintro x y z (h | ⟨l, l', h1, h2, h3⟩) (k | ⟨m, m', k1, k2, k3⟩)
          · exact Or.inl (ρ.trans' h k)
          · exact Or.inr ⟨m, m', k1, ρ.trans' h k2, k3⟩
          · exact Or.inr ⟨l, l', h1, h2, ρ.trans' h3 k⟩
          · have : l' = m := hρ _ _ (ρ.trans' h3 k2)
            subst this
            exact Or.inr ⟨l, m', lam.trans' h1 k1, h2, k3⟩ }
  have h1 : Setoid.map lam j ⊔ ρ ≤ T := by
    refine sup_le (Setoid.map_le_iff_le_comap.2 ?_) fun x y h => Or.inl h
    intro l l' h
    exact Or.inr ⟨l, l', h, ρ.refl' _, ρ.refl' _⟩
  intro a b hab
  rcases h1 hab with h | ⟨l, l', h, h2, h3⟩
  · rw [hρ _ _ h]
  · rw [hρ _ _ h2, ← hρ _ _ h3]
    exact h

/-- Detaching a local site, seen in the placed partition. -/
theorem detach_map (hj : Function.Injective j) (lam : Setoid τ) (a : τ) :
    detach (Setoid.map lam j) (j a) = Setoid.map (detach lam a) j := by
  ext x y
  rw [detach_apply, Setoid.map_apply_of_injective hj, Setoid.map_apply_of_injective hj]
  constructor
  · rintro (h | ⟨hx, hy, h | ⟨l, l', h, rfl, rfl⟩⟩)
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inr ⟨l, l', Or.inr ⟨fun h => hx (h ▸ rfl), fun h => hy (h ▸ rfl), h⟩, rfl, rfl⟩
  · rintro (h | ⟨l, l', rfl | ⟨hl, hl', h⟩, rfl, rfl⟩)
    · exact Or.inl h
    · exact Or.inl rfl
    · exact Or.inr ⟨fun h => hl (hj h), fun h => hl' (hj h), Or.inr ⟨l, l', h, rfl, rfl⟩⟩

/-- Detaching a local site, seen among the other sites. -/
theorem detach_map_sup (hj : Function.Injective j) {a : τ} {ρ : Setoid σ}
    (ha : IsAlone ρ (j a)) (lam : Setoid τ) :
    detach (Setoid.map lam j ⊔ ρ) (j a) = Setoid.map (detach lam a) j ⊔ ρ := by
  rw [detach_sup ha, detach_map hj]

/-- Whether a local site is alone, seen among the other sites. -/
theorem isAlone_map_sup_iff (hj : Function.Injective j) {a : τ} {ρ : Setoid σ}
    (ha : IsAlone ρ (j a)) (lam : Setoid τ) :
    IsAlone (Setoid.map lam j ⊔ ρ) (j a) ↔ IsAlone lam a := by
  refine (isAlone_sup_iff ha).trans ⟨fun h l hl => ?_, fun h x hx => ?_⟩
  · exact hj (h (j l) ((Setoid.map_apply_of_injective hj).2 (Or.inr ⟨l, a, hl, rfl, rfl⟩)))
  · rcases (Setoid.map_apply_of_injective hj).1 hx with h' | ⟨l, l', hl, rfl, hl'⟩
    · exact h'
    · rw [hj hl'] at hl
      rw [h l hl]

end Place

/-! ### Partitions with one block -/

/-- The partition whose only block with more than one site is `G`. -/
def blockSetoid (G : Set σ) : Setoid σ where
  r s t := s = t ∨ (s ∈ G ∧ t ∈ G)
  iseqv := by
    refine ⟨fun s => Or.inl rfl, ?_, ?_⟩
    · rintro s t (h | ⟨h1, h2⟩)
      · exact Or.inl h.symm
      · exact Or.inr ⟨h2, h1⟩
    · rintro s t u (rfl | ⟨h1, h2⟩) (rfl | ⟨k1, k2⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨k1, k2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inr ⟨h1, k2⟩

/-- Two sites are related by the partition with the block `G` when they are equal or both lie
in `G`. -/
theorem blockSetoid_apply (G : Set σ) (s t : σ) :
    blockSetoid G s t ↔ s = t ∨ (s ∈ G ∧ t ∈ G) :=
  Iff.rfl

section Block

variable {j : τ → σ} {G : Set σ} {g : τ}

/-- A partition with one block is the local partition with one block, placed among the other
sites, which carry the block of the other sites together with one local site `g` of the
block. -/
theorem blockSetoid_eq_map_sup (hj : Function.Injective j) (hg : j g ∈ G) :
    blockSetoid G =
      Setoid.map (blockSetoid (j ⁻¹' G)) j ⊔ blockSetoid (insert (j g) (G \ Set.range j)) := by
  refine le_antisymm ?_ (sup_le (Setoid.map_le_iff_le_comap.2 ?_) ?_)
  · -- every site of `G` is related to `j g` on the right
    have key : ∀ s ∈ G, (Setoid.map (blockSetoid (j ⁻¹' G)) j ⊔
        blockSetoid (insert (j g) (G \ Set.range j))) s (j g) := by
      intro s hs
      by_cases hr : s ∈ Set.range j
      · obtain ⟨l, rfl⟩ := hr
        exact (le_sup_left : Setoid.map (blockSetoid (j ⁻¹' G)) j ≤ _)
          ((Setoid.map_apply_of_injective hj).2 (Or.inr ⟨l, g, Or.inr ⟨hs, hg⟩, rfl, rfl⟩))
      · exact (le_sup_right : blockSetoid (insert (j g) (G \ Set.range j)) ≤ _)
          (Or.inr ⟨Set.mem_insert_of_mem _ ⟨hs, hr⟩, Set.mem_insert _ _⟩)
    rintro s t (rfl | ⟨hs, ht⟩)
    · exact Setoid.refl' _ _
    · exact Setoid.trans' _ (key s hs) (Setoid.symm' _ (key t ht))
  · rintro l l' (rfl | ⟨h1, h2⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨h1, h2⟩
  · rintro s t (rfl | ⟨h1, h2⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨?_, ?_⟩
      · rcases h1 with rfl | h1
        · exact hg
        · exact h1.1
      · rcases h2 with rfl | h2
        · exact hg
        · exact h2.1

/-- The rest partition of `blockSetoid_eq_map_sup` relates no two different local sites. -/
theorem eq_of_blockSetoid_insert (hj : Function.Injective j) {l l' : τ}
    (h : blockSetoid (insert (j g) (G \ Set.range j)) (j l) (j l')) : l = l' := by
  rcases h with h | ⟨h1, h2⟩
  · exact hj h
  · have h1' : j l = j g := by
      rcases h1 with h1 | h1
      · exact h1
      · exact absurd ⟨l, rfl⟩ h1.2
    have h2' : j l' = j g := by
      rcases h2 with h2 | h2
      · exact h2
      · exact absurd ⟨l', rfl⟩ h2.2
    exact hj (h1'.trans h2'.symm)

/-- In the rest partition of `blockSetoid_eq_map_sup` every local site other than `g` is
alone. -/
theorem isAlone_blockSetoid_insert (hj : Function.Injective j) {a : τ} (ha : a ≠ g) :
    IsAlone (blockSetoid (insert (j g) (G \ Set.range j))) (j a) := by
  rintro s (h | ⟨-, h2⟩)
  · exact h
  · rcases h2 with h2 | h2
    · exact absurd (hj h2) ha
    · exact absurd ⟨a, rfl⟩ h2.2

end Block

/-! ### The operators of a local word -/

/-- A letter moved along a map of the sites. -/
def Letter.map (f : τ → σ) : Letter τ ι → Letter σ ι
  | .edge i j x => .edge (f i) (f j) x
  | .lift i x => .lift (f i) x
  | .cut i => .cut (f i)

/-- The sites that a letter detaches. -/
def Letter.cuts : Letter σ ι → List σ
  | .edge _ _ _ => []
  | .lift i _ => [i]
  | .cut i => [i]

section Operators

variable [CommSemiring K]

/-- A combination of partitions of a few sites placed among the other sites, which carry the
partition `ρ`: a partition `lam` goes to `Setoid.map lam j ⊔ ρ`. -/
noncomputable def placeOp (j : τ → σ) (ρ : Setoid σ) : (Setoid τ →₀ K) →ₗ[K] (Setoid σ →₀ K) :=
  Finsupp.lmapDomain K K fun lam => Setoid.map lam j ⊔ ρ

/-- A placed partition. -/
theorem placeOp_single (j : τ → σ) (ρ : Setoid σ) (lam : Setoid τ) (x : K) :
    placeOp j ρ (single lam x) = single (Setoid.map lam j ⊔ ρ) x := by
  simp [placeOp]

variable {j : τ → σ} {ρ : Setoid σ}

/-- **Locality of the join.** The join of two placed local sites acts on a placed combination as
the join of the two local sites. -/
theorem joinOp_placeOp (d : K) (hρ : ∀ l l', ρ (j l) (j l') → l = l') (l l' : τ)
    (ψ : Setoid τ →₀ K) :
    joinOp d (j l) (j l') (placeOp j ρ ψ) = placeOp j ρ (joinOp d l l' ψ) := by
  classical
  induction ψ using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single lam x =>
    rw [placeOp_single, joinOp_single, joinOp_single, map_smul, placeOp_single, merge_map_sup]
    have h : (Setoid.map lam j ⊔ ρ) (j l) (j l') ↔ lam l l' := by
      rw [← Setoid.comap_rel j, Setoid.comap_map_sup hρ]
    simp only [h]

/-- **Locality of the detachment.** The detachment of a placed local site that is alone in `ρ`
acts on a placed combination as the detachment of the local site. -/
theorem detachOp_placeOp (c : K) (hj : Function.Injective j) {a : τ} (ha : IsAlone ρ (j a))
    (ψ : Setoid τ →₀ K) :
    detachOp c (j a) (placeOp j ρ ψ) = placeOp j ρ (detachOp c a ψ) := by
  classical
  induction ψ using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single lam x =>
    rw [placeOp_single, detachOp_single, detachOp_single, map_smul, placeOp_single,
      detach_map_sup hj ha]
    simp only [isAlone_map_sup_iff hj ha]

/-- **Locality of a letter.** -/
theorem letterOp_placeOp (c d : K) (wt : ι → K × K) (hj : Function.Injective j)
    (hρ : ∀ l l', ρ (j l) (j l') → l = l') {a : Letter τ ι}
    (ha : ∀ i ∈ a.cuts, IsAlone ρ (j i)) (ψ : Setoid τ →₀ K) :
    letterOp c d wt (a.map j) (placeOp j ρ ψ) = placeOp j ρ (letterOp c d wt a ψ) := by
  cases a with
  | edge i i' x =>
    simp only [Letter.map, letterOp, LinearMap.add_apply, LinearMap.id_apply,
      LinearMap.smul_apply, map_add, map_smul, joinOp_placeOp d hρ]
  | lift i x =>
    simp only [Letter.map, letterOp, LinearMap.add_apply, LinearMap.id_apply,
      LinearMap.smul_apply, map_add, map_smul,
      detachOp_placeOp c hj (ha i (by simp [Letter.cuts]))]
  | cut i =>
    simp only [Letter.map, letterOp, detachOp_placeOp c hj (ha i (by simp [Letter.cuts]))]

/-- **Locality of a word.** A word in the letters of the placed local sites acts on a placed
combination of local partitions as the local word, whatever partition `ρ` the other sites
carry, as long as `ρ` relates no two different local sites and every site that the word
detaches is alone in `ρ`. -/
theorem wordOp_placeOp (c d : K) (wt : ι → K × K) (hj : Function.Injective j)
    (hρ : ∀ l l', ρ (j l) (j l') → l = l') {w : List (Letter τ ι)}
    (hw : ∀ a ∈ w, ∀ i ∈ a.cuts, IsAlone ρ (j i)) (ψ : Setoid τ →₀ K) :
    wordOp c d wt (w.map (Letter.map j)) (placeOp j ρ ψ) = placeOp j ρ (wordOp c d wt w ψ) := by
  induction w generalizing ψ with
  | nil => rfl
  | cons a w ih =>
    rw [List.map_cons, wordOp, wordOp, LinearMap.comp_apply, LinearMap.comp_apply,
      letterOp_placeOp c d wt hj hρ (hw a List.mem_cons_self),
      ih fun a' ha' => hw a' (List.mem_cons_of_mem _ ha')]

end Operators

end Transfer

end Graph
