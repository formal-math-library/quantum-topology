import Canon.Lemmas.Graph.Transfer.Operator

/-!
# The dual word on the gaps of a row of sites

A word of letters over a row of sites `0, …, m` that joins neighbouring sites and puts new
vertices over inner sites has a dual word over the row of the gaps `0, …, m - 1` between the
sites: an edge between the sites `p` and `p + 1` becomes a new vertex over the gap `p`, and a
new vertex over the site `p` becomes an edge between the gaps `p - 1` and `p`. On the partitions
the two words correspond through the complement of a noncrossing partition: two gaps lie in
one block of the dual partition when no block of the partition has a site between them and a
site that is not between them.

With the parameters `(c, d) = (0, 1)` for the word (a block that is left behind by all its sites
counts `0`: the sets of edges that keep the graph connected) and `(1, 0)` for the dual word (an
edge inside a block counts `0`: the forests), and the two weights of every label exchanged, the
operator of the word is carried to the operator of the dual word.

## Main definitions

* `Graph.Transfer.IsNoncrossing`: a partition of a row of sites without two crossing blocks.
* `Graph.Transfer.gapSetoid`: the dual partition of the gaps.
* `Graph.Transfer.Letter.dual`, `Graph.Transfer.Letter.IsInner`: the dual letter, and the
  letters that have one.

## Main statements

* `Graph.Transfer.gapSetoid_merge`, `Graph.Transfer.gapSetoid_detach`,
  `Graph.Transfer.isAlone_iff_gapSetoid`: joining two neighbouring sites detaches their gap,
  detaching an inner site joins its two gaps, and a site is alone when its two gaps are joined.
* `Graph.Transfer.mapDomain_gapSetoid_wordOp`: the operator of a word at `(0, 1)` and the
  operator of its dual word at `(1, 0)`.
* `Graph.Transfer.wordValue_dual_bot`: if a word at `(0, 1)` sends the partition with one block
  to a multiple of itself, that multiple is the value of the dual word at `(1, 0)` on the
  partition into single gaps.
-/

namespace Graph

namespace Transfer

open Finsupp

variable {m n : ℕ} {ι K : Type*}

/-- A partition of a row of sites is noncrossing: when `a < b < c < d`, the sites `a` and `c`
lie in one block and the sites `b` and `d` lie in one block, all four lie in one block. -/
def IsNoncrossing (P : Setoid (Fin n)) : Prop :=
  ∀ a b c d : Fin n, a < b → b < c → c < d → P a c → P b d → P a b

/-- The partition of the gaps of a row that is dual to a partition of the sites `0, …, m`; the
gap `g` lies between the sites `g` and `g + 1`. Two gaps lie in one block when no block of the
partition of the sites has a site between the two gaps and a site that is not between them:
two sites of one block lie on the same side of the pair of gaps. -/
def gapSetoid (P : Setoid (Fin (m + 1))) : Setoid (Fin m) where
  r g h := ∀ a b : Fin (m + 1), P a b →
    (((g : ℕ) < a ↔ (h : ℕ) < a) ↔ ((g : ℕ) < b ↔ (h : ℕ) < b))
  iseqv := by
    refine ⟨fun g a b _ => by simp, fun {g h} H a b hab => ?_, fun {g h k} H1 H2 a b hab => ?_⟩
    · have := H a b hab
      tauto
    · have := H1 a b hab
      have := H2 a b hab
      tauto

/-- Two gaps lie in one block of the dual partition when two sites of one block always lie on
the same side of the pair of gaps. -/
theorem gapSetoid_apply (P : Setoid (Fin (m + 1))) (g h : Fin m) :
    gapSetoid P g h ↔ ∀ a b : Fin (m + 1), P a b →
      (((g : ℕ) < a ↔ (h : ℕ) < a) ↔ ((g : ℕ) < b ↔ (h : ℕ) < b)) :=
  Iff.rfl

/-- The partition with one block is noncrossing. -/
theorem isNoncrossing_top : IsNoncrossing (⊤ : Setoid (Fin n)) :=
  fun _ _ _ _ _ _ _ _ _ => trivial

/-- A noncrossing partition stays noncrossing when a site is taken out of its block. -/
theorem IsNoncrossing.detach {P : Setoid (Fin n)} (h : IsNoncrossing P) (i : Fin n) :
    IsNoncrossing (detach P i) := by
  intro a b c d hab hbc hcd hac hbd
  rw [detach_apply] at hac hbd ⊢
  rcases hac with rfl | ⟨ha, hc, hac⟩
  · exact absurd (hab.trans hbc) (lt_irrefl _)
  rcases hbd with rfl | ⟨hb, hd, hbd⟩
  · exact absurd (hbc.trans hcd) (lt_irrefl _)
  exact Or.inr ⟨ha, hb, h a b c d hab hbc hcd hac hbd⟩

/-- A noncrossing partition stays noncrossing when the blocks of two neighbouring sites are
merged. -/
theorem IsNoncrossing.merge {P : Setoid (Fin n)} (h : IsNoncrossing P) {i j : Fin n}
    (hij : (i : ℕ) + 1 = j) : IsNoncrossing (merge P i j) := by
  intro a b c d hab hbc hcd hac hbd
  rw [merge_apply] at hac hbd ⊢
  have hs : ∀ {x y}, P x y → P y x := fun h => P.symm h
  have ht : ∀ {x y z}, P x y → P y z → P x z := fun h h' => P.trans h h'
  grind [IsNoncrossing]

/-- The dual of the partition with one block is the partition into single gaps. -/
theorem gapSetoid_top : gapSetoid (⊤ : Setoid (Fin (m + 1))) = ⊥ := by
  ext g h
  rw [gapSetoid_apply, Setoid.bot_def]
  constructor
  · intro H
    have h1 := H 0 ⟨g + 1, by omega⟩ trivial
    have h2 := H 0 ⟨h + 1, by omega⟩ trivial
    simp only [Fin.val_zero] at h1 h2
    ext
    omega
  · rintro rfl a b -
    simp

/-- Merging the blocks of two neighbouring sites takes the gap between them out of its block
in the dual partition. -/
theorem gapSetoid_merge (P : Setoid (Fin (m + 1))) {i j : Fin (m + 1)} {g : Fin m}
    (hi : (i : ℕ) = g) (hj : (j : ℕ) = g + 1) :
    gapSetoid (merge P i j) = detach (gapSetoid P) g := by
  ext g' h'
  rw [detach_apply, gapSetoid_apply, gapSetoid_apply]
  constructor
  · intro H
    by_cases hgh : g' = h'
    · exact Or.inl hgh
    · have h1 := H i j (Or.inr (Or.inl ⟨P.refl i, P.refl j⟩))
      have hne : (g' : ℕ) ≠ h' := fun h => hgh (Fin.ext h)
      refine Or.inr ⟨fun h => ?_, fun h => ?_, fun a b hab => H a b (Or.inl hab)⟩
      · subst h
        omega
      · subst h
        omega
  · rintro (rfl | ⟨hg, hh, H⟩) a b hab
    · simp
    · have hg' : (g' : ℕ) ≠ g := fun h => hg (Fin.ext h)
      have hh' : (h' : ℕ) ≠ g := fun h => hh (Fin.ext h)
      rcases hab with hab | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact H a b hab
      · have e1 := H a i h1
        have e2 := H j b h2
        omega
      · have e1 := H a j h1
        have e2 := H i b h2
        omega

/-- An inner site is a block by itself exactly when the two gaps beside it lie in one block of
the dual partition. -/
theorem isAlone_iff_gapSetoid (P : Setoid (Fin (m + 1))) {p : Fin (m + 1)} {g₁ g₂ : Fin m}
    (h₁ : (g₁ : ℕ) + 1 = p) (h₂ : (g₂ : ℕ) = p) : IsAlone P p ↔ gapSetoid P g₁ g₂ := by
  rw [gapSetoid_apply]
  constructor
  · intro H a b hab
    by_cases ha : a = p
    · have hb : b = p := H b (P.symm (ha ▸ hab))
      rw [ha, hb]
    · have hb : b ≠ p := fun hb => ha (H a (hb ▸ hab))
      have ha' : (a : ℕ) ≠ p := fun h => ha (Fin.ext h)
      have hb' : (b : ℕ) ≠ p := fun h => hb (Fin.ext h)
      omega
  · intro H a hap
    have := H a p hap
    ext
    omega

/-- In a noncrossing partition, let the site `p` lie in one block with a site `b₁` on the other
side of the pair of cuts `g`, `h`, and let the sites other than `p` of every block lie on one
side of that pair. Then two sites of a block that does not contain `p` are separated by the
cut `g` exactly when `p` lies between them. -/
theorem IsNoncrossing.lt_iff_lt_iff {P : Setoid (Fin n)} (hP : IsNoncrossing P) {p b₁ : Fin n}
    {g h : ℕ} (hb₁ : P b₁ p) (hside : ¬ ((g < (b₁ : ℕ) ↔ h < (b₁ : ℕ)) ↔ (g < (p : ℕ) ↔ h < p)))
    (H : ∀ a b, a ≠ p → b ≠ p → P a b → ((g < (a : ℕ) ↔ h < (a : ℕ)) ↔ (g < (b : ℕ) ↔ h < b)))
    {a b : Fin n} (hlt : a < b) (hab : P a b) (hQ : ¬ P a p) :
    (g < (a : ℕ) ↔ g < (b : ℕ)) ↔ ((p : ℕ) < a ↔ (p : ℕ) < b) := by
  have hlt' : (a : ℕ) < b := hlt
  have ha : a ≠ p := fun h => hQ (h ▸ P.refl a)
  have hb : b ≠ p := fun h => hQ (h ▸ hab)
  have ha' : (a : ℕ) ≠ p := fun h => ha (Fin.ext h)
  have hb' : (b : ℕ) ≠ p := fun h => hb (Fin.ext h)
  have hb₁a : (b₁ : ℕ) ≠ a := fun h => hQ (Fin.ext h ▸ hb₁)
  have hb₁b : (b₁ : ℕ) ≠ b := fun h => hQ (P.trans hab (Fin.ext h ▸ hb₁))
  have e := H a b ha hb hab
  by_cases hpab : (a : ℕ) < p ∧ (p : ℕ) < b
  · have h1 : ¬ (b₁ : ℕ) < a := fun h =>
      hQ (P.trans (P.symm (hP b₁ a p b h hpab.1 hpab.2 hb₁ hab)) hb₁)
    have h2 : ¬ (b : ℕ) < b₁ := fun h =>
      hQ (hP a p b b₁ hpab.1 hpab.2 h hab (P.symm hb₁))
    omega
  · have h1 : (p : ℕ) < a → ¬ ((a : ℕ) < b₁ ∧ (b₁ : ℕ) < b) := fun h h' =>
      hQ (P.symm (hP p a b₁ b h h'.1 h'.2 (P.symm hb₁) hab))
    have h2 : (b : ℕ) < p → ¬ ((a : ℕ) < b₁ ∧ (b₁ : ℕ) < b) := fun h h' =>
      hQ (P.trans (hP a b₁ b p h'.1 h'.2 h hab hb₁) hb₁)
    omega

/-- Taking an inner site out of its block in a noncrossing partition merges the blocks of the
two gaps beside it in the dual partition. -/
theorem gapSetoid_detach {P : Setoid (Fin (m + 1))} (hP : IsNoncrossing P) {p : Fin (m + 1)}
    {g₁ g₂ : Fin m} (h₁ : (g₁ : ℕ) + 1 = p) (h₂ : (g₂ : ℕ) = p) :
    gapSetoid (detach P p) = merge (gapSetoid P) g₁ g₂ := by
  ext g h
  rw [merge_apply]
  constructor
  · intro H
    rw [gapSetoid_apply] at H
    have H' : ∀ a b, a ≠ p → b ≠ p → P a b →
        (((g : ℕ) < a ↔ (h : ℕ) < a) ↔ ((g : ℕ) < b ↔ (h : ℕ) < b)) :=
      fun a b ha hb hab => H a b (Or.inr ⟨ha, hb, hab⟩)
    by_cases hA : ∀ b, P b p → (((g : ℕ) < b ↔ (h : ℕ) < b) ↔ ((g : ℕ) < p ↔ (h : ℕ) < p))
    · refine Or.inl fun a b hab => ?_
      by_cases ha : a = p
      · by_cases hb : b = p
        · rw [ha, hb]
        · have := hA b (P.symm (ha ▸ hab))
          rw [ha]
          tauto
      · by_cases hb : b = p
        · have := hA a (hb ▸ hab)
          rw [hb]
          exact this
        · exact H' a b ha hb hab
    · obtain ⟨b₁, hb₁'⟩ := not_forall.1 hA
      obtain ⟨hb₁, hside⟩ := Classical.not_imp.1 hb₁'
      have hb₁p : b₁ ≠ p := by
        rintro rfl
        exact hside Iff.rfl
      have hb₁p' : (b₁ : ℕ) ≠ p := fun h => hb₁p (Fin.ext h)
      have core : ∀ a b, a ≠ p → b ≠ p → P a b →
          (((g : ℕ) < a ↔ (g : ℕ) < b) ↔ ((p : ℕ) < a ↔ (p : ℕ) < b)) := by
        intro a b ha hb hab
        by_cases hQ : P a p
        · have e1 := H' a b₁ ha hb₁p (P.trans hQ (P.symm hb₁))
          have e2 := H' b b₁ hb hb₁p (P.trans (P.symm hab) (P.trans hQ (P.symm hb₁)))
          have ha' : (a : ℕ) ≠ p := fun h => ha (Fin.ext h)
          have hb' : (b : ℕ) ≠ p := fun h => hb (Fin.ext h)
          omega
        · rcases lt_trichotomy a b with hlt | rfl | hlt
          · exact hP.lt_iff_lt_iff hb₁ hside H' hlt hab hQ
          · simp
          · have := hP.lt_iff_lt_iff hb₁ hside H' hlt (P.symm hab)
              (fun h => hQ (P.trans hab h))
            exact ⟨fun h => Iff.symm (this.1 h.symm), fun h => Iff.symm (this.2 h.symm)⟩
      by_cases hc : ((g : ℕ) < p ∧ (p : ℕ) ≤ h) ∨ ((h : ℕ) < g ∧ ((p : ℕ) ≤ h ∨ (g : ℕ) < p))
      · have key : ∀ a b, P a b →
            ((((g : ℕ) < a ↔ (g₁ : ℕ) < a) ↔ ((g : ℕ) < b ↔ (g₁ : ℕ) < b)) ∧
              (((g₂ : ℕ) < a ↔ (h : ℕ) < a) ↔ ((g₂ : ℕ) < b ↔ (h : ℕ) < b))) := by
          intro a b hab
          by_cases ha : a = p
          · by_cases hb : b = p
            · rw [ha, hb]
              simp
            · have hb' : (b : ℕ) ≠ p := fun h => hb (Fin.ext h)
              have e := H' b b₁ hb hb₁p (P.trans (P.symm (ha ▸ hab)) (P.symm hb₁))
              rw [ha]
              omega
          · have ha' : (a : ℕ) ≠ p := fun h => ha (Fin.ext h)
            by_cases hb : b = p
            · have e := H' a b₁ ha hb₁p (P.trans (hb ▸ hab) (P.symm hb₁))
              rw [hb]
              omega
            · have hb' : (b : ℕ) ≠ p := fun h => hb (Fin.ext h)
              have e := H' a b ha hb hab
              have c := core a b ha hb hab
              omega
        exact Or.inr (Or.inl ⟨fun a b hab => (key a b hab).1, fun a b hab => (key a b hab).2⟩)
      · have key : ∀ a b, P a b →
            ((((g : ℕ) < a ↔ (g₂ : ℕ) < a) ↔ ((g : ℕ) < b ↔ (g₂ : ℕ) < b)) ∧
              (((g₁ : ℕ) < a ↔ (h : ℕ) < a) ↔ ((g₁ : ℕ) < b ↔ (h : ℕ) < b))) := by
          intro a b hab
          by_cases ha : a = p
          · by_cases hb : b = p
            · rw [ha, hb]
              simp
            · have hb' : (b : ℕ) ≠ p := fun h => hb (Fin.ext h)
              have e := H' b b₁ hb hb₁p (P.trans (P.symm (ha ▸ hab)) (P.symm hb₁))
              rw [ha]
              omega
          · have ha' : (a : ℕ) ≠ p := fun h => ha (Fin.ext h)
            by_cases hb : b = p
            · have e := H' a b₁ ha hb₁p (P.trans (hb ▸ hab) (P.symm hb₁))
              rw [hb]
              omega
            · have hb' : (b : ℕ) ≠ p := fun h => hb (Fin.ext h)
              have e := H' a b ha hb hab
              have c := core a b ha hb hab
              omega
        exact Or.inr (Or.inr ⟨fun a b hab => (key a b hab).1, fun a b hab => (key a b hab).2⟩)
  · intro H a b hab
    rcases hab with rfl | ⟨ha, hb, hab⟩
    · simp
    · have ha' : (a : ℕ) ≠ p := fun h => ha (Fin.ext h)
      have hb' : (b : ℕ) ≠ p := fun h => hb (Fin.ext h)
      rcases H with H | ⟨H1, H2⟩ | ⟨H1, H2⟩
      · exact H a b hab
      · have e1 := H1 a b hab
        have e2 := H2 a b hab
        omega
      · have e1 := H1 a b hab
        have e2 := H2 a b hab
        omega

/-- The letter on the gaps that is dual to a letter on the sites `0, …, m`: an edge from the
site `p` to the site `p + 1` becomes a new vertex over the gap `p`, joined to the old one with
the same label, and a new vertex over the site `p` becomes an edge with the same label between
the gaps `p - 1` and `p`. A new vertex that is not joined to the old one has no dual; it keeps
its kind. -/
def Letter.dual [NeZero m] : Letter (Fin (m + 1)) ι → Letter (Fin m) ι
  | .edge i _ x => .lift (Fin.ofNat m i) x
  | .lift i x => .edge (Fin.ofNat m (i - 1)) (Fin.ofNat m i) x
  | .cut i => .cut (Fin.ofNat m i)

/-- The letters over the sites `0, …, m` that have a dual letter over the gaps: an edge from a
site to the next one, and a new vertex joined to the old one over a site other than the first
and the last. -/
def Letter.IsInner : Letter (Fin (m + 1)) ι → Prop
  | .edge i j _ => (i : ℕ) + 1 = j
  | .lift i _ => 0 < (i : ℕ) ∧ (i : ℕ) < m
  | .cut _ => False

/-- **The operator of the dual word.** For a word of edges between neighbouring sites and new
vertices over inner sites, the operator of the word at `(c, d) = (0, 1)` on a noncrossing
partition goes over, under the passage to the dual partitions of the gaps, to the operator of
the dual word at `(1, 0)` with the two weights of every label exchanged. -/
theorem mapDomain_gapSetoid_wordOp [CommSemiring K] [NeZero m] (wt : ι → K × K)
    (w : List (Letter (Fin (m + 1)) ι)) (hw : ∀ a ∈ w, a.IsInner)
    {P : Setoid (Fin (m + 1))} (hP : IsNoncrossing P) (x : K) :
    Finsupp.mapDomain gapSetoid (wordOp 0 1 wt w (single P x)) =
      wordOp 1 0 (fun i => (wt i).swap) (w.map Letter.dual) (single (gapSetoid P) x) := by
  induction w generalizing P x with
  | nil =>
    rw [List.map_nil, wordOp, wordOp, LinearMap.id_apply, LinearMap.id_apply,
      Finsupp.mapDomain_single]
  | cons a w ih =>
    have hw' : ∀ b ∈ w, b.IsInner := fun b hb => hw b (List.mem_cons_of_mem _ hb)
    have ha := hw a List.mem_cons_self
    rw [List.map_cons, wordOp, wordOp, LinearMap.comp_apply, LinearMap.comp_apply]
    cases a with
    | edge i j y =>
      have hij : (i : ℕ) + 1 = j := ha
      have hg : ((Fin.ofNat m (i : ℕ) : Fin m) : ℕ) = i := by
        rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [letterOp, Letter.dual, letterOp]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, joinOp_single,
        detachOp_single, ite_self, one_smul, map_add, map_smul, Finsupp.mapDomain_add,
        Finsupp.mapDomain_smul, Prod.fst_swap, Prod.snd_swap]
      rw [ih hw' hP, ih hw' (hP.merge hij), gapSetoid_merge P hg.symm (by omega), add_comm]
    | lift p y =>
      have hp : 0 < (p : ℕ) ∧ (p : ℕ) < m := ha
      have h₁ : ((Fin.ofNat m ((p : ℕ) - 1) : Fin m) : ℕ) + 1 = p := by
        rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega
      have h₂ : ((Fin.ofNat m (p : ℕ) : Fin m) : ℕ) = p := by
        rw [Fin.val_ofNat, Nat.mod_eq_of_lt hp.2]
      rw [letterOp, Letter.dual, letterOp]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, joinOp_single,
        detachOp_single, map_add, map_smul, Finsupp.mapDomain_add,
        Finsupp.mapDomain_smul, Prod.fst_swap, Prod.snd_swap]
      rw [ih hw' hP, ih hw' (hP.detach p), gapSetoid_detach hP h₁ h₂, add_comm]
      by_cases hal : IsAlone P p
      · rw [if_pos hal, if_pos ((isAlone_iff_gapSetoid P h₁ h₂).1 hal)]
      · rw [if_neg hal, if_neg fun h => hal ((isAlone_iff_gapSetoid P h₁ h₂).2 h)]
    | cut i => exact ha.elim

/-- At `c = 1` the end value is the sum of the coefficients, so it is kept by every map of the
partitions. -/
theorem endValue_one_mapDomain [CommSemiring K] {σ τ : Type*} (f : Setoid σ → Setoid τ)
    (v : Setoid σ →₀ K) : endValue 1 (Finsupp.mapDomain f v) = endValue 1 v := by
  unfold endValue
  rw [Finsupp.linearCombination_mapDomain]
  simp only [one_pow]
  rfl

/-- **The value of the dual word.** For a word of edges between neighbouring sites and new
vertices over inner sites and a noncrossing partition `P`, the value of the dual word at
`(1, 0)`, with the two weights of every label exchanged, on the dual partition of `P` is the sum
of the coefficients of the image of `P` under the operator of the word at `(0, 1)`. -/
theorem wordValue_dual [CommSemiring K] [NeZero m] (wt : ι → K × K)
    (w : List (Letter (Fin (m + 1)) ι)) (hw : ∀ a ∈ w, a.IsInner)
    {P : Setoid (Fin (m + 1))} (hP : IsNoncrossing P) :
    wordValue 1 0 (fun i => (wt i).swap) (w.map Letter.dual) (gapSetoid P) =
      endValue 1 (wordOp 0 1 wt w (single P 1)) := by
  rw [wordValue_eq_endValue_wordOp, ← mapDomain_gapSetoid_wordOp wt w hw hP,
    endValue_one_mapDomain]

/-- **The forests of the dual word.** Let a word of edges between neighbouring sites and new
vertices over inner sites send, at `(c, d) = (0, 1)`, the partition with one block to `κ` times
itself. Then `κ` is the value at `(1, 0)` of the dual word, with the two weights of every label
exchanged, on the partition into single gaps. -/
theorem wordValue_dual_bot [CommSemiring K] [NeZero m] (wt : ι → K × K)
    (w : List (Letter (Fin (m + 1)) ι)) (hw : ∀ a ∈ w, a.IsInner) {κ : K}
    (h : wordOp 0 1 wt w (single ⊤ 1) = κ • single ⊤ 1) :
    wordValue 1 0 (fun i => (wt i).swap) (w.map Letter.dual) ⊥ = κ := by
  rw [← gapSetoid_top, wordValue_dual wt w hw isNoncrossing_top, h, map_smul, endValue_single,
    one_pow, mul_one, smul_eq_mul, mul_one]

end Transfer

end Graph
