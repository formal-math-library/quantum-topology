/-
Bands of nested caps and cups as planar words.
-/
import Canon.Lemmas.FoamCategories.Kirby.CabledMoves
import Canon.Lemmas.FoamCategories.Kirby.Planar.PlanarArrows

/-!
# Planar bands

A band on strands is nested caps followed by nested cups.  It closes no circle, and two bands
with one centre are as far apart as the numbers of their caps differ.  So the saddles that take
off the outer caps and cups one by one compose to the canonical class.

## Main definitions

* `FoamCat.bandWord`: the word.
* `FoamCat.IsBandDiagram`: its diagram.

## Main results

* `FoamCat.exists_hasSmoothing_bandWord`: the smoothing of a band.
* `FoamCat.isTopPair_bandWord`: the canonical classes between bands with one centre.
* `FoamCat.topClass_comp_of_isTopPair`: composites of canonical classes of the same degree.
-/

open CategoryTheory BarNatan Finset

noncomputable section

namespace FoamCat

open PlanarPiece TemperleyLiebB
open TemperleyLiebB (Diagram skipTwo)

/-- The band with `m` nested caps and cups from the place `c`. -/
def bandWord (c m : ℕ) : List PlanarPiece :=
  (nestedCaps m ++ nestedCups m).map (PlanarPiece.move c)

/-- No cap is straight strands. -/
@[simp] theorem bandWord_zero (c : ℕ) : bandWord c 0 = [] := rfl

/-- One more cap and cup inside. -/
theorem bandWord_succ (c m : ℕ) :
    bandWord c (m + 1) = .cap (c + m) :: (bandWord c m ++ [.cup (c + m)]) := by
  simp [bandWord, nestedCaps_succ, nestedCups_succ, List.append_assoc]

/-- A band is a planar word. -/
theorem isPlanarWord_bandWord : ∀ {n c m : ℕ}, c + 2 * m ≤ n → IsPlanarWord n n (bandWord c m)
  | _, _, 0, _ => ⟨trivial, rfl, rfl⟩
  | n + 2, c, m + 1, h => by
    obtain ⟨hf, hc, ha⟩ := isPlanarWord_bandWord (n := n) (c := c) (m := m) (by omega)
    have e : (PlanarPiece.cap (c + m)).after (n + 2) = n := by simp [PlanarPiece.after]
    rw [bandWord_succ]
    refine ⟨⟨by simp [place, ins]; omega, ?_⟩, ?_, ?_⟩
    · rw [e, fits_append, ha]
      exact ⟨hf, by simp [place, ins]; omega, trivial⟩
    · simp [hc, PlanarPiece.crossings]
    · rw [wordAfter, e, wordAfter_append, ha]
      simp [wordAfter, PlanarPiece.after]
  | 0, _, _ + 1, h => absurd h (by omega)
  | 1, _, _ + 1, h => absurd h (by omega)

/-! ### The diagram -/

variable {n b c c' m m' : ℕ}

/-- The diagram of a band: the legs of each cap and of each cup are joined, the other strands are
straight. -/
structure IsBandDiagram (c m : ℕ) (D : Diagram n n) : Prop where
  bottom : ∀ x y : Fin n, c ≤ (x : ℕ) → c ≤ (y : ℕ) → (x : ℕ) + y + 1 = 2 * (c + m) →
    D.1 (Sum.inl x) = Sum.inl y
  top : ∀ x y : Fin n, c ≤ (x : ℕ) → c ≤ (y : ℕ) → (x : ℕ) + y + 1 = 2 * (c + m) →
    D.1 (Sum.inr x) = Sum.inr y
  straight : ∀ x : Fin n, (x : ℕ) < c ∨ c + 2 * m ≤ (x : ℕ) → D.1 (Sum.inl x) = Sum.inr x

/-- One more cap and cup inside a band. -/
theorem IsBandDiagram.succ {D : Diagram n n} (hD : IsBandDiagram c m D) (h : c + m ≤ n) :
    IsBandDiagram c (m + 1)
      ((Diagram.capAt (c + m) h).comp (D.comp (Diagram.cupAt (c + m) h))) := by
  let E := D.comp (Diagram.cupAt (c + m) h)
  obtain ⟨hA, hB, -⟩ := capAtPartner_stack_spec h E.isPairing
  obtain ⟨hA', hB', -⟩ := capAtPartner_stack_spec h D.flip.isPairing
  have hE : E = ((Diagram.capAt (c + m) h).comp D.flip).flip := by
    rw [Diagram.flip_comp, Diagram.flip_flip]
    rfl
  have eJ : E.1 (Sum.inr ⟨c + m, by omega⟩) = Sum.inr ⟨c + m + 1, by omega⟩ := by
    rw [hE]
    exact congrArg Sum.swap hA'
  have eL : ∀ i, E.1 (Sum.inl i) = Sum.map id (skipTwo (c + m)) (D.1 (Sum.inl i)) := fun i => by
    rw [hE]
    refine (congrArg Sum.swap (hB' (Sum.inr i))).trans ?_
    show Sum.swap (Sum.map (skipTwo (c + m)) id (Sum.swap (D.1 (Sum.inl i)))) = _
    cases D.1 (Sum.inl i) <;> rfl
  have eR : ∀ i, E.1 (Sum.inr (skipTwo (c + m) i)) =
      Sum.map id (skipTwo (c + m)) (D.1 (Sum.inr i)) := fun i => by
    rw [hE]
    refine (congrArg Sum.swap (hB' (Sum.inl i))).trans ?_
    show Sum.swap (Sum.map (skipTwo (c + m)) id (Sum.swap (D.1 (Sum.inr i)))) = _
    cases D.1 (Sum.inr i) <;> rfl
  set F := (Diagram.capAt (c + m) h).comp E
  have fJ : F.1 (Sum.inl ⟨c + m, by omega⟩) = Sum.inl ⟨c + m + 1, by omega⟩ := hA
  have fJ' : F.1 (Sum.inr ⟨c + m, by omega⟩) = Sum.inr ⟨c + m + 1, by omega⟩ := by
    have := hB (Sum.inr ⟨c + m, by omega⟩)
    rw [eJ] at this
    exact this
  have fL : ∀ i, F.1 (Sum.inl (skipTwo (c + m) i)) =
      Sum.map (skipTwo (c + m)) (skipTwo (c + m)) (D.1 (Sum.inl i)) := fun i => by
    refine (hB (Sum.inl i)).trans ?_
    rw [eL]
    cases D.1 (Sum.inl i) <;> rfl
  have fR : ∀ i, F.1 (Sum.inr (skipTwo (c + m) i)) =
      Sum.map (skipTwo (c + m)) (skipTwo (c + m)) (D.1 (Sum.inr i)) := fun i => by
    refine (hB (Sum.inr (skipTwo (c + m) i))).trans ?_
    rw [eR]
    cases D.1 (Sum.inr i) <;> rfl
  have hv : ∀ i : Fin n, ((i : ℕ) < c + m ∧ (skipTwo (c + m) i : ℕ) = i) ∨
      (c + m ≤ (i : ℕ) ∧ (skipTwo (c + m) i : ℕ) = i + 2) := fun i => by
    rw [skipTwo_val]; split_ifs <;> omega
  refine ⟨fun x y hx hy hxy => ?_, fun x y hx hy hxy => ?_, fun x hx => ?_⟩
  · rcases eq_or_eq_or_exists_skipTwo h x with rfl | rfl | ⟨i, rfl⟩ <;> try simp only at hxy
    · exact fJ.trans (congrArg Sum.inl (Fin.ext (show c + m + 1 = (y : ℕ) by omega)))
    · exact ((congrArg F.1 fJ).symm.trans (F.2.1 _)).trans
        (congrArg Sum.inl (Fin.ext (show c + m = (y : ℕ) by omega)))
    · rcases eq_or_eq_or_exists_skipTwo h y with rfl | rfl | ⟨z, rfl⟩ <;> try simp only at hxy
      · have := hv i; omega
      · have := hv i; omega
      · have := hv i; have := hv z
        rw [fL, hD.bottom i z (by omega) (by omega) (by omega)]
        rfl
  · rcases eq_or_eq_or_exists_skipTwo h x with rfl | rfl | ⟨i, rfl⟩ <;> try simp only at hxy
    · exact fJ'.trans (congrArg Sum.inr (Fin.ext (show c + m + 1 = (y : ℕ) by omega)))
    · exact ((congrArg F.1 fJ').symm.trans (F.2.1 _)).trans
        (congrArg Sum.inr (Fin.ext (show c + m = (y : ℕ) by omega)))
    · rcases eq_or_eq_or_exists_skipTwo h y with rfl | rfl | ⟨z, rfl⟩ <;> try simp only at hxy
      · have := hv i; omega
      · have := hv i; omega
      · have := hv i; have := hv z
        rw [fR, hD.top i z (by omega) (by omega) (by omega)]
        rfl
  · rcases eq_or_eq_or_exists_skipTwo h x with rfl | rfl | ⟨i, rfl⟩
    · simp only at hx; omega
    · simp only at hx; omega
    · have := hv i
      rw [fL, hD.straight i (by omega)]
      rfl

variable {k : Type} [CommRing k]

variable (k) in
/-- **The smoothing of a band** closes no circle. -/
theorem exists_hasSmoothing_bandWord : ∀ {n c m : ℕ}, c + 2 * m ≤ n →
    ∃ D : Diagram n n, HasSmoothing k n (bandWord c m) D 0 ∧ IsBandDiagram c m D
  | n, c, 0, _ => ⟨_, HasSmoothing.nil n,
      fun x y hx hy e => absurd e (by omega), fun x y hx hy e => absurd e (by omega),
      fun _ _ => rfl⟩
  | n + 2, c, m + 1, h => by
    obtain ⟨D, hD, hb⟩ := exists_hasSmoothing_bandWord (n := n) (c := c) (m := m) (by omega)
    refine ⟨_, ?_, hb.succ (show c + m ≤ n by omega)⟩
    rw [bandWord_succ]
    exact (hD.snoc_cup (show c + m ≤ n by omega)).cons_cap (show c + m ≤ n by omega)
  | 0, _, _ + 1, h => absurd h (by omega)
  | 1, _, _ + 1, h => absurd h (by omega)

/-! ### Counting circles -/

/-- The circles of two smoothings, labelled. -/
theorem arcCircles_eq_card {N : ℕ} {O O' : Smoothing N} {α : Type} [Fintype α]
    (f : Fin N → α) (hf : Function.Surjective f) (h : ∀ i, f (O.pair i) = f i)
    (h' : ∀ i, f (O'.pair i) = f i)
    (hc : ∀ i j, f i = f j → j = i ∨ j = O.pair i ∨ j = O'.pair i ∨ j = O'.pair (O.pair i) ∨
      j = O.pair (O'.pair i)) :
    arcCircles O O' = Fintype.card α := by
  have eqv := Smoothing.sameCircle_equivalence O O'
  have hto : ∀ {i j}, O.SameCircle O' i j → f i = f j := by
    rintro i j ⟨N, hN⟩
    have ht : ∀ a : ℕ, f ((O.turn O')^[a] i) = f i := fun a => by
      induction a with
      | zero => rfl
      | succ a ih =>
        rw [Function.iterate_succ_apply', Smoothing.turn, h', h, ih]
    rcases hN with rfl | rfl
    · exact (ht _).symm
    · rw [h, ht]
  have hof : ∀ {i j}, f i = f j → O.SameCircle O' i j := fun {i j} e => by
    rcases hc i j e with rfl | rfl | rfl | rfl | rfl
    · exact eqv.refl _
    · exact O.sameCircle_pair O' i
    · exact O.sameCircle_pair' O' i
    · exact eqv.trans (O.sameCircle_pair O' i) (O.sameCircle_pair' O' _)
    · exact eqv.trans (O.sameCircle_pair' O' i) (O.sameCircle_pair O' _)
  choose g hg using hf
  rw [← Finset.card_univ]
  refine (card_bij (fun a _ => univ.filter (O.SameCircle O' (g a))) ?_ ?_ ?_).symm
  · exact fun a _ => mem_image_of_mem _ (mem_univ _)
  · intro a _ a' _ e
    have hm : g a' ∈ univ.filter (O.SameCircle O' (g a')) :=
      mem_filter.2 ⟨mem_univ _, eqv.refl _⟩
    rw [← e] at hm
    simpa [hg] using hto (mem_filter.1 hm).2
  · intro r hr
    obtain ⟨i, -, rfl⟩ := mem_image.1 hr
    refine ⟨f i, mem_univ _, filter_congr fun z _ => ?_⟩
    have hi : O.SameCircle O' (g (f i)) i := hof (hg _)
    exact ⟨eqv.trans (eqv.symm hi), eqv.trans hi⟩

/-- The distance of two diagrams from labels of their circles. -/
theorem isApart_of_labels {D D' : Diagram n b} {α : Type} [Fintype α]
    (f : Fin n ⊕ Fin b → α) (hf : Function.Surjective f) (h : ∀ x, f (D.1 x) = f x)
    (h' : ∀ x, f (D'.1 x) = f x)
    (hc : ∀ x y, f x = f y → y = x ∨ y = D.1 x ∨ y = D'.1 x ∨ y = D'.1 (D.1 x) ∨
      y = D.1 (D'.1 x))
    {δ : ℤ} (hδ : 2 * (Fintype.card α : ℤ) = n + b + 2 * δ) : IsApart δ D 0 D' 0 := by
  intro O O' hO hl hO' hl'
  let β := boundaryEquiv n b
  have pO : ∀ z, O.pair (β z) = β (D.1 z) := Smoothing.pair_boundaryEquiv_of_toDiagram hO
  have pO' : ∀ z, O'.pair (β z) = β (D'.1 z) := Smoothing.pair_boundaryEquiv_of_toDiagram hO'
  have e₁ : ∀ i, f (β.symm (O.pair i)) = f (β.symm i) := fun i => by
    obtain ⟨z, rfl⟩ := β.surjective i
    rw [pO, β.symm_apply_apply, β.symm_apply_apply, h]
  have e₂ : ∀ i, f (β.symm (O'.pair i)) = f (β.symm i) := fun i => by
    obtain ⟨z, rfl⟩ := β.surjective i
    rw [pO', β.symm_apply_apply, β.symm_apply_apply, h']
  have key : arcCircles O O' = Fintype.card α ∧ arcCircles O' O = Fintype.card α := by
    have hs : Function.Surjective (f ∘ β.symm) := hf.comp β.symm.surjective
    refine ⟨arcCircles_eq_card (f ∘ β.symm) hs e₁ e₂ fun i j e => ?_,
      arcCircles_eq_card (f ∘ β.symm) hs e₂ e₁ fun i j e => ?_⟩
    all_goals
      obtain ⟨x, rfl⟩ := β.surjective i
      obtain ⟨y, rfl⟩ := β.surjective j
      simp only [Function.comp_apply, β.symm_apply_apply] at e
      rcases hc x y e with rfl | rfl | rfl | rfl | rfl <;> simp [pO, pO']
  have h2 := two_mul_card_even O
  rw [deg_bareDisks, deg_bareDisks, key.1, key.2]
  change Fintype.card O.Loop = 0 at hl
  change Fintype.card O'.Loop = 0 at hl'
  omega

/-- **Two bands with one centre** are as far apart as their caps differ. -/
theorem IsBandDiagram.isApart {D D' : Diagram n n} (hD : IsBandDiagram c m D)
    (hD' : IsBandDiagram c' m' D') (hle : m' ≤ m) (he : c + m = c' + m') (h : c + 2 * m ≤ n) :
    IsApart ((m' : ℤ) - m) D 0 D' 0 := by
  obtain ⟨p, rfl⟩ : ∃ p, n = c + 2 * m + p := ⟨n - (c + 2 * m), by omega⟩
  -- the label: the place of the strand or of the leg nearer the left, and the side inside
  let r : ℕ → ℕ := fun x => if x < c + m then x else
    if x < c + 2 * m then 2 * (c + m) - 1 - x else x - m
  have hr : ∀ x, x < c + 2 * m + p → r x < c + m + p := fun x hx => by
    simp only [r]; split_ifs <;> omega
  let f : Fin (c + 2 * m + p) ⊕ Fin (c + 2 * m + p) → Fin (c + m + p) ⊕ Fin m' :=
    Sum.elim (fun x => Sum.inl ⟨r x, hr x x.2⟩) fun x =>
      if hx : c' ≤ r x ∧ r x < c + m then Sum.inr ⟨r x - c', by omega⟩
      else Sum.inl ⟨r x, hr x x.2⟩
  -- the partner of a leg
  let σ : ∀ x : Fin (c + 2 * m + p), Fin (c + 2 * m + p) := fun x =>
    if hx : c ≤ (x : ℕ) ∧ (x : ℕ) < c + 2 * m then ⟨2 * (c + m) - 1 - x, by omega⟩ else x
  have hσ : ∀ x, r (σ x) = r x := fun x => by
    simp only [σ]
    split_ifs with hx
    · simp only [r]; split_ifs <;> omega
    · rfl
  have band : ∀ (E : Diagram (c + 2 * m + p) (c + 2 * m + p)) (d u : ℕ), IsBandDiagram d u E →
      d + u = c + m → u ≤ m → ∀ x : Fin (c + 2 * m + p),
        if d ≤ (x : ℕ) ∧ (x : ℕ) < d + 2 * u then
          E.1 (Sum.inl x) = Sum.inl (σ x) ∧ E.1 (Sum.inr x) = Sum.inr (σ x)
        else E.1 (Sum.inl x) = Sum.inr x ∧ E.1 (Sum.inr x) = Sum.inl x := by
    intro E d u hE hd hu x
    split_ifs with hx
    · have e : ((σ x : Fin _) : ℕ) = 2 * (c + m) - 1 - x := by
        simp only [σ]; rw [dif_pos ⟨by omega, by omega⟩]
      exact ⟨hE.bottom x (σ x) hx.1 (by omega) (by omega),
        hE.top x (σ x) hx.1 (by omega) (by omega)⟩
    · have e := hE.straight x (by omega)
      exact ⟨e, by rw [← e, E.2.1]⟩
  have hb := band D c m hD rfl le_rfl
  have hb' := band D' c' m' hD' he.symm hle
  have hrc : ∀ x : Fin (c + 2 * m + p),
      (c' ≤ r x ∧ r x < c + m) ↔ (c' ≤ (x : ℕ) ∧ (x : ℕ) < c' + 2 * m') := fun x => by
    simp only [r]; split_ifs <;> omega
  refine isApart_of_labels f (fun a => ?_) (fun x => ?_) (fun x => ?_) (fun x y e => ?_) (by
    simp only [Fintype.card_sum, Fintype.card_fin]; push_cast; ring)
  · rcases a with a | a
    · refine ⟨Sum.inl ⟨if (a : ℕ) < c + m then a else a + m, by split_ifs <;> omega⟩, ?_⟩
      simp only [f, Sum.elim_inl, r, Sum.inl.injEq, Fin.ext_iff]
      have := a.2
      split_ifs <;> omega
    · refine ⟨Sum.inr ⟨c' + a, by omega⟩, ?_⟩
      have e : r (c' + (a : ℕ)) = c' + a := by
        simp only [r]; rw [if_pos (by omega)]
      simp only [f, Sum.elim_inr, e]
      rw [dif_pos ⟨by omega, by omega⟩]
      exact congrArg Sum.inr (Fin.ext (by simp))
  · rcases x with x | x <;> have hx := hb x <;> split_ifs at hx with hc₁
    · simp [f, hx.1, hσ]
    · have : ¬(c' ≤ r x ∧ r x < c + m) := fun e => by have := (hrc x).1 e; omega
      simp [f, hx.1, this]
    · simp only [f, hx.2, Sum.elim_inr, hσ]
    · have : ¬(c' ≤ r x ∧ r x < c + m) := fun e => by have := (hrc x).1 e; omega
      simp [f, hx.2, this]
  · rcases x with x | x <;> have hx := hb' x <;> split_ifs at hx with hc₁
    · simp [f, hx.1, hσ]
    · have : ¬(c' ≤ r x ∧ r x < c + m) := fun e => hc₁ ((hrc x).1 e)
      simp [f, hx.1, this]
    · simp only [f, hx.2, Sum.elim_inr, hσ]
    · have : ¬(c' ≤ r x ∧ r x < c + m) := fun e => hc₁ ((hrc x).1 e)
      simp [f, hx.2, this]
  · -- equal places up to the partner
    have same : ∀ u v : Fin (c + 2 * m + p), r u = r v → v = u ∨
        ((c ≤ (u : ℕ) ∧ (u : ℕ) < c + 2 * m) ∧ v = σ u) := fun u v e => by
      simp only [r, Fin.ext_iff, σ] at e ⊢
      split_ifs at e ⊢ <;> simp_all <;> omega
    rcases x with u | u <;> rcases y with v | v <;>
      simp only [f, Sum.elim_inl, Sum.elim_inr] at e
    · obtain rfl | ⟨hu, rfl⟩ := same u v (by simpa [Fin.ext_iff] using e)
      · exact Or.inl rfl
      · have := hb u; rw [if_pos hu] at this
        exact Or.inr (Or.inl this.1.symm)
    · split_ifs at e with hv
      have e' : r u = r v := by simpa [Fin.ext_iff] using e
      have hu' : ¬(c' ≤ (u : ℕ) ∧ (u : ℕ) < c' + 2 * m') := fun a => hv (e' ▸ (hrc u).2 a)
      have h₂ := hb' u; rw [if_neg hu'] at h₂
      obtain rfl | ⟨hu, rfl⟩ := same u v e'
      · exact Or.inr (Or.inr (Or.inl h₂.1.symm))
      · have h₁ := hb u; rw [if_pos hu] at h₁
        refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
        rw [h₂.1, h₁.2]
    · split_ifs at e with hv
      have e' : r u = r v := by simpa [Fin.ext_iff] using e
      have hu' : ¬(c' ≤ (u : ℕ) ∧ (u : ℕ) < c' + 2 * m') := fun a => hv ((hrc u).2 a)
      have h₂ := hb' u; rw [if_neg hu'] at h₂
      obtain rfl | ⟨hu, rfl⟩ := same u v e'
      · exact Or.inr (Or.inr (Or.inl h₂.2.symm))
      · have h₁ := hb u; rw [if_pos hu] at h₁
        refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
        rw [h₂.2, h₁.1]
    · obtain rfl | ⟨hu, rfl⟩ := same u v (by split_ifs at e <;> simp [Fin.ext_iff] at e <;> omega)
      · exact Or.inl rfl
      · have := hb u; rw [if_pos hu] at this
        exact Or.inr (Or.inl this.2.symm)

/-! ### Composites of canonical classes -/

/-- The composite of canonical maps of the summed degree is canonical. -/
theorem topMap_comp_of_isTopPair {R : Type} [CommRing R] {N : ℕ} {X Y Z : ShiftedDotted R N}
    [IsEmpty Y.smoothing.Loop] (h : IsTopPair X Y) (h' : IsTopPair Y Z) (ht : IsTopPair X Z) :
    topMap X Y h ≫ topMap Y Z h' = topMap X Z ht := by
  obtain ⟨C, hf, hc, hd⟩ := exists_surface_topMap_comp h h'
  refine eq_topMap ht (hf.trans (congrArg _ ?_))
  exact eq_bareDisks_of_degree_eq C hc (hd.trans ht)

variable [Nontrivial k] {w w' w'' : List PlanarPiece} {q q' q'' : ℤ}

/-- **Composites of canonical classes of the summed degree** are canonical. -/
theorem topClass_comp_of_isTopPair {hp : IsPlanarWord n b w} {hp' : IsPlanarWord n b w'}
    {hp'' : IsPlanarWord n b w''} (h : ℤ)
    (ht : IsTopPair (planarObj k hp q) (planarObj k hp' q'))
    (ht' : IsTopPair (planarObj k hp' q') (planarObj k hp'' q''))
    {D' : Diagram n b} (hs' : HasSmoothing k n w' D' 0)
    (ht'' : IsTopPair (planarObj k hp q) (planarObj k hp'' q'')) :
    topClass h ht ≫ topClass h ht' = topClass h ht'' := by
  have : IsEmpty (planarObj k hp' q').smoothing.Loop :=
    isEmpty_loop_planarSmoothing (hp := hp') hs'
  exact (stageClass_comp hp hp' hp'' h _ _).trans
    (congrArg _ (topMap_comp_of_isTopPair ht ht' ht''))

/-- **The canonical classes between bands with one centre**, in both directions. -/
theorem isTopPair_bandWord {hp : IsPlanarWord n n (bandWord c m)}
    {hp' : IsPlanarWord n n (bandWord c' m')} (he : c + m = c' + m') (h : c + 2 * m ≤ n)
    (h' : c' + 2 * m' ≤ n) (hq : q - q' = -(((m : ℤ) - m').natAbs : ℤ)) :
    IsTopPair (planarObj k hp q) (planarObj k hp' q') := by
  obtain ⟨D, hs, hD⟩ := exists_hasSmoothing_bandWord k h
  obtain ⟨D', hs', hD'⟩ := exists_hasSmoothing_bandWord k h'
  rcases le_total m' m with hle | hle
  · exact isTopPair_planarObj hs hs' (hD.isApart hD' hle he h) (by omega)
  · exact isTopPair_planarObj hs hs' (hD'.isApart hD hle he.symm h').symm (by omega)

/-- A saddle between bands with one centre changes the arcs at the outer legs. -/
theorem IsBandDiagram.ne_outer {D D' : Diagram n n} (hD : IsBandDiagram (c + 1) m D)
    (hD' : IsBandDiagram c (m + 1) D') (h : c + 2 * (m + 1) ≤ n) :
    D'.1 (Sum.inl ⟨c, by omega⟩) = Sum.inl ⟨c + 2 * m + 1, by omega⟩ ∧
      D'.1 (Sum.inl ⟨c, by omega⟩) ≠ D.1 (Sum.inl ⟨c, by omega⟩) := by
  have e := hD'.bottom ⟨c, by omega⟩ ⟨c + 2 * m + 1, by omega⟩ le_rfl (by simp only; omega)
    (by simp only; omega)
  refine ⟨e, ?_⟩
  rw [e, hD.straight _ (Or.inl (by simp only; omega))]
  exact Sum.inl_ne_inr

omit [Nontrivial k] in
/-- **A dot passes the canonical classes.** -/
theorem stageDot_topClass {hp : IsPlanarWord n b w} {hp' : IsPlanarWord n b w'} (h : ℤ)
    (ht : IsTopPair (planarObj k hp q) (planarObj k hp' q'))
    (ht' : IsTopPair (planarObj k hp (q + 2)) (planarObj k hp' (q' + 2))) (x : Fin (n + b)) :
    stageDot h q w hp.after x ≫ topClass h ht' = topClass h ht ≫ stageDot h q' w' hp'.after x := by
  rw [stageDot_eq_stageClass hp, stageDot_eq_stageClass hp', topClass, topClass, stageClass_comp,
    stageClass_comp]
  refine congrArg _ (WideSubcategory.hom_ext _ ?_)
  change Cob3Dotl.homMk k _ ≫ (topMap _ _ ht').hom = (topMap _ _ ht).hom ≫ Cob3Dotl.homMk k _
  rw [hom_topMap, hom_topMap]
  exact homMk_dotAt_comp k x _

/-- **A canonical class between equal diagrams without circles is an isomorphism**, inverse to
the class back. -/
theorem topClass_comp_symm {hp : IsPlanarWord n b w} {hp' : IsPlanarWord n b w'} (h : ℤ)
    (ht : IsTopPair (planarObj k hp q) (planarObj k hp' q))
    (ht' : IsTopPair (planarObj k hp' q) (planarObj k hp q)) {D : Diagram n b}
    (hs : HasSmoothing k n w D 0) (hs' : HasSmoothing k n w' D 0) :
    topClass h ht ≫ topClass h ht' = 𝟙 _ := by
  have e : IsTopPair (planarObj k hp q) (planarObj k hp q) :=
    isTopPair_planarObj hs hs (isApart_birth D 0 0) (by simp)
  rw [topClass_comp_of_isTopPair h ht ht' hs' e, topClass_self h hs]

end FoamCat

end
