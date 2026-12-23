import Canon.Lemmas.GeometricCanonicalBasis.CellDegree
import Canon.Lemmas.GeometricCanonicalBasis.StepPaving
import Canon.FurtherNotions.GeometricCanonicalBasis.GraphCartanDatum

/-!
# The cells of pairs of flags whose blocks are lines

Let `w` and `w'` be words in the vertices of a graph. We consider pairs of stable flags of types `w`
and `w'`, either in the same representation, or in the same subrepresentation of a larger one; then
the flags have one more block, the first one. The scheme of these pairs is paved by affine spaces,
and these correspond to the cells that are counted in `CellCount`, in the same degrees.

## Main results

* `natCard_cells`: the number of cells in each degree.
* `exists_wordPaving`: the paving.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits

namespace ComparisonTheorems.GeometricCanonicalBasis

section Place

variable {I : Type*} {m m' n s : ℕ} {w w' : Fin n → I} {N : I → ℕ} {P P₀ : ∀ i, Fin (N i) → ℕ}
  {ν : Fin m → I → ℕ} {ν' : Fin m' → I → ℕ}

namespace IsWordPlace

/-- The element of the block with number `s + q` is the place of the `q`-th letter. -/
theorem eq_mk_place (h : IsWordPlace s w P) {i : I} {x : Fin (N i)} {q : Fin n}
    (hx : P i x = s + q) : (⟨i, x⟩ : Σ i, Fin (N i)) = ⟨w q, h.place q⟩ := by
  obtain ⟨r, hr⟩ := h.exists_place_eq (i := i) (x := x) (by omega)
  have h₁ : P (w r) (h.place r) = P i x := congrArg (fun y : Σ i, Fin (N i) => P y.1 y.2) hr
  rw [h.apply_place, hx, add_right_inj, Fin.val_inj] at h₁
  rw [← hr, h₁]

/-- The number of places from a block on. -/
theorem natCard_le (h : IsWordPlace s w P) {r : ℕ} (hr : s ≤ r) (i : I) :
    Nat.card {x // r ≤ P i x} = Nat.card {q // w q = i ∧ r ≤ s + q} := by
  have key (x : {x // r ≤ P i x}) : ∃ q : {q // w q = i ∧ r ≤ s + q}, P i x = s + q := by
    obtain ⟨q, hq, h'⟩ := h.exists_eq (hr.trans x.2)
    exact ⟨⟨q, hq, h' ▸ x.2⟩, h'⟩
  choose f hf using key
  refine Nat.card_congr (.ofBijective f ⟨fun x y hxy => Subtype.ext ?_, fun q => ?_⟩)
  · exact h.eq_of_eq (hr.trans x.2) (by rw [hf, hf, hxy])
  · obtain ⟨q, rfl, hq⟩ := q
    refine ⟨⟨h.place q, (h.apply_place q).symm ▸ hq⟩, Subtype.ext (Fin.ext ?_)⟩
    exact Nat.add_left_cancel ((hf _).symm.trans (h.apply_place q))

/-- A flag whose blocks from `s` on are lines is determined by the places of these blocks. -/
theorem eq_of_place (h : IsWordPlace s w P) (h₀ : IsWordPlace s w P₀) (hs : s ≤ 1)
    (hP : ∀ q, h.place q = h₀.place q) : P = P₀ := by
  ext i x
  by_cases hx : s ≤ P i x
  · obtain ⟨q, hq⟩ := h.exists_place_eq hx
    obtain ⟨rfl, hq⟩ := Sigma.mk.inj_iff.1 hq
    obtain rfl := eq_of_heq hq
    rw [h.apply_place, hP, h₀.apply_place]
  · by_cases hx' : s ≤ P₀ i x
    · obtain ⟨q, hq⟩ := h₀.exists_place_eq hx'
      obtain ⟨rfl, hq⟩ := Sigma.mk.inj_iff.1 hq
      obtain rfl := eq_of_heq hq
      exact absurd (by rw [← hP, h.apply_place]; omega) hx
    · omega

/-- Different places can be given to the blocks from `s` on. -/
theorem exists_of_injective {y : Fin n → Σ i, Fin (N i)} (hy : ∀ q, (y q).1 = w q)
    (hinj : Function.Injective y) (hsurj : s = 0 → Function.Surjective y) :
    ∃ P : ∀ i, Fin (N i) → ℕ, IsWordPlace s w P ∧ ∀ q, P (y q).1 (y q).2 = s + q := by
  classical
  let P (i : I) (x : Fin (N i)) : ℕ := if h : ∃ q, y q = ⟨i, x⟩ then s + h.choose else 0
  have hP (q : Fin n) : P (y q).1 (y q).2 = s + q := by
    have h : ∃ q', y q' = ⟨(y q).1, (y q).2⟩ := ⟨q, rfl⟩
    rw [show P (y q).1 (y q).2 = s + h.choose from dif_pos h, hinj h.choose_spec]
  have hP' {i : I} {x : Fin (N i)} (hx : s ≤ P i x) : ∃ q, y q = ⟨i, x⟩ := by
    by_contra h
    have h₀ : P i x = 0 := dif_neg h
    exact h (hsurj (by omega) _)
  refine ⟨P, ⟨fun {i x} hx => ?_, fun {i x x'} hx h => ?_, fun q => ?_⟩, hP⟩
  · obtain ⟨q, hq⟩ := hP' hx
    refine ⟨q, (hy q).symm.trans (congrArg Sigma.fst hq), ?_⟩
    rw [← hP, hq]
  · obtain ⟨q, hq⟩ := hP' hx
    obtain ⟨q', hq'⟩ := hP' (h ▸ hx)
    have h₁ := hP q
    have h₂ := hP q'
    rw [hq] at h₁
    rw [hq'] at h₂
    obtain rfl : q = q' := Fin.ext (by simp only at h₁ h₂; omega)
    exact eq_of_heq (Sigma.mk.inj_iff.1 (hq.symm.trans hq')).2
  · exact hy q ▸ ⟨(y q).2, hP q⟩

variable {Q : ∀ i, Fin (N i) → ℕ}

/-- The relative position of two flags with a common step whose blocks from there on are lines. -/
theorem exists_perm (h : IsWordPlace s w P) (hQ : IsWordPlace s w' Q)
    (hPQ : ∀ i x, s ≤ P i x ↔ s ≤ Q i x) : ∃ u : Equiv.Perm (Fin n),
      ∀ q, w' (u q) = w q ∧ Q (w q) (h.place q) = s + u q := by
  choose u hu using fun q => hQ.exists_eq ((hPQ (w q) (h.place q)).1 (by rw [h.apply_place]; omega))
  have hinj : Function.Injective u := fun q q' e => h.injective_place
    ((hQ.eq_mk_place (hu q).2).trans (e ▸ (hQ.eq_mk_place (hu q').2).symm))
  exact ⟨.ofBijective u (Finite.injective_iff_bijective.1 hinj), hu⟩

/-- Two block numberings with the same places of letters up to a permutation of the letters have the
same blocks. -/
theorem eq_iff_eq (h : IsWordPlace s w P) (hs : s ≤ 1) (hPQ : ∀ i x, s ≤ P i x ↔ s ≤ Q i x)
    {u : Equiv.Perm (Fin n)} (hu : ∀ q, Q (w q) (h.place q) = s + u q) (i j : I) (x : Fin (N i))
    (y : Fin (N j)) : P i x = P j y ↔ Q i x = Q j y := by
  have h₁ := hPQ i x
  have h₂ := hPQ j y
  by_cases hx : s ≤ P i x
  · by_cases hy : s ≤ P j y
    · obtain ⟨q, hq⟩ := h.exists_place_eq hx
      obtain ⟨q', hq'⟩ := h.exists_place_eq hy
      obtain ⟨rfl, hq⟩ := Sigma.mk.inj_iff.1 hq
      obtain rfl := eq_of_heq hq
      obtain ⟨rfl, hq'⟩ := Sigma.mk.inj_iff.1 hq'
      obtain rfl := eq_of_heq hq'
      rw [h.apply_place, h.apply_place, hu, hu, add_right_inj, add_right_inj, Fin.val_inj,
        Fin.val_inj, u.apply_eq_iff_eq]
    · omega
  · omega

end IsWordPlace

/-- The blocks from `s` on are lines, the block `s + q` at the vertex `w q`. -/
structure IsWordType (s : ℕ) (w : Fin n → I) (ν : Fin m → I → ℕ) : Prop where
  length_eq : m = s + n
  apply_self (r : Fin m) (q : Fin n) : (r : ℕ) = s + q → ν r (w q) = 1
  apply_of_ne (r : Fin m) (q : Fin n) {i : I} : (r : ℕ) = s + q → i ≠ w q → ν r i = 0

namespace IsWordType

/-- Each block number from `s` on belongs to a letter. -/
theorem exists_block (h : IsWordType s w ν) {r : Fin m} (hr : s ≤ r) :
    ∃ q : Fin n, (r : ℕ) = s + q := by
  have hm := h.length_eq
  exact ⟨⟨r - s, by omega⟩, (Nat.add_sub_cancel' hr).symm⟩

/-- The places of a flag of such a type. -/
theorem isWordPlace (h : IsWordType s w ν) {σ : ∀ i, (Σ r, Fin (ν r i)) ≃ Fin (N i)}
    (hP : ∀ i j, P i (σ i j) = level j) : IsWordPlace s w P where
  exists_eq {i x} hx := by
    obtain ⟨⟨r, a⟩, rfl⟩ := (σ i).surjective x
    rw [hP] at hx ⊢
    obtain ⟨q, hq⟩ := h.exists_block hx
    refine ⟨q, ?_, hq⟩
    by_contra hne
    have h₀ := h.apply_of_ne r q hq (Ne.symm hne)
    have := a.2
    omega
  eq_of_eq {i x y} hx hxy := by
    obtain ⟨⟨r, a⟩, rfl⟩ := (σ i).surjective x
    obtain ⟨⟨r', b⟩, rfl⟩ := (σ i).surjective y
    rw [hP, hP] at hxy
    rw [hP] at hx
    obtain rfl : r = r' := Fin.ext hxy
    obtain ⟨q, hq⟩ := h.exists_block hx
    have ha := a.2
    have hb := b.2
    have hle : ν r i ≤ 1 := by
      by_cases hi : i = w q
      · exact (hi ▸ h.apply_self r q hq).le
      · exact (h.apply_of_ne r q hq hi).le.trans zero_le_one
    rw [show a = b from Fin.ext (by omega)]
  exists_apply q := by
    have hm := h.length_eq
    have hq := h.apply_self ⟨s + q, by omega⟩ q rfl
    exact ⟨σ (w q) ⟨⟨s + q, _⟩, ⟨0, hq ▸ Nat.one_pos⟩⟩, hP _ _⟩

/-- All places of the blocks from `s` on occur. -/
theorem exists_equiv (h : IsWordType s w ν) (hs : s ≤ 1)
    (σ : ∀ i, (Σ r, Fin (ν r i)) ≃ Fin (N i)) (hP : IsWordPlace s w P) (i : I) :
    ∃ τ : (Σ r, Fin (ν r i)) ≃ Fin (N i), ∀ j, P i (τ j) = level j := by
  refine exists_equiv_of_card_le_eq fun r => ?_
  have h₀ : IsWordPlace s w fun i x => level ((σ i).symm x) :=
    h.isWordPlace (σ := σ) fun i j => by rw [Equiv.symm_apply_apply]
  have h₁ : Nat.card {j : Σ r, Fin (ν r i) // r ≤ level j} =
      Nat.card {x // r ≤ level ((σ i).symm x)} :=
    Nat.card_congr ((σ i).subtypeEquiv fun j => by rw [Equiv.symm_apply_apply])
  rw [h₁]
  by_cases hr : s ≤ r
  · rw [h₀.natCard_le hr, hP.natCard_le hr]
  · obtain rfl : r = 0 := by omega
    simp

end IsWordType

end Place

section Cell

variable {I Ω : Type u} [Fintype I] [Finite Ω] [DecidableEq I] {out inn : Ω → I} {m m' n s : ℕ}
  {w w' : Fin n → I} {N : I → ℕ} {P P' Q : ∀ i, Fin (N i) → ℕ} {ν : Fin m → I → ℕ}
  {ν' : Fin m' → I → ℕ} {e σ' : ∀ i, (Σ r, Fin (ν' r i)) ≃ Fin (N i)}
  {σ : ∀ i, (Σ r, Fin (ν r i)) ≃ Fin (N i)} {c : I → I → ℤ}

/-- The degree of a cell. -/
theorem card_add_card_sub (hc : ∀ i j, c i j =
      (if i = j then 2 else 0) - Nat.card {h // s(out h, inn h) = s(i, j)})
    (hloop : ∀ h, out h ≠ inn h) (hs : s ≤ 1) (hP : ∀ i j, P i (σ i j) = level j)
    (hP' : ∀ i j, P' i (σ' i j) = level j) (hQ : ∀ i j, Q i (e i j) = level j)
    (he : ∀ i, Monotone (Q i)) (h : IsWordPlace s w P) (h' : IsWordPlace s w' P')
    (hPQ : ∀ i x, s ≤ P i x ↔ s ≤ Q i x) {u : Equiv.Perm (Fin n)}
    (hu : ∀ q, Q (w q) (h.place q) = s + u q) :
    (Nat.card (ChartIndex out inn ν) : ℤ) + Nat.card (ChartIndex out inn ν') -
        2 * Nat.card (CellIndex out inn e σ' σ) =
      2 * ∑ q, (freeBelow w' (fun q => h'.place q) q : ℤ) - KLRAlgebra.invPairing c w u := by
  have := Fintype.ofFinite Ω
  have hQP' (i : I) : ∑ a, ∑ b, (if Q i a < Q i b then (1 : ℤ) else 0) =
      ∑ a, ∑ b, if P' i a < P' i b then 1 else 0 := by
    rw [← card_pairs (e i) (e i) fun a b => Q i a < Q i b,
      ← card_pairs (σ' i) (σ' i) fun a b => P' i a < P' i b]
    simp_rw [hQ, hP']
  rw [card_chartIndex_eq_sum hP, card_chartIndex_eq_sum hQ, card_cellIndex_eq_sum hP hP' hQ,
    ← h'.sum_freeBelow hs, ← h.sum_inversionCount hs c hPQ hu,
    ← degree_eq hc hloop he (h.eq_iff_eq hs hPQ hu) hQP']
  simp_rw [hQP']

/-- The cells of pairs of flags with a common step whose blocks from there on are lines correspond
to the pairs of places and permutations, and twice the codimension becomes the degree. -/
theorem natCard_cells (hc : ∀ i j, c i j =
      (if i = j then 2 else 0) - Nat.card {h // s(out h, inn h) = s(i, j)})
    (hloop : ∀ h, out h ≠ inn h) (hs : s ≤ 1) (hν : IsWordType s w ν) (hν' : IsWordType s w' ν')
    (σ : ∀ i, (Σ r, Fin (ν r i)) ≃ Fin (N i)) (he : ∀ i, Monotone fun b => level ((e i).symm b))
    (t : ℤ) : Nat.card {p : {p : FlagPlacement N ν' × FlagPlacement N ν // HasCommonStep e s s p} //
      (Nat.card (ChartIndex out inn ν) : ℤ) + Nat.card (ChartIndex out inn ν') -
        2 * Nat.card (CellIndex out inn e p.1.1.equiv p.1.2.equiv) = t} =
      Nat.card (flagCells c N w w' t) := by
  let Q (i : I) (x : Fin (N i)) : ℕ := level ((e i).symm x)
  have hQe (i : I) (j) : Q i (e i j) = level j := congrArg level ((e i).symm_apply_apply j)
  have hQ : IsWordPlace s w' Q := hν'.isWordPlace hQe
  have hP (p : FlagPlacement N ν) : IsWordPlace s w fun i => (p i).1 :=
    hν.isWordPlace fun i => (p i).apply_equiv
  have hP' (p : FlagPlacement N ν') : IsWordPlace s w' fun i => (p i).1 :=
    hν'.isWordPlace fun i => (p i).apply_equiv
  have hPQ (p : FlagPlacement N ν' × FlagPlacement N ν) :
      HasCommonStep e s s p ↔ ∀ i x, s ≤ (p.2 i).1 x ↔ s ≤ Q i x := by
    refine forall_congr' fun i => ((p.2 i).equiv.forall_congr fun {j} => ?_)
    rw [(p.2 i).apply_equiv]
  choose u hu using fun p : {p : FlagPlacement N ν' × FlagPlacement N ν // HasCommonStep e s s p} =>
    (hP p.1.2).exists_perm hQ ((hPQ p.1).1 p.2)
  let f (p : {p : FlagPlacement N ν' × FlagPlacement N ν // HasCommonStep e s s p}) :
      (Fin n → ℕ) × Equiv.Perm (Fin n) := (fun q => (hP' p.1.1).place q, u p)
  have hdeg (p) : (Nat.card (ChartIndex out inn ν) : ℤ) + Nat.card (ChartIndex out inn ν') -
      2 * Nat.card (CellIndex out inn e p.1.1.equiv p.1.2.equiv) =
        2 * ∑ q, (freeBelow w' (f p).1 q : ℤ) - KLRAlgebra.invPairing c w (f p).2 :=
    card_add_card_sub hc hloop hs (fun i => (p.1.2 i).apply_equiv) (fun i => (p.1.1 i).apply_equiv)
      hQe he (hP p.1.2) (hP' p.1.1) ((hPQ p.1).1 p.2) fun q => (hu p q).2
  have hf (p) : ((∀ q, (f p).1 q < N (w' q)) ∧
      ∀ q r, w' q = w' r → (f p).1 q = (f p).1 r → q = r) ∧ ∀ q, w' ((f p).2 q) = w q :=
    ⟨⟨fun q => ((hP' p.1.1).place q).2, fun q r h₁ h₂ => (hP' p.1.1).injective_place
      (sigma_fin_ext h₁ h₂)⟩, fun q => (hu p q).1⟩
  have hinj : Function.Injective f := by
    intro p p' h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    refine Subtype.ext (Prod.ext (funext fun i => Subtype.ext ?_) (funext fun i => Subtype.ext ?_))
    · exact congrFun ((hP' p.1.1).eq_of_place (hP' p'.1.1) hs fun q => Fin.ext (congrFun h₁ q)) i
    · refine congrFun ((hP p.1.2).eq_of_place (hP p'.1.2) hs fun q => hQ.eq_of_eq ?_ ?_) i
      · rw [(hu p q).2]
        omega
      · rw [(hu p q).2, (hu p' q).2, h₂]
  have hsurj (x : (Fin n → ℕ) × Equiv.Perm (Fin n)) (hx : ((∀ q, x.1 q < N (w' q)) ∧
      ∀ q r, w' q = w' r → x.1 q = x.1 r → q = r) ∧ ∀ q, w' (x.2 q) = w q) : ∃ p, f p = x := by
    have hinj' : Function.Injective fun q => (⟨w' q, x.1 q, hx.1.1 q⟩ : Σ i, Fin (N i)) :=
      fun q r h => hx.1.2 q r (congrArg Sigma.fst h)
        (congrArg (fun y : Σ i, Fin (N i) => (y.2 : ℕ)) h)
    have hsurj (h₀ : s = 0) {y : Fin n → Σ i, Fin (N i)} (hy : Function.Injective y) :
        Function.Surjective y := by
      refine (hy.bijective_of_nat_card_le (Nat.card_le_card_of_surjective
        (fun q => (⟨w' q, hQ.place q⟩ : Σ i, Fin (N i))) fun z => ?_)).2
      exact hQ.exists_place_eq (by omega)
    obtain ⟨P', h₁, h₂⟩ := IsWordPlace.exists_of_injective (s := s) (fun _ => rfl) hinj'
      fun h₀ => hsurj h₀ hinj'
    have hinj := hQ.injective_place.comp x.2.injective
    obtain ⟨P, h₃, h₄⟩ := IsWordPlace.exists_of_injective (s := s) hx.2 hinj fun h₀ => hsurj h₀ hinj
    choose τ' hτ' using hν'.exists_equiv hs e h₁
    choose τ hτ using hν.exists_equiv hs σ h₃
    let p : FlagPlacement N ν' × FlagPlacement N ν := (fun i => ⟨P' i, τ' i, funext fun a => by
      simp [← hτ']⟩, fun i => ⟨P i, τ i, funext fun a => by simp [← hτ]⟩)
    have h₅ (q : Fin n) : (⟨w' (x.2 q), hQ.place (x.2 q)⟩ : Σ i, Fin (N i)) =
        ⟨w q, h₃.place q⟩ := h₃.eq_mk_place (h₄ q)
    have hp : HasCommonStep e s s p := (hPQ p).2 fun i a => by
      constructor
      · intro ha
        obtain ⟨q, hq⟩ := h₃.exists_place_eq ha
        have := congrArg (fun y : Σ i, Fin (N i) => Q y.1 y.2) ((h₅ q).trans hq)
        exact (Nat.le_add_right s _).trans ((hQ.apply_place (x.2 q)).symm.trans this).le
      · intro ha
        obtain ⟨q, hq⟩ := hQ.exists_place_eq ha
        obtain ⟨q, rfl⟩ := x.2.surjective q
        have := congrArg (fun y : Σ i, Fin (N i) => P y.1 y.2) ((h₅ q).symm.trans hq)
        exact (Nat.le_add_right s _).trans ((h₃.apply_place q).symm.trans this).le
    refine ⟨⟨p, hp⟩, Prod.ext (funext fun q => ?_) (Equiv.ext fun q => Fin.ext ?_)⟩
    · exact congrArg (fun y : Σ i, Fin (N i) => (y.2 : ℕ)) ((hP' p.1).eq_mk_place (h₂ q)).symm
    · have := congrArg (fun y : Σ i, Fin (N i) => Q y.1 y.2) (h₅ q)
      have := (hQ.apply_place (x.2 q)).symm.trans (this.trans (hu ⟨p, hp⟩ q).2)
      exact (Nat.add_left_cancel this).symm
  refine Nat.card_congr (.ofBijective (fun p => ⟨f p.1, (hf p.1).1, (hf p.1).2,
    (hdeg p.1).symm.trans p.2⟩) ⟨fun p p' h => ?_, fun x => ?_⟩)
  · exact Subtype.ext (hinj (congrArg Subtype.val h))
  · obtain ⟨p, hp⟩ := hsurj x ⟨x.2.1, x.2.2.1⟩
    refine ⟨⟨p, (hdeg p).trans ?_⟩, Subtype.ext hp⟩
    rw [hp]
    exact x.2.2.2

end Cell

section Paving

variable {I Ω : Type u} [Fintype I] [Finite Ω] [DecidableEq I] {out inn : Ω → I} {k : Type u}
  [Field k] {m m' n : ℕ} {w w' : Fin n → I} {N : I → ℕ} {ν : Fin m → I → ℕ} {ν' : Fin m' → I → ℕ}
  {Y Z : Scheme.{u}} {q : flagScheme out inn k N ν ⟶ Y}
  {q' : flagScheme out inn k N ν' ⟶ Y} {a : Z ⟶ flagScheme out inn k N ν}
  {a' : Z ⟶ flagScheme out inn k N ν'}

/-- A numbering of the members of an adapted basis in the order of the blocks. -/
theorem exists_monotone_level {n : ℕ} {μ : Fin m → ℕ} (h : ∑ r, μ r = n) :
    ∃ e : (Σ r, Fin (μ r)) ≃ Fin n, Monotone fun b => level (e.symm b) := by
  let e := finSigmaFinEquiv.trans (finCongr h)
  refine ⟨e.trans (Tuple.sort fun b => level (e.symm b)).symm, ?_⟩
  exact Tuple.monotone_sort fun b => level (e.symm b)

/-- **The pairs of stable flags with a common step whose blocks from there on are lines** form a
scheme that is paved by affine spaces. Each of them lies over an affine chart of the scheme of the
second flags, and their number in each codimension is that of the cells of the two words. -/
theorem exists_wordPaving (hloop : ∀ h, out h ≠ inn h) (hN : ∀ i, ∑ r, ν r i = N i)
    (hN' : ∀ i, ∑ r, ν' r i = N i) {s : ℕ} (hs : s ≤ 1) (hν : IsWordType s w ν)
    (hν' : IsWordType s w' ν') (hZ : IsPullback a a' q q') {hm : s < m + 1} {hm' : s < m' + 1}
    (hq : ∀ ⦃T : Scheme.{u}⦄ (f : T ⟶ flagScheme out inn k N ν)
      (f' : T ⟶ flagScheme out inn k N ν'), f ≫ q = f' ≫ q' ↔
        f ≫ flagMap out inn k N ν = f' ≫ flagMap out inn k N ν' ∧
          ∀ i t, (flagPoint f i).sub t ⟨s, hm⟩ = (flagPoint f' i).sub t ⟨s, hm'⟩) :
    ∃ (ι : Type u) (E : ι → Type u) (ψ : ∀ i, 𝔸(E i; Spec (.of k)) ⟶ Z), IsPaving ψ ∧
      (∀ i, Finite (E i) ∧
        ∃ (φ : 𝔸(ChartIndex out inn ν'; Spec (.of k)) ⟶ flagScheme out inn k N ν')
          (g : 𝔸(E i; Spec (.of k)) ⟶ 𝔸(ChartIndex out inn ν'; Spec (.of k))),
          IsOpenImmersion φ ∧ g ≫ φ = ψ i ≫ a' ∧
          g ≫ (𝔸(ChartIndex out inn ν'; Spec (.of k)) ↘ Spec (.of k)) =
            (𝔸(E i; Spec (.of k)) ↘ Spec (.of k))) ∧
      ∀ t : ℤ, Nat.card {i // (Nat.card (ChartIndex out inn ν) : ℤ) +
          Nat.card (ChartIndex out inn ν') - 2 * Nat.card (E i) = t} =
        Nat.card (flagCells (graphCartanDatum out inn hloop).pairing N w w' t) := by
  choose σ hσ using fun i => exists_monotone_level (hN i)
  choose e he using fun i => exists_monotone_level (hN' i)
  obtain ⟨ψ, hψ, h⟩ := exists_stepPaving hZ hq he
  refine ⟨_, _, ψ, hψ, fun p => ⟨inferInstance, ?_⟩, fun t => ?_⟩
  · obtain ⟨φ, hφ, hover, -, hfac⟩ := exists_flagChart (out := out) (inn := inn) (k := k)
      p.1.1.equiv
    obtain ⟨g, hg⟩ := hfac (ψ p ≫ a') _ (h p).2.snd
    refine ⟨φ, g, hφ, hg, ?_⟩
    rw [← hover, ← Category.assoc, hg, ← (h p).1, Category.assoc (ψ p ≫ a')]
  · exact natCard_cells (fun i j => by simp [QuantumGroup.CartanDatum.pairing, graphCartanDatum])
      hloop hs hν hν' σ he t

end Paving

end ComparisonTheorems.GeometricCanonicalBasis
