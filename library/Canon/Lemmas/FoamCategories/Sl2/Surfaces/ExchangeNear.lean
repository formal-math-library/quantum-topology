/-
The surface of the exchange of two rungs at neighbouring nodes acts like the foam.
-/
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.Exchange
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.TripleTables

/-!
# The exchange of rungs at neighbouring nodes on coloured ladders

* `FoamCat.Sl2.exchangeSum_near`: the two membranes of the exchange act on coloured ladders like the
  foam.
-/

open PresentedBicategory GlFoam GlFoam.Brick
open Finsupp (single)
open MvPolynomial (X)

noncomputable section

namespace FoamCat.Sl2

set_option maxSynthPendingDepth 3

variable {m : ℕ} {K : Type*} [Field K] {φ : MvPolynomial (Fin 2) ℤ →+* K} {ℓ : Labels m}
  {w w' : Rows m} {H H' H'' : ℤ × ℤ →₀ ℤ} {b g : Fin 2 → ℤ × ℤ →₀ ℤ} {n : ℕ} {j : ℤ}
  {c : Fin 2 → ℤ} {U M M' D : TripleState} {k : Bool} {a : Step m}

/-- The pigments on three successive uprights. -/
def tripleAt (hn : n + 2 < m) (R : Colouring m) : TripleState :=
  ((R false ⟨n, by omega⟩, R false ⟨n + 1, by omega⟩, R false ⟨n + 2, hn⟩),
    (R true ⟨n, by omega⟩, R true ⟨n + 1, by omega⟩, R true ⟨n + 2, hn⟩))

theorem pigment_tripleAt (hn : n + 2 < m) (R : Colouring m) (p : Bool) :
    (tripleAt hn R).pigment p =
      (R p ⟨n, by omega⟩, R p ⟨n + 1, by omega⟩, R p ⟨n + 2, hn⟩) := by
  cases p <;> rfl

/-- Two of the three uprights are those at a node. -/
theorem pairState_tripleAt (hn : n + 2 < m) (hk : (a.2 : ℕ) = n + k.toNat) (R : Colouring m) :
    (tripleAt hn R).pairState k = pairAt a.2 R := by
  cases k <;> simp only [Bool.toNat_false, Bool.toNat_true, add_zero] at hk <;>
    simp [tripleAt, pairAt, TripleState.pairState, TripleState.pair, Step.left, Step.right, hk]

theorem canMove_iff_tripleAt (hn : n + 2 < m) (hk : (a.2 : ℕ) = n + k.toNat) {p : Bool}
    {R : Colouring m} :
    Colouring.CanMove a p R ↔ TripleState.CanMove k a.dir p (tripleAt hn R) := by
  rw [canMove_iff, ← pairState_tripleAt hn hk]
  cases p <;> rfl

theorem tripleAt_move (hn : n + 2 < m) (hk : (a.2 : ℕ) = n + k.toNat) (p : Bool)
    (R : Colouring m) :
    tripleAt hn (Colouring.move a p R) = (tripleAt hn R).put k p a.dir := by
  cases k <;> simp only [Bool.toNat_false, Bool.toNat_true, add_zero] at hk <;>
  rcases Int.units_eq_one_or a.1 with h | h <;> cases p <;>
    simp [tripleAt, Colouring.move, Step.source, Step.target, Step.dir, TripleState.put,
      PairState.only, h, hk, Step.left, Step.right, show (-1 : ℤˣ) ≠ 1 by decide,
      show ¬n = n + 1 + 1 by omega]

/-- The heights of a family in the columns round three uprights, with the heights `c` on the left of
them, are those of the states `U` above, `M` at and `D` below the level `j`. -/
structure IsTriplePicture (b : Fin 2 → ℤ × ℤ →₀ ℤ) (n : ℕ) (j : ℤ) (c : Fin 2 → ℤ)
    (U M D : TripleState) : Prop where
  /-- The heights above. -/
  above : ∀ x (i : Fin 4), b x ((n : ℤ) + (i : ℕ), j - 1) =
    TripleState.height (U.pigment (finTwoEquiv x)) i + c x
  /-- The heights at the level. -/
  beside : ∀ x (i : Fin 4), b x ((n : ℤ) + (i : ℕ), j) =
    TripleState.height (M.pigment (finTwoEquiv x)) i + c x
  /-- The heights below. -/
  below : ∀ x (i : Fin 4), b x ((n : ℤ) + (i : ℕ), j + 1) =
    TripleState.height (D.pigment (finTwoEquiv x)) i + c x

namespace IsTriplePicture

/-- The heights of the neighbours. -/
theorem ring_eq (h : IsTriplePicture b n j c U M D) (hk : (a.2 : ℕ) = n + k.toNat) (x : Fin 2)
    (i : Fin 6) : b x (hexNeighbour (((a.2 : ℕ) : ℤ) + 1, j) i) =
      TripleState.ring k (U.pigment (finTwoEquiv x)) (M.pigment (finTwoEquiv x))
        (D.pigment (finTwoEquiv x)) i + c x := by
  have h₁ := fun (i : Fin 4) {z : ℤ} (hz : z = n + (i : ℕ)) =>
    (congrArg (fun z => b x (z, j - 1)) hz).trans (h.above x i)
  have h₂ := fun (i : Fin 4) {z : ℤ} (hz : z = n + (i : ℕ)) =>
    (congrArg (fun z => b x (z, j)) hz).trans (h.beside x i)
  have h₃ := fun (i : Fin 4) {z : ℤ} (hz : z = n + (i : ℕ)) =>
    (congrArg (fun z => b x (z, j + 1)) hz).trans (h.below x i)
  cases k <;> simp only [Bool.toNat_false, Bool.toNat_true] at hk <;> fin_cases i
  · exact h₁ 1 (by simp [hk])
  · exact h₁ 2 (by simp [hk]; ring)
  · exact h₂ 2 (by simp [hk]; ring)
  · exact h₃ 1 (by simp [hk])
  · exact h₃ 0 (by simp [hk])
  · exact h₂ 0 (by simp [hk])
  · exact h₁ 2 (by simp [hk]; ring)
  · exact h₁ 3 (by simp [hk]; ring)
  · exact h₂ 3 (by simp [hk]; ring)
  · exact h₃ 2 (by simp [hk]; ring)
  · exact h₃ 1 (by simp [hk])
  · exact h₂ 1 (by simp [hk])

/-- The height of the brick. -/
theorem mid_eq (h : IsTriplePicture b n j c U M D) (hk : (a.2 : ℕ) = n + k.toNat) (x : Fin 2) :
    b x (((a.2 : ℕ) : ℤ) + 1, j) =
      TripleState.height (M.pigment (finTwoEquiv x)) (TripleState.column k) + c x := by
  rw [← h.beside x, hk]
  cases k <;> simp [TripleState.column, add_assoc]

/-- The pigments that can move are seen in the picture. -/
theorem fits_iff (h : IsTriplePicture b n j c U M D) (hk : (a.2 : ℕ) = n + k.toNat)
    (hb : IsHeightFamily H b) (q : Bool) : IsHeightFamily
      (H + single (((a.2 : ℕ) : ℤ) + 1, j) (a.1 : ℤ)) (moved b a j q) ↔
        TripleState.Fits k q (dirSign a.dir) U M D := by
  rw [dirSign_dir]
  exact isHeightFamily_raise_single_iff hb (h.ring_eq hk)
    (g := fun p => TripleState.height (M.pigment p) (TripleState.column k)) (h.mid_eq hk) q _

/-- The value of the weight of a membrane is seen in the picture. -/
theorem specialValue_moved (hφ : φ (X 0) ≠ φ (X 1)) (h : IsTriplePicture b n j c U M D)
    (hk : (a.2 : ℕ) = n + k.toNat) {q : Bool} (h' : IsTriplePicture (moved b a j q) n j c U M' D) :
    specialValue φ (stepWeight (((a.2 : ℕ) : ℤ) + 1, j) b (moved b a j q)) =
      expValue (φ (X 0) - φ (X 1)) (TripleState.stepExp k (c 1 % 2) U M M' D) :=
  specialValue_eq_ringExp hφ (h.ring_eq hk)
    (g := fun p => TripleState.height (M.pigment p) (TripleState.column k)) (h.mid_eq hk)
    (fun _ _ hr => raise_apply_of_ne _ _ _ hr)
    (g' := fun p => TripleState.height (M'.pigment p) (TripleState.column k)) (h'.mid_eq hk)

/-- The heights on the left of the uprights. -/
theorem left_eq (h : IsTriplePicture b n j c U M D) (x : Fin 2) :
    b x (n, j) = c x ∧ b x (n, j + 1) = c x := by
  have h₁ := h.beside x 0
  have h₂ := h.below x 0
  simp only [Fin.val_zero, Nat.cast_zero, add_zero] at h₁ h₂
  exact ⟨h₁.trans (by simp [TripleState.height]), h₂.trans (by simp [TripleState.height])⟩

end IsTriplePicture

/-- The heights in the columns round three uprights. -/
theorem IsColoured.apply_triple {R : Colouring m} (h : IsColoured b j R) (hn : n + 2 < m)
    (x : Fin 2) (i : Fin 4) : b x ((n : ℤ) + (i : ℕ), j) =
      TripleState.height ((tripleAt hn R).pigment (finTwoEquiv x)) i + b x (n, j) := by
  have h₀ := h x ⟨n, by omega⟩
  have h₁ := h x ⟨n + 1, by omega⟩
  have h₂ := h x ⟨n + 2, hn⟩
  push_cast at h₁ h₂
  rw [show (n : ℤ) + 1 + 1 = n + 2 by ring] at h₁
  rw [show (n : ℤ) + 2 + 1 = n + 3 by ring] at h₂
  rw [pigment_tripleAt]
  fin_cases i
  · simp [TripleState.height]
  · simpa [TripleState.height, add_comm] using h₀
  · simp only [TripleState.height, Fin.reduceFinMk, Matrix.cons_val]
    push_cast
    linarith
  · simp only [TripleState.height, Fin.reduceFinMk, Matrix.cons_val]
    push_cast
    linarith

/-- The picture of three levels that have one height on the left of the uprights. -/
theorem isTriplePicture {L M R : Colouring m} (hn : n + 2 < m) (hL : IsColoured b (j - 1) L)
    (hM : IsColoured b j M) (hR : IsColoured b (j + 1) R) (h₁ : ∀ x, b x (n, j - 1) = c x)
    (h₂ : ∀ x, b x (n, j) = c x) (h₃ : ∀ x, b x (n, j + 1) = c x) :
    IsTriplePicture b n j c (tripleAt hn L) (tripleAt hn M) (tripleAt hn R) :=
  ⟨fun x i => by rw [hL.apply_triple hn, h₁], fun x i => by rw [hM.apply_triple hn, h₂],
    fun x i => by rw [hR.apply_triple hn, h₃]⟩

/-- The picture after a pigment is moved between two of the uprights. -/
theorem IsTriplePicture.moved {M : Colouring m} {hn : n + 2 < m}
    (h : IsTriplePicture b n j c U (tripleAt hn M) D) (hk : (a.2 : ℕ) = n + k.toNat)
    (hM : IsColoured b j M) {q : Bool} (hq : Colouring.CanMove a q M) :
    IsTriplePicture (moved b a j q) n j c U (tripleAt hn (Colouring.move a q M)) D := by
  refine ⟨fun x i => ?_, fun x i => ?_, fun x i => ?_⟩
  · rw [FoamCat.Sl2.moved, raise_apply_of_ne _ _ _ (by simp), h.above]
  · rw [(hM.moved hq).apply_triple hn x i, FoamCat.Sl2.moved,
      raise_apply_of_ne _ _ _ (by rw [hk]; simp; omega), (h.left_eq x).1]
  · rw [FoamCat.Sl2.moved, raise_apply_of_ne _ _ _ (by simp), h.below]

/-- The factor of a coloured rung labelled `1` is seen on three uprights below it. -/
theorem IsColoured.rungGauge_triple {δ : K} {R : Colouring m} (h : IsColoured b j R)
    (hn : n + 2 < m) (hk : (a.2 : ℕ) = n + k.toNat) : rungGauge δ b j (.single a) =
      expValue δ (PairState.gaugeExp ((b 1 (n, j) + TripleState.offset k (tripleAt hn R)) % 2) a.dir
        ((tripleAt hn R).pairState k)) := by
  have e := h.levelColouring_eq
  rw [pairState_tripleAt hn hk, ← e]
  refine rungGauge_single ?_
  rw [e, ← pairState_tripleAt hn hk]
  have := h.apply_triple hn 1 (TripleState.column k)
  rw [hk]
  cases k
  · refine this.trans ?_
    simp [TripleState.height, TripleState.column, TripleState.pairState, TripleState.pair,
      TripleState.offset, TripleState.pigment, finTwoEquiv]
  · rw [show ((n + Bool.toNat true : ℕ) : ℤ) + 1 = n + (TripleState.column true : ℕ) by
      simp [TripleState.column, add_assoc], this]
    simp [TripleState.height, TripleState.column, TripleState.pairState, TripleState.pair,
      TripleState.offset, TripleState.pigment, finTwoEquiv]
    ring

/-- The labels below a rung that can be exchanged. -/
theorem isLabelled_tripleAt {R : Colouring m} (hn : n + 2 < m) (hk : (a.2 : ℕ) = n + k.toNat)
    (hH : Shows ℓ (w ++ some (.single a) :: w') H)
    (hR : ∀ s : Fin m, H (((s : ℕ) : ℤ) + 1, (w.length : ℤ) + 1) =
      H ((s : ℕ), (w.length : ℤ) + 1) + ((R false s).toNat + (R true s).toNat)) :
    TripleState.IsLabelled k a.dir (tripleAt hn R) := by
  obtain ⟨ℓ', -, e⟩ := hH.succ (j := w.length) (by simp)
  have l₁ := e (Step.left (1, a.2))
  have r₁ := e (Step.right (1, a.2))
  have l₂ := hR (Step.left (1, a.2))
  have r₂ := hR (Step.right (1, a.2))
  have hl := (ℓ' (Step.left (1, a.2))).2
  have hr := (ℓ' (Step.right (1, a.2))).2
  have c₀ := hH.sub_row (i := a.2) (by omega)
  have c₁ := hH.sub_row (i := a.2 + 1) (by omega)
  have c₂ := hH.sub_row (i := a.2 + 1 + 1) (by omega)
  have key : TripleState.IsLabelled k a.dir (tripleAt hn R) ↔
      1 ≤ (R false a.source).toNat + (R true a.source).toNat ∧
        (R false a.target).toNat + (R true a.target).toNat ≤ 1 := by
    unfold TripleState.IsLabelled
    have e := pairState_tripleAt hn hk R
    rw [TripleState.pairState, pairAt, Prod.mk.injEq] at e
    rw [e.1, e.2]
    rcases Int.units_eq_one_or a.1 with h | h <;>
      simp [Step.dir, Step.source, Step.target, h, show (-1 : ℤˣ) ≠ 1 by decide, Step.left,
        Step.right]
  rw [key]
  simp only [Option.elim_some, Rung.step, Rung.label, Step.left, Step.right, Nat.left_eq_add,
    one_ne_zero, if_false, if_true, Nat.add_eq_left] at l₁ r₁ l₂ r₂ hl hr c₀ c₁ c₂
  push_cast at l₁ r₁ l₂ r₂ c₀ c₁ c₂
  rcases Int.units_eq_one_or a.1 with h | h <;>
    simp only [Step.source, Step.target, h, if_true, show (-1 : ℤˣ) ≠ 1 by decide, if_false,
      Units.val_one, Units.val_neg, Step.left, Step.right] at c₁ ⊢ <;> omega

/-- Two rungs at neighbouring nodes that follow each other. -/
theorem target_eq_source_iff {b : Step m} (hk : (a.2 : ℕ) = n + k.toNat)
    (hk' : (b.2 : ℕ) = n + (!k).toNat) : a.target = b.source ↔ a.dir = b.dir ∧ k = a.dir := by
  rcases Int.units_eq_one_or a.1 with ha | ha <;> rcases Int.units_eq_one_or b.1 with hb | hb <;>
    cases k <;> simp [Step.target, Step.source, Step.dir, ha, hb, Fin.ext_iff, Step.left,
      Step.right, hk, hk', show (-1 : ℤˣ) ≠ 1 by decide] <;> omega

/-- The two membranes of the exchange of two rungs at neighbouring nodes act on coloured ladders
like the foam. -/
theorem exchangeSum_near (hφ : φ (X 0) ≠ φ (X 1)) {a b : Step m} (hab : a.Near b)
    (hH : Shows ℓ (w ++ [some (.single a), some (.single b)] ++ w') H)
    (hH'' : Shows ℓ (w ++ [some (.single b), some (.single a)] ++ w') H'')
    (h' : H' = H + single (((b.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1) (b.reverse.1 : ℤ))
    (h'' : H'' = H' + single (((a.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1) (a.1 : ℤ))
    {f : Fin 2 → ℤ × ℤ →₀ ℤ} (hf : IsHeightFamily H f) : exchangeSum φ H' H'' f a b w.length =
      rowGauge (φ (X 0) - φ (X 1)) f [some (.single a), some (.single b)] w.length •
        Colouring.pieceValue (dotVar φ) (.exchange a b)
          (rowPath f [some (.single a), some (.single b)] w.length) := by
  obtain ⟨n, k, hk, hk'⟩ : ∃ n, ∃ k : Bool, (a.2 : ℕ) = n + k.toNat ∧
      (b.2 : ℕ) = n + (!k).toNat := by
    rcases hab with h | h
    exacts [⟨b.2, true, by simpa using h, by simp⟩, ⟨a.2, false, by simp, by simpa using h⟩]
  have hn : n + 2 < m := by
    have := a.2.2
    have := b.2.2
    cases k <;> simp at hk hk' <;> omega
  have e₂ : (w.length : ℤ) + 1 + 1 = w.length + 2 := by ring
  have e₀ : (w.length : ℤ) + 1 - 1 = w.length := by ring
  have hHa : Shows ℓ (w ++ some (.single a) :: (some (.single b) :: w')) H := by simpa using hH
  have hHb : Shows ℓ ((w ++ [some (.single a)]) ++ some (.single b) :: w') H := by simpa using hH
  have cL : IsColoured f _ _ := isColoured_levelColouring hf hH (j := w.length) (by simp)
  have cM : IsColoured f _ _ := isColoured_levelColouring hf hH (j := w.length + 1) (by simp)
  have cR : IsColoured f _ _ := isColoured_levelColouring hf hH (j := w.length + 2) (by simp)
  push_cast at cM cR
  obtain ⟨p, hp, hL⟩ := rungMove_levelColouring hf hHa
  obtain ⟨q, hq, hM⟩ : Colouring.rungMove (.single b)
      (levelColouring m f ((w.length : ℤ) + 1)) (levelColouring m f ((w.length : ℤ) + 2)) := by
    have := rungMove_levelColouring hf hHb
    simpa [e₂] using this
  have n₀ : ∀ x, f x (n, w.length) = f x (n, (w.length : ℤ) + 1) := fun x =>
    apply_row_of_ne hf hHa x (by omega) (by rintro r ⟨⟩; simp [Rung.step]; omega)
  have n₂ : ∀ x, f x (n, (w.length : ℤ) + 2) = f x (n, (w.length : ℤ) + 1) := fun x => by
    have := apply_row_of_ne hf hHb x (i := n) (by omega) (by rintro r ⟨⟩; simp [Rung.step]; omega)
    simpa [e₂] using this.symm
  have h₀ := isTriplePicture hn (c := fun x => f x (n, (w.length : ℤ) + 1)) (by rwa [e₀]) cM
    (by rwa [e₂]) (by simpa [e₀] using n₀) (fun _ => rfl) (by simpa [e₂] using n₂)
  have hlab : TripleState.IsLabelled k a.dir
      (tripleAt hn (levelColouring m f ((w.length : ℤ) + 2))) := by
    refine isLabelled_tripleAt hn hk (w := w ++ [some (.single b)]) (w' := w')
      (by simpa using hH'') fun s => ?_
    have hs : ∀ r, H r = f 0 r + f 1 r := fun r => by
      rw [← hf.1, Fin.sum_univ_two, Finsupp.add_apply]
    have h₁ : f 0 _ = _ + ((_ : ℕ) : ℤ) := cR 0 s
    have h₂ : f 1 _ = _ + ((_ : ℕ) : ℤ) := cR 1 s
    have hj : (w.length : ℤ) + 2 ≠ w.length + 1 := by omega
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.cast_add, Nat.cast_one,
      zero_add, e₂, h'', h', Finsupp.add_apply, Finsupp.single_apply, Prod.mk.injEq, hj.symm,
      and_false, if_false, add_zero, hs, h₁, h₂]
    exact add_add_add_comm _ _ _ _
  have lev : ∀ q p (j : ℤ), j ≠ (w.length : ℤ) + 1 →
      levelColouring m (moved (moved f b.reverse ((w.length : ℤ) + 1) q) a
        ((w.length : ℤ) + 1) p) j = levelColouring m f j := fun q p j hj => by
    rw [moved, levelColouring_raise_of_ne hj, moved, levelColouring_raise_of_ne hj]
  have g₁ := cM.rungGauge_triple (δ := φ (X 0) - φ (X 1)) hn hk
  have g₂ := cR.rungGauge_triple (δ := φ (X 0) - φ (X 1)) hn hk'
  simp only [exchangeSum, exchanged, rowPath, rowGauge, Colouring.pieceValue, e₂, mul_one,
    lev _ _ w.length (by omega),
    lev _ _ ((w.length : ℤ) + 2) (by omega), g₁, g₂, Finset.smul_sum]
  rw [Finset.sum_comm]
  generalize levelColouring m f w.length = L at *
  generalize levelColouring m f ((w.length : ℤ) + 1) = M at *
  generalize levelColouring m f ((w.length : ℤ) + 2) = R at *
  refine Finset.sum_congr rfl fun p' _ => Finset.sum_congr rfl fun q' _ => ?_
  have hM' : Colouring.CanMove b.reverse q M := hM ▸ Colouring.canMove_reverse_move
  have hMR : Colouring.move b.reverse q M = R := by rw [hM, Colouring.move_reverse_move hq]
  have c₁ := cM.moved hM'
  have h₁ := h₀.moved (a := b.reverse) hk' cM hM'
  rw [hMR] at c₁ h₁
  have tM : tripleAt hn M = (tripleAt hn R).put (!k) q b.dir := by rw [hM, tripleAt_move hn hk']
  have tL : tripleAt hn L = (tripleAt hn M).put k p a.dir := by rw [hL, tripleAt_move hn hk]
  have m₁ := (canMove_iff_tripleAt hn hk').1 hq
  have m₂ := (canMove_iff_tripleAt hn hk).1 hp
  rw [tM] at m₂ tL
  rw [tL, tM] at h₀
  rw [tL] at h₁
  have hfit : (IsHeightFamily H' (moved f b.reverse ((w.length : ℤ) + 1) q') ∧ IsHeightFamily H''
      (moved (moved f b.reverse ((w.length : ℤ) + 1) q') a ((w.length : ℤ) + 1) p')) ↔
        q' = q ∧ p' = p ∧ Colouring.CanMove a p R := by
    have A := h₀.fits_iff (a := b.reverse) hk' hf q'
    change IsHeightFamily (H + single (((b.2 : ℕ) : ℤ) + 1, _) _) _ ↔ _ at A
    rw [← h', dir_reverse] at A
    have B := fun h => h₁.fits_iff (a := a) hk (hb := h) p' (H := H')
    rw [← h''] at B
    have F := TripleState.fits_exchange k a.dir b.dir p q p' (tripleAt hn R) m₁ m₂ hlab
    rw [← canMove_iff_tripleAt hn hk] at F
    constructor
    · rintro ⟨h, h₂⟩
      obtain rfl := TripleState.eq_of_fits _ _ _ _ _ _ _ m₁ m₂ hlab (A.1 h)
      exact ⟨rfl, F.1 ⟨A.1 h, (B h).1 h₂⟩⟩
    · rintro ⟨rfl, h⟩
      obtain ⟨h₂, h₃⟩ := F.2 h
      exact ⟨A.2 h₂, (B (A.2 h₂)).2 h₃⟩
  have hmove : (M = Colouring.move b q' R ∧ L = Colouring.move a p' M ∧ Colouring.CanMove a p' R) ↔
      q' = q ∧ p' = p ∧ Colouring.CanMove a p R := by
    constructor
    · rintro ⟨e₁, e₂, h⟩
      obtain rfl := Colouring.move_inj_pigment hq (hM.symm.trans e₁)
      obtain rfl := Colouring.move_inj_pigment hp (hL.symm.trans e₂)
      exact ⟨rfl, rfl, h⟩
    · rintro ⟨rfl, rfl, h⟩
      exact ⟨hM, hL, h⟩
  by_cases hc : q' = q ∧ p' = p ∧ Colouring.CanMove a p R
  · refine (if_pos (hfit.2 hc)).trans ?_
    rw [if_pos (hmove.2 hc), Finsupp.smul_single]
    obtain ⟨rfl, rfl, h⟩ := hc
    have c₂ := c₁.moved h
    have h₂ := h₁.moved hk c₁ h
    have cR₂ := (cR.moved_of_ne (a := b.reverse) (i := (w.length : ℤ) + 1) (q := q')
      (by simp)).moved_of_ne (a := a) (i := (w.length : ℤ) + 1) (q := p') (by simp)
    have g₃ := c₂.rungGauge_triple (δ := φ (X 0) - φ (X 1)) hn hk'
    have g₄ := cR₂.rungGauge_triple (δ := φ (X 0) - φ (X 1)) hn hk
    have hδ : φ (X 0) - φ (X 1) ≠ 0 := sub_ne_zero.2 hφ
    rw [c₂.levelColouring_eq]
    congr 1
    rw [show specialValue φ (stepWeight (((b.2 : ℕ) : ℤ) + 1, (w.length : ℤ) + 1) f _) = _ from
      h₀.specialValue_moved (a := b.reverse) hφ hk' h₁, h₁.specialValue_moved hφ hk h₂]
    have l₂ := h₂.left_eq 1
    rw [e₂] at l₂
    obtain ⟨r, hr⟩ := exists_fin_two (f 1 (n, (w.length : ℤ) + 1))
    have hr' : ∀ z, (f 1 (n, (w.length : ℤ) + 1) + z) % 2 = (((r : ℕ) : ℤ) + z) % 2 := fun z => by
      omega
    rw [g₃, g₄, l₂.1, l₂.2, n₂, tripleAt_move hn hk, tM, hr]
    simp only [hr']
    have E := (TripleState.stepExp_exchange r k a.dir b.dir p' q' (tripleAt hn R) m₁ m₂
      ((canMove_iff_tripleAt hn hk).1 h)).expValue_eq (φ (X 0) - φ (X 1))
    simp only [expValue_add hδ] at E
    rw [E, smul_eq_mul]
    congr 1
    have hiff := target_eq_source_iff hk hk'
    simp only [hiff]
    split_ifs with hs
    · rw [(Bool.eq_or_eq_not p' q').resolve_left fun e => ?_, across_dotVar]
      have := h.2
      rw [hiff.2 hs, e, hq.1] at this
      exact Bool.noConfusion this
    · exact expValue_zero _
  · refine (if_neg (mt hfit.1 hc)).trans ?_
    rw [if_neg (mt hmove.1 hc), smul_zero]

end FoamCat.Sl2
