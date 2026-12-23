/-
The heights round a membrane between two uprights.
-/
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.Levels
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.PairTables
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickStepFamilies

/-!
# The heights round a membrane between two uprights

* `FoamCat.Sl2.IsPicture`: the heights round a brick between two uprights.
-/

open PresentedBicategory GlFoam GlFoam.Brick
open Finsupp (single)
open MvPolynomial (X)

noncomputable section

namespace FoamCat.Sl2

set_option maxSynthPendingDepth 3

variable {m : ℕ} {K : Type*} [Field K]

/-- The value of two exponents, of `-1` and of the difference of the variables. -/
def expValue (δ : K) (e : ℤ × ℤ) : K := (-1) ^ e.1 * δ ^ e.2

/-- Exponents add in products. -/
theorem expValue_add {δ : K} (hδ : δ ≠ 0) (e e' : ℤ × ℤ) :
    expValue δ (e + e') = expValue δ e * expValue δ e' := by
  simp only [expValue, Prod.fst_add, Prod.snd_add, zpow_add₀ hδ,
    zpow_add₀ (neg_ne_zero.2 (one_ne_zero (α := K)))]
  ring

/-- The sign depends on the parity of its exponent. -/
theorem neg_one_zpow_congr {n n' : ℤ} (h : (n - n') % 2 = 0) : (-1 : K) ^ n = (-1) ^ n' := by
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h
  rw [show n = n' + 2 * k by omega, zpow_add₀ (neg_ne_zero.2 one_ne_zero), zpow_mul]
  norm_num

/-- Equivalent exponents have one value. -/
theorem SameExp.expValue_eq {e e' : ℤ × ℤ} (h : SameExp e e') (δ : K) :
    expValue δ e = expValue δ e' := by
  rw [expValue, expValue, neg_one_zpow_congr h.1, h.2]

/-- The direction of a step: `true` if it leads to the left. -/
def Step.dir (a : Step m) : Bool := decide (a.1 = 1)

/-- The pigments on the two uprights at a node. -/
def pairAt (n : Fin (m - 1)) (R : Colouring m) : PairState :=
  ((R false (Step.left (1, n)), R false (Step.right (1, n))),
    (R true (Step.left (1, n)), R true (Step.right (1, n))))

theorem pigment_pairAt (n : Fin (m - 1)) (R : Colouring m) (p : Bool) :
    (pairAt n R).pigment p = (R p (Step.left (1, n)), R p (Step.right (1, n))) := by
  cases p <;> rfl

/-- A pigment can move if it is on the source alone. -/
theorem canMove_iff {a : Step m} {p : Bool} {R : Colouring m} :
    Colouring.CanMove a p R ↔ (pairAt a.2 R).pigment p = PairState.only (!a.dir) := by
  rw [pigment_pairAt]
  rcases Int.units_eq_one_or a.1 with h | h <;>
    simp [Colouring.CanMove, Step.source, Step.target, Step.dir, PairState.only, h, Step.left,
      Step.right, show (-1 : ℤˣ) ≠ 1 by decide, and_comm]

/-- A pigment that moves is then on the target alone. -/
theorem pairAt_move (a : Step m) (p : Bool) (R : Colouring m) :
    pairAt a.2 (Colouring.move a p R) = (pairAt a.2 R).put p a.dir := by
  rcases Int.units_eq_one_or a.1 with h | h <;> cases p <;>
    simp [pairAt, Colouring.move, Step.source, Step.target, Step.dir, PairState.put, PairState.only,
      h, Step.left, Step.right, show (-1 : ℤˣ) ≠ 1 by decide]

/-- The heights of a family at and round the brick `p` between two uprights, with the heights `c` on
the left of both, are those of the states `U` above, `M` beside and `D` below it. -/
structure IsPicture (b : Fin 2 → ℤ × ℤ →₀ ℤ) (p : ℤ × ℤ) (c : Fin 2 → ℤ) (U M D : PairState) :
    Prop where
  /-- The heights of the neighbours. -/
  ring_eq : ∀ x k, b x (hexNeighbour p k) = PairState.ring (U.pigment (finTwoEquiv x))
    (M.pigment (finTwoEquiv x)) (D.pigment (finTwoEquiv x)) k + c x
  /-- The height of the brick. -/
  mid_eq : ∀ x, b x p = (M.pigment (finTwoEquiv x)).1.toNat + c x

variable {b a : Fin 2 → ℤ × ℤ →₀ ℤ} {p : ℤ × ℤ} {c : Fin 2 → ℤ} {U M M' D : PairState}
  {H : ℤ × ℤ →₀ ℤ}

/-- The neighbours of a brick are other bricks. -/
theorem hexNeighbour_ne (p : ℤ × ℤ) (k : Fin 6) : hexNeighbour p k ≠ p := by
  fin_cases k <;> simp [hexNeighbour, Prod.ext_iff]

/-- The pigments that can move are seen in the heights round a brick. -/
theorem isHeightFamily_raise_single_iff (hb : IsHeightFamily H b) {G : Bool → Fin 6 → ℤ}
    {g : Bool → ℤ} (hG : ∀ x k, b x (hexNeighbour p k) = G (finTwoEquiv x) k + c x)
    (hg : ∀ x, b x p = g (finTwoEquiv x) + c x) (q : Bool) (ε : ℤ) :
    IsHeightFamily (H + single p ε) (raise b p (Pi.single (finTwoEquiv.symm q) ε)) ↔
      RingFits G fun p => g p + if p = q then ε else 0 := by
  have hH : ∀ r, H r = b 0 r + b 1 r := fun r => by
    rw [← hb.1, Fin.sum_univ_two, Finsupp.add_apply]
  rw [isHeightFamily_raise_iff hb (by simp)]
  refine forall_congr' fun k => ?_
  rw [← finTwoEquiv.forall_congr_right]
  refine forall_congr' fun x => ?_
  have hy : ∀ x, b x p + (Pi.single (finTwoEquiv.symm q) ε : Fin 2 → ℤ) x -
      b x (hexNeighbour p k) = g (finTwoEquiv x) + (if finTwoEquiv x = q then ε else 0) -
        G (finTwoEquiv x) k := fun x => by
    rw [hg, hG, Pi.single_apply]
    simp only [Equiv.eq_symm_apply]
    ring
  have hs : H p + ε - H (hexNeighbour p k) =
      (b 0 p + (Pi.single (finTwoEquiv.symm q) ε : Fin 2 → ℤ) 0 - b 0 (hexNeighbour p k)) +
        (b 1 p + (Pi.single (finTwoEquiv.symm q) ε : Fin 2 → ℤ) 1 - b 1 (hexNeighbour p k)) := by
    have : (Pi.single (finTwoEquiv.symm q) ε : Fin 2 → ℤ) 0 +
        (Pi.single (finTwoEquiv.symm q) ε : Fin 2 → ℤ) 1 = ε := by
      rw [← Fin.sum_univ_two (Pi.single (finTwoEquiv.symm q) ε)]
      simp
    rw [hH, hH]
    linarith
  rw [hs, hy, hy, hy]
  rfl

/-- The value of the weight of a membrane is seen in the heights round its brick. -/
theorem specialValue_eq_ringExp {φ : MvPolynomial (Fin 2) ℤ →+* K} (hφ : φ (X 0) ≠ φ (X 1))
    {G : Bool → Fin 6 → ℤ} {g g' : Bool → ℤ}
    (hG : ∀ x k, b x (hexNeighbour p k) = G (finTwoEquiv x) k + c x)
    (hg : ∀ x, b x p = g (finTwoEquiv x) + c x) (ha : ∀ x r, r ≠ p → a x r = b x r)
    (hg' : ∀ x, a x p = g' (finTwoEquiv x) + c x) :
    specialValue φ (stepWeight p b a) =
      expValue (φ (X 0) - φ (X 1)) (ringExp (c 1 % 2) G g g') := by
  refine specialValue_stepWeight hφ (c := c 0) (d := c 1 / 2)
    (fun x k => ha x _ (hexNeighbour_ne p k)) (hG 0) (fun k => ?_) (hg 0) ?_ (hg' 0) ?_
  · have : b 1 _ = G true k + c 1 := hG 1 k
    omega
  · have : b 1 p = g true + c 1 := hg 1
    omega
  · have : a 1 p = g' true + c 1 := hg' 1
    omega

/-- The pigments that can move are seen in the picture. -/
theorem IsPicture.fits_iff (h : IsPicture b p c U M D) (hb : IsHeightFamily H b) (q : Bool)
    (ε : ℤ) : IsHeightFamily (H + single p ε) (raise b p (Pi.single (finTwoEquiv.symm q) ε)) ↔
      PairState.Fits ε q U M D :=
  isHeightFamily_raise_single_iff hb h.ring_eq (g := fun p => (M.pigment p).1.toNat) h.mid_eq q ε

/-- The value of the weight of a membrane is seen in the picture. -/
theorem IsPicture.specialValue_eq {φ : MvPolynomial (Fin 2) ℤ →+* K} (hφ : φ (X 0) ≠ φ (X 1))
    (h : IsPicture b p c U M D) (ha : ∀ x r, r ≠ p → a x r = b x r)
    (hm : ∀ x, a x p = (M'.pigment (finTwoEquiv x)).1.toNat + c x) :
    specialValue φ (stepWeight p b a) =
      expValue (φ (X 0) - φ (X 1)) (PairState.stepExp (c 1 % 2) U M M' D) :=
  specialValue_eq_ringExp hφ h.ring_eq h.mid_eq ha hm

variable {ℓ : Labels m} {w w' : Rows m}

/-- In the columns away from its rung the heights of a family do not change across a row. -/
theorem apply_row_of_ne (hb : IsHeightFamily H b) {o : Option (Rung m)}
    (hH : Shows ℓ (w ++ o :: w') H) (x : Fin 2) {i : ℕ} (hi : i ≤ m)
    (hne : ∀ r ∈ o, i ≠ (r.step.2 : ℕ) + 1) :
    b x (i, w.length) = b x (i, (w.length : ℤ) + 1) := by
  cases o with
  | none => exact apply_row_none hb hH x hi
  | some r =>
    obtain ⟨c, -, -, h⟩ := exists_apply_row_some hb hH
    rw [h x i hi, if_neg (hne r rfl), add_zero]

/-- A change at a brick does not touch the other levels. -/
theorem levelColouring_raise_of_ne {δ : Fin 2 → ℤ} {j : ℤ} (hj : j ≠ p.2) :
    levelColouring m (raise b p δ) j = levelColouring m b j := by
  have : ∀ (x : Fin 2) (i : ℤ), raise b p δ x (i, j) = b x (i, j) := fun x i =>
    raise_apply_of_ne _ _ _ fun h => hj (congrArg Prod.snd h)
  funext q s
  simp only [levelColouring, this]

/-- The heights of a family at the level `j` rise at the uprights with the pigments of the colouring
`R`. -/
def IsColoured (b : Fin 2 → ℤ × ℤ →₀ ℤ) (j : ℤ) (R : Colouring m) : Prop :=
  ∀ x (s : Fin m), b x (((s : ℕ) : ℤ) + 1, j) = b x ((s : ℕ), j) + (R (finTwoEquiv x) s).toNat

/-- The colouring is determined by the heights. -/
theorem IsColoured.levelColouring_eq {j : ℤ} {R : Colouring m} (h : IsColoured b j R) :
    levelColouring m b j = R := by
  funext p s
  have h := h (finTwoEquiv.symm p) s
  rw [Equiv.apply_symm_apply] at h
  change decide (_ ≠ _) = _
  rw [h]
  cases R p s <;> simp

/-- The levels of a ladder are coloured. -/
theorem isColoured_levelColouring (hb : IsHeightFamily H b) (hH : Shows ℓ w H) {j : ℕ}
    (hj : j ≤ w.length) : IsColoured b j (levelColouring m b j) := fun x s => by
  rw [apply_succ hb hH hj]
  cases levelColouring m b j (finTwoEquiv x) s <;> rfl

/-- The picture of three coloured levels. -/
theorem isPicture_of_isColoured {L M R : Colouring m} {j : ℤ} (hL : IsColoured b (j - 1) L)
    (hM : IsColoured b j M) (hR : IsColoured b (j + 1) R) {n : Fin (m - 1)}
    (h₁ : ∀ x, b x ((n : ℕ), j - 1) = b x ((n : ℕ), j))
    (h₂ : ∀ x, b x ((n : ℕ), j + 1) = b x ((n : ℕ), j)) :
    IsPicture b (((n : ℕ) : ℤ) + 1, j) (fun x => b x ((n : ℕ), j)) (pairAt n L) (pairAt n M)
      (pairAt n R) := by
  have key : ∀ {j : ℤ} {R : Colouring m}, IsColoured b j R → ∀ x,
      b x (((n : ℕ) : ℤ) + 1, j) = b x ((n : ℕ), j) +
          ((pairAt n R).pigment (finTwoEquiv x)).1.toNat ∧
        b x (((n : ℕ) : ℤ) + 1 + 1, j) = b x ((n : ℕ), j) +
          ((pairAt n R).pigment (finTwoEquiv x)).1.toNat +
            ((pairAt n R).pigment (finTwoEquiv x)).2.toNat := fun {j R} h x => by
    have e₁ := h x (Step.left (1, n))
    have e₂ := h x (Step.right (1, n))
    rw [pigment_pairAt]
    simp only [Step.left, Step.right] at e₁ e₂ ⊢
    push_cast at e₂
    rw [e₂, e₁]
    exact ⟨rfl, rfl⟩
  have kL := fun x => key hL x
  have kM := fun x => key hM x
  have kR := fun x => key hR x
  refine ⟨fun x k => ?_, fun x => (kM x).1.trans (add_comm _ _)⟩
  fin_cases k <;> simp [hexNeighbour, PairState.ring, kL, kM, kR, h₁, h₂] <;> ring

/-- The picture of two rows of a ladder with their rungs at one node. -/
theorem Shows.isPicture (hb : IsHeightFamily H b) {r₁ r₂ : Option (Rung m)} {n : Fin (m - 1)}
    (h₁ : ∀ r ∈ r₁, r.step.2 = n) (h₂ : ∀ r ∈ r₂, r.step.2 = n)
    (hH : Shows ℓ (w ++ [r₁, r₂] ++ w') H) :
    IsPicture b (((n : ℕ) : ℤ) + 1, (w.length : ℤ) + 1)
      (fun x => b x ((n : ℕ), (w.length : ℤ) + 1)) (pairAt n (levelColouring m b w.length))
      (pairAt n (levelColouring m b ((w.length : ℤ) + 1)))
      (pairAt n (levelColouring m b ((w.length : ℤ) + 2))) := by
  have e₀ : (w.length : ℤ) + 1 - 1 = w.length := by ring
  have e₂ : (w.length : ℤ) + 1 + 1 = w.length + 2 := by ring
  have hL : IsColoured b _ _ := isColoured_levelColouring hb hH (j := w.length) (by simp)
  have hM : IsColoured b _ _ := isColoured_levelColouring hb hH (j := w.length + 1) (by simp)
  have hR : IsColoured b _ _ := isColoured_levelColouring hb hH (j := w.length + 2) (by simp)
  push_cast at hM hR
  refine isPicture_of_isColoured (by rwa [e₀]) hM (by rwa [e₂]) (fun x => ?_) fun x => ?_
  · rw [e₀]
    exact apply_row_of_ne hb (w' := [r₂] ++ w') (by simpa using hH) x (by omega)
      fun r hr => by rw [h₁ r hr]; omega
  · have := apply_row_of_ne hb (w := w ++ [r₁]) (w' := w') (by simpa using hH) x (i := n) (by omega)
      fun r hr => by rw [h₂ r hr]; omega
    simpa [e₂] using this.symm

/-- The family with the pigment `q` moved along the step `a` at the level `j`. -/
def moved (b : Fin 2 → ℤ × ℤ →₀ ℤ) (a : Step m) (j : ℤ) (q : Bool) : Fin 2 → ℤ × ℤ →₀ ℤ :=
  raise b (((a.2 : ℕ) : ℤ) + 1, j) (Pi.single (finTwoEquiv.symm q) (a.1 : ℤ))

/-- A pigment that is moved does not touch the other levels. -/
theorem IsColoured.moved_of_ne {a : Step m} {q : Bool} {i j : ℤ} {R : Colouring m}
    (h : IsColoured b j R) (hj : j ≠ i) : IsColoured (moved b a i q) j R := fun x s => by
  rw [moved, raise_apply_of_ne _ _ _ fun h => hj (congrArg Prod.snd h), h,
    raise_apply_of_ne _ _ _ fun h => hj (congrArg Prod.snd h)]

/-- The colouring after a pigment is moved between two uprights. -/
theorem IsColoured.moved {a : Step m} {q : Bool} {j : ℤ} {R : Colouring m} (h : IsColoured b j R)
    (hq : Colouring.CanMove a q R) :
    IsColoured (moved b a j q) j (Colouring.move a q R) := fun x s => by
  have e : ∀ i : ℤ, FoamCat.Sl2.moved b a j q x (i, j) = b x (i, j) +
      if finTwoEquiv x = q ∧ i = (a.2 : ℕ) + 1 then (a.1 : ℤ) else 0 := fun i => by
    simp only [FoamCat.Sl2.moved, raise, Finsupp.add_apply, Finsupp.single_apply, Prod.mk.injEq,
      and_true, Pi.single_apply, Equiv.eq_symm_apply, eq_comm (b := i)]
    by_cases hp : finTwoEquiv x = q <;> simp [hp]
  rw [e, e, h]
  generalize b x ((s : ℕ), j) = z
  generalize finTwoEquiv x = p
  obtain ⟨h₁, h₂⟩ := hq
  by_cases hp : p = q
  · subst hp
    rcases Int.units_eq_one_or a.1 with h | h <;>
      simp only [Step.source, Step.target, Step.left, Step.right, h, if_true, true_and,
        Colouring.move, show (-1 : ℤˣ) ≠ 1 by decide, if_false, Units.val_one, Units.val_neg,
        Fin.ext_iff] at h₁ h₂ ⊢ <;>
      by_cases h₃ : (s : ℕ) = a.2
    · rw [show s = ⟨a.2, by omega⟩ from Fin.ext h₃, h₂]
      simp
    · by_cases h₄ : (s : ℕ) = a.2 + 1
      · rw [show s = ⟨a.2 + 1, by omega⟩ from Fin.ext h₄, h₁]
        simp
      · simp [h₃, h₄, show (s : ℤ) ≠ (a.2 : ℕ) + 1 by omega]
    · rw [show s = ⟨a.2, by omega⟩ from Fin.ext h₃, h₁]
      simp
    · by_cases h₄ : (s : ℕ) = a.2 + 1
      · rw [show s = ⟨a.2 + 1, by omega⟩ from Fin.ext h₄, h₂]
        simp
      · simp [h₃, h₄, show (s : ℤ) ≠ (a.2 : ℕ) + 1 by omega]
  · simp [hp, Colouring.move]

/-- The factor of a coloured rung labelled `1` is seen on its two uprights below it. -/
theorem rungGauge_single {δ : K} {a : Step m} {j c : ℤ} (hc : b 1 (((a.2 : ℕ) : ℤ) + 1, j) =
    (pairAt a.2 (levelColouring m b j)).2.1.toNat + c) : rungGauge δ b j (.single a) =
      expValue δ (PairState.gaugeExp (c % 2) a.dir (pairAt a.2 (levelColouring m b j))) := by
  have ht : ∀ p, (if a.dir then ((pairAt a.2 (levelColouring m b j)).pigment p).1
      else ((pairAt a.2 (levelColouring m b j)).pigment p).2) =
        levelColouring m b j p a.target := fun p => by
    rw [pigment_pairAt]
    rcases Int.units_eq_one_or a.1 with h | h <;>
      simp [Step.dir, Step.target, Step.left, Step.right, h, show (-1 : ℤˣ) ≠ 1 by decide]
  have hd : (levelColouring m b j true a.target = true ↔ a.1 = 1) ↔
      levelColouring m b j true a.target = a.dir := by
    generalize levelColouring m b j true a.target = t
    cases t <;> simp [Step.dir]
  rw [rungGauge, PairState.gaugeExp]
  simp only [ht, hd]
  split_ifs
  · simp [expValue]
  · rw [expValue, zpow_zero, mul_one, hc]
    exact neg_one_zpow_congr (by omega)
  · simp [expValue]

end FoamCat.Sl2
