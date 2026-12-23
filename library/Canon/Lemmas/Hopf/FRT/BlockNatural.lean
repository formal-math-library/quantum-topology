/-
The two blocks of a vector datum commute with the intertwiners of a vector representation.
-/
import Canon.Lemmas.Hopf.FRT.BlockClosure
import Canon.Lemmas.Hopf.FRT.BlockSlices

/-!
# The blocks of a vector datum are natural

The slices of the two blocks of the braiding of a vector datum are triangular and, by the
Yang–Baxter equation, satisfy the exchange relations. So a matrix between spaces of words commutes
with all of them as soon as it commutes with those on and next to the diagonal. If a representation
has, up to diagonal factors, skew primitive elements that act by the latter, and its group-like
elements separate the weights of words, then the blocks are natural for its coefficients.

## Main results

* `BMW.Datum.intertwines_downBlock`, `BMW.Datum.intertwines_upBlock`.
* `BMW.Datum.isNatural_blocks_of_rep`.
-/

open scoped TensorProduct

open Finset Matrix Coalgebra Bialgebra.FRT YangBaxter WithConv

universe u v w

namespace BMW.Datum

variable {k : Type u} [Field k]

section Exchange

variable {ι : Type} [Fintype ι] [DecidableEq ι] (d : Datum k k ι)

/-- A matrix on the first letter as an operator on words. -/
noncomputable def firstLetter (p : ℕ) :
    Matrix ι ι k →ₐ[k] Matrix (Fin (p + 1) → ι) (Fin (p + 1) → ι) k :=
  AlgHom.ofLinearMap
    { toFun := fun x => consWord x 1
      map_add' := fun x y => by ext I J; simp [add_mul]
      map_smul' := fun c x => by ext I J; simp [mul_assoc] }
    (consWord_one p) fun x y => by simp [consWord_mul]

/-- A matrix on the later letters as an operator on words. -/
noncomputable def laterLetters (p : ℕ) :
    Matrix (Fin p → ι) (Fin p → ι) k →ₐ[k] Matrix (Fin (p + 1) → ι) (Fin (p + 1) → ι) k :=
  AlgHom.ofLinearMap
    { toFun := fun y => consWord 1 y
      map_add' := fun x y => by ext I J; simp [mul_add]
      map_smul' := fun c x => by ext I J; simp [mul_left_comm] }
    (consWord_one p) fun x y => by simp [consWord_mul]

/-- The two factors commute. -/
theorem commute_first_later (p : ℕ) (x : Matrix ι ι k) (y : Matrix (Fin p → ι) (Fin p → ι) k) :
    Commute (firstLetter p x) (laterLetters p y) := by
  simp [Commute, SemiconjBy, firstLetter, laterLetters, consWord_mul]

/-- The slices of the lower block on words, transposed as a matrix, satisfy the exchange
relations. -/
theorem intertwines_downSlices : ∀ p : ℕ,
    Intertwines (sliceWord d.downBlock p)ᵀ d.braidWord := by
  have hR : ∀ i j a b, (Matrix.of fun (x y : ι × ι) => d.X x.2 x.1 y.1 y.2) (i, j) (a, b) =
      d.X j i a b := fun _ _ _ _ => rfl
  have h1 : Intertwines (sliceOne d.downBlock)ᵀ d.braidWord := by
    rw [intertwines_braidWord_iff]
    intro c e u v
    ext I J
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, transpose_apply, sliceOne,
      downBlock, of_apply, smul_eq_mul, Finset.mul_sum]
    have := d.ybe I c e u v J
    simp only [← Fintype.sum_prod_type'] at this ⊢
    refine (Fintype.sum_equiv ⟨fun t => (t.1, t.2.2, t.2.1), fun t => (t.1, t.2.2, t.2.1),
      fun _ => rfl, fun _ => rfl⟩ _ _ fun t => ?_).trans (this.trans ?_)
    · dsimp only [Equiv.coe_fn_mk]; ring
    · refine Fintype.sum_equiv ⟨fun t => (t.2.1, t.2.2, t.1), fun t => (t.2.2, t.1, t.2.1),
        fun _ => rfl, fun _ => rfl⟩ _ _ fun t => ?_
      dsimp only [Equiv.coe_fn_mk]; ring
  intro p
  rw [← d.isRTT_iff_intertwines hR] at h1 ⊢
  induction p with
  | zero => rw [sliceWord_zero, transpose_one]; exact isRTT_one
  | succ p ih =>
    have e : (sliceWord d.downBlock (p + 1))ᵀ = (sliceWord d.downBlock p)ᵀ.map (laterLetters p) *
        (sliceOne d.downBlock)ᵀ.map (firstLetter p) := by
      refine Matrix.ext fun i j => ?_
      simp [Matrix.mul_apply, sliceWord_succ, firstLetter, laterLetters, consWord_mul]
    rw [e]
    exact (ih.map _).mul (h1.map _) fun a b c e => (commute_first_later p _ _).symm

/-- The transposed slices of the upper block on words satisfy the exchange relations. -/
theorem intertwines_upSlices : ∀ p : ℕ,
    Intertwines ((sliceWord d.upBlock p).map Matrix.transpose) d.braidWord := by
  have hR : ∀ i j a b, (Matrix.of fun (x y : ι × ι) => d.X x.2 x.1 y.1 y.2) (i, j) (a, b) =
      d.X j i a b := fun _ _ _ _ => rfl
  have h1 : Intertwines ((sliceOne d.upBlock).map Matrix.transpose) d.braidWord := by
    rw [intertwines_braidWord_iff]
    intro c e u v
    ext I J
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, map_apply, transpose_apply,
      sliceOne, upBlock, of_apply, smul_eq_mul, Finset.mul_sum]
    have := d.ybe c e J I u v
    simp only [← Fintype.sum_prod_type'] at this ⊢
    refine (Fintype.sum_equiv ⟨fun t => (t.1, t.2.2, t.2.1), fun t => (t.1, t.2.2, t.2.1),
      fun _ => rfl, fun _ => rfl⟩ _ _ fun t => ?_).trans (this.symm.trans ?_)
    · dsimp only [Equiv.coe_fn_mk]; ring
    · refine Fintype.sum_equiv ⟨fun t => (t.1, t.2.1, t.2.2), fun t => (t.1, t.2.1, t.2.2),
        fun _ => rfl, fun _ => rfl⟩ _ _ fun t => ?_
      dsimp only [Equiv.coe_fn_mk]; ring
  intro p
  rw [← d.isRTT_iff_intertwines hR] at h1 ⊢
  induction p with
  | zero =>
    rw [sliceWord_zero, Matrix.map_one _ Matrix.transpose_zero Matrix.transpose_one]
    exact isRTT_one
  | succ p ih =>
    have e : (sliceWord d.upBlock (p + 1)).map Matrix.transpose =
        ((sliceOne d.upBlock).map Matrix.transpose).map (firstLetter p) *
          ((sliceWord d.upBlock p).map Matrix.transpose).map (laterLetters p) := by
      refine Matrix.ext fun i j => ?_
      simp [Matrix.mul_apply, sliceWord_succ, firstLetter, laterLetters, consWord_mul,
        transpose_sum, consWord_transpose]
    rw [e]
    exact (h1.map _).mul (ih.map _) fun a b c e => commute_first_later p _ _

end Exchange

/-- The pairs of operators on two spaces of words that commute with `g`. -/
def commPairs {ι : Type} [Fintype ι] [DecidableEq ι] {a b : ℕ}
    (g : Matrix (Fin b → ι) (Fin a → ι) k) :
    Subalgebra k (Matrix (Fin b → ι) (Fin b → ι) k × Matrix (Fin a → ι) (Fin a → ι) k) where
  carrier := {z | z.1 * g = g * z.2}
  mul_mem' {y z} (hy : y.1 * g = g * y.2) (hz : z.1 * g = g * z.2) := by
    change y.1 * z.1 * g = g * (y.2 * z.2)
    rw [Matrix.mul_assoc, hz, ← Matrix.mul_assoc, hy, Matrix.mul_assoc]
  add_mem' {y z} (hy : y.1 * g = g * y.2) (hz : z.1 * g = g * z.2) := by
    change (y.1 + z.1) * g = g * (y.2 + z.2)
    rw [Matrix.add_mul, Matrix.mul_add, hy, hz]
  algebraMap_mem' c := by
    change (algebraMap k (Matrix _ _ k) c) * g = g * algebraMap k (Matrix _ _ k) c
    simp [Algebra.algebraMap_eq_smul_one]

section Vector

variable {n : ℕ} {ε : ℤˣ} {q : k} {d : Datum k k (Fin n)}

/-- The diagonal of the blocks on single letters. -/
def blockDiag (q : k) (s i : Fin n) : k :=
  if s = i then (if s = Fin.rev s then 1 else q) else if s = Fin.rev i then q⁻¹ else 1

/-- Next to the diagonal: at distance one and, in the orthogonal series, the two entries two
steps across the middle. -/
def IsNear (ε : ℤˣ) (n : ℕ) (s t : Fin n) : Prop :=
  (s : ℕ) + 1 = t ∨ (ε = 1 ∧ (s : ℕ) + 2 = t ∧ ((s : ℕ) + t + 2 = n ∨ (s : ℕ) + t = n))

variable (h : IsVector ε n q d)
include h

/-- The lower block on single letters is upper triangular. -/
theorem sliceOne_downBlock_eq_zero {s t : Fin n} (hts : t < s) :
    sliceOne d.downBlock s t = 0 := by
  ext I J
  simp only [sliceOne, downBlock, of_apply, h.X_eq, vectorBraiding, Matrix.zero_apply]
  rw [if_neg fun e => hts.ne e.2, if_neg fun e => ?_, if_neg fun e => ?_]
  · simp
  · exact absurd e.2.2 (not_lt.2 hts.le)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e.1
    exact absurd e.2 (not_lt.2 hts.le)

/-- The upper block on single letters is upper triangular. -/
theorem sliceOne_upBlock_eq_zero {s t : Fin n} (hts : t < s) :
    sliceOne d.upBlock s t = 0 := by
  ext I J
  simp only [sliceOne, upBlock, of_apply, h.X_eq, vectorBraiding, Matrix.zero_apply]
  rw [if_neg fun e => hts.ne' e.1, if_neg fun e => ?_, if_neg fun e => ?_]
  · simp
  · obtain ⟨e1, e2, e3⟩ := e
    rw [e1, e2, Fin.rev_lt_rev] at hts
    exact absurd e3 (not_lt.2 hts.le)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e.1
    exact absurd e.2 (not_lt.2 hts.le)

/-- The diagonal slices of the lower block. -/
theorem sliceOne_downBlock_self (s : Fin n) :
    sliceOne d.downBlock s s = diagonal (blockDiag q s) := by
  ext I J
  simp only [sliceOne, downBlock, of_apply, h.X_eq, vectorBraiding, diagonal_apply, blockDiag]
  rw [if_neg (fun e => ?_ : ¬((I, s) = (s, J) ∧ s < J)),
    if_neg (fun e => ?_ : ¬(J = Fin.rev s ∧ I = Fin.rev s ∧ s < s))]
  · by_cases hIJ : I = J
    · subst hIJ
      by_cases h1 : s = I
      · subst h1; simp
      · by_cases h2 : I = Fin.rev s
        · subst h2; simp [h1]
        · have h3 : s ≠ Fin.rev I := fun e => h2 (by rw [e, Fin.rev_rev])
          simp [h1, h2, h3]
    · simp [hIJ]
  · exact absurd e.2.2 (lt_irrefl _)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e.1
    exact absurd e.2 (lt_irrefl _)

/-- The diagonal slices of the upper block. -/
theorem sliceOne_upBlock_self (s : Fin n) :
    sliceOne d.upBlock s s = diagonal (blockDiag q s) := by
  ext I J
  simp only [sliceOne, upBlock, of_apply, h.X_eq, vectorBraiding, diagonal_apply, blockDiag]
  rw [if_neg (fun e => ?_ : ¬((s, I) = (J, s) ∧ J < s)),
    if_neg (fun e => ?_ : ¬(s = Fin.rev J ∧ s = Fin.rev I ∧ J < I))]
  · by_cases hIJ : I = J
    · subst hIJ
      by_cases h1 : s = I
      · subst h1; simp
      · simp [h1, Ne.symm h1]
    · simp [hIJ]
  · obtain ⟨e1, e2, e3⟩ := e
    exact absurd e3 (by rw [Fin.rev_injective (e1.symm.trans e2)]; exact lt_irrefl _)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e.1
    exact absurd e.2 (lt_irrefl _)

/-- In the orthogonal series the two middle entries of the blocks cancel. -/
theorem sliceOne_middle_eq_zero (hε : ε = 1) {s t : Fin n} (hst : (s : ℕ) + 1 = t)
    (hn : (s : ℕ) + t + 1 = n) :
    sliceOne d.downBlock s t = 0 ∧ sliceOne d.upBlock s t = 0 := by
  subst hε
  have hr : Fin.rev s = t := Fin.ext (by rw [Fin.val_rev]; omega)
  have hr' : Fin.rev t = s := by rw [← hr, Fin.rev_rev]
  have hlt : s < t := Fin.lt_def.2 (by omega)
  have hw : vectorWeight 1 n q t / vectorWeight 1 n q s = 1 := by
    have e : vectorRho 1 n t = 0 := by
      rw [vectorRho, show (n : ℤ) - 1 - 2 * (t : ℤ) = -1 by omega]
      simp
    rw [vectorWeight, vectorWeight, if_neg (by omega), if_pos (by omega), e]
    simp
  constructor <;> ext I J <;>
    simp only [sliceOne, downBlock, upBlock, of_apply, h.X_eq, vectorBraiding, Matrix.zero_apply]
  · rw [if_neg fun e => hlt.ne' e.2, hr, hr', zero_add]
    by_cases hIJ : I = s ∧ J = t
    · obtain ⟨rfl, rfl⟩ := hIJ
      simp [hlt, hw]
    · rw [if_neg fun e => hIJ ⟨(Prod.mk.inj e.1).1, (Prod.mk.inj e.1).2.symm⟩,
        if_neg fun e => hIJ ⟨e.2.1, e.1⟩, sub_zero]
  · rw [if_neg fun e => hlt.ne e.1, zero_add]
    by_cases hIJ : J = s ∧ I = t
    · obtain ⟨rfl, rfl⟩ := hIJ
      simp [hlt, hw, hr, hr']
    · rw [if_neg fun e => hIJ ⟨(Prod.mk.inj e.1).1.symm, (Prod.mk.inj e.1).2⟩,
        if_neg fun e => hIJ ⟨?_, ?_⟩, sub_zero]
      · rw [← hr', e.1, Fin.rev_rev]
      · rw [← hr, e.2.1, Fin.rev_rev]

omit h in
/-- Between two entries next to the diagonal the middle one vanishes. -/
theorem sliceOne_between_eq_zero {L : Matrix (Fin n) (Fin n) (Matrix (Fin n) (Fin n) k)}
    (hL : ∀ s t : Fin n, ε = 1 → (s : ℕ) + 1 = t → (s : ℕ) + t + 1 = n → sliceOne L s t = 0)
    (htri : ∀ s t, t < s → sliceOne L s t = 0) {s t : Fin n} (hst : IsNear ε n s t) :
    ∀ p r, s < r → r < t → sliceOne L s r = 0 ∨ sliceWord L p r t = 0 := by
  intro p r h1 h2
  rw [Fin.lt_def] at h1 h2
  rcases hst with hst | ⟨hε, hst, hn | hn⟩
  · omega
  · refine Or.inr (sliceWord_eq_zero_of_sliceOne htri (Fin.lt_def.2 h2)
      (hL r t hε (by omega) (by omega)) (fun _ x hx hx' => ?_) p)
    rw [Fin.lt_def] at hx hx'
    omega
  · exact Or.inl (hL s r hε (by omega) (by omega))

variable (hq : q ^ 2 + 1 ≠ 0)
include hq

/-- The closure of the slices next to the diagonal. -/
theorem mem_commPairs_of_near {a b : ℕ} {g : Matrix (Fin b → Fin n) (Fin a → Fin n) k}
    {Zb : Matrix (Fin n) (Fin n) (Matrix (Fin b → Fin n) (Fin b → Fin n) k)}
    {Za : Matrix (Fin n) (Fin n) (Matrix (Fin a → Fin n) (Fin a → Fin n) k)}
    (hb : Intertwines Zb d.braidWord) (ha : Intertwines Za d.braidWord)
    (htri : (∀ i j, i < j → Zb i j = 0 ∧ Za i j = 0) ∨ (∀ i j, j < i → Zb i j = 0 ∧ Za i j = 0))
    (hdb : ∀ i, Zb i i = diagonal fun I => ∏ l, blockDiag q i (I l))
    (hda : ∀ i, Za i i = diagonal fun I => ∏ l, blockDiag q i (I l))
    (hnear : ∀ i j, i = j ∨ IsNear ε n i j ∨ IsNear ε n j i → Zb i j * g = g * Za i j) :
    ∀ i j, Zb i j * g = g * Za i j := by
  have hq0 : q ≠ 0 := h.q_eq ▸ d.hq
  let Z : Matrix (Fin n) (Fin n) (Matrix (Fin b → Fin n) (Fin b → Fin n) k ×
      Matrix (Fin a → Fin n) (Fin a → Fin n) k) := Matrix.of fun i j => (Zb i j, Za i j)
  have hZ : Intertwines Z d.braidWord := by
    rw [intertwines_braidWord_iff] at ha hb ⊢
    intro i j m l
    refine Prod.ext ?_ ?_
    · simpa [Z, Prod.fst_sum] using hb i j m l
    · simpa [Z, Prod.snd_sum] using ha i j m l
  have hne : ∀ (p : ℕ) (i : Fin n) (I : Fin p → Fin n), ∏ l, blockDiag q i (I l) ≠ 0 :=
    fun p i I => Finset.prod_ne_zero_iff.2 fun l _ => by
      unfold blockDiag
      split_ifs <;> simp [hq0]
  refine fun i j => mem_of_triangular h hZ ?_ hq (commPairs g)
    (fun i => hnear i i (Or.inl rfl)) (fun i => ?_) (fun i j hij => hnear i j (Or.inr ?_))
    (fun hε i j hij hm => hnear i j (Or.inr ?_)) i j
  · exact htri.imp (fun f i j hij => Prod.ext (f i j hij).1 (f i j hij).2)
      fun f i j hij => Prod.ext (f i j hij).1 (f i j hij).2
  · refine ⟨(diagonal fun I => (∏ l, blockDiag q i (I l))⁻¹,
      diagonal fun I => (∏ l, blockDiag q i (I l))⁻¹), ?_, ?_⟩
    · change diagonal (fun I => (∏ l, blockDiag q i (I l))⁻¹) * g =
        g * diagonal fun I => (∏ l, blockDiag q i (I l))⁻¹
      ext I J
      have e := congrFun (congrFun (hnear i i (Or.inl rfl)) I) J
      simp only [hdb, hda, diagonal_mul, mul_diagonal] at e ⊢
      field_simp [hne b i I, hne a i J]
      linear_combination -e
    · simp [Z, hdb, hda, diagonal_mul_diagonal, hne]
  · exact hij.imp Or.inl Or.inl
  · rcases hij with hij | hij
    · exact Or.inl (Or.inr ⟨hε, hij, hm⟩)
    · exact Or.inr (Or.inr ⟨hε, hij, by omega⟩)

/-- What commutes with the lower block next to the diagonal intertwines it. -/
theorem intertwines_downBlock {a b : ℕ} {g : Matrix (Fin b → Fin n) (Fin a → Fin n) k}
    (hnear : ∀ s t, s = t ∨ IsNear ε n s t →
      sliceWord d.downBlock b s t * g = g * sliceWord d.downBlock a s t) :
    Intertwines d.downBlock g := by
  have htri := fun s t => sliceOne_downBlock_eq_zero h (s := s) (t := t)
  have key := mem_commPairs_of_near h hq (g := g) (d.intertwines_downSlices b)
    (d.intertwines_downSlices a)
    (Or.inl fun i j hij => ⟨sliceWord_eq_zero htri b j i hij, sliceWord_eq_zero htri a j i hij⟩)
    (fun i => sliceWord_self htri (sliceOne_downBlock_self h) b i)
    (fun i => sliceWord_self htri (sliceOne_downBlock_self h) a i) fun i j hij => by
      rcases hij with rfl | hij | hij
      · exact hnear i i (Or.inl rfl)
      · have hlt : i < j := Fin.lt_def.2 (by rcases hij with e | ⟨-, e, -⟩ <;> omega)
        simp [sliceWord_eq_zero htri b j i hlt, sliceWord_eq_zero htri a j i hlt]
      · exact hnear j i (Or.inr hij)
  exact intertwines_iff_slices.2 fun s t => key t s

/-- What commutes with the upper block next to the diagonal intertwines it. -/
theorem intertwines_upBlock {a b : ℕ} {g : Matrix (Fin b → Fin n) (Fin a → Fin n) k}
    (hnear : ∀ s t, s = t ∨ IsNear ε n s t →
      sliceWord d.upBlock b s t * g = g * sliceWord d.upBlock a s t) :
    Intertwines d.upBlock g := by
  have htri := fun s t => sliceOne_upBlock_eq_zero h (s := s) (t := t)
  have key := mem_commPairs_of_near h hq (g := gᵀ) (d.intertwines_upSlices a)
    (d.intertwines_upSlices b)
    (Or.inr fun i j hij => by
      simp [sliceWord_eq_zero htri a i j hij, sliceWord_eq_zero htri b i j hij])
    (fun i => by simp [sliceWord_self htri (sliceOne_upBlock_self h) a i])
    (fun i => by simp [sliceWord_self htri (sliceOne_upBlock_self h) b i]) fun i j hij => by
      simp only [map_apply, ← transpose_mul]
      rcases hij with rfl | hij | hij
      · rw [hnear i i (Or.inl rfl)]
      · rw [hnear i j (Or.inr hij)]
      · have hlt : j < i := Fin.lt_def.2 (by rcases hij with e | ⟨-, e, -⟩ <;> omega)
        simp [sliceWord_eq_zero htri b i j hlt, sliceWord_eq_zero htri a i j hlt]
  refine intertwines_iff_slices.2 fun s t => transpose_injective ?_
  rw [transpose_mul, transpose_mul]
  exact (key s t).symm

/-- **Naturality of the blocks.**  If the group-like elements `G` separate the weights of words
and, up to diagonal factors, skew primitive elements act by the slices next to the diagonal, the
two blocks are natural for the coefficients of `ρ`. -/
theorem isNatural_blocks_of_rep {U : Type w} [Ring U] [Bialgebra k U]
    {ρ : U →ₐ[k] Matrix (Fin n) (Fin n) k} {J₀ : Type*} {G : J₀ → U} {P : J₀ → Fin n → k}
    (hG : ∀ j, comul (R := k) (G j) = G j ⊗ₜ G j) (hGε : ∀ j, counit (R := k) (G j) = 1)
    (hρG : ∀ j, ρ (G j) = diagonal (P j))
    (hwt : ∀ (a b : ℕ) (I : Fin a → Fin n) (J : Fin b → Fin n),
      (∀ j, ∏ l, P j (I l) = ∏ l, P j (J l)) →
        ∀ s, ∏ l, blockDiag q s (I l) = ∏ l, blockDiag q s (J l))
    (hskew : ∀ L ∈ ({d.downBlock, d.upBlock} : Set _), ∀ s t, IsNear ε n s t →
      sliceOne L s t = 0 ∨ ∃ (u : Fin n) (x g h : U),
        comul (R := k) x = x ⊗ₜ g + h ⊗ₜ x ∧ counit (R := k) x = 0 ∧
        comul (R := k) g = g ⊗ₜ g ∧ counit (R := k) g = 1 ∧
        sliceOne L s t = diagonal (blockDiag q u) * ρ x ∧
        diagonal (blockDiag q u) * ρ h = diagonal (blockDiag q s) ∧
        diagonal (blockDiag q u) * ρ g = diagonal (blockDiag q t)) :
    IsNatural (k := k) (coordFun ρ) d.downBlock ∧ IsNatural (k := k) (coordFun ρ) d.upBlock := by
  have comm : ∀ L ∈ ({d.downBlock, d.upBlock} : Set _),
      (∀ s t, t < s → sliceOne L s t = 0) →
      (∀ s, sliceOne L s s = diagonal (blockDiag q s)) →
      (∀ s t : Fin n, ε = 1 → (s : ℕ) + 1 = t → (s : ℕ) + t + 1 = n → sliceOne L s t = 0) →
      ∀ {a b : ℕ} (g : Matrix (Fin b → Fin n) (Fin a → Fin n) k), Intertwines (coordFun ρ) g →
        ∀ s t, s = t ∨ IsNear ε n s t → sliceWord L b s t * g = g * sliceWord L a s t := by
    intro L hL htri hδ hmid a b g hg
    have hdiag : ∀ u, (diagonal fun I : Fin b → Fin n => ∏ l, blockDiag q u (I l)) * g =
        g * diagonal fun I : Fin a → Fin n => ∏ l, blockDiag q u (I l) := fun u => by
      ext I J
      rw [diagonal_mul, mul_diagonal, mul_comm (g I J)]
      rcases eq_or_ne (g I J) 0 with h0 | h0
      · simp [h0]
      · rw [hwt b a I J (fun j => ?_) u]
        have e := congrFun (congrFun (wordRep_mul_comm_of_intertwines hg (G j)) I) J
        rw [wordRep_of_groupLike (hG j) (hGε j) (hρG j),
          wordRep_of_groupLike (hG j) (hGε j) (hρG j), diagonal_mul, mul_diagonal,
          mul_comm (g I J)] at e
        exact mul_right_cancel₀ h0 e
    rintro s t (rfl | hst)
    · rw [sliceWord_self htri hδ, sliceWord_self htri hδ]
      exact hdiag s
    · have hlt : s < t := Fin.lt_def.2 (by rcases hst with e | ⟨-, e, -⟩ <;> omega)
      have hb := sliceOne_between_eq_zero hmid htri hst
      rcases hskew L hL s t hst with h0 | ⟨u, x, g', h', hx, hxε, hg', hgε, e1, e2, e3⟩
      · simp [sliceWord_eq_zero_of_sliceOne htri hlt h0 hb]
      · rw [sliceWord_eq_diagonal_mul_wordRep htri hδ hlt hb hx hxε hg' hgε e1 e2 e3,
          sliceWord_eq_diagonal_mul_wordRep htri hδ hlt hb hx hxε hg' hgε e1 e2 e3,
          Matrix.mul_assoc, wordRep_mul_comm_of_intertwines hg, ← Matrix.mul_assoc, hdiag,
          Matrix.mul_assoc]
  refine ⟨isNatural_of_forall_intertwines fun a b g hg => ?_,
    isNatural_of_forall_intertwines fun a b g hg => ?_⟩
  · exact intertwines_downBlock h hq (comm _ (by simp) (fun s t => sliceOne_downBlock_eq_zero h)
      (sliceOne_downBlock_self h) (fun s t he h1 h2 => (sliceOne_middle_eq_zero h he h1 h2).1) g hg)
  · exact intertwines_upBlock h hq (comm _ (by simp) (fun s t => sliceOne_upBlock_eq_zero h)
      (sliceOne_upBlock_self h) (fun s t he h1 h2 => (sliceOne_middle_eq_zero h he h1 h2).2) g hg)

end Vector

end BMW.Datum
