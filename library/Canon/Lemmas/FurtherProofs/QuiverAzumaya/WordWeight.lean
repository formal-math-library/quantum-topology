/-
The entries of two words in the arrows of a quiver commute up to smaller ones.
-/
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.TwoStrands
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.WordEntry

/-!
# The entries of two words commute up to smaller ones

The matrices of the arrows of a quiver satisfy the rule for the exchange of letters on two braided
strands. So the entries of two words between two fixed basis vectors, the first of which is alone at
its vertex, commute up to a scalar and products of entries of smaller weight.

* `FurtherProofs.QuiverAzumaya.isExchange`: the matrices satisfy the rule.
* `FurtherProofs.QuiverAzumaya.exists_weight`: the entries commute in this sense.
* `FurtherProofs.QuiverAzumaya.exists_wordWeight`: the same for the generators.
-/

noncomputable section

universe u v

namespace FurtherProofs.QuiverAzumaya

open Matrix QuantumGroup QuantumGroup.QuiverFrobenius SourceTargetQuiver
open scoped Kronecker

section Places

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀]

/-- There are four places at an arrow. -/
theorem outPoint_lt (a : Q.I₁ ⊕ Q.I₁) : (ofLex (outPoint a)).2 < 4 := by
  rcases a with e | e <;> simp only [outPoint, ofLex_toLex] <;> grind

theorem inPoint_lt (a : Q.I₁ ⊕ Q.I₁) : (ofLex (inPoint a)).2 < 4 := by
  rcases a with e | e <;> simp only [inPoint, ofLex_toLex] <;> grind

theorem inPoint_injective : Function.Injective (inPoint (Q := Q)) := by
  rintro (e | e) (f | f) h <;> simp only [inPoint, toLex_inj, Prod.mk.injEq] at h <;> grind

theorem outPoint_injective : Function.Injective (outPoint (Q := Q)) := by
  rintro (e | e) (f | f) h <;> simp only [outPoint, toLex_inj, Prod.mk.injEq] at h <;> grind

/-- An arrow of the doubled quiver does not end at the place where another one starts. -/
theorem inPoint_ne_outPoint (a b : Q.I₁ ⊕ Q.I₁) : inPoint a ≠ outPoint b := by
  rcases a with e | e <;> rcases b with f | f <;>
    simp only [inPoint, outPoint, ne_eq, toLex_inj, Prod.mk.injEq] <;> grind

variable [Fintype Q.I₁] [LinearOrder Q.I₁]

/-- A place at an arrow as an integer. -/
def placeNumber (x : Q.I₁ ×ₗ ℕ) : ℤ :=
  4 * ((Fintype.orderIsoFinOfCardEq Q.I₁ rfl).symm (ofLex x).1 : ℕ) + (ofLex x).2 + 2

omit [DecidableEq Q.I₀] in
/-- The numbers of the places are in the order of the places. -/
theorem placeNumber_lt_iff {x y : Q.I₁ ×ₗ ℕ} (hx : (ofLex x).2 < 4) (hy : (ofLex y).2 < 4) :
    placeNumber x < placeNumber y ↔ x < y := by
  rw [← toLex_ofLex x, ← toLex_ofLex y, Prod.Lex.toLex_lt_toLex,
    ← (Fintype.orderIsoFinOfCardEq Q.I₁ rfl).symm.lt_iff_lt,
    ← (Fintype.orderIsoFinOfCardEq Q.I₁ rfl).symm.injective.eq_iff]
  simp only [placeNumber, ofLex_toLex, Fin.lt_def, Fin.ext_iff]
  omega

omit [DecidableEq Q.I₀] in
theorem placeNumber_ne {x y : Q.I₁ ×ₗ ℕ} (hx : (ofLex x).2 < 4) (hy : (ofLex y).2 < 4)
    (h : x ≠ y) : placeNumber x ≠ placeNumber y := by
  rcases h.lt_or_gt with h | h
  · exact ((placeNumber_lt_iff hx hy).2 h).ne
  · exact ((placeNumber_lt_iff hy hx).2 h).ne'

/-- The places of the arrows of the doubled quiver are different. -/
theorem arePoints : ArePoints (fun a : Q.I₁ ⊕ Q.I₁ => placeNumber (inPoint a))
    fun a => placeNumber (outPoint a) where
  inn_injective := fun a b h => by
    by_contra hab
    exact placeNumber_ne (inPoint_lt a) (inPoint_lt b) (inPoint_injective.ne hab) h
  out_injective := fun a b h => by
    by_contra hab
    exact placeNumber_ne (outPoint_lt a) (outPoint_lt b) (outPoint_injective.ne hab) h
  inn_ne_out a b := placeNumber_ne (inPoint_lt a) (outPoint_lt b) (inPoint_ne_outPoint a b)
  one_lt_inn a := by unfold placeNumber; omega
  one_lt_out a := by unfold placeNumber; omega

end Places

section Braid

variable {k : Type*} [Field k] (q : kˣ) (B : Type*) [Ring B] [Algebra k B] {V : Type*} [Fintype V]
  [DecidableEq V] (d : V → ℕ)

/-- The braiding as a unit. -/
def braidUnit : (Matrix (Pairs d) (Pairs d) B)ˣ :=
  ⟨braiding q B d true, braiding q B d false, braiding_mul_not q true, braiding_mul_not q false⟩

variable {B d}

/-- The rows of the matrix live at one pair of vertices. -/
def AtVertices (x : Matrix (Pairs d) (Pairs d) B) : Prop :=
  ∃ v w, ∀ v' w', ¬(v' = v ∧ w' = w) → pairRows B d v' w' * x = 0

/-- The braiding exchanges the two vertices. -/
theorem AtVertices.braid {x : Matrix (Pairs d) (Pairs d) B} (h : AtVertices x) (s : Bool) :
    AtVertices (braiding q B d s * x) := by
  obtain ⟨v, w, h⟩ := h
  refine ⟨w, v, fun v' w' hv => ?_⟩
  rw [pairRows_braiding_assoc, h _ _ fun e => hv e.symm, Matrix.mul_zero]

/-- A matrix between two vertices moves the first strand. -/
theorem AtVertices.letter {x : Matrix (Pairs d) (Pairs d) B} (h : AtVertices x) {r c : V}
    (P : Matrix (Fin (d r)) (Fin (d c)) B) : AtVertices (strand P * x) := by
  obtain ⟨v, w, h⟩ := h
  refine ⟨r, w, fun v' w' hv => ?_⟩
  rcases eq_or_ne v' r with rfl | hr
  · rw [pairRows_strand_assoc, h _ _ fun e => hv ⟨rfl, e.2⟩, Matrix.mul_zero]
  · exact pairRows_strand_assoc_ne P hr w' x

/-- The braiding satisfies a quadratic relation or is its own inverse, as the vertices are equal or
not. -/
theorem AtVertices.quadratic {x : Matrix (Pairs d) (Pairs d) B} (h : AtVertices x) :
    braiding q B d true * x =
        braiding q B d false * x ∨
      braiding q B d true * x -
        braiding q B d false * x =
          ((q : k) - ((q⁻¹ : kˣ) : k)) • x := by
  obtain ⟨v, w, h⟩ := h
  rw [← sub_eq_zero, ← Matrix.sub_mul, braiding_sub, Matrix.smul_mul]
  have key (v' w' : V) : pairRows B d v' w' * (sameVertex B d * x) =
      if v' = w' then pairRows B d v' w' * x else 0 := by
    rw [← Matrix.mul_assoc, pairRows_mul_sameVertex]
    split_ifs
    exacts [rfl, Matrix.zero_mul x]
  by_cases hv : v = w
  · right
    congr 1
    refine ext_pairRows fun v' w' => ?_
    rw [key]
    by_cases hv' : v' = w'
    · rw [if_pos hv']
    · rw [if_neg hv', h _ _ fun e => hv' (e.1.trans (hv.trans e.2.symm))]
  · left
    rw [ext_pairRows (M := sameVertex B d * x) (N := 0) fun v' w' => ?_, smul_zero]
    rw [key, Matrix.mul_zero]
    split_ifs with hv'
    · exact h _ _ fun e => hv (e.1.symm.trans (hv'.trans e.2))
    · rfl

/-- The flip of two different vertices is zero or agrees with the braiding. -/
theorem AtVertices.constant {x : Matrix (Pairs d) (Pairs d) B} (h : AtVertices x) {v₁ w₁ : V}
    (hvw : v₁ ≠ w₁) : flipAt B d v₁ w₁ * x = 0 ∨
      braiding q B d true * x =
        braiding q B d false * x ∧
      flipAt B d v₁ w₁ * x = braiding q B d true * x := by
  obtain ⟨v, w, h⟩ := h
  have key : pairRows B d v₁ w₁ * (flipAt B d v₁ w₁ * x) =
      flipMat B (d v₁) (d w₁) * (pairRows B d w₁ v₁ * x) := by
    rw [← Matrix.mul_assoc, pairRows_mul_flipAt, Matrix.mul_assoc]
  have key' (v' w' : V) (hv : ¬(v' = v₁ ∧ w' = w₁)) :
      pairRows B d v' w' * (flipAt B d v₁ w₁ * x) = 0 := by
    rw [← Matrix.mul_assoc, pairRows_mul_flipAt_ne hv, Matrix.zero_mul]
  by_cases hv : w₁ = v ∧ v₁ = w
  · obtain ⟨rfl, rfl⟩ := hv
    refine .inr ⟨ext_pairRows fun v' w' => ?_, ext_pairRows fun v' w' => ?_⟩ <;>
      rw [pairRows_braiding_assoc] <;> by_cases hv : v' = v₁ ∧ w' = w₁
    · obtain ⟨rfl, rfl⟩ := hv
      rw [pairRows_braiding_assoc, braidingAt_ne q hvw, braidingAt_ne q hvw]
    · rw [pairRows_braiding_assoc, h _ _ fun e => hv e.symm, Matrix.mul_zero, Matrix.mul_zero]
    · obtain ⟨rfl, rfl⟩ := hv
      rw [key, braidingAt_ne q hvw]
    · rw [key' _ _ hv, h _ _ fun e => hv e.symm, Matrix.mul_zero]
  · refine .inl (ext_pairRows fun v' w' => ?_)
    rw [Matrix.mul_zero]
    by_cases hv' : v' = v₁ ∧ w' = w₁
    · obtain ⟨rfl, rfl⟩ := hv'
      rw [key, h _ _ hv, Matrix.mul_zero]
    · exact key' _ _ hv'

/-- The signed braiding of two places is a power of the braiding. -/
theorem val_braidUnit_zpow {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] [Fintype Q.I₀]
    [Fintype Q.I₁] [LinearOrder Q.I₁] {d : Q.I₀ → ℕ} {x y : Q.I₁ ×ₗ ℕ} (hx : (ofLex x).2 < 4)
    (hy : (ofLex y).2 < 4) (h : x ≠ y) :
    ((braidUnit q B d ^ orderSign (placeNumber x) (placeNumber y) : (Matrix _ _ B)ˣ) :
      Matrix (Pairs d) (Pairs d) B) = crossing q B d x y := by
  rcases h.lt_or_gt with h | h
  · rw [orderSign_of_lt (by exact_mod_cast (placeNumber_lt_iff hx hy).2 h), crossing_of_le h.le,
      zpow_one, braidUnit]
  · rw [orderSign_of_gt (by exact_mod_cast (placeNumber_lt_iff hy hx).2 h), crossing_of_lt h,
      _root_.zpow_neg_one, braidUnit, Units.inv_mk]

end Braid

section Exchange

variable {k : Type*} [Field k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B]
  {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] [Fintype Q.I₀] [Fintype Q.I₁]
  [LinearOrder Q.I₁] {d : Q.I₀ → ℕ} {G : Q.MatrixFamily d B}

/-- The matrices of the arrows on the first of two strands are exchanged by the rule. -/
theorem isExchange (h : IsQuiverFamily q G) :
    IsExchange (fun a : Q.I₁ ⊕ Q.I₁ => placeNumber (inPoint a)) (fun a => placeNumber (outPoint a))
      (braidUnit q B d) (fun a => strand (G a))
      (fun a b => contractionSign a b • flipAt B d (Q.doubledSource a) (Q.doubledSource b))
      ((q : k) - ((q⁻¹ : kˣ) : k)) AtVertices where
  toArePoints := arePoints
  self a := by
    have e := letter_exchange h a a
    have h₀ : contractionSign a a = 0 := by cases a <;> rfl
    rw [h₀, zero_smul, add_zero, crossing_of_le (le_refl (inPoint a)),
      crossing_of_le (le_refl (outPoint a))] at e
    rw [val_braidUnit_zpow q (inPoint_lt a) (outPoint_lt a) (inPoint_ne_outPoint a a)]
    change _ * braiding q B d true = braiding q B d true * _
    simpa only [mul_assoc] using e
  ne {a b} hab := by
    rw [val_braidUnit_zpow q (inPoint_lt a) (outPoint_lt b) (inPoint_ne_outPoint a b),
      val_braidUnit_zpow q (inPoint_lt b) (inPoint_lt a) (inPoint_injective.ne hab.symm),
      val_braidUnit_zpow q (outPoint_lt a) (outPoint_lt b) (outPoint_injective.ne hab),
      val_braidUnit_zpow q (inPoint_lt b) (outPoint_lt a) (inPoint_ne_outPoint b a)]
    exact letter_exchange h a b
  braid hx := hx.braid q true
  braid_inv hx := hx.braid q false
  letter a hx := hx.letter (G a)
  quadratic hx := hx.quadratic q
  constant {x} a b hx := by
    rcases eq_or_ne (Q.doubledSource a) (Q.doubledSource b) with hab | hab
    · refine .inl ?_
      have h₀ : contractionSign a b = 0 := by
        rcases a with e | e <;> rcases b with f | f
        exacts [rfl, if_neg fun h' => h'.2 (h'.1 ▸ hab), if_neg fun h' => h'.2 (h'.1 ▸ hab.symm),
          rfl]
      rw [h₀, zero_smul, zero_mul]
    · rcases hx.constant q hab with h | h
      · exact .inl (by rw [smul_mul_assoc, h, smul_zero])
      · exact .inr ⟨h.1, contractionSign a b, by
          rw [smul_mul_assoc, h.2, Int.cast_smul_eq_zsmul]
          rfl⟩

end Exchange

section Entry

variable {k : Type*} [Field k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B] {V : Type*} [Fintype V]
  [DecidableEq V] {d : V → ℕ}

variable (k B) in
/-- The entry at two basis vectors, each on both strands. -/
def twinEntry (x y : Σ v, Fin (d v)) : Matrix (Pairs d) (Pairs d) B →ₗ[k] B :=
  Matrix.entryLinearMap k B (x, x) (y, y)

/-- The braiding multiplies a row at two equal basis vectors by `q`. -/
theorem twinEntry_braiding_mul (x y : Σ v, Fin (d v)) (M : Matrix (Pairs d) (Pairs d) B) :
    twinEntry k B x y (braiding q B d true * M) = (q : k) • twinEntry k B x y M := by
  change (braiding q B d true * M) (x, x) (y, y) = (q : k) • M (x, x) (y, y)
  rw [Matrix.mul_apply, Finset.sum_eq_single (x, x)]
  · rw [braiding_apply, if_pos rfl, if_pos rfl, zero_add, ← Algebra.smul_def]
    simp [stayCoeff]
  · intro z _ hz
    rw [braiding_apply, if_pos rfl, if_neg hz, zero_add, zero_mul]
  · simp

/-- The braiding multiplies a column at two equal basis vectors by `q`. -/
theorem braiding_mul_single (y : Σ v, Fin (d v)) :
    braiding q B d true * Matrix.single (y, y) (y, y) 1 =
      (q : k) • Matrix.single (y, y) (y, y) (1 : B) := by
  ext x z
  by_cases hz : z = (y, y)
  · rw [hz, Matrix.mul_single_apply_same, mul_one, braiding_apply, Matrix.smul_apply]
    rcases eq_or_ne x (y, y) with rfl | hx
    · simp [stayCoeff, Algebra.smul_def]
    · rw [Matrix.single_apply_of_row_ne hx.symm, smul_zero, if_neg hx.symm, add_zero,
        if_neg (c := (y, y) = x.swap) fun e => hx (by rw [← Prod.swap_swap x, ← e]; rfl), ite_self]
  · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hz, Matrix.smul_apply,
      Matrix.single_apply_of_col_ne _ _ (Ne.symm hz), smul_zero]

/-- A matrix unit lives at one pair of vertices. -/
theorem atVertices_single (y : Σ v, Fin (d v)) :
    AtVertices (Matrix.single (y, y) (y, y) (1 : B)) := by
  refine ⟨y.1, y.1, fun v w h => ?_⟩
  ext x z
  rw [pairRows_mul_apply, Matrix.single_apply_of_row_ne]
  · rfl
  · rintro e
    exact h ⟨congrArg (fun p => p.1.1) e.symm, congrArg (fun p => p.2.1) e.symm⟩

/-- The entries of the product with a matrix on the first strand. -/
theorem kronecker_one_mul_apply {ι : Type*} (C : Matrix (Σ v, Fin (d v)) (Σ v, Fin (d v)) B)
    (N : Matrix (Pairs d) ι B) (x : Pairs d) (y : ι) :
    ((C ⊗ₖ (1 : Matrix (Σ v, Fin (d v)) (Σ v, Fin (d v)) B)) * N) x y =
      ∑ i, C x.1 i * N (i, x.2) y := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

/-- The product of matrices on the first strand. -/
theorem prod_map_kronecker_one {L : Type*} (P : L → Matrix (Σ v, Fin (d v)) (Σ v, Fin (d v)) B)
    (p : List L) :
    (p.map fun a => P a ⊗ₖ (1 : Matrix (Σ v, Fin (d v)) (Σ v, Fin (d v)) B)).prod =
      (p.map P).prod ⊗ₖ 1 := by
  induction p with
  | nil => simp
  | cons a p ih =>
    ext x y
    rw [List.map_cons, List.prod_cons, ih, kronecker_one_mul_apply, List.map_cons, List.prod_cons]
    simp [Matrix.mul_apply, Matrix.one_apply]

/-- The entry of two matrices, one on each strand, is a multiple of the product of their entries. -/
theorem twinEntry_mul_braiding_mul {x : Σ v, Fin (d v)} (hx : d x.1 = 1) (y : Σ v, Fin (d v))
    (C C' : Matrix (Σ v, Fin (d v)) (Σ v, Fin (d v)) B) :
    twinEntry k B x y ((C ⊗ₖ 1) * (braiding q B d true * ((C' ⊗ₖ 1) *
      Matrix.single (y, y) (y, y) 1))) = (if x = y then (q : k) else 1) • (C x y * C' x y) := by
  have h₁ (i : Σ v, Fin (d v)) (N : Matrix (Pairs d) (Pairs d) B) :
      (braiding q B d true * N) (i, x) (y, y) = (if i = x then 0 else N (x, i) (y, y)) +
        (if i = x then (q : k) else 0) • N (i, x) (y, y) := by
    have h₀ : stayCoeff q true i x = if i = x then (q : k) else 0 := by
      have h (h : i.1 = x.1) : (i.2 : ℕ) = x.2 := by
        have hi := i.2.isLt.trans_eq ((congrArg d h).trans hx)
        have hx' := x.2.isLt.trans_eq hx
        omega
      simp only [stayCoeff, basis_eq_iff, if_true]
      grind
    simp only [Matrix.mul_apply, braiding_apply, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      one_mul, h₀]
    refine congrArg₂ (· + ·) ?_ ?_
    · split_ifs with hi
      · simp
      · simp
    · simp [Algebra.smul_def]
  have h₂ (i j : Σ v, Fin (d v)) :
      ∑ l, C' i l * Matrix.single (y, y) (y, y) (1 : B) (l, j) (y, y) =
        if j = y then C' i y else 0 := by
    rw [Finset.sum_eq_single y]
    · rcases eq_or_ne j y with rfl | hj
      · simp
      · rw [if_neg hj, Matrix.single_apply_of_row_ne (by simpa using hj.symm), mul_zero]
    · intro l _ hl
      rw [Matrix.single_apply_of_row_ne (by simp [hl.symm]), mul_zero]
    · simp
  rw [twinEntry, Matrix.entryLinearMap_apply]
  simp only [kronecker_one_mul_apply, h₁, h₂]
  rcases eq_or_ne x y with rfl | hxy
  · rw [Finset.sum_eq_single x]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  · rw [Finset.sum_eq_single y]
    · simp [hxy, hxy.symm]
    · intro i _ hi
      simp [hi, hxy]
    · simp

end Entry

section Words

/-- **The entries of two words commute** up to a scalar and products of entries of smaller weight,
between a basis vector that is alone at its vertex and another one. -/
theorem exists_weight {k : Type*} [Field k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B]
    {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] [Fintype Q.I₀] [Fintype Q.I₁]
    [LinearOrder Q.I₁] {d : Q.I₀ → ℕ} {G : Q.MatrixFamily d B} (h : IsQuiverFamily q G)
    {x : Σ v, Fin (d v)} (hx : d x.1 = 1) (y : Σ v, Fin (d v)) {c : List (Q.I₁ ⊕ Q.I₁) → B}
    (hc : ∀ p, c p = (p.map fun a => block (G a)).prod x y) :
    ∃ w : List (Q.I₁ ⊕ Q.I₁) → ℝ, (∀ p, 0 ≤ w p) ∧ (∀ t, {p | w p ≤ t}.Finite) ∧
      ∀ p p', ∃ s : k, s ≠ 0 ∧ c p * c p' - s • (c p' * c p) ∈
        Submodule.span k {f | ∃ r r', w r + w r' < w p + w p' ∧ f = c r * c r'} := by
  have h' := isExchange h
  obtain ⟨w, hw⟩ := h'.exists_isWeight
  refine ⟨w, fun p => (Nat.cast_nonneg _).trans (hw.length_le p), fun t => ?_, fun p p' => ?_⟩
  · refine (List.finite_length_le _ ⌊t⌋₊).subset fun p hp => ?_
    exact Nat.le_floor ((hw.length_le p).trans hp)
  have key (p p' : List (Q.I₁ ⊕ Q.I₁)) : pairing (braidUnit q B d) (fun a => strand (G a))
      (Matrix.single (y, y) (y, y) 1) (twinEntry k B x y) p p' =
        (if x = y then q else 1 : kˣ) • (c p * c p') := by
    simp only [pairing, strand_eq, prod_map_kronecker_one, hc]
    refine (twinEntry_mul_braiding_mul hx y _ _).trans ?_
    split_ifs <;> rfl
  obtain ⟨e, he⟩ := exists_pairing_sub_mem h' (atVertices_single y) (twinEntry_braiding_mul x y)
    (braiding_mul_single y) hw p p'
  refine ⟨(q ^ e : kˣ), (q ^ e).ne_zero, ?_⟩
  rw [key, key, smul_comm, ← smul_sub] at he
  refine (Submodule.smul_mem_iff' _ _).1 (Submodule.span_le.2 ?_ he)
  rintro _ ⟨r, r', hr, rfl⟩
  rw [key]
  exact (Submodule.smul_mem_iff' _ _).2 (Submodule.subset_span ⟨r, r', hr, rfl⟩)

variable {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [Fintype Q.I₀] [Fintype Q.I₁]
  [LinearOrder Q.I₁] {d : Q.I₀ → ℕ}

/-- The entries of two words in the arrows of the quiver commute in this sense. -/
theorem exists_wordWeight (q : ℂˣ) {x : Σ v, Fin (d v)} (hx : d x.1 = 1) (y : Σ v, Fin (d v)) :
    ∃ w : List (Q.I₁ ⊕ Q.I₁) → ℝ, (∀ p, 0 ≤ w p) ∧ (∀ t, {p | w p ≤ t}.Finite) ∧
      ∀ p p', ∃ s : ℂ, s ≠ 0 ∧ wordEntry q x y p * wordEntry q x y p' -
          s • (wordEntry q x y p' * wordEntry q x y p) ∈
        Submodule.span ℂ {f | ∃ r r', w r + w r' < w p + w p' ∧
          f = wordEntry q x y r * wordEntry q x y r'} :=
  exists_weight (DetLocalizedQuantumQuiverAlgebra.isLocalizedFamily_gen (q := q) (Q := Q)
    (d := d)).toIsQuiverFamily hx y fun _ => rfl

end Words

end FurtherProofs.QuiverAzumaya
