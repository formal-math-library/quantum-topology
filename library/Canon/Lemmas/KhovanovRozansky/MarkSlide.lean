import Canon.Diagram.Component
import Canon.Lemmas.KhovanovRozansky.CrossinglessHomology
import Canon.Lemmas.KhovanovRozansky.InducedMap
import Canon.Lemmas.KhovanovRozansky.ReplaceComm

/-!
# The marks on one component of a link act alike

On the complex of a crossing the composites of `χ₀` and `χ₁` are the multiplications with the
difference of two marks on one strand, and the sum of the marks that leave the crossing acts like
that of the marks that arrive.  So the marks on the two sides of a crossing, on one strand, act
alike up to homotopy on the complex of a marked link diagram, and all marks on one component act
alike on link homology.

## Main definitions

* `KhovanovRozansky.LinkMarking.factorMap`: a matrix in one tensor factor.
* `KhovanovRozansky.LinkMarking.nullIdeal`: the polynomials in the marks that act by zero up to
  homotopy.

## Main results

* `KhovanovRozansky.LinkMarking.X_markAt_sub_mem_nullIdeal`: the marks on the two sides of a
  crossing.
* `KhovanovRozansky.LinkMarking.X_markAt_sub_mem_nullIdeal_of_componentOf_eq`: the marks on one
  component of the minimally marked diagram.
* `KhovanovRozansky.LinkMarking.represents_zero_of_mem_nullIdeal`: the action on link homology.
-/

noncomputable section

open MatrixFactorization

namespace KhovanovRozansky

namespace LinkMarking

variable {X : Σ P : Diagram.PD, P.Orientation} (m : LinkMarking X) (n : ℕ)

/-- A matrix on the basis elements of one factor, tensored with the identities of the other
factors. -/
def factorMap (r : m.Position)
    (M : FactorGen n (m.kind r) → FactorGen n (m.kind r) → MvPolynomial m.MarkVar ℚ) :
    m.Chain n →ₗ[MvPolynomial m.MarkVar ℚ] m.Chain n :=
  ∑ x ∈ genFinset n (m.kind r) ×ˢ genFinset n (m.kind r), M x.2 x.1 • m.replaceGen n r x.1 x.2

/-- The matrix changes the parity by `p` and the cohomological degree by `h`. -/
def HasChange (r : m.Position)
    (M : FactorGen n (m.kind r) → FactorGen n (m.kind r) → MvPolynomial m.MarkVar ℚ)
    (p : ZMod 2) (h : ℤ) : Prop :=
  ∀ b a, M b a ≠ 0 → genParity n (m.kind r) a + genParity n (m.kind r) b = p ∧
    genHeight n (m.kind r) b - genHeight n (m.kind r) a = h

variable {m n} {r s : m.Position}
  {M : FactorGen n (m.kind r) → FactorGen n (m.kind r) → MvPolynomial m.MarkVar ℚ}
  {N : FactorGen n (m.kind s) → FactorGen n (m.kind s) → MvPolynomial m.MarkVar ℚ}
  {p p' : ZMod 2} {h h' : ℤ}

open Classical in
/-- The coefficients of a chain after a matrix in one factor. -/
theorem factorMap_apply (hM : m.HasChange n r M p h) (v : m.Chain n) (γ : m.Index n) :
    m.factorMap n r M v γ = m.passSign n r γ p h • ∑ a ∈ genFinset n (m.kind r),
      M (γ r) a * v (Function.update γ r a) := by
  simp only [factorMap, LinearMap.sum_apply, Finsupp.finsetSum_apply, LinearMap.smul_apply,
    Finsupp.smul_apply, replaceGen_apply, smul_eq_mul, Finset.smul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (γ r)]
  · rw [if_pos rfl]
    by_cases h0 : M (γ r) a = 0
    · simp [h0]
    · rw [(hM _ _ h0).1, (hM _ _ h0).2, mul_smul_comm]
  · intro b _ hb
    rw [if_neg hb.symm, mul_zero]
  · exact fun h => absurd (mem_genFinset n _) h

/-- Matrices in different factors commute up to the Koszul signs. -/
theorem factorMap_comm (hrs : r ≠ s) (hM : m.HasChange n r M p h) (hN : m.HasChange n s N p' h')
    (v : m.Chain n) :
    m.factorMap n r M (m.factorMap n s N v) =
      (paritySign (p * p') * (h * h').negOnePow : ℤ) •
        m.factorMap n s N (m.factorMap n r M v) := by
  simp only [factorMap, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h0 : M x.2 x.1 = 0
  · simp [h0]
  by_cases h1 : N y.2 y.1 = 0
  · simp [h1]
  rw [replaceGen_replaceGen m n hrs, (hM _ _ h0).1, (hM _ _ h0).2, (hN _ _ h1).1, (hN _ _ h1).2,
    smul_comm (N y.2 y.1), smul_comm (N y.2 y.1), smul_comm (M x.2 x.1)]

/-- The signs of two maps in one factor multiply. -/
theorem passSign_mul (γ : m.Index n) (p p' : ZMod 2) (h h' : ℤ) :
    m.passSign n r γ p h * m.passSign n r γ p' h' = m.passSign n r γ (p + p') (h + h') := by
  have hadd (a b : ZMod 2) : paritySign (a + b) = paritySign a * paritySign b := by
    revert a b
    decide
  simp only [passSign, add_mul, hadd, Int.negOnePow_add, Units.val_mul]
  ring

/-- The product of two matrices in one factor. -/
theorem factorMap_factorMap
    {M' : FactorGen n (m.kind r) → FactorGen n (m.kind r) → MvPolynomial m.MarkVar ℚ}
    {L : FactorGen n (m.kind r) → FactorGen n (m.kind r) → MvPolynomial m.MarkVar ℚ}
    (hM : m.HasChange n r M p h) (hM' : m.HasChange n r M' p' h')
    (hL : ∀ b a, L b a = ∑ k ∈ genFinset n (m.kind r), M b k * M' k a) (v : m.Chain n) :
    m.factorMap n r M (m.factorMap n r M' v) = m.factorMap n r L v := by
  classical
  have hL' : m.HasChange n r L (p + p') (h + h') := fun b a hba => by
    rw [hL] at hba
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hba
    obtain ⟨h₁, h₂⟩ := hM b k (left_ne_zero_of_mul hk)
    obtain ⟨h₃, h₄⟩ := hM' k a (right_ne_zero_of_mul hk)
    refine ⟨?_, by rw [← h₂, ← h₄]; ring⟩
    rw [← h₁, ← h₃]
    linear_combination -genParity n (m.kind r) k * (CharTwo.two_eq_zero (R := ZMod 2))
  refine Finsupp.ext fun γ => ?_
  rw [factorMap_apply hM, factorMap_apply hL', ← passSign_mul, mul_smul]
  refine congrArg _ ?_
  rw [Finset.smul_sum]
  simp only [factorMap_apply hM', Function.update_self, Function.update_idem, passSign_update, hL,
    mul_smul_comm, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, mul_assoc]
  rw [Finset.sum_comm]

/-- The multiple of the identity. -/
theorem factorMap_scalar {q : MvPolynomial m.MarkVar ℚ} (hq : ∀ a, M a a = q)
    (h0 : ∀ b a, b ≠ a → M b a = 0) (v : m.Chain n) : m.factorMap n r M v = q • v := by
  classical
  have hM' : m.HasChange n r M 0 0 := fun b a hba => by
    obtain rfl : b = a := by
      by_contra hne
      exact hba (h0 b a hne)
    exact ⟨CharTwo.add_self_eq_zero _, sub_self _⟩
  refine Finsupp.ext fun γ => ?_
  rw [factorMap_apply hM', Finset.sum_eq_single (γ r)]
  · simp [hq, passSign, paritySign]
  · intro a _ ha
    rw [h0 _ _ ha.symm, zero_mul]
  · exact fun h => absurd (mem_genFinset n _) h

variable (m n) in
/-- The matrices of the factorizations change the parity. -/
theorem hasChange_dEntry (r : m.Position) : m.HasChange n r (m.dEntry n r) 1 0 := by
  intro b a hba
  rcases r with c | a' | l
  · obtain ⟨b, y⟩ := (b : Bool × (Fin 2 ⊕ Fin 2))
    obtain ⟨a, z⟩ := (a : Bool × (Fin 2 ⊕ Fin 2))
    simp only [dEntry] at hba
    split_ifs at hba with hab
    · obtain rfl : b = a := hab
      refine ⟨?_, sub_self _⟩
      rcases y with y | y <;> rcases z with z | z <;> cases b <;>
        first
          | rfl
          | exact absurd (by simp [resolutionBlocks]) hba
    · exact absurd rfl hba
  · revert hba
    change !![0, _; _, 0] (b : Fin 2) (a : Fin 2) ≠ 0 → _
    intro hba
    refine ⟨?_, sub_self 0⟩
    change ((a : Fin 2) : ℕ) + (((b : Fin 2) : ℕ) : ZMod 2) = 1
    generalize (a : Fin 2) = a at *
    generalize (b : Fin 2) = b at *
    fin_cases a <;> fin_cases b <;> simp at hba ⊢
  · exact absurd rfl hba

variable (m n) in
/-- The matrices of the maps `χ` change the cohomological degree. -/
theorem hasChange_eEntry (r : m.Position) : m.HasChange n r (m.eEntry n r) 0 1 := by
  intro b a hba
  rcases r with c | r
  · obtain ⟨b, y⟩ := (b : Bool × (Fin 2 ⊕ Fin 2))
    obtain ⟨a, z⟩ := (a : Bool × (Fin 2 ⊕ Fin 2))
    simp only [eEntry] at hba
    split_ifs at hba with hab
    · obtain ⟨ha, hb⟩ := hab
      refine ⟨?_, ?_⟩
      · rcases y with y | y <;> rcases z with z | z <;> cases a <;>
          first
            | rfl
            | exact absurd (by simp [chiBlocks]) hba
      · change crossingHeight _ b - crossingHeight _ a = 1
        change a = _ at ha
        change b = _ at hb
        rw [ha, hb]
        generalize complex.isPositive _ (linkOrientation X.1 X.2) c = s
        cases s <;> rfl
    · exact absurd rfl hba
  · exact absurd rfl hba

variable (m n) in
/-- The differential of the factorizations as the sum over the factors. -/
theorem factorDifferential_eq_sum (v : m.Chain n) :
    m.factorDifferential n v = ∑ r, m.factorMap n r (m.dEntry n r) v := by
  refine Finsupp.ext fun γ => ?_
  rw [factorDifferential_apply, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [factorMap_apply (m.hasChange_dEntry n r), passSign, one_mul, zero_mul, Int.negOnePow_zero,
    Units.val_one, mul_one]

variable (m n) in
/-- The differential of the complex as the sum over the factors. -/
theorem edgeDifferential_eq_sum (v : m.Chain n) :
    m.edgeDifferential n v = ∑ r, m.factorMap n r (m.eEntry n r) v := by
  refine Finsupp.ext fun γ => ?_
  rw [edgeDifferential_apply, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [factorMap_apply (m.hasChange_eEntry n r), passSign, one_mul, zero_mul,
    show paritySign 0 = 1 from rfl, one_mul]

/-- The commutator of a sum over the factors with a matrix in one factor is local. -/
theorem sum_factorMap_factorMap
    {E : ∀ r : m.Position, FactorGen n (m.kind r) → FactorGen n (m.kind r) →
      MvPolynomial m.MarkVar ℚ}
    (hE : ∀ r, m.HasChange n r (E r) p h) (hN : m.HasChange n s N p' h') (v : m.Chain n) :
    (∑ r, m.factorMap n r (E r) (m.factorMap n s N v)) -
        (paritySign (p * p') * (h * h').negOnePow : ℤ) •
          m.factorMap n s N (∑ r, m.factorMap n r (E r) v) =
      m.factorMap n s (E s) (m.factorMap n s N v) -
        (paritySign (p * p') * (h * h').negOnePow : ℤ) •
          m.factorMap n s N (m.factorMap n s (E s) v) := by
  rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_single s (fun r _ hr => ?_) fun h => absurd (Finset.mem_univ s) h
  rw [factorMap_comm hr (hE r) hN, sub_self]

end LinkMarking

/-! ### The matrices of a crossing -/

section matrices

variable {ι : Type} (n : ℕ) (b : Bool) (i₁ i₂ i₃ i₄ : ι)

/-- The matrix of the map against the differential of a crossing, leaving the resolution `b`:
`χ₁` with the parameter `l = 1`, or `χ₀` with `μ = 1`. -/
def chiBackBlocks : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (MvPolynomial ι ℚ) :=
  let x : ι → MvPolynomial ι ℚ := MvPolynomial.X
  bif b then
    Matrix.fromBlocks (chiOneMatrices n 1 (x i₁) (x i₂) (x i₃) (x i₄)).1 0 0
      (chiOneMatrices n 1 (x i₁) (x i₂) (x i₃) (x i₄)).2
  else
    Matrix.fromBlocks (chiZeroMatrices n 1 (x i₁) (x i₂) (x i₃) (x i₄)).1 0 0
      (chiZeroMatrices n 1 (x i₁) (x i₂) (x i₃) (x i₄)).2

/-- The difference of two variables on one strand, which `χ₀` and `χ₁` compose to. -/
def chiDifference : MvPolynomial ι ℚ :=
  bif b then MvPolynomial.X i₄ - MvPolynomial.X i₂ else MvPolynomial.X i₁ - MvPolynomial.X i₃

/-- The map against the differential, then the differential. -/
theorem chiBlocks_mul_chiBackBlocks :
    chiBlocks n (!b) i₁ i₂ i₃ i₄ * chiBackBlocks n b i₁ i₂ i₃ i₄ =
      chiDifference b i₁ i₂ i₃ i₄ • 1 := by
  cases b <;> simp only [chiBlocks, chiBackBlocks, chiDifference, Bool.not_true, Bool.not_false,
    cond_true, cond_false, Matrix.fromBlocks_multiply] <;>
  · refine Matrix.ext fun i j => ?_
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [chiOneMatrices, chiZeroMatrices] <;> ring

/-- The differential, then the map against it. -/
theorem chiBackBlocks_mul_chiBlocks :
    chiBackBlocks n b i₁ i₂ i₃ i₄ * chiBlocks n (!b) i₁ i₂ i₃ i₄ =
      chiDifference b i₁ i₂ i₃ i₄ • 1 := by
  cases b <;> simp only [chiBlocks, chiBackBlocks, chiDifference, Bool.not_true, Bool.not_false,
    cond_true, cond_false, Matrix.fromBlocks_multiply] <;>
  · refine Matrix.ext fun i j => ?_
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [chiOneMatrices, chiZeroMatrices] <;> ring

/-- The map against the differential is one of factorizations. -/
theorem resolutionBlocks_mul_chiBackBlocks :
    resolutionBlocks n (!b) i₁ i₂ i₃ i₄ * chiBackBlocks n b i₁ i₂ i₃ i₄ =
      chiBackBlocks n b i₁ i₂ i₃ i₄ * resolutionBlocks n b i₁ i₂ i₃ i₄ := by
  cases b <;> simp only [resolutionBlocks, chiBackBlocks, Bool.not_true, Bool.not_false,
    cond_true, cond_false, Matrix.fromBlocks_multiply, chiOneMatrices_snd_mul,
    chiOneMatrices_fst_mul, chiZeroMatrices_snd_mul, chiZeroMatrices_fst_mul] <;> simp

/-- The homotopy of the sum of the variables that leave a crossing with those that arrive. -/
def sumBlocks : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (MvPolynomial ι ℚ) :=
  bif b then Matrix.fromBlocks 0 !![0, 0; 0, -1] !![1, 0; 0, 0] 0
  else Matrix.fromBlocks 0 !![0, 0; 1, -1] !![1, 0; 1, 0] 0

/-- It is one. -/
theorem resolutionBlocks_mul_sumBlocks_add :
    resolutionBlocks n b i₁ i₂ i₃ i₄ * sumBlocks b +
        sumBlocks b * resolutionBlocks n b i₁ i₂ i₃ i₄ =
      (MvPolynomial.X i₁ + MvPolynomial.X i₂ - MvPolynomial.X i₃ - MvPolynomial.X i₄ :
        MvPolynomial ι ℚ) • 1 := by
  cases b <;> simp only [resolutionBlocks, sumBlocks, cond_true, cond_false,
    Matrix.fromBlocks_multiply] <;>
  · refine Matrix.ext fun i j => ?_
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [resolutionZeroMatrices, resolutionOneMatrices] <;> ring

end matrices

/-- The matrices between the resolutions of a crossing, in blocks. -/
abbrev Blocks (R : Type*) : Type _ :=
  Bool → Bool → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R

namespace LinkMarking

variable {X : Σ P : Diagram.PD, P.Orientation} (m : LinkMarking X) (n : ℕ) (c : X.1.Crossing)

/-- The matrix of a crossing with the given blocks. -/
def blockEntry (P : Blocks (MvPolynomial m.MarkVar ℚ))
    (b a : FactorGen n (m.kind (.inl c))) : MvPolynomial m.MarkVar ℚ :=
  P (b : Bool × (Fin 2 ⊕ Fin 2)).1 (a : Bool × (Fin 2 ⊕ Fin 2)).1 b.2 a.2

/-- The blocks of the map against the differential at one crossing. -/
def backBlocks : Blocks (MvPolynomial m.MarkVar ℚ) := fun b a =>
  let x := complex.crossingMarks _ (linkOrientation X.1 X.2) m c
  let s := complex.isPositive _ (linkOrientation X.1 X.2) c
  if a = s ∧ b = !s then chiBackBlocks n s x.1 x.2.1 x.2.2.1 x.2.2.2 else 0

/-- The blocks of the differential at one crossing. -/
def edgeBlocks : Blocks (MvPolynomial m.MarkVar ℚ) := fun b a =>
  let x := complex.crossingMarks _ (linkOrientation X.1 X.2) m c
  let s := complex.isPositive _ (linkOrientation X.1 X.2) c
  if a = !s ∧ b = s then chiBlocks n a x.1 x.2.1 x.2.2.1 x.2.2.2 else 0

/-- The blocks of the differential of the factorizations at one crossing. -/
def factorBlocks : Blocks (MvPolynomial m.MarkVar ℚ) := fun b a =>
  let x := complex.crossingMarks _ (linkOrientation X.1 X.2) m c
  if b = a then resolutionBlocks n a x.1 x.2.1 x.2.2.1 x.2.2.2 else 0

/-- The matrix of the differential of the complex at a crossing, in blocks. -/
theorem eEntry_eq : m.eEntry n (.inl c) = m.blockEntry n c (m.edgeBlocks n c) := by
  funext b a
  simp only [eEntry, edgeBlocks, blockEntry]
  split_ifs <;> rfl

/-- The matrix of the differential of the factorizations at a crossing, in blocks. -/
theorem dEntry_eq : m.dEntry n (.inl c) = m.blockEntry n c (m.factorBlocks n c) := by
  funext b a
  simp only [dEntry, factorBlocks, blockEntry]
  split_ifs <;> rfl

variable {m n c} {P Q : Blocks (MvPolynomial m.MarkVar ℚ)} {p p' : ZMod 2} {h h' : ℤ}

/-- The product of two matrices of a crossing, in blocks. -/
theorem factorMap_blockEntry_mul (hP : m.HasChange n (.inl c) (m.blockEntry n c P) p h)
    (hQ : m.HasChange n (.inl c) (m.blockEntry n c Q) p' h') (v : m.Chain n) :
    m.factorMap n (.inl c) (m.blockEntry n c P) (m.factorMap n (.inl c) (m.blockEntry n c Q) v) =
      m.factorMap n (.inl c)
        (m.blockEntry n c fun b a => P b true * Q true a + P b false * Q false a) v := by
  refine factorMap_factorMap hP hQ (fun b a => ?_) v
  obtain ⟨b, y⟩ := (b : Bool × (Fin 2 ⊕ Fin 2))
  obtain ⟨a, z⟩ := (a : Bool × (Fin 2 ⊕ Fin 2))
  refine Eq.symm ((Fintype.sum_prod_type (α₁ := Bool) (α₂ := Fin 2 ⊕ Fin 2) _).trans ?_)
  rw [Fintype.sum_bool]
  rfl

/-- The sum of two matrices of a crossing, in blocks. -/
theorem factorMap_blockEntry_add (v : m.Chain n) :
    m.factorMap n (.inl c) (m.blockEntry n c P) v + m.factorMap n (.inl c) (m.blockEntry n c Q) v =
      m.factorMap n (.inl c) (m.blockEntry n c fun b a => P b a + Q b a) v := by
  simp only [factorMap, LinearMap.sum_apply, LinearMap.smul_apply, ← Finset.sum_add_distrib,
    ← add_smul]
  rfl

/-- A multiple of the identity of a crossing, in blocks. -/
theorem factorMap_blockEntry_scalar {q : MvPolynomial m.MarkVar ℚ}
    (hP : ∀ b a, P b a = if b = a then q • 1 else 0) (v : m.Chain n) :
    m.factorMap n (.inl c) (m.blockEntry n c P) v = q • v := by
  refine factorMap_scalar (fun a => ?_) (fun b a hne => ?_) v
  · rw [blockEntry, hP, if_pos rfl, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  · rw [blockEntry, hP]
    split_ifs with h
    · rw [Matrix.smul_apply, Matrix.one_apply_ne fun e => hne (Prod.ext h e), smul_zero]
    · rfl

variable (m n c)

/-- The map against the differential lowers the cohomological degree. -/
theorem hasChange_backBlocks :
    m.HasChange n (.inl c) (m.blockEntry n c (m.backBlocks n c)) 0 (-1) := by
  rintro ⟨b, y⟩ ⟨a, z⟩ hba
  simp only [blockEntry, backBlocks] at hba
  split_ifs at hba with hab
  · obtain ⟨ha, hb⟩ := hab
    refine ⟨?_, ?_⟩
    · rcases y with y | y <;> rcases z with z | z
      · rfl
      · exact absurd (by
          cases complex.isPositive _ (linkOrientation X.1 X.2) c <;> simp [chiBackBlocks]) hba
      · exact absurd (by
          cases complex.isPositive _ (linkOrientation X.1 X.2) c <;> simp [chiBackBlocks]) hba
      · rfl
    · change crossingHeight _ b - crossingHeight _ a = -1
      rw [ha, hb]
      generalize complex.isPositive _ (linkOrientation X.1 X.2) c = s
      cases s <;> rfl
  · exact absurd rfl hba

/-- The homotopy of the sum changes the parity. -/
theorem hasChange_sumBlocks : m.HasChange n (.inl c)
    (m.blockEntry n c fun b a => if b = a then sumBlocks a else 0) 1 0 := by
  rintro ⟨b, y⟩ ⟨a, z⟩ hba
  simp only [blockEntry] at hba
  split_ifs at hba with hab
  · obtain rfl : b = a := hab
    refine ⟨?_, sub_self _⟩
    rcases y with y | y <;> rcases z with z | z
    · exact absurd (by cases b <;> simp [sumBlocks]) hba
    · rfl
    · rfl
    · exact absurd (by cases b <;> simp [sumBlocks]) hba
  · exact absurd rfl hba

/-- The map against the differential at one crossing, tensored with the identities of the other
factors. -/
def crossingBack : m.Chain n →ₗ[MvPolynomial m.MarkVar ℚ] m.Chain n :=
  m.factorMap n (.inl c) (m.blockEntry n c (m.backBlocks n c))

/-- The homotopy of the sum of the variables that leave a crossing with those that arrive,
tensored with the identities of the other factors. -/
def crossingSum : m.Chain n →ₗ[MvPolynomial m.MarkVar ℚ] m.Chain n :=
  m.factorMap n (.inl c) (m.blockEntry n c fun b a => if b = a then sumBlocks a else 0)

/-- The map against the differential at a crossing makes the difference of two variables on one of
its strands null-homotopic. -/
theorem edgeDifferential_crossingBack (v : m.Chain n) :
    m.edgeDifferential n (m.crossingBack n c v) + m.crossingBack n c (m.edgeDifferential n v) =
      (let x := complex.crossingMarks _ (linkOrientation X.1 X.2) m c
      chiDifference (complex.isPositive _ (linkOrientation X.1 X.2) c) x.1 x.2.1 x.2.2.1 x.2.2.2) •
        v := by
  have hE := m.hasChange_eEntry n (.inl c)
  have hB := m.hasChange_backBlocks n c
  have key := sum_factorMap_factorMap (m.hasChange_eEntry n) hB v
  rw [← edgeDifferential_eq_sum, ← edgeDifferential_eq_sum,
    show (paritySign (0 * 0) * ((1 : ℤ) * -1).negOnePow : ℤ) = -1 from rfl, neg_one_smul,
    sub_neg_eq_add, neg_one_smul, sub_neg_eq_add] at key
  refine key.trans ?_
  rw [eEntry_eq] at hE ⊢
  rw [factorMap_blockEntry_mul hE hB, factorMap_blockEntry_mul hB hE, factorMap_blockEntry_add]
  refine factorMap_blockEntry_scalar (fun b a => ?_) v
  simp only [edgeBlocks, backBlocks]
  generalize complex.crossingMarks _ (linkOrientation X.1 X.2) m c = x
  generalize complex.isPositive _ (linkOrientation X.1 X.2) c = s
  have h₁ := chiBlocks_mul_chiBackBlocks n s x.1 x.2.1 x.2.2.1 x.2.2.2
  have h₂ := chiBackBlocks_mul_chiBlocks n s x.1 x.2.1 x.2.2.1 x.2.2.2
  cases s <;> simp only [Bool.not_true, Bool.not_false] at h₁ h₂ ⊢ <;>
    cases b <;> cases a <;> simp [h₁, h₂]

/-- The map against the differential is one of factorizations. -/
theorem factorDifferential_crossingBack (v : m.Chain n) :
    m.factorDifferential n (m.crossingBack n c v) =
      m.crossingBack n c (m.factorDifferential n v) := by
  have hD := m.hasChange_dEntry n (.inl c)
  have hB := m.hasChange_backBlocks n c
  have key := sum_factorMap_factorMap (m.hasChange_dEntry n) hB v
  rw [← factorDifferential_eq_sum, ← factorDifferential_eq_sum,
    show (paritySign (1 * 0) * ((0 : ℤ) * -1).negOnePow : ℤ) = 1 from rfl, one_smul, one_smul]
    at key
  refine sub_eq_zero.1 (key.trans (sub_eq_zero.2 ?_))
  rw [dEntry_eq] at hD ⊢
  rw [factorMap_blockEntry_mul hD hB, factorMap_blockEntry_mul hB hD]
  refine congrArg (fun P => m.factorMap n (.inl c) (m.blockEntry n c P) v)
    (funext₂ fun b a => ?_)
  simp only [factorBlocks, backBlocks]
  generalize complex.crossingMarks _ (linkOrientation X.1 X.2) m c = x
  generalize complex.isPositive _ (linkOrientation X.1 X.2) c = s
  have h := resolutionBlocks_mul_chiBackBlocks n s x.1 x.2.1 x.2.2.1 x.2.2.2
  cases s <;> cases b <;> cases a <;> simp
  all_goals exact h

/-- The sum of the variables that leave a crossing and that of those that arrive act alike up to a
homotopy of factorizations. -/
theorem factorDifferential_crossingSum (v : m.Chain n) :
    m.factorDifferential n (m.crossingSum n c v) + m.crossingSum n c (m.factorDifferential n v) =
      (let x := complex.crossingMarks _ (linkOrientation X.1 X.2) m c
      (MvPolynomial.X x.1 + MvPolynomial.X x.2.1 - MvPolynomial.X x.2.2.1 - MvPolynomial.X x.2.2.2 :
        MvPolynomial m.MarkVar ℚ)) • v := by
  have hD := m.hasChange_dEntry n (.inl c)
  have hS := m.hasChange_sumBlocks n c
  have key := sum_factorMap_factorMap (m.hasChange_dEntry n) hS v
  rw [← factorDifferential_eq_sum, ← factorDifferential_eq_sum,
    show (paritySign (1 * 1) * ((0 : ℤ) * 0).negOnePow : ℤ) = -1 from rfl, neg_one_smul,
    sub_neg_eq_add, neg_one_smul, sub_neg_eq_add] at key
  refine key.trans ?_
  rw [dEntry_eq] at hD ⊢
  rw [factorMap_blockEntry_mul hD hS, factorMap_blockEntry_mul hS hD, factorMap_blockEntry_add]
  refine factorMap_blockEntry_scalar (fun b a => ?_) v
  simp only [factorBlocks]
  generalize complex.crossingMarks _ (linkOrientation X.1 X.2) m c = x
  have h := resolutionBlocks_mul_sumBlocks_add n b x.1 x.2.1 x.2.2.1 x.2.2.2
  cases b <;> cases a <;> simp
  all_goals exact h

end LinkMarking

/-! ### Polynomials that act by zero -/

namespace LinkMarking

variable {X : Σ P : Diagram.PD, P.Orientation} (m : LinkMarking X) (n : ℕ)

/-- The polynomials in the marks whose multiplication is null-homotopic on the complex of a marked
diagram, by maps that are linear over all marks; degrees are left out. -/
def nullIdeal : Ideal (MvPolynomial m.MarkVar ℚ) where
  carrier := {q | ∃ η K : m.Chain n →ₗ[MvPolynomial m.MarkVar ℚ] m.Chain n,
    (∀ v, m.factorDifferential n (η v) = η (m.factorDifferential n v)) ∧
    ∀ v, q • v = m.edgeDifferential n (η v) + η (m.edgeDifferential n v) +
      (m.factorDifferential n (K v) + K (m.factorDifferential n v))}
  zero_mem' := ⟨0, 0, by simp, by simp⟩
  add_mem' := by
    rintro p q ⟨η, K, h, e⟩ ⟨η', K', h', e'⟩
    refine ⟨η + η', K + K', fun v => by simp [h, h'], fun v => ?_⟩
    rw [add_smul, e, e']
    simp only [LinearMap.add_apply, map_add]
    abel
  smul_mem' := by
    rintro p q ⟨η, K, h, e⟩
    refine ⟨p • η, p • K, fun v => by simp [h], fun v => ?_⟩
    rw [smul_eq_mul, mul_smul, e]
    simp only [LinearMap.smul_apply, map_smul, smul_add]

variable {m n}

/-- The variables of the marks on the two sides of a crossing, on one strand, act alike up to
homotopy. -/
theorem X_markAt_sub_mem_nullIdeal (d : X.1.Dart) :
    (MvPolynomial.X (m.markAt d) - MvPolynomial.X (m.markAt (X.1.opp d)) :
      MvPolynomial m.MarkVar ℚ) ∈ m.nullIdeal n := by
  obtain ⟨c, i⟩ := d
  let f (i : ZMod 4) : MvPolynomial m.MarkVar ℚ := MvPolynomial.X (m.markAt (c, i))
  generalize hr : outIndex (linkOrientation X.1 X.2) c = r
  have hB : (bif complex.isPositive _ (linkOrientation X.1 X.2) c then f (r + 2) - f r
      else f (r + 1) - f (r + 3)) ∈ m.nullIdeal n :=
    ⟨m.crossingBack n c, 0, m.factorDifferential_crossingBack n c, fun v => by
      rw [m.edgeDifferential_crossingBack n c, ← hr]
      simp [chiDifference, complex.crossingMarks, f, markAt]⟩
  have hS : f (r + 1) + f r - f (r + 3) - f (r + 2) ∈ m.nullIdeal n :=
    ⟨0, m.crossingSum n c, by simp, fun v => by
      rw [m.factorDifferential_crossingSum n c, ← hr]
      simp [complex.crossingMarks, f, markAt]⟩
  have h₀ : f r - f (r + 2) ∈ m.nullIdeal n := by
    cases h : complex.isPositive _ (linkOrientation X.1 X.2) c
    · rw [h, cond_false] at hB
      convert sub_mem hS hB using 1
      ring
    · rw [h, cond_true] at hB
      convert neg_mem hB using 1
      ring
  have h₁ : f (r + 1) - f (r + 3) ∈ m.nullIdeal n := by
    convert sub_mem hS h₀ using 1
    ring
  change f i - f (i + 2) ∈ m.nullIdeal n
  obtain ⟨k, rfl⟩ : ∃ k, i = r + k := ⟨i - r, by ring⟩
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by revert k; decide
  rcases hk with rfl | rfl | rfl | rfl
  · rwa [add_zero]
  · rwa [add_assoc, show (1 + 2 : ZMod 4) = 3 from rfl]
  · rw [add_assoc, show (2 + 2 : ZMod 4) = 0 from rfl, add_zero, ← neg_sub]
    exact neg_mem h₀
  · rw [add_assoc, show (3 + 2 : ZMod 4) = 1 from rfl, ← neg_sub]
    exact neg_mem h₁

/-- A polynomial whose multiplication is null-homotopic takes a cycle to the sum of a boundary of
factorizations and the image of a cycle of factorizations. -/
theorem exists_eq_of_mem_nullIdeal {q : MvPolynomial m.MarkVar ℚ} (hq : q ∈ m.nullIdeal n)
    {ε : ZMod 2} {i j k : ℤ} {v : m.Chain n} (hv : m.IsCycle n ε i j v)
    (ht : m.HasTridegree n ε i k (q • v)) :
    ∃ x z, m.HasTridegree n ε (i - 1) k z ∧ m.factorDifferential n z = 0 ∧
      q • v = m.factorDifferential n x + m.edgeDifferential n z := by
  obtain ⟨η, K, hη, h⟩ := hq
  obtain ⟨-, hd, u, hu⟩ := hv
  refine ⟨m.tridegreePart n (ε - 1, i, k - (n + 1)) (η u + K v),
    m.tridegreePart n (ε, i - 1, k) (η v), hasTridegree_tridegreePart _ _ _ _, ?_, ?_⟩
  · rw [factorDifferential_tridegreePart, hη, hd, map_zero, map_zero]
  · have he : m.edgeDifferential n (m.tridegreePart n (ε, i - 1, k) (η v)) =
        m.tridegreePart n (ε, i, k) (m.edgeDifferential n (η v)) := by
      have := tridegreePart_map ((m.edgeDifferential n).restrictScalars ℚ) 0 1 0
        (fun ε i j v h => by rw [add_zero, add_zero]; exact h.edgeDifferential) (ε, i - 1, k) (η v)
      rw [Prod.mk_add_mk, Prod.mk_add_mk, add_zero, sub_add_cancel, add_zero] at this
      exact this.symm
    rw [he, factorDifferential_tridegreePart, Prod.mk_add_mk, Prod.mk_add_mk, sub_add_cancel,
      add_zero, sub_add_cancel, ← map_add]
    refine ((ht.tridegreePart_eq (ε, i, k)).trans (if_pos rfl)).symm.trans (congrArg _ ?_)
    rw [h, hd, map_zero, add_zero, map_add, hη, hu]
    abel

/-- In the minimal marking the two ends of a segment have one mark. -/
theorem markAt_edge_minimalMarking (d : X.1.Dart) :
    (minimalMarking X).markAt (X.1.edge d) = (minimalMarking X).markAt d := by
  have near : ∀ d : X.1.Dart, ∃ e : {d : (TangleB.PD.ofLinkCode X.1).Dart //
      (linkOrientation X.1 X.2).out d = true}, (e.1 = Sum.inl d ∨ e.1 = Sum.inl (X.1.edge d)) ∧
      (minimalMarking X).markAt d ∈ (minimalMarking X).arcMarks (linkOrientation X.1 X.2) e := by
    intro d
    unfold markAt Marking.nearMark
    split
    · exact ⟨_, Or.inl rfl, List.head_mem _⟩
    · exact ⟨_, Or.inr rfl, List.getLast_mem _⟩
  obtain ⟨e, he, hx⟩ := near d
  obtain ⟨e', he', hx'⟩ := near (X.1.edge d)
  obtain rfl : e' = e := by
    have hout : (linkOrientation X.1 X.2).out (Sum.inl (X.1.edge d)) =
      !(linkOrientation X.1 X.2).out (Sum.inl d) := X.2.out_edge d
    rw [X.1.edge_edge] at he'
    refine Subtype.ext ?_
    have h := e.2
    have h' := e'.2
    rcases he with he | he <;> rcases he' with he' | he' <;> rw [he, he'] <;>
      rw [he] at h <;> rw [he'] at h' <;> simp [h, h'] at hout
  obtain ⟨r, hr⟩ := exists_eq_arcMark _ hx
  obtain ⟨r', hr'⟩ := exists_eq_arcMark _ hx'
  have hle : (minimalMarking X).marks e'.1 ≤ 1 := by
    unfold minimalMarking Marking.minimal
    dsimp only
    split <;> omega
  obtain rfl : r = r' := Fin.ext (by have := r.2; have := r'.2; omega)
  rw [hr, hr']

/-- The variables of the marks on one component of the link act alike up to homotopy. -/
theorem X_markAt_sub_mem_nullIdeal_of_componentOf_eq {d d' : X.1.Dart}
    (h : X.1.componentOf d = X.1.componentOf d') :
    (MvPolynomial.X ((minimalMarking X).markAt d) - MvPolynomial.X ((minimalMarking X).markAt d') :
      MvPolynomial (minimalMarking X).MarkVar ℚ) ∈ (minimalMarking X).nullIdeal n := by
  have h' : Relation.EqvGen _ d d' := Quotient.exact (Sum.inl_injective h)
  clear h
  induction h' with
  | rel x y hxy =>
    rcases hxy with rfl | rfl
    · rw [markAt_edge_minimalMarking, sub_self]
      exact zero_mem _
    · exact X_markAt_sub_mem_nullIdeal x
  | refl x =>
    rw [sub_self]
    exact zero_mem _
  | symm x y _ ih =>
    rw [← neg_sub]
    exact neg_mem ih
  | trans x y z _ _ ih ih' =>
    rw [← sub_add_sub_cancel]
    exact add_mem ih ih'

/-- A polynomial whose multiplication is null-homotopic acts as zero on link homology. -/
theorem represents_zero_of_mem_nullIdeal {q : MvPolynomial (minimalMarking X).MarkVar ℚ}
    (hq : q ∈ (minimalMarking X).nullIdeal n) {ε : ZMod 2} {i j k : ℤ}
    {v : (minimalMarking X).Chain n} (hv : (minimalMarking X).IsCycle n ε i j v)
    (ht : (minimalMarking X).HasTridegree n ε i k (q • v)) : Represents n X ε i k (q • v) 0 := by
  obtain ⟨x, z, hz, hzd, h⟩ := exists_eq_of_mem_nullIdeal hq hv ht
  exact represents_zero_of_eq ht (by rw [map_smul, hv.2.1, smul_zero]) hz hzd h

end LinkMarking

end KhovanovRozansky
