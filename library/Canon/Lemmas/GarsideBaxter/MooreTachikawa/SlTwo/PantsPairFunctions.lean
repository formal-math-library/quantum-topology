/-
The functions on two glued copies of the trinion of SL₂.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.IsotropicPairs
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlTwo.Invariants
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlTwo.LegForm
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlTwo.PantsPairPoint
import Canon.Lemmas.InvariantTheory.Comodule.InvariantQuotient
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# Functions on two glued copies of `ℂ² ⊗ ℂ² ⊗ ℂ²`

The functions on two copies of `ℂ² ⊗ ℂ² ⊗ ℂ²` fixed by `SL₂` acting on the last index of the
first and the first index of the second are polynomials in the four moment matrices and in the
contraction of the two copies.  Modulo the radical of the zero fibre of the glued moment map they
have the symmetries exchanging two neighbours among the four free indices: on the points with
slices of rank one this is a change of the point, and these points are dense in the fibre.

## Main definitions

* `GarsideBaxter.MooreTachikawa.fourMoment`, `GarsideBaxter.MooreTachikawa.fourProduct`: the
  generators of the invariants.
* `GarsideBaxter.MooreTachikawa.pairEval m n`: evaluation at a pair of points.
* `GarsideBaxter.MooreTachikawa.gluedSubst M`: a matrix substituted in the glued index.

## Main results

* `GarsideBaxter.MooreTachikawa.mem_adjoin_four`: the generators generate.
* `GarsideBaxter.MooreTachikawa.mem_radical_of_pairEval`: the dense points of the fibre.
* `GarsideBaxter.MooreTachikawa.exists_isPartner`: the exchange of neighbours at a point.
* `GarsideBaxter.MooreTachikawa.exists_algHom_swap`: the symmetry of an invariant quotient.
-/

noncomputable section

open MvPolynomial TensorProduct Matrix

namespace GarsideBaxter.MooreTachikawa

/-- The functions on two copies of `ℂ² ⊗ ℂ² ⊗ ℂ²`. -/
abbrev PairFunctions : Type :=
  MvPolynomial (Fin 3 → Fin 2) ℂ ⊗[ℂ] MvPolynomial (Fin 3 → Fin 2) ℂ

/-- The slices of the first copy along its last index. -/
def leftSlices : Fin 2 → Matrix (Fin 2) (Fin 2) PairFunctions :=
  fun a => Matrix.of fun i j => X ![i, j, a] ⊗ₜ 1

/-- The slices of the second copy along its first index. -/
def rightSlices : Fin 2 → Matrix (Fin 2) (Fin 2) PairFunctions :=
  fun a => Matrix.of fun k l => 1 ⊗ₜ X ![a, k, l]

/-- The moment matrices of the four free indices. -/
def fourMoment : Fin 4 → Matrix (Fin 2) (Fin 2) PairFunctions :=
  ![sliceMoment₁ leftSlices, sliceMoment₂ leftSlices, sliceMoment₁ rightSlices,
    sliceMoment₂ rightSlices]

/-- The contraction of the glued index, a tensor in the four free indices. -/
def fourProduct (u : Fin 4 → Fin 2) : PairFunctions :=
  sliceProduct leftSlices rightSlices (u 0) (u 1) (u 2) (u 3)

/-- Evaluation at the pair of points with slices `m` and `n`. -/
def pairEval (m n : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) : PairFunctions →ₐ[ℂ] ℂ :=
  Algebra.TensorProduct.productMap (aeval fun u => m (u 2) (u 0) (u 1))
    (aeval fun u => n (u 0) (u 1) (u 2))

/-- A matrix substituted in one index of a copy. -/
def legSubst (r : Fin 3) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    MvPolynomial (Fin 3 → Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 3 → Fin 2) ℂ :=
  aeval (legMap r M X)

/-- A matrix substituted in the glued index of both copies. -/
def gluedSubst (M : Matrix (Fin 2) (Fin 2) ℂ) : PairFunctions →ₐ[ℂ] PairFunctions :=
  Algebra.TensorProduct.map (legSubst 2 M) (legSubst 0 M)

variable {m n : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ}

/-- The values of the slices of the first copy. -/
@[simp]
theorem pairEval_leftSlices (a i j : Fin 2) : pairEval m n (leftSlices a i j) = m a i j := by
  simp [pairEval, leftSlices]

/-- The values of the slices of the second copy. -/
@[simp]
theorem pairEval_rightSlices (a k l : Fin 2) : pairEval m n (rightSlices a k l) = n a k l := by
  simp [pairEval, rightSlices]

/-- The values of the moment matrices. -/
theorem pairEval_fourMoment (b : Fin 4) (i j : Fin 2) :
    pairEval m n (fourMoment b i j) =
      ![sliceMoment₁ m, sliceMoment₂ m, sliceMoment₁ n, sliceMoment₂ n] b i j := by
  fin_cases b <;>
    simp [fourMoment, sliceMoment₁, sliceMoment₂, planeForm, mul_apply, Fin.sum_univ_two]

/-- The values of the contraction. -/
theorem pairEval_fourProduct (u : Fin 4 → Fin 2) :
    pairEval m n (fourProduct u) = sliceProduct m n (u 0) (u 1) (u 2) (u 3) := by
  simp [fourProduct, sliceProduct]

/-! ### The dense points of the fibre -/

/-- A slice from its four orthonormal coordinates. -/
def coordSlice {R : Type*} [CommRing R] [Algebra ℂ R] (L : Fin 4 → R) :
    Matrix (Fin 2) (Fin 2) R :=
  (1 / 2 : ℂ) • !![L 0 - Complex.I • L 1, L 3 - Complex.I • L 2;
    -(L 3 + Complex.I • L 2), L 0 + Complex.I • L 1]

/-- The orthonormal coordinates of a slice. -/
def sliceCoords (A : Matrix (Fin 2) (Fin 2) ℂ) : Fin 4 → ℂ :=
  ![A 0 0 + A 1 1, Complex.I * (A 0 0 - A 1 1), Complex.I * (A 0 1 + A 1 0), A 0 1 - A 1 0]

/-- A slice is recovered from its coordinates. -/
theorem coordSlice_sliceCoords (A : Matrix (Fin 2) (Fin 2) ℂ) :
    coordSlice (sliceCoords A) = A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coordSlice, sliceCoords, ← mul_assoc] <;> ring

/-- The polar form of the determinant is the standard form in these coordinates. -/
theorem detPolar_coordSlice (L L' : Fin 4 → ℂ) :
    2 * detPolar (coordSlice L) (coordSlice L') = ∑ k, L k * L' k := by
  simp [detPolar, coordSlice, Fin.sum_univ_four]
  linear_combination (-(L 1 * L' 1 + L 2 * L' 2)) * Complex.I_mul_I

/-- The slices of the two points given by coordinates. -/
def slicesOf (z : Fin 2 → Fin 4 ⊕ Fin 4 → ℂ) (c : Fin 4 → Fin 4 ⊕ Fin 4) :
    Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  fun a => coordSlice fun k => z a (c k)

/-- **Dense points.**  A function lies in the radical of an ideal cutting out a part of the zero
fibre as soon as it vanishes where the form on the first slices is nondegenerate. -/
theorem mem_radical_of_pairEval {I : Ideal PairFunctions}
    (hI : ∀ m n, (∀ f ∈ I, pairEval m n f = 0) → IsPairZero m n) {f : PairFunctions}
    (hf : ∀ m n, IsPairZero m n → (sliceGram m).det ≠ 0 → pairEval m n f = 0) : f ∈ I.radical := by
  have main : ∀ m n, IsPairZero m n → pairEval m n f = 0 := by
    intro m n hz
    obtain ⟨g, hg⟩ : ∃ g : MvPolynomial (Fin 2 × (Fin 4 ⊕ Fin 4)) ℂ,
        ∀ z, eval (fun a => z a.1 a.2) g = pairEval (slicesOf z .inl) (slicesOf z .inr) f := by
      refine ⟨Algebra.TensorProduct.productMap
        (aeval fun u => coordSlice (fun k => X (u 2, .inl k)) (u 0) (u 1))
        (aeval fun u => coordSlice (fun k => X (u 0, .inr k)) (u 1) (u 2)) f, fun z => ?_⟩
      rw [← coe_aeval_eq_eval, RingHom.coe_coe, ← AlgHom.comp_apply]
      refine DFunLike.congr_fun (Algebra.TensorProduct.ext (algHom_ext fun u => ?_)
        (algHom_ext fun u => ?_)) f
      all_goals
        simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars', pairEval, slicesOf,
          Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
          Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one, one_mul, aeval_X]
      · generalize u 0 = i, u 1 = j
        fin_cases i <;> fin_cases j <;> simp [coordSlice] <;> ring
      · generalize u 1 = i, u 2 = j
        fin_cases i <;> fin_cases j <;> simp [coordSlice] <;> ring
    set z : Fin 2 → Fin 4 ⊕ Fin 4 → ℂ :=
      fun a => Sum.elim (sliceCoords (m a)) (sliceCoords (n a)) with hzdef
    have hm : slicesOf z .inl = m := funext fun a => coordSlice_sliceCoords _
    have hn : slicesOf z .inr = n := funext fun a => coordSlice_sliceCoords _
    have hgram : ∀ (w : Fin 2 → Fin 4 ⊕ Fin 4 → ℂ) a b,
        pairing w w a b = 2 * (sliceGram (slicesOf w .inl) a b + sliceGram (slicesOf w .inr) a b) ∧
          leftGram w a b = 2 * sliceGram (slicesOf w .inl) a b := fun w a b => by
      simp only [sliceGram, pairing, leftGram, of_apply, slicesOf, mul_add, detPolar_coordSlice,
        Fintype.sum_sum_type, and_self]
    rw [← hm, ← hn, ← hg]
    refine eval_eq_zero_of_isIsotropicPair g (fun w hw hdet => ?_) ?_
    · rw [hg]
      refine hf _ _ (Matrix.ext fun a b => ?_) fun e => hdet ?_
      · have h2 := (hgram w a b).1
        rw [show pairing w w = 0 from hw] at h2
        simpa using h2.symm
      · rw [show leftGram w = (2 : ℂ) • sliceGram (slicesOf w .inl) from
          Matrix.ext fun a b => (hgram w a b).2, det_smul, e, mul_zero]
    · refine Matrix.ext fun a b => ?_
      rw [(hgram z a b).1, hm, hn, ← Matrix.add_apply, show sliceGram m + sliceGram n = 0 from hz]
      simp
  let e := tensorEquivSum ℂ (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ
  suffices e f ∈ (I.map e.toRingEquiv).radical by
    obtain ⟨k, hk⟩ := this
    exact ⟨k, (Ideal.apply_mem_of_equiv_iff (f := e.toRingEquiv)).1 (by simpa using hk)⟩
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
  intro p hp
  set x : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun a => .of fun i j => p (.inl ![i, j, a])
  set y : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun a => .of fun k l => p (.inr ![a, k, l])
  have hp' : ∀ h, aeval p (e h) = pairEval x y h := fun h => by
    refine DFunLike.congr_fun (f := (aeval p).comp e.toAlgHom) (g := pairEval x y)
      (Algebra.TensorProduct.ext (algHom_ext fun u => ?_) (algHom_ext fun u => ?_)) h <;>
      simp [pairEval, x, y, e, vecCons_three_eta]
  rw [hp']
  refine main x y (hI x y fun h hh => ?_)
  rw [← hp']
  exact hp _ (Ideal.mem_map_of_mem e.toRingEquiv hh)

/-! ### The generators -/

/-- The vectors of the glued index as one family. -/
def vectorEntry (v : Fin 2 × ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2))) : PairFunctions :=
  Sum.elim (fun p => leftSlices v.1 p.1 p.2) (fun p => rightSlices v.1 p.1 p.2) v.2

/-- A minor of two vectors of one copy is a combination of its moment matrices. -/
theorem two_mul_sliceProduct {R : Type*} [CommRing R] (m : Fin 2 → Matrix (Fin 2) (Fin 2) R)
    (i j k l : Fin 2) :
    2 * sliceProduct m m i j k l = planeForm j l * sliceMoment₁ m i k +
      planeForm i k * sliceMoment₂ m j l := by
  simp only [sliceProduct, sliceMoment₁, sliceMoment₂, mul_apply, Matrix.sub_apply,
    transpose_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [planeForm] <;> ring

/-- The functions fixed by `SL₂` on the glued index are polynomials in the generators. -/
theorem mem_adjoin_four {f : PairFunctions}
    (hf : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, M.det = 1 → gluedSubst M f = f) :
    f ∈ Algebra.adjoin ℂ
      (Set.range (fun p : Fin 4 × Fin 2 × Fin 2 => fourMoment p.1 p.2.1 p.2.2) ∪
        Set.range fourProduct) := by
  let Φ : PairFunctions →ₐ[ℂ] MvPolynomial (Fin 2 × ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2))) ℂ :=
    Algebra.TensorProduct.productMap (aeval fun u => X (u 2, .inl (u 0, u 1)))
      (aeval fun u => X (u 0, .inr (u 1, u 2)))
  have hΦ : (aeval vectorEntry).comp Φ = AlgHom.id ℂ PairFunctions := by
    refine Algebra.TensorProduct.ext (algHom_ext fun u => ?_) (algHom_ext fun u => ?_) <;>
      simp [Φ, vectorEntry, leftSlices, rightSlices, vecCons_three_eta]
  have hsubst : ∀ M, Φ.comp (gluedSubst M) = (substitute M).comp Φ := fun M => by
    refine Algebra.TensorProduct.ext (algHom_ext fun u => ?_) (algHom_ext fun u => ?_) <;>
      simp only [Φ, gluedSubst, legSubst, legMap, substitute, update_zero_eq, update_two_eq,
        smul_eq_C_mul,
        Algebra.TensorProduct.map_tmul, AlgHom.comp_apply, AlgHom.coe_restrictScalars',
        Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one, one_mul, aeval_X, map_sum,
        map_mul, algHom_C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> rfl
  have hmem := Subalgebra.mem_map (f := aeval vectorEntry).2
    ⟨Φ f, mem_adjoin_pairMinor fun M hM => by
      rw [← AlgHom.comp_apply, ← hsubst, AlgHom.comp_apply, hf M hM], rfl⟩
  rw [show aeval vectorEntry (Φ f) = f from DFunLike.congr_fun hΦ f, AlgHom.map_adjoin] at hmem
  refine Algebra.adjoin_le ?_ hmem
  rintro _ ⟨_, ⟨⟨a, b⟩, rfl⟩, rfl⟩
  set S := Algebra.adjoin ℂ
      (Set.range (fun p : Fin 4 × Fin 2 × Fin 2 => fourMoment p.1 p.2.1 p.2.2) ∪
        Set.range fourProduct) with hS
  have hmom : ∀ b i j, fourMoment b i j ∈ S := fun b i j =>
    Algebra.subset_adjoin (Or.inl ⟨(b, i, j), rfl⟩)
  have hprod : ∀ u, fourProduct u ∈ S := fun u => Algebra.subset_adjoin (Or.inr ⟨u, rfl⟩)
  have hω : ∀ i j : Fin 2, (planeForm i j : PairFunctions) ∈ S := fun i j => by
    fin_cases i <;> fin_cases j <;>
      first | exact zero_mem _ | exact one_mem _ | exact neg_mem (one_mem _)
  have half : ∀ x : PairFunctions, 2 * x ∈ S → x ∈ S := fun x hx => by
    have := S.smul_mem hx (1 / 2 : ℂ)
    rwa [two_mul, smul_add, ← add_smul, add_halves, one_smul] at this
  have left : ∀ i j k l, sliceProduct leftSlices leftSlices i j k l ∈ S := fun i j k l =>
    half _ <| two_mul_sliceProduct leftSlices i j k l ▸
      add_mem (mul_mem (hω _ _) (hmom 0 i k)) (mul_mem (hω _ _) (hmom 1 j l))
  have right : ∀ i j k l, sliceProduct rightSlices rightSlices i j k l ∈ S := fun i j k l =>
    half _ <| two_mul_sliceProduct rightSlices i j k l ▸
      add_mem (mul_mem (hω _ _) (hmom 2 i k)) (mul_mem (hω _ _) (hmom 3 j l))
  have mixed : ∀ i j k l, sliceProduct leftSlices rightSlices i j k l ∈ S := fun i j k l =>
    hprod ![i, j, k, l]
  rcases a with ⟨i, j⟩ | ⟨i, j⟩ <;> rcases b with ⟨k, l⟩ | ⟨k, l⟩ <;>
    simp only [pairMinor, map_sub, map_mul, aeval_X]
  · exact left i j k l
  · exact mixed i j k l
  · refine Set.mem_of_eq_of_mem ?_ (neg_mem (mixed k l i j))
    simp only [sliceProduct, vectorEntry, Sum.elim_inl, Sum.elim_inr]
    ring
  · exact right i j k l

/-! ### The symmetry -/

/-- The point `(m', n')` of the zero fibre is a partner of `(m, n)` along a permutation `σ` of the
free indices: its generators take at `b` the values of those of `(m, n)` at `σ b`. -/
def IsPartner (σ : Equiv.Perm (Fin 4)) (m n m' n' : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  IsPairZero m' n' ∧
    (∀ b i j, pairEval m' n' (fourMoment b i j) = pairEval m n (fourMoment (σ b) i j)) ∧
    ∀ u, pairEval m' n' (fourProduct u) = pairEval m n (fourProduct (u ∘ σ.symm))

/-- Every point where the form on the first slices is nondegenerate has a partner along the
exchange of two neighbouring indices. -/
theorem exists_isPartner (k : Fin 3) (hz : IsPairZero m n) (hdet : (sliceGram m).det ≠ 0) :
    ∃ m' n', IsPartner (Equiv.swap k.castSucc k.succ) m n m' n' := by
  have hgram : ∀ p : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ,
      sliceGram (fun a => (p a)ᵀ) = sliceGram p := fun p => by
    ext a b
    simp [sliceGram, detPolar]
    ring
  fin_cases k
  · refine ⟨fun a => (m a)ᵀ, n, (congrArg (· + sliceGram n) (hgram m)).trans hz,
      fun b i j => ?_, fun u => ?_⟩
    · rw [pairEval_fourMoment, pairEval_fourMoment]
      fin_cases b <;> simp [sliceMoment₁, sliceMoment₂, Equiv.swap_apply_def]
    · rw [pairEval_fourProduct, pairEval_fourProduct]
      simp [sliceProduct, Equiv.swap_apply_def]
  · obtain ⟨m', n', h', e₁, e₂, e₃, e₄, e₅⟩ := exists_isPairZero_swap hz hdet
    refine ⟨m', n', h', fun b i j => ?_, fun u => ?_⟩
    · rw [pairEval_fourMoment, pairEval_fourMoment, e₁, e₂, e₃, e₄]
      fin_cases b <;> rfl
    · rw [pairEval_fourProduct, pairEval_fourProduct, e₅]
      rfl
  · refine ⟨m, fun a => (n a)ᵀ, (congrArg (sliceGram m + ·) (hgram n)).trans hz,
      fun b i j => ?_, fun u => ?_⟩
    · rw [pairEval_fourMoment, pairEval_fourMoment]
      fin_cases b <;> simp [sliceMoment₁, sliceMoment₂, Equiv.swap_apply_def]
    · rw [pairEval_fourProduct, pairEval_fourProduct]
      simp [sliceProduct, Equiv.swap_apply_def]

/-- The symmetry of the quotient of the invariants by the radical of the zero fibre. -/
theorem exists_algHom_swap {W : Type*} [CommRing W] [Algebra ℂ W] {S : Subalgebra ℂ PairFunctions}
    {I : Ideal PairFunctions} {π : S →ₐ[ℂ] W}
    (hπ : RightComodule.IsInvariantQuotient S I.radical π)
    (hI : ∀ m n, (∀ f ∈ I, pairEval m n f = 0) ↔ IsPairZero m n)
    (hS : ∀ f ∈ S, ∀ M : Matrix (Fin 2) (Fin 2) ℂ, M.det = 1 → gluedSubst M f = f)
    (hmom : ∀ b i j, fourMoment b i j ∈ S) (hprod : ∀ u, fourProduct u ∈ S)
    (σ : Equiv.Perm (Fin 4))
    (hσ : ∀ m n, IsPairZero m n → (sliceGram m).det ≠ 0 → ∃ m' n', IsPartner σ m n m' n') :
    Algebra.adjoin ℂ
        (Set.range (fun p : Fin 4 × Fin 2 × Fin 2 => π ⟨_, hmom p.1 p.2.1 p.2.2⟩) ∪
          Set.range fun u => π ⟨_, hprod u⟩) = ⊤ ∧
      ∃ φ : W →ₐ[ℂ] W,
        (∀ b i j, φ (π ⟨_, hmom b i j⟩) = π ⟨_, hmom (σ b) i j⟩) ∧
        ∀ u, φ (π ⟨_, hprod u⟩) = π ⟨_, hprod (u ∘ σ.symm)⟩ := by
  let gen : (Fin 4 × Fin 2 × Fin 2) ⊕ (Fin 4 → Fin 2) → S :=
    Sum.elim (fun p => ⟨_, hmom p.1 p.2.1 p.2.2⟩) fun u => ⟨_, hprod u⟩
  let perm : (Fin 4 × Fin 2 × Fin 2) ⊕ (Fin 4 → Fin 2) →
      (Fin 4 × Fin 2 × Fin 2) ⊕ (Fin 4 → Fin 2) :=
    Sum.map (fun p => (σ p.1, p.2)) fun u => u ∘ σ.symm
  let ρ : MvPolynomial ((Fin 4 × Fin 2 × Fin 2) ⊕ (Fin 4 → Fin 2)) ℂ →ₐ[ℂ] S := aeval gen
  have hval : ∀ P, (ρ P : PairFunctions) = aeval (fun g => (gen g : PairFunctions)) P := fun P =>
    DFunLike.congr_fun (f := S.val.comp ρ) (g := aeval fun g => (gen g : PairFunctions))
      (algHom_ext fun g => by simp [ρ]) P
  have hsurj : Function.Surjective (π.comp ρ) := fun w => by
    obtain ⟨⟨f, hfS⟩, rfl⟩ := hπ.1 w
    have hmem := mem_adjoin_four (hS f hfS)
    rw [← Set.Sum.elim_range, Algebra.adjoin_range_eq_range_aeval] at hmem
    obtain ⟨P, hP⟩ := hmem
    refine ⟨P, congrArg π (Subtype.ext ((hval P).trans ?_))⟩
    refine Eq.trans (congrArg (fun v => aeval v P) (funext ?_)) hP
    rintro (g | g) <;> rfl
  have hker : ∀ P, π (ρ P) = 0 → π (ρ (rename perm P)) = 0 := by
    intro P hP
    rw [hπ.2, hval] at hP ⊢
    refine mem_radical_of_pairEval (fun m n => (hI m n).1) fun m n hz hdet => ?_
    obtain ⟨m', n', hz', e₁, e₂⟩ := hσ m n hz hdet
    obtain ⟨k, hk⟩ := hP
    have h0 := (hI m' n').2 hz' _ hk
    rw [map_pow, pow_eq_zero_iff'] at h0
    rw [aeval_rename, ← AlgHom.comp_apply, comp_aeval]
    rw [← AlgHom.comp_apply, comp_aeval] at h0
    refine Eq.trans (congrArg (fun v => aeval v P) (funext ?_)) h0.1
    rintro (⟨b, i, j⟩ | u)
    · exact (e₁ b i j).symm
    · exact (e₂ u).symm
  let q := π.comp (ρ.comp (rename perm))
  let φ : W →ₐ[ℂ] W := (Ideal.Quotient.liftₐ (RingHom.ker (π.comp ρ)) q fun P hP => hker P hP).comp
    (Ideal.quotientKerAlgEquivOfSurjective hsurj).symm.toAlgHom
  have hφ : ∀ P, φ (π (ρ P)) = q P := fun P => by
    have : (Ideal.quotientKerAlgEquivOfSurjective hsurj).symm (π (ρ P)) = Ideal.Quotient.mk _ P :=
      (Ideal.quotientKerAlgEquivOfSurjective hsurj).injective
        (((Ideal.quotientKerAlgEquivOfSurjective hsurj).apply_symm_apply _).trans rfl)
    simp only [φ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, this]
    rfl
  refine ⟨?_, φ, fun b i j => ?_, fun u => ?_⟩
  · rw [← Set.Sum.elim_range, Algebra.adjoin_range_eq_range_aeval]
    refine eq_top_iff.2 fun w _ => ?_
    obtain ⟨P, rfl⟩ := hsurj w
    refine ⟨P, ?_⟩
    change aeval _ P = π (ρ P)
    rw [← AlgHom.comp_apply, comp_aeval]
    refine congrArg (fun v => aeval v P) (funext ?_)
    rintro (g | g) <;> rfl
  · have h := hφ (X (.inl (b, i, j)))
    simpa [q, ρ, gen, perm] using h
  · have h := hφ (X (.inr u))
    simpa [q, ρ, gen, perm] using h

end GarsideBaxter.MooreTachikawa
