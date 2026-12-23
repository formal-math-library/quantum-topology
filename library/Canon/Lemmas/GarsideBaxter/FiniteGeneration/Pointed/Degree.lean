import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Kernel
import Mathlib.LinearAlgebra.FreeAlgebra
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.LinearAlgebra.DFinsupp

/-!
# The grading of the Nichols algebra by degrees of words

The values of the iterated derivations at constant term separate the elements of the quotient, and
those of a word only see words of the same degree.  So the quotient is the direct sum of the spans
of the words of each degree.

## Main definitions

* `GarsideBaxter.FiniteGeneration.Pointed.pairing`: all iterated derivations at constant term.
* `GarsideBaxter.FiniteGeneration.Pointed.wordDegree`, `piece`: the degree of a word, the span of
  the words of one degree.
* `GarsideBaxter.FiniteGeneration.Pointed.freeLength`: the span of the words of one length.

## Main statements

* `GarsideBaxter.FiniteGeneration.Pointed.iSupIndep_piece`, `iSup_piece`: the grading.
* `GarsideBaxter.FiniteGeneration.Pointed.finite_ne_bot`: finitely many degrees when the quotient
  is finite.
-/

noncomputable section

open FreeAlgebra

namespace GarsideBaxter.FiniteGeneration.Pointed

variable {k ι : Type*} [Field k] [DecidableEq ι] (q : ι → ι → k)

/-- All iterated right derivations, at constant term. -/
def pairing : FreeAlgebra k ι →ₗ[k] List ι → k where
  toFun u w := algebraMapInv (rightDWord q w u)
  map_add' u v := by
    ext w
    simp [rightDWord_add]
  map_smul' r u := by
    ext w
    simp [rightDWord_smul]

/-- The pairing is the constant term of an iterated derivation. -/
theorem pairing_apply (u : FreeAlgebra k ι) (w : List ι) :
    pairing q u w = algebraMapInv (rightDWord q w u) := rfl

/-- The degree of a word. -/
def wordDegree (w : List ι) : ι → ℤ := fun i => (w.count i : ℤ)

@[simp] theorem wordDegree_nil : wordDegree ([] : List ι) = 0 := by
  ext j
  simp [wordDegree]

/-- A letter adds its unit vector to the degree. -/
theorem wordDegree_cons (i : ι) (w : List ι) :
    wordDegree (i :: w) = Pi.single i 1 + wordDegree w := by
  ext j
  by_cases h : j = i <;> simp [wordDegree, h, Ne.symm, add_comm]

/-- Degrees add under concatenation. -/
theorem wordDegree_append (u w : List ι) :
    wordDegree (u ++ w) = wordDegree u + wordDegree w := by
  ext j
  simp [wordDegree]

/-- The monomial of a word. -/
def wordProd (w : List ι) : FreeAlgebra k ι :=
  (w.map (FreeAlgebra.ι k)).prod

omit [DecidableEq ι] in
@[simp] theorem wordProd_nil : wordProd ([] : List ι) = (1 : FreeAlgebra k ι) := rfl

omit [DecidableEq ι] in
/-- The product of a word with a first letter. -/
theorem wordProd_cons (i : ι) (w : List ι) :
    wordProd (i :: w) = FreeAlgebra.ι k i * wordProd w := by simp [wordProd]

omit [DecidableEq ι] in
/-- Concatenation multiplies the products. -/
theorem wordProd_append (u w : List ι) :
    (wordProd (u ++ w) : FreeAlgebra k ι) = wordProd u * wordProd w := by simp [wordProd]

omit [DecidableEq ι] in
/-- A scaling multiplies a monomial by a scalar. -/
theorem scaleHom_wordProd (c : ι → k) (w : List ι) :
    scaleHom c (wordProd w) = (w.map c).prod • (wordProd w : FreeAlgebra k ι) := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [wordProd_cons, map_mul, scaleHom_ι, ih, smul_mul_smul_comm, List.map_cons, List.prod_cons]

variable (k) in
/-- The span of the monomials of one degree in the free algebra. -/
def freePiece (v : ι → ℤ) : Submodule k (FreeAlgebra k ι) :=
  Submodule.span k (wordProd '' {w | wordDegree w = v})

variable (k) in
/-- The span of the monomials of one length in the free algebra. -/
def freeLength (n : ℕ) : Submodule k (FreeAlgebra k ι) :=
  Submodule.span k (wordProd '' {w | w.length = n})

/-- A word lies in the piece of its degree. -/
theorem wordProd_mem_freePiece (w : List ι) :
    wordProd w ∈ freePiece k (wordDegree w) :=
  Submodule.subset_span ⟨w, rfl, rfl⟩

/-- Degrees add under products. -/
theorem mul_mem_freePiece {v v' : ι → ℤ} {a b : FreeAlgebra k ι} (ha : a ∈ freePiece k v)
    (hb : b ∈ freePiece k v') : a * b ∈ freePiece k (v + v') := by
  have h := Submodule.mul_mem_mul ha hb
  rw [freePiece, freePiece, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨u, rfl, rfl⟩, _, ⟨w, rfl, rfl⟩, rfl⟩
  exact ⟨u ++ w, wordDegree_append u w, wordProd_append u w⟩

/-- A scaling keeps the degree. -/
theorem scaleHom_mem_freePiece (c : ι → k) {v : ι → ℤ} {u : FreeAlgebra k ι}
    (hu : u ∈ freePiece k v) : scaleHom c u ∈ freePiece k v := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl, rfl⟩ := hx
    induction w with
    | nil => simpa using wordProd_mem_freePiece (k := k) ([] : List ι)
    | cons i w ih =>
      rw [wordProd_cons, map_mul, scaleHom_ι, wordDegree_cons, smul_mul_assoc]
      refine Submodule.smul_mem _ _ (mul_mem_freePiece ?_ ih)
      simpa [wordProd, wordDegree_cons] using wordProd_mem_freePiece (k := k) [i]
  | zero => simp
  | add x y _ _ hx hy => simpa using add_mem hx hy
  | smul r x _ hx => simpa using Submodule.smul_mem _ r hx

/-- A right derivation lowers the degree. -/
theorem rightD_mem_freePiece (i : ι) {v : ι → ℤ} {u : FreeAlgebra k ι}
    (hu : u ∈ freePiece k v) : rightD q i u ∈ freePiece k (v - Pi.single i 1) := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl, rfl⟩ := hx
    induction w with
    | nil =>
      rw [wordProd_nil, ← map_one (algebraMap k (FreeAlgebra k ι)), rightD_algebraMap]
      exact zero_mem _
    | cons j w ih =>
      rw [wordProd_cons, rightD_mul, rightD_ι, wordDegree_cons]
      refine add_mem ?_ ?_
      · by_cases h : j = i
        · simpa [h] using scaleHom_mem_freePiece (q i) (wordProd_mem_freePiece (k := k) w)
        · simp [h]
      · have hj : FreeAlgebra.ι k j ∈ freePiece k (Pi.single j (1 : ℤ)) := by
          simpa [wordProd, wordDegree_cons] using wordProd_mem_freePiece (k := k) [j]
        simpa [add_sub_assoc] using mul_mem_freePiece hj ih
  | zero => simp
  | add x y _ _ hx hy => simpa using add_mem hx hy
  | smul r x _ hx => simpa using Submodule.smul_mem _ r hx

/-- The constant term of a homogeneous element of nonzero degree vanishes. -/
theorem algebraMapInv_eq_zero {v : ι → ℤ} (hv : v ≠ 0) {u : FreeAlgebra k ι}
    (hu : u ∈ freePiece k v) : algebraMapInv u = 0 := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl, rfl⟩ := hx
    cases w with
    | nil => exact absurd wordDegree_nil hv
    | cons i w => simp [wordProd_cons, algebraMapInv]
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul r x _ hx => simp [hx]

/-- The derivations along a word lower the degree by that of the word. -/
theorem rightDWord_mem_freePiece (w : List ι) {v : ι → ℤ} {u : FreeAlgebra k ι}
    (hu : u ∈ freePiece k v) : rightDWord q w u ∈ freePiece k (v - wordDegree w) := by
  induction w with
  | nil => simpa using hu
  | cons i w ih =>
    rw [rightDWord_cons, wordDegree_cons, sub_add_eq_sub_sub_swap]
    exact rightD_mem_freePiece q i ih

/-- A word only sees its own degree. -/
theorem pairing_eq_zero_of_ne {v : ι → ℤ} {u : FreeAlgebra k ι} (hu : u ∈ freePiece k v)
    {w : List ι} (hw : wordDegree w ≠ v) : pairing q u w = 0 :=
  algebraMapInv_eq_zero (sub_ne_zero.2 (Ne.symm hw)) (rightDWord_mem_freePiece q w hu)

/-- The span of the monomials of one degree in the quotient. -/
def piece (v : ι → ℤ) : Submodule k (NullQuotient q) :=
  (freePiece k v).map (nullMk q).toLinearMap

/-- The pieces span the free algebra. -/
theorem iSup_freePiece :
    ⨆ v, freePiece k v = (⊤ : Submodule k (FreeAlgebra k ι)) := by
  rw [eq_top_iff]
  rintro u -
  induction u using FreeAlgebra.induction with
  | grade0 r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r (Submodule.mem_iSup_of_mem _ (wordProd_mem_freePiece []))
  | grade1 j =>
    exact Submodule.mem_iSup_of_mem _ (by
      simpa [wordProd] using wordProd_mem_freePiece (k := k) [j])
  | mul a b ha hb =>
    induction ha using Submodule.iSup_induction' with
    | mem v a ha =>
      induction hb using Submodule.iSup_induction' with
      | mem v' b hb => exact Submodule.mem_iSup_of_mem _ (mul_mem_freePiece ha hb)
      | zero => simp
      | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | add a b ha hb => exact add_mem ha hb

/-- The pieces span the quotient. -/
theorem iSup_piece : ⨆ v, piece q v = ⊤ := by
  simp only [piece, ← Submodule.map_iSup, iSup_freePiece, Submodule.map_top]
  exact LinearMap.range_eq_top.2 (nullMk_surjective q)

/-- The pieces are independent. -/
theorem iSupIndep_piece : iSupIndep (piece q) := by
  refine iSupIndep_def.2 fun v => Submodule.disjoint_def.2 fun x hx hx' => ?_
  obtain ⟨u, hu, rfl⟩ := hx
  have hx'' : (nullMk q).toLinearMap u ∈
      Submodule.map (nullMk q).toLinearMap (⨆ (v' : ι → ℤ) (_ : v' ≠ v), freePiece k v') := by
    simpa only [Submodule.map_iSup, piece] using hx'
  obtain ⟨u', hu', he⟩ := hx''
  refine nullMk_eq_zero_iff.2 fun w => ?_
  by_cases hw : wordDegree w = v
  · have h0 : ∀ y ∈ ⨆ (v' : ι → ℤ) (_ : v' ≠ v), freePiece k v', pairing q y w = 0 := by
      intro y hy
      have hle : (⨆ (v' : ι → ℤ) (_ : v' ≠ v), freePiece k v') ≤
          LinearMap.ker (LinearMap.proj w ∘ₗ pairing q) :=
        iSup₂_le fun v' hv' y hy => pairing_eq_zero_of_ne q hy (by rw [hw]; exact hv'.symm)
      exact hle hy
    have h1 : IsNull q (u - u') := nullMk_eq_zero_iff.1 (by
      rw [map_sub, sub_eq_zero]; exact he.symm)
    have h2 := h1 w
    rw [← pairing_apply, map_sub, Pi.sub_apply, h0 u' hu', sub_zero] at h2
    exact h2
  · exact pairing_eq_zero_of_ne q hu hw

/-- A finite quotient has finitely many degrees. -/
theorem finite_ne_bot [Module.Finite k (NullQuotient q)] : {v | piece q v ≠ ⊥}.Finite :=
  WellFoundedGT.finite_ne_bot_of_iSupIndep (iSupIndep_piece q)

end GarsideBaxter.FiniteGeneration.Pointed
