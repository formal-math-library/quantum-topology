import Canon.Lemmas.Links2.Proofs.StrandShift.Evaluation
import Canon.Lemmas.Links2.Proofs.TemperleyLieb.RowMatrix
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CapBeside
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.ClassicalDiagrams
import Canon.Published3.TemperleyLieb.TensorFunctor

/-!
# Strands as letters

At `A = -1` the proofs use an algebra with a strand shift whose elements are operators on functions
of sequences of two letters. Such a function is a family of vectors of the `n`-th tensor power of a
module of rank two: one vector for each sequence of letters behind the first `n`. On these vectors
the values of the official Temperley–Lieb diagrams act by the official functor to the tensor powers
of the module with the skew-symmetric form, the official form at `q = -1`.

## Main results

* `leadingVector_diagramOperator`: the operator of a planar matching is the official map of its
  diagram between tensor powers.
* `leadingVector_evaluate`, `leadingVector_evaluate_complex`: the algebra of the proofs is the
  official functor.
* `mem_diagramSpan_iff`: the combinations of the operators of matchings.
-/

noncomputable section

namespace Published2.Links.StrandShift

open Canon Canon.PlanarMatching Matrix Published2.Links.TemperleyLieb
open Published3.TemperleyLieb (quantumForm tensorMap tensorMatrix tensorFunctor words)

variable {n m : ℕ} {K : Type*} [CommRing K]

/-- A function of sequences of letters, at the sequences with the given letters behind the first
`n`: a vector of the `n`-th tensor power, by its coordinates. -/
def leadingVector (n : ℕ) (φ : (ℕ → Fin 2) → K) (t : ℕ → Fin 2) : (Fin n → Fin 2) → K :=
  fun a => φ (prependLetters a t)

omit [CommRing K] in
/-- A function of sequences is determined by these vectors. -/
theorem leadingVector_injective (n : ℕ) :
    Function.Injective (leadingVector n : ((ℕ → Fin 2) → K) → _) := fun φ ψ h => funext fun s => by
  have := congrFun (congrFun h (trailingLetters n s)) (leadingLetters n s)
  simpa only [leadingVector, prependLetters_leading_trailing] using this

/-- A matrix that acts on the first letters acts on each of these vectors. -/
theorem leadingVector_leadingOperator (M : Matrix (Fin n → Fin 2) (Fin m → Fin 2) K)
    (φ : (ℕ → Fin 2) → K) (t : ℕ → Fin 2) :
    leadingVector m (leadingOperator M φ) t = leadingVector n φ t ᵥ* M := by
  funext b
  rw [leadingVector, leadingOperator_apply, leadingLetters_prependLetters,
    trailingLetters_prependLetters]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

/-- The operator that the proofs attach to a planar matching acts on these vectors by the official
matrix of the diagram for the skew-symmetric form. -/
theorem leadingVector_diagramOperator (D : PlanarMatching n m) (φ : (ℕ → Fin 2) → K)
    (t : ℕ → Fin 2) :
    leadingVector m (diagramOperator D φ) t =
      tensorMatrix (quantumForm (-1 : Kˣ)) (matchingEquiv n m D) *ᵥ leadingVector n φ t := by
  rw [diagramOperator, leadingVector_leadingOperator,
    weightMatrix_eq_tensorMatrix (isSnakePair_skewForm K), formUnit_isSnakePair_skewForm,
    vecMul_transpose]

/-- The operator of a matching does not depend on how the numbers of its points are written. -/
theorem diagramOperator_cast {N M : ℕ} (hn : n = N) (hm : m = M) (D : PlanarMatching n m) :
    diagramOperator (K := K) (D.cast hn hm) = diagramOperator D := by
  subst hn hm
  rfl

variable [Algebra ℂ K]

/-- The operator of a cap between strands. -/
theorem diagramOperator_capAt (i : Fin (n + 1)) :
    diagramOperator (K := K) (capAt i) = (classicalStrands K).sh i (classicalStrands K).cap := by
  obtain ⟨k, hk⟩ := i
  obtain ⟨r, rfl⟩ : ∃ r, n = k + r := ⟨n - k, by omega⟩
  have h : nestedCap 1 = capAt (n := 0) 0 := by decide +kernel
  rw [← id_tensor_capAt_tensor_id k r, diagramOperator_cast, diagramOperator_tensor,
    diagramOperator_tensor, diagramOperator_id, diagramOperator_id, map_one, mul_one, one_mul, ← h]
  rfl

/-- The value of a planar matching is its operator. -/
theorem isValue_diagramOperator (D : PlanarMatching n m) :
    IsValue (classicalStrands K) D (diagramOperator D) := by
  induction D using matching_induction with
  | id n => exact diagramOperator_id (K := K) n ▸ .id n
  | @cap n m i D h =>
    have := diagramOperator_mul (K := K) D (capAt i)
    rw [loopCount_capAt, pow_zero, one_smul, capAt_comp_eq, diagramOperator_capAt] at this
    exact this ▸ h.cap i
  | @cup n m i D h =>
    have := diagramOperator_mul (K := K) (cupAt i) D
    rw [loopCount_cupAt, pow_zero, one_smul, diagramOperator_cupAt] at this
    exact this ▸ h.cup i

/-- **The model is the official action on tensor powers.** In the algebra with a strand shift that
the proofs use at `A = -1`, the value of a combination of official diagrams acts on the vectors of
the tensor powers by the official map of this combination for the skew-symmetric form. -/
theorem leadingVector_evaluate (x : TemperleyLiebB.Diagram n m →₀ ℂ) (φ : (ℕ → Fin 2) → K)
    (t : ℕ → Fin 2) :
    leadingVector m (evaluate (classicalStrands K) n m x φ) t = tensorMap (quantumForm (-1 : Kˣ))
      (x.mapRange (algebraMap ℂ K) (map_zero _)) (leadingVector n φ t) := by
  induction x using Finsupp.induction_linear with
  | zero =>
    rw [map_zero, Finsupp.mapRange_zero, map_zero]
    rfl
  | add x y hx hy =>
    rw [map_add, Finsupp.mapRange_add (map_add _), map_add]
    exact congrArg₂ (· + ·) hx hy
  | single a r =>
    obtain ⟨D, rfl⟩ := (matchingEquiv n m).surjective a
    rw [← Finsupp.smul_single_one, map_smul, evaluate_single (isValue_diagramOperator D),
      Finsupp.smul_single_one, Finsupp.mapRange_single, Published3.TemperleyLieb.tensorMap_single]
    refine (funext fun b => algebra_compatible_smul K r _).trans
      (congrArg (algebraMap ℂ K r • ·) (leadingVector_diagramOperator D φ t))

/-- Over the complex numbers the value of a combination of diagrams acts by the official functor
from the Temperley–Lieb category to the representations of quantum `sl₂`, here with `q = -1`. -/
theorem leadingVector_evaluate_complex (x : TemperleyLiebB.Diagram n m →₀ ℂ)
    (φ : (ℕ → Fin 2) → ℂ) (t : ℕ → Fin 2) :
    leadingVector m (evaluate (classicalStrands ℂ) n m x φ) t ∘ words (-1 : ℂˣ) 1 m =
      ((tensorFunctor (-1 : ℂˣ)).map (X := TemperleyLiebB.TLCat.obj ℂ _ n)
        (Y := TemperleyLiebB.TLCat.obj ℂ _ m) x).1 *ᵥ
          (leadingVector n φ t ∘ words (-1 : ℂˣ) 1 n) := by
  refine Eq.trans ?_ (submatrix_mulVec_equiv
    (LinearMap.toMatrix' (tensorMap (quantumForm (-1 : ℂˣ)) x))
    (leadingVector n φ t ∘ words (-1 : ℂˣ) 1 n) (words (-1 : ℂˣ) 1 m) (words (-1 : ℂˣ) 1 n)).symm
  rw [leadingVector_evaluate, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id,
    LinearMap.toMatrix'_mulVec]
  exact congrArg (tensorMap _ · _ ∘ _) (Finsupp.mapRange_id x)

/-- The complex combinations of the operators of planar matchings are the values of the complex
combinations of official diagrams. -/
theorem diagramSpan_eq_range :
    diagramSpan K n m = LinearMap.range (evaluate (classicalStrands K) n m) := by
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨D, rfl⟩
    exact ⟨_, evaluate_single (isValue_diagramOperator D)⟩
  · rintro _ ⟨x, rfl⟩
    induction x using Finsupp.induction_linear with
    | zero => exact map_zero (evaluate (classicalStrands K) n m) ▸ zero_mem _
    | add x y hx hy => exact map_add (evaluate (classicalStrands K) n m) x y ▸ add_mem hx hy
    | single a r =>
      obtain ⟨D, rfl⟩ := (matchingEquiv n m).surjective a
      rw [← Finsupp.smul_single_one, map_smul, evaluate_single (isValue_diagramOperator D)]
      exact Submodule.smul_mem _ r (diagramOperator_mem D)

/-- The complex combinations of the operators of planar matchings are the operators that act on the
vectors of the tensor powers by the official maps of complex combinations of diagrams. -/
theorem mem_diagramSpan_iff {X : StrandOperator K} :
    X ∈ diagramSpan K n m ↔ ∃ x : TemperleyLiebB.Diagram n m →₀ ℂ, ∀ φ t,
      leadingVector m (X φ) t = tensorMap (quantumForm (-1 : Kˣ))
        (x.mapRange (algebraMap ℂ K) (map_zero _)) (leadingVector n φ t) := by
  rw [diagramSpan_eq_range, LinearMap.mem_range]
  refine exists_congr fun x => ⟨fun h => h ▸ leadingVector_evaluate x, fun h => ?_⟩
  exact LinearMap.ext fun φ => leadingVector_injective m <| funext fun t =>
    (leadingVector_evaluate x φ t).trans (h φ t).symm

end Published2.Links.StrandShift
