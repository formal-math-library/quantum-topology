/-
The power-sum moments of coloured invariants as values of decorated bundles.
-/
import Canon.Lemmas.LMOV.Assembly.BundledMoments
import Canon.Lemmas.LMOV.Assembly.FreeEnergy
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# The moments of a decorated word

A decorated word whose classes are `0, …, p - 1` has as value the combination of its values at
the idempotents of the tuples of shapes, with the products of the block traces of the decorations.
Where these traces are the characters at the cycle types of a monomial of power sums, this is the
coefficient of the monomial in the generating series of the values at the idempotents, times its
symmetry factor.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `LMOV.Configuration.Bundled.value_eq_sum_prod_blockTrace`.
* `LMOV.symmetryFactor_mul_partitionFunction_eq_sum`.
* `LMOV.Configuration.Bundled.value_eq_symmetryFactor_mul_partitionFunction`.
-/

noncomputable section

namespace LMOV

open Finset Homfly SymmetricFunction

/-- A coefficient of the generating series times its symmetry factor is the combination of the
values with the characters. -/
theorem symmetryFactor_mul_partitionFunction_eq_sum {p : ℕ}
    (W : (Fin p → YoungDiagram) → AQField) (n : Fin p × ℕ →₀ ℕ) :
    Cumulant.symmetryFactor partSize n * partitionFunction W n =
      ∑ A ∈ tuplesOfSize (familyDegree n),
        (∏ i, (symmetricCharacter (A i) (n.curry i) : AQField)) * W A := by
  rw [partitionFunction_apply, mul_sum]
  refine sum_congr rfl fun A _ => ?_
  rw [mul_left_comm, ← algebraMap_tupleExpansion, mul_comm]
  simp [tupleExpansion, expansionCoeff_eq_symmetricCharacter]

namespace Configuration.Bundled

open Function Congruence HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram

variable {p : ℕ} {B : Bundled} {K : Type*} [Field K] (u : Kˣ) (cK pK : K)

/-- Decorations that all traces do not tell apart give the same value. -/
theorem value_eq_of_trace_eq (hB : B.IsValid) {N : ℕ} {S : Finset ℕ} (hN : B.strands S ≤ N)
    (hS : S ⊆ B.classes) {D D' : ∀ c, Hk u (B.size c)}
    (h : ∀ c ∈ S, ∀ τ : Hk u (B.size c) →ₗ[K] K, (∀ x y, τ (x * y) = τ (y * x)) →
      τ (D c) = τ (D' c)) :
    B.value u cK pK N D S = B.value u cK pK N D' S := by
  classical
  have key : ∀ T ⊆ S, B.value u cK pK N D S = B.value u cK pK N (T.piecewise D' D) S := by
    intro T
    induction T using Finset.induction with
    | empty => simp
    | insert c T hcT ih =>
      intro hT
      rw [insert_subset_iff] at hT
      obtain ⟨τ, hτ, hcomm⟩ := exists_trace_eq_value_update u cK pK hB hN (hS hT.1) hT.1
        (T.piecewise D' D)
      rw [ih hT.2, piecewise_insert, hτ]
      conv_lhs => rw [← update_eq_self c (T.piecewise D' D), hτ]
      rw [piecewise_eq_of_notMem T _ _ hcT, h c hT.1 τ hcomm]
  exact (key S subset_rfl).trans (value_congr u cK pK fun c _ hc =>
    piecewise_eq_of_mem S _ _ hc)

/-- The decorations on the classes below `p`, completed by ones. -/
private def extend (x : ∀ i : Fin p, Hk u (B.size i)) (c : ℕ) : Hk u (B.size c) :=
  if h : c < p then x ⟨c, h⟩ else 1

/-- The completion at a class below `p`. -/
private theorem extend_val (x : ∀ i : Fin p, Hk u (B.size i)) (i : Fin p) :
    extend u x i = x i :=
  dif_pos i.2

/-- The completion of one changed decoration. -/
private theorem extend_update {_ : DecidableEq (Fin p)} (x : ∀ i : Fin p, Hk u (B.size i))
    (i : Fin p) (y : Hk u (B.size i)) :
    extend u (update x i y) = update (extend u x) (i : ℕ) y := by
  funext c
  rcases eq_or_ne c (i : ℕ) with rfl | hne
  · rw [extend_val, update_self, update_self]
  · rw [update_of_ne hne, extend, extend]
    split_ifs with h
    · exact update_of_ne (fun e => hne (congrArg Fin.val e)) _ _
    · rfl

/-- **The value of a decorated word through the block traces of its decorations.** -/
theorem value_eq_sum_prod_blockTrace [DecidableEq YoungDiagram] (ht : Admissible (u ^ 2))
    (hB : B.IsValid) {N : ℕ} (hN : B.strands B.classes ≤ N) (hcl : B.classes = range p)
    (y : ∀ c, Hk u (B.size c)) (E : (Fin p → YoungDiagram) → ∀ c, Hk u (B.size c))
    (hE : ∀ A (i : Fin p), E A i = shapeIdem ht (B.size i) (A i)) :
    B.value u cK pK N y B.classes = ∑ A ∈ tuplesOfSize (fun i : Fin p => B.size i),
      (∏ i : Fin p, Matrix.blockTrace (seminormalRep ht (B.size i) (y i)) Std.shape (A i)) *
        B.value u cK pK N (E A) B.classes := by
  classical
  have hV := isMultilinearMoments_value (R := K) u cK pK hB hN
  have hmem : ∀ i : Fin p, (i : ℕ) ∈ B.classes := fun i => hcl ▸ mem_range.2 i.2
  let F : MultilinearMap K (fun i : Fin p => Hk u (B.size i)) K :=
    { toFun := fun x => B.value u cK pK N (extend u x) B.classes
      map_update_add' := fun {_} x i a b => by
        rw [extend_update, extend_update, extend_update]
        simpa using hV.linear (extend u x) _ subset_rfl i (hmem i) 1 1 a b
      map_update_smul' := fun {_} x i r a => by
        rw [extend_update, extend_update]
        simpa using hV.linear (extend u x) _ subset_rfl i (hmem i) r 0 a 0 }
  let g : ∀ i : Fin p, YoungDiagram → Hk u (B.size i) := fun i A =>
    Matrix.blockTrace (seminormalRep ht (B.size i) (y i)) Std.shape A • shapeIdem ht (B.size i) A
  calc B.value u cK pK N y B.classes
      = F fun i => ∑ A ∈ diagramsOfSize (B.size i), g i A := by
        refine value_eq_of_trace_eq u cK pK hB hN subset_rfl fun c hc τ hτ => ?_
        obtain ⟨i, rfl⟩ : ∃ i : Fin p, (i : ℕ) = c := ⟨⟨c, mem_range.1 (hcl ▸ hc)⟩, rfl⟩
        rw [extend_val, map_sum, trace_eq_sum_blockTrace ht τ hτ (y i)]
        exact sum_congr rfl fun A _ => (map_smul τ _ _).symm
    _ = ∑ A ∈ tuplesOfSize (fun i : Fin p => B.size i), F fun i => g i (A i) :=
        F.map_sum_finset g fun i : Fin p => diagramsOfSize (B.size i)
    _ = _ := sum_congr rfl fun A _ => by
        rw [F.map_smul_univ, smul_eq_mul]
        refine congrArg _ (value_congr u cK pK fun c hc _ => ?_)
        obtain ⟨i, rfl⟩ : ∃ i : Fin p, (i : ℕ) = c := ⟨⟨c, mem_range.1 (hcl ▸ hc)⟩, rfl⟩
        rw [extend_val, hE]

/-- Equal decorated words take equal values at the idempotents of the shapes. -/
theorem value_shapeIdem_congr (ht : Admissible (u ^ 2)) {B' : Bundled} (h : B = B') (N : ℕ)
    (col : ℕ → YoungDiagram) :
    B.value u cK pK N (fun c => shapeIdem ht (B.size c) (col c)) B.classes =
      B'.value u cK pK N (fun c => shapeIdem ht (B'.size c) (col c)) B'.classes := by
  subst h
  rfl

/-- **The power-sum moments.** Decorations whose block traces are the characters at the cycle
types of a monomial give the coefficient of the monomial in the generating series of the values
at the idempotents, times its symmetry factor.  Here `col A` continues the tuple `A` to all
classes. -/
theorem value_eq_symmetryFactor_mul_partitionFunction {B : Bundled} (u : AQFieldˣ)
    (cK pK : AQField) [DecidableEq YoungDiagram] (ht : Admissible (u ^ 2)) (hB : B.IsValid)
    {N : ℕ} (hN : B.strands B.classes ≤ N) (hcl : B.classes = range p)
    (W : (Fin p → YoungDiagram) → AQField) (n : Fin p × ℕ →₀ ℕ)
    (hsz : ∀ i : Fin p, B.size i = familyDegree n i) (y : ∀ c, Hk u (B.size c))
    (hy : ∀ i : Fin p, ∀ A : YoungDiagram, A.card = B.size i →
      Matrix.blockTrace (seminormalRep ht (B.size i) (y i)) Std.shape A =
        (symmetricCharacter A (n.curry i) : AQField))
    (col : (Fin p → YoungDiagram) → ℕ → YoungDiagram) (hcol : ∀ A (i : Fin p), col A i = A i)
    (hcard : ∀ A : Fin p → YoungDiagram, (∀ i, (A i).card = familyDegree n i) →
      ∀ c, (col A c).card = B.size c)
    (hW : ∀ A : Fin p → YoungDiagram, (∀ i, (A i).card = familyDegree n i) →
      W A = (⟨B.k, B.word, B.lab, fun c => (col A c).card⟩ : Bundled).value u cK pK N
        (fun c => shapeIdem ht (col A c).card (col A c))
        (⟨B.k, B.word, B.lab, fun c => (col A c).card⟩ : Bundled).classes) :
    B.value u cK pK N y B.classes =
      Cumulant.symmetryFactor partSize n * partitionFunction W n := by
  rw [symmetryFactor_mul_partitionFunction_eq_sum, value_eq_sum_prod_blockTrace u cK pK ht hB hN
    hcl y (fun A c => shapeIdem ht (B.size c) (col A c)) fun A i => by rw [hcol],
    show (fun i : Fin p => B.size i) = familyDegree n from funext hsz]
  refine sum_congr rfl fun A hA => ?_
  rw [mem_tuplesOfSize] at hA
  refine congrArg₂ _ (prod_congr rfl fun i _ => hy i (A i) ((hA i).trans (hsz i).symm)) ?_
  rw [hW A hA]
  exact value_shapeIdem_congr u cK pK ht
    (show B = ⟨B.k, B.word, B.lab, fun c => (col A c).card⟩ by
      rw [show (fun c => (col A c).card) = B.size from funext (hcard A hA)]) N (col A)

end Configuration.Bundled

end LMOV
