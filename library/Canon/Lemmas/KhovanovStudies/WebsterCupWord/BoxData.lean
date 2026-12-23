/-
The box of a cap as a function of its divided-power sequence.
-/
import Canon.KLR.CupCap
import Canon.Lemmas.KLR.Juxtaposition
import Canon.Lemmas.KLR.NilIdempotent

/-!
# The box of a cap and entries without strands

The labels and the idempotent of the box of a cap are read off the sequence `i^μ` of a word. An
entry with exponent zero has no strand, so it changes neither. Thus two words whose sequences have
the same entries with strands have the same box, the same shift of the box and the same numbers
`2⟨μ, ρ⟩` and `2ρ^∨(μ)`.

## Main definitions

* `KhovanovStudies.WebsterCupWord.boxData`: the labels of the box with its idempotent.
* `KhovanovStudies.WebsterCupWord.strandEntries`: the entries of a sequence that have strands.

## Main results

* `KhovanovStudies.WebsterCupWord.boxData_congr`: equal strand entries give equal boxes.
* `KhovanovStudies.WebsterCupWord.boxShift_congr`, `KhovanovStudies.WebsterCupWord.twoRho_congr`,
  `KhovanovStudies.WebsterCupWord.twoRhoCheck_congr`: and equal shifts.
-/

universe u v

namespace KhovanovStudies.WebsterCupWord

open KLR KLR.CupCap QuantumGroup

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k}

/-- The entries of a divided-power sequence that have strands. -/
abbrev strandEntries (L : List (I × ℕ)) : List (I × ℕ) :=
  L.filter fun p => p.2 ≠ 0

variable (Q) in
/-- The labels of a divided-power sequence with its idempotent. -/
noncomputable abbrev seqData (L : List (I × ℕ)) : Σ' ν : Multiset I, KLRAlgebra Q ν :=
  ⟨KLRAlgebra.divContent L, KLRAlgebra.dividedSeqIdem Q L⟩

/-- An entry without strands in front changes nothing. -/
theorem seqData_zero_cons (i : I) (L : List (I × ℕ)) :
    seqData Q ((i, 0) :: L) = seqData Q L := by
  have h0 : (0 : ℕ) • ({i} : Multiset I) = 0 := zero_nsmul _
  have cast : ∀ {ν ν' : Multiset I} (e : ν = ν') (x : KLRAlgebra Q ν),
      (⟨ν', KLRAlgebra.congr Q e x⟩ : Σ' ν : Multiset I, KLRAlgebra Q ν) = ⟨ν, x⟩ := by
    intro ν ν' e x
    subst e
    rfl
  have key : ∀ {μ : Multiset I} (hμ : μ = 0) {ν : Multiset I} (x : KLRAlgebra Q ν),
      (⟨μ + ν, KLRAlgebra.juxt Q μ ν ((1 : KLRAlgebra Q μ) ⊗ₜ[k] x)⟩ :
        Σ' ν : Multiset I, KLRAlgebra Q ν) = ⟨ν, x⟩ := by
    intro μ hμ ν x
    subst hμ
    refine (cast (zero_add ν) _).symm.trans ?_
    rw [KLRAlgebra.juxt_one_tmul]
  have := key h0 (KLRAlgebra.dividedSeqIdem Q L)
  rw [← KLRAlgebra.nilIdem_zero Q i] at this
  exact this

variable (Q) in
/-- Only the entries with strands matter. -/
theorem seqData_strandEntries : ∀ L : List (I × ℕ), seqData Q (strandEntries L) = seqData Q L
  | [] => rfl
  | (i, 0) :: L => by
    rw [seqData_zero_cons, ← seqData_strandEntries L]
    simp [strandEntries]
  | (i, m + 1) :: L => by
    let cons : (Σ' ν : Multiset I, KLRAlgebra Q ν) → Σ' ν : Multiset I, KLRAlgebra Q ν :=
      fun d => ⟨(m + 1) • ({i} : Multiset I) + d.1,
        KLRAlgebra.juxt Q _ _ (KLRAlgebra.nilIdem Q i (m + 1) ⊗ₜ[k] d.2)⟩
    show seqData Q (strandEntries ((i, m + 1) :: L)) = cons (seqData Q L)
    rw [← seqData_strandEntries L]
    simp [strandEntries]
    rfl

variable (C Q) in
/-- The labels of the box of a cap with its idempotent. -/
noncomputable abbrev boxData (w : List I) (lam mu : I → ℕ) :
    Σ' g : Multiset I, TensorProductAlgebra Q ![lam, mu] g :=
  ⟨content C w lam, boxIdem C Q w lam mu⟩

/-- The blocks of a box are empty, the whole sequence, and empty. -/
theorem block_redPlaces (w : List I) (lam : I → ℕ) :
    (fun b => StendhalAlgebra.dividedIdem.block
        (extremalSequence C w fun j => (lam j : ℤ)) (redPlaces C w lam) b) =
      ![[], extremalSequence C w fun j => (lam j : ℤ), []] := by
  funext b
  fin_cases b <;>
    simp [StendhalAlgebra.dividedIdem.block, redPlaces, Matrix.cons_val_zero,
      DFunLike.coe]

/-- Sequences with the same entries with strands give the same box. -/
theorem boxData_congr {w w' : List I} {lam : I → ℕ} (mu : I → ℕ)
    (h : strandEntries (extremalSequence C w fun j => (lam j : ℤ)) =
      strandEntries (extremalSequence C w' fun j => (lam j : ℤ))) :
    boxData C Q w lam mu = boxData C Q w' lam mu := by
  let place : (Fin 3 → Σ' ν : Multiset I, KLRAlgebra Q ν) →
      Σ' g : Multiset I, TensorProductAlgebra Q ![lam, mu] g :=
    fun B => ⟨∑ b, (B b).1, TensorProductAlgebra.flip Q ![lam, mu]
      (TensorProductAlgebra.mk Q ![lam, mu] (StendhalAlgebra.ofTensorKLR Q ![lam, mu]
        (fun b => (B b).1) (PiTensorProduct.tprod k fun b => (B b).2)))⟩
  have e : ∀ v : List I, boxData C Q v lam mu = place fun b => seqData Q
      (StendhalAlgebra.dividedIdem.block (extremalSequence C v fun j => (lam j : ℤ))
        (redPlaces C v lam) b) := fun _ => rfl
  rw [e, e]
  refine congrArg place (funext fun b => ?_)
  rw [congrFun (block_redPlaces w lam) b, congrFun (block_redPlaces w' lam) b]
  fin_cases b
  · rfl
  · show seqData Q (extremalSequence C w fun j => (lam j : ℤ)) =
      seqData Q (extremalSequence C w' fun j => (lam j : ℤ))
    rw [← seqData_strandEntries, h, seqData_strandEntries]
  · rfl

/-- A sum over the entries that is zero on exponent zero only reads the entries with strands. -/
theorem sum_map_strandEntries (f : I × ℕ → ℕ) (hf : ∀ i, f (i, 0) = 0) :
    ∀ L : List (I × ℕ), ((strandEntries L).map f).sum = (L.map f).sum
  | [] => rfl
  | (i, 0) :: L => by
    simp [strandEntries, hf, ← sum_map_strandEntries f hf L]
  | (i, m + 1) :: L => by
    simp [strandEntries, ← sum_map_strandEntries f hf L]

variable {w w' : List I} {lam : I → ℕ}
  (h : strandEntries (extremalSequence C w fun j => (lam j : ℤ)) =
    strandEntries (extremalSequence C w' fun j => (lam j : ℤ)))

include h

/-- The shift of the box only reads the entries with strands. -/
theorem boxShift_congr : boxShift C w lam = boxShift C w' lam := by
  have hf : ∀ i : I, (fun p : I × ℕ => C.d p.1 * p.2.choose 2) (i, 0) = 0 := fun _ => by simp
  rw [boxShift, boxShift, ← sum_map_strandEntries _ hf, h, sum_map_strandEntries _ hf]

/-- The number `2⟨λ, ρ⟩` only reads the entries with strands. -/
theorem twoRho_congr : KLR.CupCap.twoRho C w lam = KLR.CupCap.twoRho C w' lam := by
  have hf : ∀ i : I, (fun p : I × ℕ => C.d p.1 * p.2) (i, 0) = 0 := fun _ => by simp
  rw [KLR.CupCap.twoRho, KLR.CupCap.twoRho, ← sum_map_strandEntries _ hf, h,
    sum_map_strandEntries _ hf]

/-- The number `2ρ^∨(λ)` only reads the entries with strands. -/
theorem twoRhoCheck_congr : twoRhoCheck C w lam = twoRhoCheck C w' lam := by
  have hf : ∀ i : I, (Prod.snd : I × ℕ → ℕ) (i, 0) = 0 := fun _ => rfl
  rw [twoRhoCheck, twoRhoCheck, ← sum_map_strandEntries _ hf, h, sum_map_strandEntries _ hf]

end KhovanovStudies.WebsterCupWord
