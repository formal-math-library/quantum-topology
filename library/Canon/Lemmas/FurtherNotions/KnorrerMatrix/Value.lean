import Canon.Lemmas.FurtherNotions.KnorrerMatrix.Reduction
import Canon.OblomkovRozansky.KoszulMatrices.KnorrerValue

/-!
# Koszul matrices as values of the Knörrer functor

A Koszul matrix on `𝒳_2` whose first rows are the entries of `Ad_{g₁}⁻¹ X` below the diagonal is
that of a value of the Knörrer functor: of its value on the matrix of the other rows, restricted to
the reduced space.

## Main results

* `FurtherNotions.KnorrerMatrix.exists_value_of_basis`: the value on a given factorization.
* `FurtherNotions.KnorrerMatrix.exists_value`: a factorization and its value.
-/

noncomputable section

open CategoryTheory Matrix MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky
open FurtherTheory
open LinearAlgebraicGroup (regularFunctions)
open RingTheory.Sequence

namespace FurtherNotions.KnorrerMatrix

variable {n : ℕ}

/-- A regular character of the group of `𝒳_2` restricts to one of the group of the reduced space. -/
theorem comp_sliceStrong_mem {χ : StrongGroup (GL (Fin n) ℂ) n 2 →* ℂˣ}
    (hχ : χ ∈ regularCharacters (regularFunctions (Fin n) ℂ) n 2) :
    χ.comp (sliceStrong n) ∈ regularCharacters unitFunctions n 2 := by
  have e : ∀ h, χ (sliceStrong n (strongProj Unit n 2 h)) = χ (strongProj _ n 2 (sliceHom n h)) :=
    fun h => char_eq hχ.1 rfl
  refine ⟨fun g => map_one _, ?_, ?_⟩
  · convert comp_sliceHom_mem hχ.2.1 using 1
    exact funext fun h => congrArg Units.val (e h)
  · convert comp_sliceHom_mem hχ.2.2 using 1
    exact funext fun h => congrArg (fun x : ℂˣ => (x : ℂ)⁻¹) (e h)

/-- The character of a row of the first copy is the inverse of the weight of the normal direction at
its place. -/
theorem unitRowCharacter_strongProj (a : Root n 1) (h : EquivGroup (GL (Fin n) ℂ) n 2) :
    unitRowCharacter (a.moveTo 0) (strongProj _ n 2 h) = (normalWeight a h)⁻¹ := by
  rw [unitRowCharacter, if_pos rfl]
  simp [normalWeight, entryCharacter, strongProj_apply, mul_assoc]

/-- The value of the Knörrer functor on a factorization that has the differential of a Koszul matrix
on some basis.  The value has the equations of this matrix, extended to `𝒳_2`, and the entries of
`Ad_{g₁}⁻¹ X` below the diagonal as further ones. -/
theorem exists_value_of_basis
    {E : MixedFactorization (reducedSpace n) fun z => -reducedPotential n z}
    {e : Module.Basis (Finset (Root n 1)) ℂ E.carrier}
    {row : Root n 2 → (configurationSpace n 2).Point → ℂ}
    {col : Root n 1 → (reducedSpace n).Point → ℂ}
    {χ : Root n 2 → StrongGroup (GL (Fin n) ℂ) n 2 →* ℂˣ}
    {χ₀ : StrongGroup (GL (Fin n) ℂ) n 2 →* ℂˣ} {p₀ : ℕ}
    (he : ∀ h A, E.rep h (e A) = ((χ₀ (sliceStrong n (strongProj Unit n 2 h)) *
      ∏ a ∈ A, χ (a.moveTo 1) (sliceStrong n (strongProj Unit n 2 h)) : ℂˣ) : ℂ) • e A)
    (hs : ∀ A, E.sign (e A) = (-1 : ℂ) ^ (p₀ + A.card) • e A)
    (hd : ∀ z A A', e.repr (E.diff ∅ z (e A)) A' =
      koszulCoeff (S := reducedSpace n) (fun a => onSlice (row (a.moveTo 1))) z A A' +
        koszulCoeff col z A' A)
    (hrow : ∀ a : Root n 1, row (a.moveTo 0) = unitRow (a.moveTo 0))
    (hext : ∀ (a : Root n 1) z, row (a.moveTo 1) (sliceZero (reducedPart z)) = row (a.moveTo 1) z)
    (hchar : ∀ a : Root n 1, χ (a.moveTo 0) = unitRowCharacter (a.moveTo 0))
    (hmem : ∀ a g, χ a (g, 1, 1) = 1) (hmem₀ : ∀ g, χ₀ (g, 1, 1) = 1)
    (hμ : ∀ a μ, χ a (scalingElement n 2 μ) = μ) :
    ∃ X : MixedFactorization (configurationSpace n 2) (potential n),
      Nonempty ((knorrerFunctor n).obj ((Quotient.functor _).obj E) ≅
        (Quotient.functor _).obj X) ∧
      ∃ b : Module.Basis (Finset (Root n 2)) ℂ X.carrier,
        (∀ h C, X.rep h (b C) = ((χ₀ (strongProj _ n 2 h) *
          ∏ k ∈ C, χ k (strongProj _ n 2 h) : ℂˣ) : ℂ) • b C) ∧
        (∀ C, X.sign (b C) = (-1 : ℂ) ^ (p₀ + C.card) • b C) ∧
        (∀ z C C', b.repr (X.diff ∅ z (b C)) C' = koszulCoeff row z C C' +
          koszulCoeff (fun k => if k.copy = 0 then framedColumn k.row k.col
            else fun z => col (k.moveTo 0) (reducedPart z)) z C' C) ∧
        ∀ T ≠ ∅, ∀ z C C', C'.card < C.card ∨ C' = ∅ → b.repr (X.diff T z (b C)) C' = 0 := by
  obtain ⟨X, hX, gens, hdiff, hsign, hrep⟩ := exists_rightAdjoint_value E (upperAdjunction n)
  obtain ⟨b, hb, hbs, hbd⟩ := exists_joined_basis hdiff hsign hrep (e := e)
    (w := fun a s => χ (a.moveTo 1) (sliceStrong n s)) (w₀ := fun s => χ₀ (sliceStrong n s))
    (row := fun a => onSlice (row (a.moveTo 1))) (row' := row) (w' := fun k s => χ k s)
    (col' := fun k => if k.copy = 0 then framedColumn k.row k.col
      else fun z => col (k.moveTo 0) (reducedPart z)) he hs hd
    (fun a z => (congrFun (hrow a) z).trans (if_pos rfl)) (fun a z => (hext a z).symm)
    (fun a z => (congrFun (if_pos rfl) z).trans (by
      simp [framedColumn, dualMatrix, transition, inverseTransition]))
    (fun a z => (congrFun (if_neg one_ne_zero) z).trans (by rw [moveTo_moveTo]))
    (fun a h => by rw [hchar, unitRowCharacter_strongProj]) (fun a h => char_eq (hmem _) rfl)
  have hb' : ∀ h C, X.rep h (b C) = ((χ₀ (strongProj _ n 2 h) *
      ∏ k ∈ C, χ k (strongProj _ n 2 h) : ℂˣ) : ℂ) • b C := fun h C => by
    rw [char_eq (s := strongProj _ n 2 h) (t := sliceStrong n (strongProj Unit n 2 ((), h.2)))
      hmem₀ rfl]
    exact hb h C
  exact ⟨X, hX, b, hb', hbs, hbd, fun T hT => correction_eq_zero_of_degrees (χ := fun k s => χ k s)
    (χ₀ := fun s => χ₀ s) (fun s C => by rw [hb', strongProj_strongIncl]) hμ hT⟩

/-- The value of the Knörrer functor on the restriction of a Koszul matrix, twisted by the character
`χ` that the bottom asks for. -/
theorem exists_value (K : KoszulData (configurationSpace n 2) (potential n) (Root n 2))
    {col : Root n 2 → (configurationSpace n 2).Point → ℂ}
    (hcol : ∀ a, col a ∈ (configurationSpace n 2).leftInvariants)
    (hcolw : ∀ a, (configurationSpace n 2).HasWeight (muCharacter _ n 2 * K.char a) (col a))
    (hsum : ∀ z, ∑ a, K.row a z * col a z = potential n z)
    (hrow : ∀ a : Root n 1, K.row (a.moveTo 0) = unitRow (a.moveTo 0))
    (hext : ∀ (a : Root n 1) z, K.row (a.moveTo 1) (sliceZero (reducedPart z)) =
      K.row (a.moveTo 1) z) {l : List (Root n 1)} (hl : l.Nodup) (hl' : ∀ a, a ∈ l)
    (hreg : IsWeaklyRegular (configurationSpace n 2).leftInvariants (l.map fun a =>
      (⟨K.row (a.moveTo 1), K.row_mem _⟩ : (configurationSpace n 2).leftInvariants)))
    (hchar : ∀ a : Root n 1, K.char (a.moveTo 0) = unitRowCharacter (a.moveTo 0))
    (hmem : ∀ a, K.char a ∈ regularCharacters (regularFunctions (Fin n) ℂ) n 2)
    (hbottom : K.bottom ∈ regularCharacters (regularFunctions (Fin n) ℂ) n 2)
    (hμ : ∀ a μ, K.char a (scalingElement n 2 μ) = μ)
    {R : Finset (Root n 1)} (hR : Even (K.p₀ + R.card)) {χ : StrongGroup Unit n 2 →* ℂˣ}
    (hχ : χ ∈ regularCharacters unitFunctions n 2) (hbottom' : ∀ s, χ s =
      K.bottom (sliceStrong n s) * ∏ a ∈ R, K.char (a.moveTo 1) (sliceStrong n s)) :
    ∃ X : MixedFactorization (configurationSpace n 2) (potential n),
      (∃ (E : MixedFactorization (reducedSpace n) fun z => -reducedPotential n z) (w : _),
        Nonempty (KoszulPresentation
          (fun a => if a ∈ R then onSlice (K.row (a.moveTo 1)) else onSlice (col (a.moveTo 1)))
          (fun a => if a ∈ R then onSlice (col (a.moveTo 1)) else onSlice (K.row (a.moveTo 1)))
          (weightAction w) E) ∧
        Nonempty ((knorrerFunctor n).obj ((Quotient.functor _).obj
          ((characterTwist (χ.comp (strongProj Unit n 2)) hχ.2.1).obj E)) ≅
            (Quotient.functor _).obj X)) ∧
      ∃ b : Module.Basis (Finset (Root n 2)) ℂ X.carrier,
        (∀ h C, X.rep h (b C) = ((K.bottom (strongProj _ n 2 h) *
          ∏ k ∈ C, K.char k (strongProj _ n 2 h) : ℂˣ) : ℂ) • b C) ∧
        (∀ C, X.sign (b C) = (-1 : ℂ) ^ (K.p₀ + C.card) • b C) ∧
        (∀ z C C', b.repr (X.diff ∅ z (b C)) C' = koszulCoeff K.row z C C' +
          koszulCoeff (fun k => if k.copy = 0 then framedColumn k.row k.col
            else fun z => onSlice (col ((k.moveTo (0 : Fin 1)).moveTo 1)) (reducedPart z)) z C' C) ∧
        ∀ T ≠ ∅, ∀ z C C', C'.card < C.card ∨ C' = ∅ → b.repr (X.diff T z (b C)) C' = 0 := by
  have hν : ∏ a ∈ R, ((K.char (a.moveTo 1)).comp (sliceStrong n))⁻¹ ∈
      regularCharacters unitFunctions n 2 :=
    prod_mem fun a _ => inv_mem (comp_sliceStrong_mem (hmem _))
  obtain ⟨E, e, he, hs, hd, hT⟩ :=
    exists_reduced_basis K hcol hcolw hsum hrow hext hl hl' hreg hν
  set ν := ∏ a ∈ R, ((K.char (a.moveTo 1)).comp (sliceStrong n))⁻¹ with hν'
  have h1 : ∀ s, ν s * ∏ a ∈ R, K.char (a.moveTo 1) (sliceStrong n s) = 1 := fun s => by
    rw [hν', MonoidHom.finsetProd_apply, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun a _ => inv_mul_cancel _
  obtain ⟨P, -⟩ := exists_koszulPresentation_of_basis (R := R) (X := E) (e := e) (p₀ := K.p₀)
    (w := fun a s => K.char (a.moveTo 1) (sliceStrong n s)) (w₀ := fun s => ν s) he hs hd hT h1 hR
  let E' := (characterTwist (χ.comp (strongProj Unit n 2)) hχ.2.1).obj E
  have he' : ∀ h A, E'.rep h (e A) = ((K.bottom (sliceStrong n (strongProj Unit n 2 h)) *
      ∏ a ∈ A, K.char (a.moveTo 1) (sliceStrong n (strongProj Unit n 2 h)) : ℂˣ) : ℂ) • e A :=
    fun h A => by
      refine (congrArg (_ • ·) (he h A)).trans ((smul_smul _ _ _).trans ?_)
      rw [← Units.val_mul, MonoidHom.comp_apply, hbottom', ← mul_assoc, mul_assoc (K.bottom _),
        mul_comm (∏ a ∈ R, _), h1, mul_one]
  obtain ⟨X, hX, b, hb⟩ := exists_value_of_basis (E := E') (e := e) he' hs hd hrow hext hchar
    (fun a => (hmem a).1) hbottom.1 hμ
  exact ⟨X, ⟨E, _, ⟨P⟩, hX⟩, b, hb⟩

end FurtherNotions.KnorrerMatrix
