/-
A cycle of morphisms whose chord-free part is a homotopy equivalence is one itself.
-/
import Canon.Lemmas.BorderedFloer.CurveExistence.Reduction

/-!
# Morphisms that are equivalences without chords

Forgetting the Reeb elements sends the torus algebra onto the product of its two idempotent
lines.  A morphism of type D structures whose image there has an inverse up to homotopy is a
homotopy equivalence: between reduced structures the image is then invertible and the rest is
nilpotent.

## Main definitions

* `FloerTheory.BorderedUniqueness.chordFree`: the projection to the idempotent lines.

## Main results

* `FloerTheory.BorderedUniqueness.isHomotopyEquivalent_of_chordFree`: the criterion.
-/

noncomputable section

namespace FloerTheory.BorderedUniqueness

open BorderedFloer BorderedFloer.CurveExistence Matrix TorusAlgebra
open BorderedFloer.CurveClassification (isCompatible_δ isCompatible_add isCompatible_mul
  isCompatible_idMatrix)

/-- The projection of the torus algebra to the coefficients of the two idempotents. -/
def chordFree : TorusAlgebra →+* ZMod 2 × ZMod 2 where
  toFun a := (e₀ a, e₁ a)
  map_one' := rfl
  map_mul' a b := by simp [mul_def]
  map_zero' := rfl
  map_add' a b := rfl

/-- The element with given coefficients of the idempotents and no chord. -/
def ofChordFree : ZMod 2 × ZMod 2 →+* TorusAlgebra where
  toFun a := ofCoeffs a.1 a.2 0 0 0 0 0 0
  map_one' := one_def.symm
  map_mul' a b := by ext <;> simp [mul_def]
  map_zero' := zero_def.symm
  map_add' a b := by ext <;> simp [add_def]

/-- The projection undoes the inclusion. -/
theorem chordFree_ofChordFree (a : ZMod 2 × ZMod 2) : chordFree (ofChordFree a) = a := rfl

/-- Four elements without idempotent coefficients multiply to zero. -/
theorem mul_eq_zero_of_chordFree {a b c d : TorusAlgebra} (ha : chordFree a = 0)
    (hb : chordFree b = 0) (hc : chordFree c = 0) (hd : chordFree d = 0) :
    a * b * c * d = 0 := by
  have h : ∀ {x : TorusAlgebra}, chordFree x = 0 → e₀ x = 0 ∧ e₁ x = 0 := fun hx =>
    ⟨congrArg Prod.fst hx, congrArg Prod.snd hx⟩
  ext <;> simp [mul_def, zero_def, h ha, h hb, h hc, h hd]

variable {G G' : Type*} [Fintype G] [DecidableEq G] [Fintype G'] [DecidableEq G']

omit [DecidableEq G] in
/-- A matrix without idempotent coefficients has fourth power zero. -/
theorem pow_four_eq_zero {ν : Matrix G G TorusAlgebra} (h : ν.map chordFree = 0) :
    ν * ν * ν * ν = 0 := by
  have h' : ∀ x y, chordFree (ν x y) = 0 := fun x y => congrFun (congrFun h x) y
  ext1 x y
  simp only [Matrix.mul_apply, Finset.sum_mul, Matrix.zero_apply]
  exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ =>
    mul_eq_zero_of_chordFree (h' _ _) (h' _ _) (h' _ _) (h' _ _)

variable {N : TypeD G} {N' : TypeD G'}

/-- The part supported on the idempotents of two structures. -/
def restrict (N : TypeD G) (N' : TypeD G') (m : Matrix G G' TorusAlgebra) :
    Matrix G G' TorusAlgebra :=
  N.idMatrix * m * N'.idMatrix

/-- The restricted matrix is compatible. -/
theorem isCompatible_restrict (m : Matrix G G' TorusAlgebra) :
    N.IsCompatible N' (restrict N N' m) := fun x y => by
  simp only [restrict, TypeD.idMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [← mul_assoc, ι_mul_self]
  rw [mul_assoc _ (ι (N'.idem y)) (ι (N'.idem y)), ι_mul_self]

/-- The identity with a part without idempotent coefficients added is invertible. -/
theorem exists_inverse_idMatrix_add {ν : Matrix G G TorusAlgebra} (hν : N.IsCompatible N ν)
    (h0 : ν.map chordFree = 0) : ∃ S : Matrix G G TorusAlgebra, N.IsCompatible N S ∧
      (N.idMatrix + ν) * S = N.idMatrix ∧ S * (N.idMatrix + ν) = N.idMatrix := by
  have h2 := isCompatible_mul hν hν
  have h3 := isCompatible_mul h2 hν
  refine ⟨N.idMatrix + ν + ν * ν + ν * ν * ν,
    isCompatible_add (isCompatible_add (isCompatible_add isCompatible_idMatrix hν) h2) h3, ?_, ?_⟩
  all_goals
    simp only [Matrix.add_mul, Matrix.mul_add, idMatrix_mul hν, mul_idMatrix hν,
      mul_idMatrix h2, mul_idMatrix h3,
      idMatrix_mul (isCompatible_idMatrix (N := N)), ← Matrix.mul_assoc, pow_four_eq_zero h0,
      add_zero]
    calc _ = N.idMatrix + (ν + ν) + (ν * ν + ν * ν) + (ν * ν * ν + ν * ν * ν) := by abel
      _ = N.idMatrix := by simp [add_self]

/-- A morphism with a two-sided inverse without chords has a two-sided inverse. -/
theorem exists_inverse_of_chordFree {c : Matrix G G' TorusAlgebra} (hc : N.IsCompatible N' c)
    {L : Matrix G' G (ZMod 2 × ZMod 2)} (hL : c.map chordFree * L = N.idMatrix.map chordFree)
    (hL' : L * c.map chordFree = N'.idMatrix.map chordFree) :
    ∃ g : Matrix G' G TorusAlgebra,
      N'.IsCompatible N g ∧ c * g = N.idMatrix ∧ g * c = N'.idMatrix := by
  have hI : N.idMatrix * N.idMatrix = N.idMatrix := idMatrix_mul isCompatible_idMatrix
  have hI' : N'.idMatrix * N'.idMatrix = N'.idMatrix := idMatrix_mul isCompatible_idMatrix
  have e : (L.map ofChordFree).map chordFree = L := Matrix.ext fun _ _ => rfl
  set L₀ := restrict N' N (L.map ofChordFree) with hL₀
  have h₀ : N'.IsCompatible N L₀ := isCompatible_restrict _
  have hr : (N.idMatrix + c * L₀).map chordFree = 0 := by
    have : (c * L₀).map chordFree = N.idMatrix.map chordFree := by
      simp only [hL₀, restrict, ← Matrix.mul_assoc, mul_idMatrix hc, Matrix.map_mul, e, hL]
      rw [← Matrix.map_mul, hI]
    rw [Matrix.map_add _ (map_add chordFree), this, ← Matrix.map_add _ (map_add chordFree),
      add_self, Matrix.map_zero _ (map_zero chordFree)]
  have hl : (N'.idMatrix + L₀ * c).map chordFree = 0 := by
    have : (L₀ * c).map chordFree = N'.idMatrix.map chordFree := by
      rw [hL₀, restrict, Matrix.mul_assoc _ N.idMatrix, idMatrix_mul hc]
      simp only [Matrix.map_mul, e, Matrix.mul_assoc, hL']
      rw [← Matrix.map_mul, hI']
    rw [Matrix.map_add _ (map_add chordFree), this, ← Matrix.map_add _ (map_add chordFree),
      add_self, Matrix.map_zero _ (map_zero chordFree)]
  obtain ⟨S, hS, hS₁, -⟩ := exists_inverse_idMatrix_add
    (isCompatible_add isCompatible_idMatrix (isCompatible_mul hc h₀)) hr
  obtain ⟨T, hT, -, hT₂⟩ := exists_inverse_idMatrix_add
    (isCompatible_add isCompatible_idMatrix (isCompatible_mul h₀ hc)) hl
  rw [← add_assoc, add_self, zero_add] at hS₁ hT₂
  refine ⟨L₀ * S, isCompatible_mul h₀ hS, by rw [← Matrix.mul_assoc, hS₁], ?_⟩
  have : T * L₀ = L₀ * S := by
    rw [← mul_idMatrix (isCompatible_mul hT h₀), ← hS₁]
    rw [← Matrix.mul_assoc, Matrix.mul_assoc T L₀ (c * L₀), ← Matrix.mul_assoc L₀ c L₀,
      ← Matrix.mul_assoc T (L₀ * c) L₀, hT₂, idMatrix_mul h₀]
  rw [← this, Matrix.mul_assoc, hT₂]

/-- **The criterion.**  A morphism commuting with the structures, whose chord-free part has a
chain inverse up to homotopy, gives a homotopy equivalence. -/
theorem isHomotopyEquivalent_of_chordFree {c : Matrix G G' TorusAlgebra}
    (hc : N.IsCompatible N' c) (hcyc : N.δ * c = c * N'.δ)
    {L : Matrix G' G (ZMod 2 × ZMod 2)} {h : Matrix G G (ZMod 2 × ZMod 2)}
    {k : Matrix G' G' (ZMod 2 × ZMod 2)}
    (hLc : N'.δ.map chordFree * L = L * N.δ.map chordFree)
    (hh : c.map chordFree * L =
      N.idMatrix.map chordFree + N.δ.map chordFree * h + h * N.δ.map chordFree)
    (hk : L * c.map chordFree =
      N'.idMatrix.map chordFree + N'.δ.map chordFree * k + k * N'.δ.map chordFree) :
    N.IsHomotopyEquivalent N' := by
  obtain ⟨n, R, hR, hNR⟩ := exists_isReduced_isHomotopyEquivalent N
  obtain ⟨n', R', hR', hNR'⟩ := exists_isReduced_isHomotopyEquivalent N'
  obtain ⟨f', f, l, u, hf', hf, hl, hu, df', df, hff', hff⟩ := id hNR
  obtain ⟨g, g', l', u', hg, hg', hl', hu', dg, dg', hgg', hgg⟩ := id hNR'
  set q : Matrix (Fin n) (Fin n') TorusAlgebra := f * c * g with hqdef
  have hq : R.IsCompatible R' q := isCompatible_mul (isCompatible_mul hf hc) hg
  have dq : R.δ * q = q * R'.δ := by
    simp only [q, ← Matrix.mul_assoc]
    rw [eq_of_add_eq_zero df, Matrix.mul_assoc f, hcyc]
    simp only [Matrix.mul_assoc]
    rw [eq_of_add_eq_zero dg]
  have hz : ∀ {m : ℕ} {S : TypeD (Fin m)}, S.IsReduced → S.δ.map chordFree = 0 := fun hS =>
    Matrix.ext fun x y => Prod.ext (hS x y).1 (hS x y).2
  have hR₀ := hz hR
  have hR₀' := hz hR'
  -- the equations without chords
  have fd : f.map chordFree * N.δ.map chordFree = 0 := by
    rw [← Matrix.map_mul, ← eq_of_add_eq_zero df, Matrix.map_mul, hR₀, Matrix.zero_mul]
  have df₀ : N.δ.map chordFree * f'.map chordFree = 0 := by
    rw [← Matrix.map_mul, eq_of_add_eq_zero df', Matrix.map_mul, hR₀, Matrix.mul_zero]
  have dg₀ : N'.δ.map chordFree * g.map chordFree = 0 := by
    rw [← Matrix.map_mul, eq_of_add_eq_zero dg, Matrix.map_mul, hR₀', Matrix.mul_zero]
  have gd : g'.map chordFree * N'.δ.map chordFree = 0 := by
    rw [← Matrix.map_mul, ← eq_of_add_eq_zero dg', Matrix.map_mul, hR₀', Matrix.zero_mul]
  have dc : N.δ.map chordFree * c.map chordFree = c.map chordFree * N'.δ.map chordFree := by
    rw [← Matrix.map_mul, hcyc, Matrix.map_mul]
  have cI : c.map chordFree * N'.idMatrix.map chordFree = c.map chordFree := by
    rw [← Matrix.map_mul, mul_idMatrix hc]
  have Ic : N.idMatrix.map chordFree * c.map chordFree = c.map chordFree := by
    rw [← Matrix.map_mul, idMatrix_mul hc]
  have fI : f.map chordFree * N.idMatrix.map chordFree = f.map chordFree := by
    rw [← Matrix.map_mul, mul_idMatrix hf]
  have gI : g'.map chordFree * N'.idMatrix.map chordFree = g'.map chordFree := by
    rw [← Matrix.map_mul, mul_idMatrix hg']
  have ff' := congrArg (fun m => m.map chordFree) hff'
  have ff := congrArg (fun m => m.map chordFree) hff
  have gg' := congrArg (fun m => m.map chordFree) hgg'
  have gg := congrArg (fun m => m.map chordFree) hgg
  simp only [Matrix.map_add _ (map_add chordFree), Matrix.map_mul, hR₀, hR₀', Matrix.zero_mul,
    Matrix.mul_zero, add_zero] at ff' ff gg' gg
  set C := c.map chordFree
  set D := N.δ.map chordFree
  set D' := N'.δ.map chordFree
  set F := f.map chordFree
  set F' := f'.map chordFree
  set K := g.map chordFree
  set K' := g'.map chordFree
  obtain ⟨p, hp, hqp, hpq⟩ := exists_inverse_of_chordFree hq (L := K' * L * F') (by
    calc q.map chordFree * (K' * L * F') = F * C * (K * K') * L * F' := by
          simp only [hqdef, Matrix.map_mul, Matrix.mul_assoc]; rfl
      _ = F * C * L * F' + F * (C * D') * l'.map chordFree * L * F' +
          F * C * l'.map chordFree * ((D' * L) * F') := by
          rw [gg']; simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc]
          rw [Matrix.mul_assoc F C, cI]
      _ = F * (C * L) * F' := by
          rw [← dc, ← Matrix.mul_assoc F D, fd, hLc, Matrix.mul_assoc L D, df₀]
          simp [Matrix.mul_assoc]
      _ = F * F' := by
          rw [hh]
          simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, fd, fI, Matrix.zero_mul,
            add_zero]
          rw [Matrix.mul_assoc _ D, df₀, Matrix.mul_zero, add_zero]
      _ = _ := ff) (by
    calc K' * L * F' * q.map chordFree = K' * L * (F' * F) * C * K := by
          simp only [hqdef, Matrix.map_mul, Matrix.mul_assoc]; rfl
      _ = K' * (L * N.idMatrix.map chordFree * C) * K +
          K' * (L * D) * l.map chordFree * C * K + K' * L * l.map chordFree * (D * C * K) := by
          rw [ff']; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = K' * (L * C) * K := by
          rw [Matrix.mul_assoc L, Ic, ← hLc, ← Matrix.mul_assoc K' D', gd, dc,
            Matrix.mul_assoc C D', dg₀]
          simp [Matrix.mul_assoc]
      _ = K' * K := by
          rw [hk]
          simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, gd, gI, Matrix.zero_mul,
            add_zero]
          rw [Matrix.mul_assoc _ D', dg₀, Matrix.mul_zero, add_zero]
      _ = _ := gg)
  have dp : R'.δ * p = p * R.δ := calc
    R'.δ * p = p * (q * R'.δ) * p := by
      rw [← Matrix.mul_assoc p, hpq, idMatrix_mul isCompatible_δ]
    _ = p * R.δ * (q * p) := by rw [← dq]; simp only [Matrix.mul_assoc]
    _ = p * R.δ := by rw [hqp, Matrix.mul_assoc, mul_idMatrix isCompatible_δ]
  have hRR' : R.IsHomotopyEquivalent R' := by
    refine ⟨q, p, 0, 0, hq, hp, isCompatible_zero, isCompatible_zero, ?_, ?_, ?_, ?_⟩
    · rw [dq, add_self]
    · rw [dp, add_self]
    · simpa using hqp
    · simpa using hpq
  exact isHomotopyEquivalent_trans hNR
    (isHomotopyEquivalent_trans hRR' (isHomotopyEquivalent_symm hNR'))

end FloerTheory.BorderedUniqueness

end
