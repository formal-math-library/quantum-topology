import Canon.Lemmas.LinkPoly.MortonCromwell.Model
import Canon.Lemmas.LinkPoly.MortonCromwell.Trace

/-!
# Checks of the change of basis by the kernel
-/

namespace LinkPoly.MortonCromwell

open Sparse

attribute [local instance] prime_oneHundredOne

/-- The table of columns is the `R`-matrix at `s = 2`. -/
theorem col_slR : Col (pairMatrix (slR (2 : ZMod 101) : Matrix (Fin 4 × Fin 4) _ _)) crossCol := by
  have h : ∀ a : (Fin 4 × Fin 4) × (Fin 4 × Fin 4),
      slR (2 : ZMod 101) a.1 a.2 = colMatrix 4 crossCol a.1 a.2 := by decide +kernel
  rw [show (slR (2 : ZMod 101) : Matrix (Fin 4 × Fin 4) _ _) = colMatrix 4 crossCol from
    Matrix.ext fun a b => h (a, b)]
  exact col_colMatrix 4 crossCol

/-- The table of columns is the inverse `R`-matrix at `s = 2`. -/
theorem col_slR' :
    Col (pairMatrix (slR' (2 : ZMod 101) : Matrix (Fin 4 × Fin 4) _ _)) crossInvCol := by
  have h : ∀ a : (Fin 4 × Fin 4) × (Fin 4 × Fin 4),
      slR' (2 : ZMod 101) a.1 a.2 = colMatrix 4 crossInvCol a.1 a.2 := by decide +kernel
  rw [show (slR' (2 : ZMod 101) : Matrix (Fin 4 × Fin 4) _ _) = colMatrix 4 crossInvCol from
    Matrix.ext fun a b => h (a, b)]
  exact col_colMatrix 4 crossInvCol

/-- The inverse change of basis is a left inverse. -/
theorem dual_basis_checked :
    checkCols 101 6 (fun j => app 101 64 dualCol (basisCol j)) (fun j => [(j, 1)]) 0 64 = true := by
  decide +kernel

/-- The change of basis preserves the weights. -/
theorem basis_weight_checked :
    checkCols 101 6 (fun j => (basisCol j).map fun e => (e.1, tripleWeight e.1 * e.2 % 101))
      (fun j => (basisCol j).map fun e => (e.1, colourWeight j * e.2 % 101)) 0 64 = true := by
  decide +kernel

/-- The inverse full twist is a scalar on each colour. -/
theorem twist_checked :
    checkCols 101 6 (fun j => wordCol 4 6 crossCol crossInvCol twistLetters (basisCol j))
      (fun j => (basisCol j).map fun e => (e.1, twistScalar j * e.2 % 101)) 0 64 = true := by
  decide +kernel

/-- The first generator carries the first copy of the hook to the second. -/
theorem gen_zero_checked :
    checkCols 101 6 (fun j =>
      wordCol (m := 3) 4 6 crossCol crossInvCol [((0 : Fin 2), true)] (basisCol j))
      (fun j => basisCol (20 + j)) 0 20 = true := by
  decide +kernel

/-- The first generator on the second copy of the hook. -/
theorem gen_zero_snd_checked :
    checkCols 101 6
      (fun j => wordCol (m := 3) 4 6 crossCol crossInvCol [((0 : Fin 2), true)] (basisCol (20 + j)))
      (fun j => basisCol j ++ (basisCol (20 + j)).map fun e => (e.1, 52 * e.2 % 101)) 0 20 =
        true := by
  decide +kernel

/-- The second generator on the first copy of the hook. -/
theorem gen_one_checked :
    checkCols 101 6 (fun j =>
      wordCol (m := 3) 4 6 crossCol crossInvCol [((1 : Fin 2), true)] (basisCol j))
      (fun j => (basisCol j).map fun e => (e.1, 50 * e.2 % 101)) 0 20 = true := by
  decide +kernel

/-- The second generator on the second copy of the hook. -/
theorem gen_one_snd_checked :
    checkCols 101 6
      (fun j => wordCol (m := 3) 4 6 crossCol crossInvCol [((1 : Fin 2), true)] (basisCol (20 + j)))
      (fun j => ((basisCol j).map fun e => (e.1, 97 * e.2 % 101)) ++
        (basisCol (20 + j)).map fun e => (e.1, 2 * e.2 % 101)) 0 20 = true := by
  decide +kernel

/-- A combination of the six words acts by the number of the colour. -/
theorem colourPoly_checked :
    checkCols 101 6 (fun j => colourPolyCol (basisCol j))
      (fun j => (basisCol j).map fun e => (e.1, colourIndex j * e.2 % 101)) 0 64 = true := by
  decide +kernel

end LinkPoly.MortonCromwell
