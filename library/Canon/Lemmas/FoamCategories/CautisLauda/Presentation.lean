/-
The diagrams and relations of the categorified quantum group of Cautis and Lauda.
-/
import Canon.KacMoody.KhovanovLaudaRelations

/-!
# The 2-category of diagrams of Cautis and Lauda

Cautis and Lauda attach to a Cartan datum and a choice of scalars `t i j` a 2-category of string
diagrams. Queffelec and Rose repeat the definition for `sl_m`, where the Cartan matrix has the
entries `2`, `-1` and `0`. This file writes out their generating diagrams and relations for any
abelian group `X` of weights with simple roots `α i` and simple coroots `h i` that pair to such a
matrix.

* `FoamCat.CautisLauda.Piece`: the generating diagrams: dots and crossings on upward and on downward
  strands, and four cups and caps.
* `FoamCat.CautisLauda.Rel`: the relations.
* `FoamCat.CautisLauda.Diagrams`: the strict 2-category that they present.

## Conventions

The letters `(1, i)` and `(-1, i)` are the 1-morphisms `E_i` and `F_i`. A diagram is read from the
bottom to the top: in a product the first factor is the lowest. Its rightmost region has the weight
`lam`, and the weight of a region changes by `α i` from the right of a strand `E_i` to the left.

## See more

* S. Cautis and A. D. Lauda, *Implicit structure in 2-representations of quantum groups*,
  pages 2 to 10.
* H. Queffelec and D. E. V. Rose, *The `sl_n` foam 2-category*, pages 33 to 42.
-/

universe u v w

open PresentedBicategory KacMoody

noncomputable section

namespace FoamCat.CautisLauda

/-- The generating diagrams, without the weight of the region on their right. -/
inductive Piece (I : Type u) : Type u
  /-- The dot on the upward strand `E_i`. -/
  | dotE (i : I)
  /-- The dot on the downward strand `F_i`. -/
  | dotF (i : I)
  /-- The crossing of upward strands, from `E_i E_j` to `E_j E_i`. -/
  | crossE (i j : I)
  /-- The crossing of downward strands, from `F_i F_j` to `F_j F_i`. -/
  | crossF (i j : I)
  /-- The cup from the identity to `F_i E_i`. -/
  | cupFE (i : I)
  /-- The cup from the identity to `E_i F_i`. -/
  | cupEF (i : I)
  /-- The cap from `F_i E_i` to the identity. -/
  | capFE (i : I)
  /-- The cap from `E_i F_i` to the identity. -/
  | capEF (i : I)

namespace Piece

variable {I : Type u}

/-- The word of strands at the bottom of a generating diagram. -/
def dom : Piece I → List (Letter I)
  | dotE i => [(1, i)]
  | dotF i => [(-1, i)]
  | crossE i j => [(1, i), (1, j)]
  | crossF i j => [(-1, i), (-1, j)]
  | cupFE _ => []
  | cupEF _ => []
  | capFE i => [(-1, i), (1, i)]
  | capEF i => [(1, i), (-1, i)]

/-- The word of strands at the top of a generating diagram. -/
def cod : Piece I → List (Letter I)
  | dotE i => [(1, i)]
  | dotF i => [(-1, i)]
  | crossE i j => [(1, j), (1, i)]
  | crossF i j => [(-1, j), (-1, i)]
  | cupFE i => [(-1, i), (1, i)]
  | cupEF i => [(1, i), (-1, i)]
  | capFE _ => []
  | capEF _ => []

end Piece

variable {I : Type u} {X : Type v} [AddCommGroup X]

/-- The simple roots `α i` and the simple coroots `h i` pair to a simply laced Cartan matrix: it is
symmetric, with the entries `2` on the diagonal and `0` or `-1` elsewhere. -/
structure IsSimplyLaced (α : I → X) (h : I → X →+ ℤ) : Prop where
  /-- The diagonal entries are `2`. -/
  two (i : I) : h i (α i) = 2
  /-- The matrix is symmetric. -/
  symm (i j : I) : h i (α j) = h j (α i)
  /-- The other entries are `0` or `-1`. -/
  eq_zero_or {i j : I} (hij : i ≠ j) : h i (α j) = 0 ∨ h i (α j) = -1

variable (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)

/-- The diagram that consists of the piece `p` with the strands `u` on its left and the strands `v`
on its right. -/
def layer (lam : X) (u : List (Letter I)) (p : Piece I) (v : List (Letter I)) :
    PreCell k (Letter I) (Piece I × X) :=
  FreeAlgebra.ι k (u, (p, wordAct (act α) v lam), v)

/-- The sideways crossing from `E_i F_j` to `F_j E_i`. -/
def crossEF (lam : X) (i j : I) : PreCell k (Letter I) (Piece I × X) :=
  layer k α lam [] (.cupFE j) [(1, i), (-1, j)] * layer k α lam [(-1, j)] (.crossE j i) [(-1, j)] *
    layer k α lam [(-1, j), (1, i)] (.capEF j) []

/-- The sideways crossing from `F_j E_i` to `E_i F_j`. -/
def crossFE (lam : X) (i j : I) : PreCell k (Letter I) (Piece I × X) :=
  layer k α lam [(-1, j), (1, i)] (.cupEF j) [] * layer k α lam [(-1, j)] (.crossE i j) [(-1, j)] *
    layer k α lam [] (.capFE j) [(1, i), (-1, j)]

/-- The clockwise bubble with `m` dots. -/
def cw (lam : X) (i : I) (m : ℕ) : PreCell k (Letter I) (Piece I × X) :=
  layer k α lam [] (.cupEF i) [] * layer k α lam [] (.dotE i) [(-1, i)] ^ m *
    layer k α lam [] (.capEF i) []

/-- The counterclockwise bubble with `m` dots. -/
def ccw (lam : X) (i : I) (m : ℕ) : PreCell k (Letter I) (Piece I × X) :=
  layer k α lam [] (.cupFE i) [] * layer k α lam [(-1, i)] (.dotE i) [] ^ m *
    layer k α lam [] (.capFE i) []

/-- The clockwise bubble with `λ_i - 1 + n` dots. If this number is negative, it is the fake bubble:
the coefficient of `t ^ n` in the inverse of the series of the counterclockwise bubbles. -/
def cwDeg (lam : X) (i : I) (n : ℕ) : PreCell k (Letter I) (Piece I × X) :=
  if 0 ≤ h i lam - 1 + n then cw k α lam i (h i lam - 1 + n).toNat
  else inverseCoeff (fun b => ccw k α lam i (-h i lam - 1 + b).toNat) n

/-- The counterclockwise bubble with `-λ_i - 1 + n` dots. If this number is negative, it is the fake
bubble: the coefficient of `t ^ n` in the inverse of the series of the clockwise bubbles. -/
def ccwDeg (lam : X) (i : I) (n : ℕ) : PreCell k (Letter I) (Piece I × X) :=
  if 0 ≤ -h i lam - 1 + n then ccw k α lam i (-h i lam - 1 + n).toNat
  else inverseCoeff (fun a => cw k α lam i (h i lam - 1 + a).toNat) n

/-- The curl on the right of a strand `E_i`. -/
def curlRight (lam : X) (i : I) : PreCell k (Letter I) (Piece I × X) :=
  layer k α lam [(1, i)] (.cupEF i) [] * layer k α lam [] (.crossE i i) [(-1, i)] *
    layer k α lam [(1, i)] (.capEF i) []

/-- The curl on the left of a strand `E_i`. -/
def curlLeft (lam : X) (i : I) : PreCell k (Letter I) (Piece I × X) :=
  layer k α lam [] (.cupFE i) [(1, i)] * layer k α lam [(-1, i)] (.crossE i i) [] *
    layer k α lam [] (.capFE i) [(1, i)]

/-- The relations of Cautis and Lauda for the scalars `t i j`, as equations between combinations of
diagrams from the word `x` to the word `y`. Here `a_ij = h i (α j)` is the Cartan matrix, with the
entries `2`, `-1` and `0`, and `λ_i = h i lam`. -/
inductive Rel (t : I → I → kˣ) (lam : X) : List (Letter I) → List (Letter I) →
    PreCell k (Letter I) (Piece I × X) → PreCell k (Letter I) (Piece I × X) → Prop
  /-- `F_i` is right adjoint to `E_i`: the zigzag on `E_i`. -/
  | zigzagE (i : I) : Rel t lam [(1, i)] [(1, i)]
      (layer k α lam [(1, i)] (.cupFE i) [] * layer k α lam [] (.capEF i) [(1, i)]) 1
  /-- `F_i` is right adjoint to `E_i`: the zigzag on `F_i`. -/
  | zigzagF (i : I) : Rel t lam [(-1, i)] [(-1, i)]
      (layer k α lam [] (.cupFE i) [(-1, i)] * layer k α lam [(-1, i)] (.capEF i) []) 1
  /-- `F_i` is left adjoint to `E_i`: the zigzag on `E_i`. -/
  | zagzigE (i : I) : Rel t lam [(1, i)] [(1, i)]
      (layer k α lam [] (.cupEF i) [(1, i)] * layer k α lam [(1, i)] (.capFE i) []) 1
  /-- `F_i` is left adjoint to `E_i`: the zigzag on `F_i`. -/
  | zagzigF (i : I) : Rel t lam [(-1, i)] [(-1, i)]
      (layer k α lam [(-1, i)] (.cupEF i) [] * layer k α lam [] (.capFE i) [(-1, i)]) 1
  /-- The dot on `F_i` is the dot on `E_i`, rotated in one direction … -/
  | dotF_left (i : I) : Rel t lam [(-1, i)] [(-1, i)] (layer k α lam [] (.dotF i) [])
      (layer k α lam [] (.cupFE i) [(-1, i)] * layer k α lam [(-1, i)] (.dotE i) [(-1, i)] *
        layer k α lam [(-1, i)] (.capEF i) [])
  /-- … and in the other. -/
  | dotF_right (i : I) : Rel t lam [(-1, i)] [(-1, i)] (layer k α lam [] (.dotF i) [])
      (layer k α lam [(-1, i)] (.cupEF i) [] * layer k α lam [(-1, i)] (.dotE i) [(-1, i)] *
        layer k α lam [] (.capFE i) [(-1, i)])
  /-- The crossing of `F_i F_j` is `t_ij⁻¹` times the crossing of `E_i E_j`, rotated in one
  direction … -/
  | crossF_left (i j : I) : Rel t lam [(-1, i), (-1, j)] [(-1, j), (-1, i)]
      (layer k α lam [] (.crossF i j) [])
      (((t i j)⁻¹ : kˣ) • (layer k α lam [] (.cupFE j) [(-1, i), (-1, j)] *
        layer k α lam [(-1, j)] (.cupFE i) [(1, j), (-1, i), (-1, j)] *
        layer k α lam [(-1, j), (-1, i)] (.crossE i j) [(-1, i), (-1, j)] *
        layer k α lam [(-1, j), (-1, i), (1, j)] (.capEF i) [(-1, j)] *
        layer k α lam [(-1, j), (-1, i)] (.capEF j) []))
  /-- … and `t_ji⁻¹` times this crossing, rotated in the other. -/
  | crossF_right (i j : I) : Rel t lam [(-1, i), (-1, j)] [(-1, j), (-1, i)]
      (layer k α lam [] (.crossF i j) [])
      (((t j i)⁻¹ : kˣ) • (layer k α lam [(-1, i), (-1, j)] (.cupEF i) [] *
        layer k α lam [(-1, i), (-1, j), (1, i)] (.cupEF j) [(-1, i)] *
        layer k α lam [(-1, i), (-1, j)] (.crossE i j) [(-1, j), (-1, i)] *
        layer k α lam [(-1, i)] (.capFE j) [(1, i), (-1, j), (-1, i)] *
        layer k α lam [] (.capFE i) [(-1, j), (-1, i)]))
  /-- A double crossing of strands of the same colour vanishes. -/
  | double_self (i : I) : Rel t lam [(1, i), (1, i)] [(1, i), (1, i)]
      (layer k α lam [] (.crossE i i) [] * layer k α lam [] (.crossE i i) []) 0
  /-- A dot that passes a crossing of strands of the same colour from the left to the right. -/
  | dot_cross_self (i : I) : Rel t lam [(1, i), (1, i)] [(1, i), (1, i)]
      (layer k α lam [] (.dotE i) [(1, i)] * layer k α lam [] (.crossE i i) [] -
        layer k α lam [] (.crossE i i) [] * layer k α lam [(1, i)] (.dotE i) []) 1
  /-- A dot that passes a crossing of strands of the same colour from the right to the left. -/
  | cross_dot_self (i : I) : Rel t lam [(1, i), (1, i)] [(1, i), (1, i)]
      (layer k α lam [] (.crossE i i) [] * layer k α lam [] (.dotE i) [(1, i)] -
        layer k α lam [(1, i)] (.dotE i) [] * layer k α lam [] (.crossE i i) []) 1
  /-- A double crossing of strands of colours `i ≠ j` with `a_ij = 0`. -/
  | double_far (i j : I) (hij : i ≠ j) (ha : h i (α j) = 0) :
      Rel t lam [(1, i), (1, j)] [(1, i), (1, j)]
        (layer k α lam [] (.crossE i j) [] * layer k α lam [] (.crossE j i) [])
        (algebraMap k _ (t i j))
  /-- A double crossing of strands of colours `i ≠ j` with `a_ij ≠ 0`. -/
  | double_near (i j : I) (hij : i ≠ j) (ha : h i (α j) ≠ 0) :
      Rel t lam [(1, i), (1, j)] [(1, i), (1, j)]
        (layer k α lam [] (.crossE i j) [] * layer k α lam [] (.crossE j i) [])
        (t i j • layer k α lam [] (.dotE i) [(1, j)] + t j i • layer k α lam [(1, i)] (.dotE j) [])
  /-- A dot slides through a crossing of strands of different colours from the left to the right. -/
  | dot_cross (i j : I) (hij : i ≠ j) : Rel t lam [(1, i), (1, j)] [(1, j), (1, i)]
      (layer k α lam [] (.dotE i) [(1, j)] * layer k α lam [] (.crossE i j) [])
      (layer k α lam [] (.crossE i j) [] * layer k α lam [(1, j)] (.dotE i) [])
  /-- A dot slides through a crossing of strands of different colours from the right to the left. -/
  | cross_dot (i j : I) (hij : i ≠ j) : Rel t lam [(1, i), (1, j)] [(1, j), (1, i)]
      (layer k α lam [(1, i)] (.dotE j) [] * layer k α lam [] (.crossE i j) [])
      (layer k α lam [] (.crossE i j) [] * layer k α lam [] (.dotE j) [(1, i)])
  /-- The two ways to cross three strands agree, unless `i = l` and `a_ij < 0` … -/
  | braid (i j l : I) (hij : ¬(i = l ∧ h i (α j) < 0)) :
      Rel t lam [(1, i), (1, j), (1, l)] [(1, l), (1, j), (1, i)]
        (layer k α lam [] (.crossE i j) [(1, l)] * layer k α lam [(1, j)] (.crossE i l) [] *
          layer k α lam [] (.crossE j l) [(1, i)])
        (layer k α lam [(1, i)] (.crossE j l) [] * layer k α lam [] (.crossE i l) [(1, j)] *
          layer k α lam [(1, l)] (.crossE i j) [])
  /-- … and then they differ by `t_ij`. -/
  | braid_near (i j : I) (hij : h i (α j) < 0) :
      Rel t lam [(1, i), (1, j), (1, i)] [(1, i), (1, j), (1, i)]
        (layer k α lam [] (.crossE i j) [(1, i)] * layer k α lam [(1, j)] (.crossE i i) [] *
            layer k α lam [] (.crossE j i) [(1, i)] -
          layer k α lam [(1, i)] (.crossE j i) [] * layer k α lam [] (.crossE i i) [(1, j)] *
            layer k α lam [(1, i)] (.crossE i j) [])
        (algebraMap k _ (t i j))
  /-- The mixed relation on `E_i F_j` with `i ≠ j`. -/
  | mixedEF (i j : I) (hij : i ≠ j) : Rel t lam [(1, i), (-1, j)] [(1, i), (-1, j)]
      (crossEF k α lam i j * crossFE k α lam i j) (algebraMap k _ (t j i))
  /-- The mixed relation on `F_i E_j` with `i ≠ j`. -/
  | mixedFE (i j : I) (hij : i ≠ j) : Rel t lam [(-1, i), (1, j)] [(-1, i), (1, j)]
      (crossFE k α lam j i * crossEF k α lam j i) (algebraMap k _ (t i j))
  /-- Clockwise bubbles of negative degree vanish … -/
  | cw_neg (i : I) (m : ℕ) (hm : m < h i lam - 1) : Rel t lam [] [] (cw k α lam i m) 0
  /-- … and those of degree zero are the identity. -/
  | cw_zero (i : I) (m : ℕ) (hm : m = h i lam - 1) : Rel t lam [] [] (cw k α lam i m) 1
  /-- Counterclockwise bubbles of negative degree vanish … -/
  | ccw_neg (i : I) (m : ℕ) (hm : m < -h i lam - 1) : Rel t lam [] [] (ccw k α lam i m) 0
  /-- … and those of degree zero are the identity. -/
  | ccw_zero (i : I) (m : ℕ) (hm : m = -h i lam - 1) : Rel t lam [] [] (ccw k α lam i m) 1
  /-- The curl on the right of a strand `E_i` vanishes for `λ_i > 0` … -/
  | curl_right_pos (i : I) (hi : 0 < h i lam) :
      Rel t lam [(1, i)] [(1, i)] (curlRight k α lam i) 0
  /-- … and is minus the identity for `λ_i = 0`. -/
  | curl_right_zero (i : I) (hi : h i lam = 0) :
      Rel t lam [(1, i)] [(1, i)] (curlRight k α lam i) (-1)
  /-- The curl on the left of a strand `E_i` vanishes for `μ_i < 0`, where `μ = λ + α i` is the
  weight of the region on the left of the strand … -/
  | curl_left_neg (i : I) (hi : h i (lam + α i) < 0) :
      Rel t lam [(1, i)] [(1, i)] (curlLeft k α lam i) 0
  /-- … and is the identity for `μ_i = 0`. -/
  | curl_left_zero (i : I) (hi : h i (lam + α i) = 0) :
      Rel t lam [(1, i)] [(1, i)] (curlLeft k α lam i) 1
  /-- The identity of `E_i F_i`. The sum is empty for `λ_i ≤ 0`. -/
  | idEF (i : I) : Rel t lam [(1, i), (-1, i)] [(1, i), (-1, i)] 1
      (-(crossEF k α lam i i * crossFE k α lam i i) +
        ∑ f ∈ dotSplits (h i lam - 1), ∑ g ∈ Finset.antidiagonal f.2,
          layer k α lam [] (.dotE i) [(-1, i)] ^ f.1 * layer k α lam [] (.capEF i) [] *
            ccwDeg k α h lam i g.1 * layer k α lam [] (.cupEF i) [] *
            layer k α lam [] (.dotE i) [(-1, i)] ^ g.2)
  /-- The identity of `F_i E_i`. The sum is empty for `λ_i ≥ 0`. -/
  | idFE (i : I) : Rel t lam [(-1, i), (1, i)] [(-1, i), (1, i)] 1
      (-(crossFE k α lam i i * crossEF k α lam i i) +
        ∑ f ∈ dotSplits (-h i lam - 1), ∑ g ∈ Finset.antidiagonal f.2,
          layer k α lam [(-1, i)] (.dotE i) [] ^ f.1 * layer k α lam [] (.capFE i) [] *
            cwDeg k α h lam i g.1 * layer k α lam [] (.cupFE i) [] *
            layer k α lam [(-1, i)] (.dotE i) [] ^ g.2)

/-- The 2-category of diagrams of Cautis and Lauda for the scalars `t i j`: the objects are the
weights, the 1-morphisms are the words in `E_i` and `F_i`, and the 2-morphisms are the combinations
of diagrams of every degree modulo the relations. -/
abbrev Diagrams (t : I → I → kˣ) : Type v :=
  PresentedBicategory k (act α) Prod.snd (fun g => g.1.dom) (fun g => g.1.cod) fun lam x y =>
    {ρ | ∃ m n, Rel k α h t lam x y m n ∧ ρ = m - n}

end FoamCat.CautisLauda
