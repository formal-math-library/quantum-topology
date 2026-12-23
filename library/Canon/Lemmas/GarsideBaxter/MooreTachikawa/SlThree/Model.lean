/-
The algebra of functions on the trinion of SL₃.
-/
import Canon.Lemmas.InvariantTheory.MatrixInvariants
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.DeriveFintype

/-!
# The trinion of `SL₃`: coordinates and functions

The space `𝔰𝔩₃³ ⊕ ℂ³ ⊗ ℂ³ ⊗ ℂ³ ⊕` its dual carries the bracket of the Lie algebra `E₆`.  Its
plane of the points with diagonal moments `(s, s, s)` and tensors `∑ m, (s (m+1) - s m) • e_m³`,
`∑ m, (s m - s (m+2)) • e_m*³` is swept by `SL₃³` onto a dense subset of the closure of the
smallest nilpotent orbit, and the functions on the trinion are the polynomials restricted to
these points.  An identity between coordinates is thus checked on the plane and its translates.

## Main definitions

* `GarsideBaxter.MooreTachikawa.SlThree.Var`: the coordinates.
* `GarsideBaxter.MooreTachikawa.SlThree.bracketTable`: their brackets.
* `GarsideBaxter.MooreTachikawa.SlThree.orbitPoint g s`: the translate by `g` of the point `s`.
* `GarsideBaxter.MooreTachikawa.SlThree.PantsFunctions`: the functions on the trinion.

## Main results

* `GarsideBaxter.MooreTachikawa.SlThree.eq_zero_of_orbitEval`: the evaluations are injective.
-/

noncomputable section

open MvPolynomial Function Matrix

namespace GarsideBaxter.MooreTachikawa.SlThree

/-- The linear coordinates: the entries of the three moments, of a tensor and of a cotensor. -/
inductive Var
  /-- The entry `(i, j)` of the moment of the leg `l`. -/
  | moment (l i j : Fin 3)
  /-- An entry of the tensor. -/
  | tensor (u : Fin 3 → Fin 3)
  /-- An entry of the cotensor. -/
  | cotensor (u : Fin 3 → Fin 3)
  deriving DecidableEq, Fintype

/-- The polynomials in the coordinates. -/
abbrev VarPolynomial :=
  MvPolynomial Var ℂ

/-- The traceless part of the entry of a moment. -/
def momentEntry (l i j : Fin 3) : VarPolynomial :=
  X (.moment l i j) - (if i = j then 3⁻¹ else 0 : ℂ) • ∑ k, X (.moment l k k)

/-- The product over the legs of the signs of the triples of indices. -/
def legSign (u v w : Fin 3 → Fin 3) : ℂ :=
  ∏ l, InvariantTheory.levi ℂ ![u l, v l, w l]

/-- The brackets of the coordinates: a moment acts on its leg with sign `{μ ξ, x} = -ξ x`, two
tensors give a cotensor by the three determinants and a tensor and a cotensor give the moments. -/
def bracketTable : Var → Var → VarPolynomial
  | .moment l i j, .moment l' u v =>
      if l = l' then
        (if i = v then X (.moment l u j) else 0) - (if u = j then X (.moment l i v) else 0)
      else 0
  | .moment l i j, .tensor u =>
      (if i = j then (3⁻¹ : ℂ) • X (.tensor u) else 0) -
        if u l = j then X (.tensor (update u l i)) else 0
  | .moment l i j, .cotensor u =>
      (if u l = i then X (.cotensor (update u l j)) else 0) -
        if i = j then (3⁻¹ : ℂ) • X (.cotensor u) else 0
  | .tensor u, .moment l i j =>
      (if u l = j then X (.tensor (update u l i)) else 0) -
        if i = j then (3⁻¹ : ℂ) • X (.tensor u) else 0
  | .cotensor u, .moment l i j =>
      (if i = j then (3⁻¹ : ℂ) • X (.cotensor u) else 0) -
        if u l = i then X (.cotensor (update u l j)) else 0
  | .tensor u, .tensor v => -∑ w, legSign u v w • X (.cotensor w)
  | .cotensor u, .cotensor v => ∑ w, legSign u v w • X (.tensor w)
  | .tensor u, .cotensor v =>
      -∑ l, if update u l 0 = update v l 0 then momentEntry l (u l) (v l) else 0
  | .cotensor v, .tensor u =>
      ∑ l, if update u l 0 = update v l 0 then momentEntry l (u l) (v l) else 0

/-- The translate by `g` of the point of the plane with eigenvalues `s`. -/
def orbitPoint (g : Fin 3 → SpecialLinearGroup (Fin 3) ℂ) (s : Fin 3 → ℂ) : Var → ℂ
  | .moment l i j => ∑ m, (g l).1 i m * s m * (g l)⁻¹.1 m j
  | .tensor u => ∑ m, (s (m + 1) - s m) * ∏ l, (g l).1 (u l) m
  | .cotensor u => ∑ m, (s m - s (m + 2)) * ∏ l, (g l)⁻¹.1 m (u l)

/-- A moment coordinate of a translate of the plane, as a product of matrices. -/
theorem orbitPoint_moment (g : Fin 3 → SpecialLinearGroup (Fin 3) ℂ) (s : Fin 3 → ℂ)
    (l i j : Fin 3) : orbitPoint g s (.moment l i j) =
      ((g l).1 * diagonal s * (g l).1.adjugate) i j := by
  simp [orbitPoint, SpecialLinearGroup.coe_inv, Matrix.mul_apply, diagonal, mul_assoc]

/-- The polynomials that vanish on the translates of the plane. -/
def pantsIdeal : Ideal VarPolynomial :=
  ⨅ (g : Fin 3 → SpecialLinearGroup (Fin 3) ℂ) (s : Fin 3 → ℂ) (_ : ∑ m, s m = 0),
    RingHom.ker (aeval (orbitPoint g s) : VarPolynomial →ₐ[ℂ] ℂ)

/-- Membership in the ideal. -/
theorem mem_pantsIdeal {f : VarPolynomial} :
    f ∈ pantsIdeal ↔ ∀ g s, ∑ m, s m = 0 → aeval (orbitPoint g s) f = 0 := by
  simp [pantsIdeal]

/-- The functions on the trinion. -/
abbrev PantsFunctions :=
  VarPolynomial ⧸ pantsIdeal

/-- A coordinate as a function on the trinion. -/
def coord (x : Var) : PantsFunctions :=
  Ideal.Quotient.mk pantsIdeal (X x)

/-- The evaluation of a function at a translate of a point of the plane. -/
def orbitEval (g : Fin 3 → SpecialLinearGroup (Fin 3) ℂ) (s : Fin 3 → ℂ) (hs : ∑ m, s m = 0) :
    PantsFunctions →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ pantsIdeal (aeval (orbitPoint g s)) fun _ hf ↦ mem_pantsIdeal.1 hf g s hs

/-- The evaluation of a coordinate. -/
@[simp]
theorem orbitEval_coord (g : Fin 3 → SpecialLinearGroup (Fin 3) ℂ) (s : Fin 3 → ℂ)
    (hs : ∑ m, s m = 0) (x : Var) : orbitEval g s hs (coord x) = orbitPoint g s x :=
  aeval_X _ x

/-- A function that vanishes at all these points is zero. -/
theorem eq_zero_of_orbitEval {f : PantsFunctions} (h : ∀ g s hs, orbitEval g s hs f = 0) :
    f = 0 := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective f
  exact Ideal.Quotient.eq_zero_iff_mem.2 (mem_pantsIdeal.2 h)

/-- The functions on the trinion are reduced. -/
theorem isReduced_pantsFunctions : IsReduced PantsFunctions :=
  ⟨fun f ⟨n, hn⟩ ↦ eq_zero_of_orbitEval fun _ _ _ ↦
    eq_zero_of_pow_eq_zero ((map_pow _ f n).symm.trans ((congrArg _ hn).trans (map_zero _)))⟩

/-- The functions on the trinion are generated by the coordinates. -/
theorem adjoin_range_coord : Algebra.adjoin ℂ (Set.range coord) = ⊤ := by
  rw [show coord = Ideal.Quotient.mkₐ ℂ pantsIdeal ∘ X from rfl, Set.range_comp,
    ← AlgHom.map_adjoin, MvPolynomial.adjoin_range_X, Algebra.map_top,
    (AlgHom.range_eq_top _).2 Ideal.Quotient.mk_surjective]

/-- The functions on the trinion are of finite type. -/
theorem finiteType_pantsFunctions : Algebra.FiniteType ℂ PantsFunctions :=
  Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ pantsIdeal) Ideal.Quotient.mk_surjective

end GarsideBaxter.MooreTachikawa.SlThree
