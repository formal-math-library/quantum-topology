import Canon.Lemmas.FoamCategories.Bending.SquareOperators

/-!
# The operators of bent squares preserve symmetry

The crossings, cups and caps of bent squares take symmetric polynomials to symmetric ones, so
that their images lie again in the images of the thick blocks.

## Main results

* `FoamCat.isSplitSymmetric_squareBack`, `FoamCat.isSplitSymmetric_squareCup`,
  `FoamCat.isBlockSymmetric_squareCounit`: the values are symmetric.
-/

open Polynomial

namespace FoamCat

variable {σ : Type*} [DecidableEq σ] {k : Type*} [CommRing k] {x y : ℕ → σ} {a b : ℕ}

/-- A polynomial with symmetric coefficients has a value at the first variable of the first
block that is symmetric in the other variables. -/
theorem IsSymmetricCoeff.isSplitSymmetric_eval (h : IsBlockPair x y a b) (ha : 0 < a)
    {P : (MvPolynomial σ k)[X]} (hP : IsSymmetricCoeff x y a b P) :
    IsSplitSymmetric x y a b (P.eval (MvPolynomial.X (x 0))) := by
  refine ⟨fun i h1 h2 => ?_, fun i hi => ?_⟩
  · rw [← eval₂_hom, ← eval_map, hP.left i h2, swapHom_X, Equiv.swap_apply_of_ne_of_ne]
    · exact fun e => (by omega : (0 : ℕ) ≠ i) (h.left 0 ha i (by omega) e)
    · exact fun e => (by omega : (0 : ℕ) ≠ i + 1) (h.left 0 ha (i + 1) h2 e)
  · rw [← eval₂_hom, ← eval_map, hP.right i hi, swapHom_X, Equiv.swap_apply_of_ne_of_ne
      (h.disjoint 0 ha i (by omega)) (h.disjoint 0 ha (i + 1) hi)]

/-- Residues of polynomials with symmetric coefficients are symmetric. -/
theorem IsSymmetricCoeff.isBlockSymmetric_res {F P : (MvPolynomial σ k)[X]}
    (hF : IsSymmetricCoeff x y a b F) (hm : F.Monic) (hP : IsSymmetricCoeff x y a b P) :
    IsBlockSymmetric x y a b (res F P) :=
  ⟨fun i hi => by rw [map_res _ hm, hF.left i hi, hP.left i hi],
    fun i hi => by rw [map_res _ hm, hF.right i hi, hP.right i hi]⟩

/-- A sign keeps split symmetry. -/
theorem IsSplitSymmetric.sign_mul {f : MvPolynomial σ k} (hf : IsSplitSymmetric x y a b f)
    (m : ℕ) : IsSplitSymmetric x y a b ((-1) ^ m * f) :=
  ⟨fun i h1 h2 => by rw [map_mul, hf.left i h1 h2, map_pow, map_neg, map_one],
    fun i hi => by rw [map_mul, hf.right i hi, map_pow, map_neg, map_one]⟩

/-- A sign keeps block symmetry. -/
theorem IsBlockSymmetric.sign_mul {f : MvPolynomial σ k} (hf : IsBlockSymmetric x y a b f)
    (m : ℕ) : IsBlockSymmetric x y a b ((-1) ^ m * f) :=
  ⟨fun i hi => by rw [map_mul, hf.left i hi, map_pow, map_neg, map_one],
    fun i hi => by rw [map_mul, hf.right i hi, map_pow, map_neg, map_one]⟩

variable [Nontrivial k] (h : IsBlockPair x y a b)

include h

/-- The values of the reverse crossing are split symmetric. -/
theorem isSplitSymmetric_squareBack (ha : 0 < a) (hb : 0 < b) {g : MvPolynomial σ k}
    (hg : IsSplitSymmetric y x b a g) : IsSplitSymmetric x y a b (squareBack x y a b g) := by
  obtain ⟨P, hP, rfl⟩ := exists_eval_eq y x b a hb h.symm g hg.left hg.right
  rw [squareBack_eval h hP.symm ha hb]
  exact ((IsSymmetricCoeff.transfer (.blockPoly_right h) (.blockPoly_left h) hP.symm
    (monic_blockPoly y b) (monic_blockPoly x a)).isSplitSymmetric_eval h ha).sign_mul _

omit [Nontrivial k] in
/-- The values of the dual cups are split symmetric. -/
theorem isSplitSymmetric_squareCup (ha : 0 < a) (n : ℕ) {c : MvPolynomial σ k}
    (hc : IsBlockSymmetric x y a b c) : IsSplitSymmetric x y a b (squareCup x y a b n c) := by
  rw [squareCup, show (kernel (blockPoly x a /ₘ blockPoly y b) n).eval (MvPolynomial.X (x 0)) * c =
    (kernel (blockPoly x a /ₘ blockPoly y b) n * Polynomial.C c).eval (MvPolynomial.X (x 0)) by
      rw [eval_mul, eval_C]]
  exact ((((IsSymmetricCoeff.blockPoly_left h).divByMonic (.blockPoly_right h)
    (monic_blockPoly y b)).kernel n).mul (.C hc.left hc.right)).isSplitSymmetric_eval h ha

/-- The values of the dual caps are symmetric in both blocks. -/
theorem isBlockSymmetric_squareCounit (hb : 0 < b) (n : ℕ) {g : MvPolynomial σ k}
    (hg : IsSplitSymmetric y x b a g) :
    IsBlockSymmetric x y a b (squareCounit x y a b n g) := by
  obtain ⟨P, hP, rfl⟩ := exists_eval_eq y x b a hb h.symm g hg.left hg.right
  rw [squareCounit_eval h hP.symm hb]
  exact ((IsSymmetricCoeff.blockPoly_right h).isBlockSymmetric_res (monic_blockPoly y b)
    (hP.symm.mul ((IsSymmetricCoeff.blockPoly_left h).mul (((IsSymmetricCoeff.blockPoly_right
      h).divByMonic (.blockPoly_left h) (monic_blockPoly x a)).kernel n)))).sign_mul _

end FoamCat
