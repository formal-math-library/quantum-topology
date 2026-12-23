/-
A criterion for endomorphisms of integral lattices of colour vectors.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.IntegralSplitting
import Canon.Lemmas.LinkPoly.FoamEvaluation.IntegralSplittingAlgebra
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamDegree
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamComposite
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# The criterion for endomorphisms of lattices

A matrix between colourings pairs in degree `d` when row times matrix times column is an integral
symmetric polynomial of the sum of the degrees.  The colour matrix of a slab foam does so.  For
such an endomorphism of a web with an integral splitting no sign of a weight has to be known: in
negative degree it is nilpotent, so all its eigenvalues vanish, and in degree zero its
characteristic polynomial has integers as coefficients, so its eigenvalues in the rational
functions are integers.

* `GlFoam.colourBlock`: the part of a matrix between colourings.
* `GlFoam.PairsInDegree`: pairing in a degree, with `GlFoam.SlabFoam.pairsInDegree_colourBlock`.
* `GlFoam.PairsInDegree.eigenvalue_eq_zero`, `GlFoam.PairsInDegree.exists_int_eigenvalue`: the
  criterion.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

open FoamBetween

variable {N : ℕ} {Γ Γ' Γ'' : PlaneWeb}

/-- The part of a matrix between the colourings of two webs. -/
def colourBlock (M : Matrix (Fin Γ.numEdges → Finset (Fin N)) (Fin Γ'.numEdges → Finset (Fin N))
    (FractionRing (MvPolynomial (Fin N) ℤ))) :
    Matrix {γ // γ ∈ Γ.colourings N} {γ // γ ∈ Γ'.colourings N}
      (FractionRing (MvPolynomial (Fin N) ℤ)) :=
  M.submatrix Subtype.val Subtype.val

section Block

variable {M : Matrix (Fin Γ.numEdges → Finset (Fin N)) (Fin Γ'.numEdges → Finset (Fin N))
  (FractionRing (MvPolynomial (Fin N) ℤ))}

/-- The block of a product, when the first matrix leads from colourings to colourings only. -/
theorem colourBlock_mul (hM : ∀ γ γ', Γ.IsColouring γ → ¬ Γ'.IsColouring γ' → M γ γ' = 0)
    (M' : Matrix (Fin Γ'.numEdges → Finset (Fin N)) (Fin Γ''.numEdges → Finset (Fin N))
      (FractionRing (MvPolynomial (Fin N) ℤ))) :
    colourBlock (M * M') = colourBlock M * colourBlock M' := by
  classical
  ext γ γ''
  simp only [colourBlock, Matrix.submatrix_apply, Matrix.mul_apply]
  exact sum_labelling_eq_sum_colourings (N := N) (fun γ' => M γ.1 γ' * M' γ' γ''.1) fun γ' h => by
    rw [hM _ _ (Finset.mem_filter.1 γ.2).2 h, zero_mul]

/-- On vectors that vanish off the colourings only the block of a matrix counts. -/
theorem vecMul_eq_of_colourBlock_eq
    {M' : Matrix (Fin Γ.numEdges → Finset (Fin N)) (Fin Γ'.numEdges → Finset (Fin N))
      (FractionRing (MvPolynomial (Fin N) ℤ))}
    (hM : ∀ γ γ', Γ.IsColouring γ → ¬ Γ'.IsColouring γ' → M γ γ' = 0)
    (hM' : ∀ γ γ', Γ.IsColouring γ → ¬ Γ'.IsColouring γ' → M' γ γ' = 0)
    (e : colourBlock M = colourBlock M') {x : ColourFunction N Γ}
    (hx : ∀ γ, ¬ Γ.IsColouring γ → x γ = 0) : Matrix.vecMul x M = Matrix.vecMul x M' := by
  classical
  funext γ'
  refine Finset.sum_congr rfl fun γ _ => ?_
  beta_reduce
  by_cases hγ : Γ.IsColouring γ
  · by_cases hγ' : Γ'.IsColouring γ'
    · exact congrArg (x γ * ·) (congrFun (congrFun e
        ⟨γ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hγ⟩⟩)
        ⟨γ', Finset.mem_filter.2 ⟨Finset.mem_univ _, hγ'⟩⟩)
    · rw [hM γ γ' hγ hγ', hM' γ γ' hγ hγ']
  · rw [hx γ hγ, zero_mul, zero_mul]

end Block

/-- Row times matrix times column is an integral symmetric polynomial of the sum of the degrees of
the row and the column and `d`. -/
def PairsInDegree (M : Matrix {γ // γ ∈ Γ.colourings N} {γ // γ ∈ Γ'.colourings N}
    (FractionRing (MvPolynomial (Fin N) ℤ))) (d : ℤ) : Prop :=
  ∀ a b : ℤ, ∀ x ∈ rowPart N Γ a, ∀ y ∈ columnPart N Γ' b,
    ∃ r : SymPoly N ℤ, IsSymDegree r (a + d + b) ∧
      algebraMap (SymPoly N ℤ) (FractionRing (MvPolynomial (Fin N) ℤ)) r = Matrix.vecMul x M ⬝ᵥ y

/-- The block of a matrix pairs in a degree when the colour vectors and covectors do. -/
theorem pairsInDegree_colourBlock
    {M : Matrix (Fin Γ.numEdges → Finset (Fin N)) (Fin Γ'.numEdges → Finset (Fin N))
      (FractionRing (MvPolynomial (Fin N) ℤ))} {d : ℤ}
    (hM : ∀ (F : FoamBetween PlaneWeb.empty Γ) (G : FoamBetween Γ' PlaneWeb.empty),
      F.toDecoratedFoam.IsHomogeneous → G.toDecoratedFoam.IsHomogeneous →
      ∃ p : SymPoly N ℤ, algebraMap (SymPoly N ℤ) (FractionRing (MvPolynomial (Fin N) ℤ)) p =
        Matrix.vecMul (colourVector N F) M ⬝ᵥ colourCovector N G ∧
        IsSymDegree p (F.toDecoratedFoam.degree N + d + G.toDecoratedFoam.degree N)) :
    PairsInDegree (colourBlock M) d := by
  intro a b x hx y hy
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, n, F, hp, hF, rfl, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨q, m, G, hq, hG, rfl, rfl⟩ := hy
      obtain ⟨r, hr, hrd⟩ := hM F G hF hG
      refine ⟨p * (q * r), ?_, ?_⟩
      · convert (IsSymDegree.of_isHomogeneous hp).mul
          ((IsSymDegree.of_isHomogeneous hq).mul hrd) using 1
        ring
      · rw [map_mul, map_mul, hr]
        simp only [colourBlock, Matrix.vecMul, dotProduct, Matrix.submatrix_apply]
        rw [sum_labelling_eq_sum_colourings (N := N) (fun γ' => (∑ γ, colourVector N F γ *
          M γ γ') * colourCovector N G γ') fun γ' h => by
            rw [colourCovector_eq_zero G fun h' => h h'.isColouring, mul_zero],
          Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ' _ => ?_
        rw [sum_labelling_eq_sum_colourings (N := N) (fun γ => colourVector N F γ *
          M γ γ'.1) fun γ h => by
            rw [colourVector_eq_zero F fun h' => h h'.isColouring, zero_mul]]
        simp only [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun γ _ => by ring
    | zero => exact ⟨0, IsSymDegree.zero _, by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨r, hr, er⟩ := hu
      obtain ⟨r', hr', er'⟩ := hv
      exact ⟨r + r', hr.add hr', by rw [map_add, er, er', dotProduct_add]⟩
    | smul c u _ hu =>
      obtain ⟨r, hr, er⟩ := hu
      refine ⟨c • r, fun s hs => hr s (MvPolynomial.support_smul (a := c) (by simpa using hs)), ?_⟩
      rw [map_zsmul, er]
      simp [dotProduct, zsmul_eq_mul, Finset.mul_sum, mul_left_comm]
  | zero => exact ⟨0, IsSymDegree.zero _, by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨r, hr, er⟩ := hu
    obtain ⟨r', hr', er'⟩ := hv
    exact ⟨r + r', hr.add hr', by rw [map_add, er, er', Matrix.add_vecMul, add_dotProduct]⟩
  | smul c u _ hu =>
    obtain ⟨r, hr, er⟩ := hu
    refine ⟨c • r, fun s hs => hr s (MvPolynomial.support_smul (a := c) (by simpa using hs)), ?_⟩
    rw [map_zsmul, er]
    simp [Matrix.vecMul, dotProduct, zsmul_eq_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]

/-- The block of the colour matrix of a slab foam pairs in the degree of the foam. -/
theorem SlabFoam.pairsInDegree_colourBlock {W : SlabFoam Γ Γ'} {d : ℤ}
    (hW : SlabFoam.HasWeightDegree N W d)
    (hΓ : ∀ γ : Fin Γ.numEdges → Finset (Fin N), Γ.IsColouring γ → FoamBetween.IsFillable γ)
    (hΓ' : ∀ γ : Fin Γ'.numEdges → Finset (Fin N), Γ'.IsColouring γ → FoamBetween.IsFillable γ) :
    PairsInDegree (colourBlock (SlabFoam.colourMatrix N W)) d :=
  GlFoam.pairsInDegree_colourBlock fun F G hF hG =>
    SlabFoam.exists_isSymDegree hW F G hF hG hΓ hΓ'

/-- A symmetric polynomial of negative degree is zero. -/
theorem IsSymDegree.eq_zero_of_neg {k : Type} [CommRing k] {q : SymPoly N k} {e : ℤ}
    (h : IsSymDegree q e) (he : e < 0) : q = 0 := by
  rcases h.eq_zero_or_isHomogeneous with h' | ⟨m, hm, -⟩
  · exact h'
  · omega

/-- A polynomial over the integers that is integral over them is a constant. -/
theorem exists_eq_C_of_isIntegral {σ : Type*} {p : MvPolynomial σ ℤ} (hp : IsIntegral ℤ p) :
    ∃ z : ℤ, p = MvPolynomial.C z := by
  obtain ⟨q, hq, hqp⟩ := hp
  refine ⟨_, MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 ?_⟩
  by_contra h0
  have hne : p ≠ 0 := fun h => h0 (by rw [h, MvPolynomial.totalDegree_zero])
  have hpow : ∀ n : ℕ, (p ^ n).totalDegree = n * p.totalDegree := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, MvPolynomial.totalDegree_mul_of_isDomain (pow_ne_zero n hne) hne, ih]
      ring
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hq.coeff_natDegree, map_one,
    one_mul] at hqp
  rcases Nat.eq_zero_or_pos q.natDegree with hn | hn
  · simp [hn] at hqp
  have h := hpow q.natDegree
  rw [eq_neg_of_add_eq_zero_right hqp, MvPolynomial.totalDegree_neg] at h
  have hle : (∑ i ∈ Finset.range q.natDegree,
      algebraMap ℤ (MvPolynomial σ ℤ) (q.coeff i) * p ^ i).totalDegree ≤
      (q.natDegree - 1) * p.totalDegree := by
    refine MvPolynomial.totalDegree_finsetSum_le fun i hi => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add, hpow]
    exact Nat.mul_le_mul_right _ (by have := Finset.mem_range.1 hi; omega)
  rw [h] at hle
  have := Nat.le_of_mul_le_mul_right hle (Nat.pos_of_ne_zero h0)
  omega

/-- An eigenvalue that is a root of a monic polynomial with integers as coefficients is an
integer. -/
theorem exists_int_eq_of_eval_eq_zero {q : Polynomial (FractionRing (MvPolynomial (Fin N) ℤ))}
    (hq : q.Monic)
    (hz : ∀ i, ∃ z : ℤ, q.coeff i = z) {s : FractionRing (MvPolynomial (Fin N) ℤ)}
    (hs : q.eval s = 0) : ∃ z : ℤ, s = z := by
  have hl : q ∈ Polynomial.lifts (algebraMap ℤ (FractionRing (MvPolynomial (Fin N) ℤ))) :=
    (Polynomial.lifts_iff_coeff_lifts q).2 fun i => by
      obtain ⟨z, hz⟩ := hz i
      exact ⟨z, by rw [hz]; simp⟩
  obtain ⟨q₀, hq₀, -, hm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hq
  have hsi : IsIntegral ℤ s := ⟨q₀, hm, by rw [← Polynomial.eval_map, hq₀, hs]⟩
  obtain ⟨p, hp⟩ := IsIntegrallyClosed.isIntegral_iff.1
    (hsi.tower_top (A := MvPolynomial (Fin N) ℤ))
  have hpi : IsIntegral ℤ p := by
    rw [← hp] at hsi
    exact (isIntegral_algebraMap_iff
      (IsFractionRing.injective (MvPolynomial (Fin N) ℤ)
        (FractionRing (MvPolynomial (Fin N) ℤ)))).1 hsi
  obtain ⟨z, rfl⟩ := exists_eq_C_of_isIntegral hpi
  exact ⟨z, by rw [← hp, eq_intCast MvPolynomial.C z, map_intCast]⟩

namespace PairsInDegree

variable {M : Matrix {γ // γ ∈ Γ.colourings N} {γ // γ ∈ Γ.colourings N}
  (FractionRing (MvPolynomial (Fin N) ℤ))} {d : ℤ}

/-- An endomorphism of negative degree of a web with a splitting is nilpotent. -/
theorem isNilpotent (hM : PairsInDegree M d) (h : HasIntegralSplitting N Γ) (hd : d < 0) :
    IsNilpotent M := by
  classical
  obtain ⟨n, w, C, X, hC, hX, hCX⟩ := h
  choose P hP hPe using fun a b => hM _ _ _ (hX a) _ (hC b)
  have hXMC : X * M * C =
      (Matrix.of P).map (algebraMap (SymPoly N ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))) :=
    Matrix.ext fun a b => (hPe a b).symm
  have hpow : ∀ k : ℕ, M ^ k = C *
      ((Matrix.of P) ^ k).map (algebraMap (SymPoly N ℤ)
        (FractionRing (MvPolynomial (Fin N) ℤ))) * X := by
    intro k
    induction k with
    | zero => rw [pow_zero, pow_zero, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one,
        hCX]
    | succ k ih =>
      rw [pow_succ (Matrix.of P), Matrix.map_mul, ← hXMC, pow_succ, ih]
      simp only [Matrix.mul_assoc, hCX, Matrix.mul_one]
  have hdeg : ∀ (k : ℕ) a b, IsSymDegree (((Matrix.of P) ^ k) a b) (w a - w b + k * d) := by
    intro k
    induction k with
    | zero =>
      intro a b
      rw [pow_zero, Matrix.one_apply]
      split_ifs with hab
      · subst hab
        simpa using IsSymDegree.one
      · exact IsSymDegree.zero _
    | succ k ih =>
      intro a b
      rw [pow_succ, Matrix.mul_apply]
      refine IsSymDegree.sum _ _ fun c _ => ?_
      rw [show w a - w b + ((k + 1 : ℕ) : ℤ) * d = w a - w c + k * d + (w c + d + -w b) by
        push_cast; ring]
      exact (ih a c).mul (hP c b)
  refine ⟨∑ a, (w a).natAbs + ∑ a, (w a).natAbs + 1, ?_⟩
  rw [hpow, show (Matrix.of P) ^ _ = 0 from Matrix.ext fun a b =>
    (hdeg _ a b).eq_zero_of_neg ?_, Matrix.map_zero _ (map_zero _), Matrix.mul_zero,
    Matrix.zero_mul]
  have ha := Finset.single_le_sum (fun x _ => Nat.zero_le (w x).natAbs) (Finset.mem_univ a)
  have hb := Finset.single_le_sum (fun x _ => Nat.zero_le (w x).natAbs) (Finset.mem_univ b)
  generalize ∑ x, (w x).natAbs = T at ha hb ⊢
  have h := mul_le_mul_of_nonneg_left (show d ≤ -1 by omega) (show (0 : ℤ) ≤ T + T + 1 by omega)
  push_cast
  omega

/-- In negative degree every eigenvalue is zero. -/
theorem eigenvalue_eq_zero (hM : PairsInDegree M d) (h : HasIntegralSplitting N Γ) (hd : d < 0)
    {s : FractionRing (MvPolynomial (Fin N) ℤ)}
    {v : {γ // γ ∈ Γ.colourings N} → FractionRing (MvPolynomial (Fin N) ℤ)} (hv : v ≠ 0)
    (hs : Matrix.vecMul v M = s • v) : s = 0 := by
  classical
  obtain ⟨k, hk⟩ := hM.isNilpotent h hd
  have hpow : ∀ n : ℕ, Matrix.vecMul v (M ^ n) = s ^ n • v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← Matrix.vecMul_vecMul, ih, Matrix.smul_vecMul, hs, smul_smul, pow_succ]
  have e := hpow k
  rw [hk, Matrix.vecMul_zero, eq_comm, smul_eq_zero] at e
  exact eq_zero_of_pow_eq_zero (e.resolve_right hv)

/-- **The criterion.**  In degree zero every eigenvalue in the rational functions is an
integer. -/
theorem exists_int_eigenvalue (hM : PairsInDegree M 0) (h : HasIntegralSplitting N Γ)
    {s : FractionRing (MvPolynomial (Fin N) ℤ)}
    {v : {γ // γ ∈ Γ.colourings N} → FractionRing (MvPolynomial (Fin N) ℤ)} (hv : v ≠ 0)
    (hs : Matrix.vecMul v M = s • v) : ∃ z : ℤ, s = z := by
  classical
  obtain ⟨n, w, C, X, hC, hX, hCX⟩ := h
  choose P hP hPe using fun a b => hM _ _ _ (hX a) _ (hC b)
  have hP' : ∀ a b, IsSymDegree (Matrix.of P a b) (w a - w b) := fun a b => by
    rw [show w a - w b = w a + 0 + -w b by ring]
    exact hP a b
  have hXMC : X * M * C =
      (Matrix.of P).map (algebraMap (SymPoly N ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))) :=
    Matrix.ext fun a b => (hPe a b).symm
  refine exists_int_eq_of_eval_eq_zero M.charpoly_monic (fun i => ?_) ?_
  · have h := exists_int_charpoly_coeff C (X * M) (Matrix.of P) w hP' hXMC i
    rwa [← Matrix.mul_assoc, hCX, Matrix.one_mul] at h
  · rw [Matrix.eval_charpoly, ← Matrix.exists_vecMul_eq_zero_iff]
    refine ⟨v, hv, ?_⟩
    rw [Matrix.vecMul_sub, hs, Matrix.scalar_apply, sub_eq_zero]
    funext γ
    simp [Matrix.vecMul_diagonal, mul_comm]

/-- A diagonal endomorphism of negative degree is zero. -/
theorem diagonal_eq_zero [DecidableEq {γ // γ ∈ Γ.colourings N}]
    {e : {γ // γ ∈ Γ.colourings N} → FractionRing (MvPolynomial (Fin N) ℤ)}
    (hM : PairsInDegree (Matrix.diagonal e) d)
    (h : HasIntegralSplitting N Γ) (hd : d < 0) : e = 0 :=
  funext fun γ => hM.eigenvalue_eq_zero h hd (v := Pi.single γ 1)
    (fun h' => one_ne_zero (α := FractionRing (MvPolynomial (Fin N) ℤ))
      (by simpa using congrFun h' γ))
    (funext fun γ' => by
      by_cases hγ : γ' = γ <;> simp [Matrix.vecMul_diagonal, hγ, mul_comm])

/-- The entries of a diagonal endomorphism of degree zero are integers. -/
theorem exists_int_diagonal [DecidableEq {γ // γ ∈ Γ.colourings N}]
    {e : {γ // γ ∈ Γ.colourings N} → FractionRing (MvPolynomial (Fin N) ℤ)}
    (hM : PairsInDegree (Matrix.diagonal e) 0)
    (h : HasIntegralSplitting N Γ) (γ : {γ // γ ∈ Γ.colourings N}) : ∃ z : ℤ, e γ = z :=
  hM.exists_int_eigenvalue h (v := Pi.single γ 1)
    (fun h' => one_ne_zero (α := FractionRing (MvPolynomial (Fin N) ℤ))
      (by simpa using congrFun h' γ))
    (funext fun γ' => by
      by_cases hγ : γ' = γ <;> simp [Matrix.vecMul_diagonal, hγ, mul_comm])

end PairsInDegree

end GlFoam
