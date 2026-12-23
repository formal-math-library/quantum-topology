import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Windows of monic polynomials

For a monic polynomial `F` of degree `m` over a ring `R` the quotient `(R[t] / F)ⁿ` has the classes
of `tⁱ e_b`, `i < m`, as a basis, so its vectors are indexed by the slots `Fin n × Fin m`.  With
`F = f ^ 2`, `f` monic of degree `a`, this is the window of lattices between `f` and `1 / f`, the
class of a vector `v` of polynomials standing for `v / f`; for `f = tᵃ` the slot `(b, i)` is then
`t^(i - a) e_b`, as in the lattice ambient varieties, so that every family of windows lives on the
same slots.  Matrices act on row vectors, as in grafting.

## Main definitions

* `LanglandsSatake.windowRemainder`: the class of a vector of polynomials.
* `LanglandsSatake.windowLift`: the representative of degree less than `m`.
* `LanglandsSatake.windowMatrix`: multiplication by a matrix of polynomials between two windows.
* `LanglandsSatake.windowTranslation`: the substitution `t ↦ t + s`.

## Main results

* `LanglandsSatake.windowMatrix_mul`: composition.
* `LanglandsSatake.windowMatrix_map`: change of rings.
* `LanglandsSatake.windowTranslation_mul`, `LanglandsSatake.windowMatrix_taylor`: translations.
-/

noncomputable section

open Polynomial Matrix

namespace LanglandsSatake

variable {R : Type*} [CommRing R] {n m m' m'' : ℕ} {F G K : R[X]}

/-- The class of a vector of polynomials in the window of `F`, in slots: the coefficients below
`tᵐ` of the remainders. -/
def windowRemainder (F : R[X]) (n m : ℕ) : (Fin n → R[X]) →ₗ[R] (Fin n × Fin m → R) where
  toFun v p := (v p.1 %ₘ F).coeff p.2
  map_add' v w := funext fun p => by simp [add_modByMonic]
  map_smul' c v := funext fun p => by simp [smul_modByMonic]

/-- The value of `windowRemainder`. -/
theorem windowRemainder_apply (F : R[X]) (v : Fin n → R[X]) (p : Fin n × Fin m) :
    windowRemainder F n m v p = (v p.1 %ₘ F).coeff p.2 :=
  rfl

/-- The representative of degree less than `m` of a vector of slots. -/
def windowLift (n m : ℕ) : (Fin n × Fin m → R) →ₗ[R] (Fin n → R[X]) where
  toFun x b := ∑ i : Fin m, monomial (i : ℕ) (x (b, i))
  map_add' x y := funext fun b => by simp [map_add, Finset.sum_add_distrib]
  map_smul' c x := funext fun b => by simp [Finset.smul_sum, smul_monomial]

/-- The value of `windowLift`. -/
theorem windowLift_apply (x : Fin n × Fin m → R) (b : Fin n) :
    windowLift n m x b = ∑ i : Fin m, monomial (i : ℕ) (x (b, i)) :=
  rfl

/-- The coefficients of a representative. -/
theorem coeff_windowLift (x : Fin n × Fin m → R) (b : Fin n) (i : Fin m) :
    (windowLift n m x b).coeff i = x (b, i) := by
  rw [windowLift_apply, finsetSum_coeff]
  simp [coeff_monomial, Fin.val_inj]

/-- A representative has degree less than `m`. -/
theorem degree_windowLift_lt (x : Fin n × Fin m → R) (b : Fin n) :
    (windowLift n m x b).degree < m := by
  rw [← mem_degreeLT, windowLift_apply]
  exact Submodule.sum_mem _ fun i _ => monomial_coe_mem_degreeLT (R := R) i _

/-- The representative of the slot `(b, i)` is `tⁱ e_b`. -/
theorem windowLift_single (p : Fin n × Fin m) :
    windowLift n m (Pi.single p (1 : R)) = Pi.single p.1 (X ^ (p.2 : ℕ)) := by
  funext b
  rw [windowLift_apply]
  rcases eq_or_ne b p.1 with rfl | hb
  · rw [Pi.single_eq_same, Finset.sum_eq_single p.2
      (fun i _ hi => by rw [Pi.single_eq_of_ne fun h => hi (congrArg Prod.snd h), map_zero])
      (fun h => absurd (Finset.mem_univ _) h), Prod.mk.eta, Pi.single_eq_same, X_pow_eq_monomial]
  · rw [Pi.single_eq_of_ne hb]
    exact Finset.sum_eq_zero fun i _ => by
      rw [Pi.single_eq_of_ne fun h => hb (congrArg Prod.fst h), map_zero]

variable (hF : F.Monic) (hm : F.natDegree = m)

include hF hm

/-- The remainder has degree less than `m`. -/
theorem degree_modByMonic_window_lt (q : R[X]) : (q %ₘ F).degree < m := by
  nontriviality R
  exact (degree_modByMonic_lt q hF).trans_le (hm ▸ degree_le_natDegree)

/-- A representative is its own remainder. -/
theorem windowLift_modByMonic (x : Fin n × Fin m → R) (b : Fin n) :
    windowLift n m x b %ₘ F = windowLift n m x b := by
  nontriviality R
  rw [modByMonic_eq_self_iff hF, degree_eq_natDegree hF.ne_zero, hm]
  exact degree_windowLift_lt x b

/-- The class of the representative is the vector. -/
theorem windowRemainder_windowLift (x : Fin n × Fin m → R) :
    windowRemainder F n m (windowLift n m x) = x :=
  funext fun p => by
    rw [windowRemainder_apply, windowLift_modByMonic hF hm, coeff_windowLift]

/-- The representative of a class is the remainder. -/
theorem windowLift_windowRemainder (v : Fin n → R[X]) :
    windowLift n m (windowRemainder F n m v) = fun b => v b %ₘ F := by
  funext b
  ext e
  rcases lt_or_ge e m with he | he
  · exact (coeff_windowLift _ b ⟨e, he⟩).trans rfl
  · rw [coeff_eq_zero_of_degree_lt ((degree_windowLift_lt _ b).trans_le (by exact_mod_cast he)),
      coeff_eq_zero_of_degree_lt ((degree_modByMonic_window_lt hF hm (v b)).trans_le
        (by exact_mod_cast he))]

/-- The vectors with zero class are the multiples of `F`. -/
theorem windowRemainder_eq_zero_iff (v : Fin n → R[X]) :
    windowRemainder F n m v = 0 ↔ ∀ b, F ∣ v b := by
  simp only [← modByMonic_eq_zero_iff_dvd hF]
  refine ⟨fun h b => ?_, fun h => funext fun p => by simp [windowRemainder_apply, h]⟩
  rw [← congrFun (windowLift_windowRemainder hF hm v) b, h, map_zero, Pi.zero_apply]

/-- Vectors congruent modulo `F` have the same class. -/
theorem windowRemainder_congr {v w : Fin n → R[X]} (h : ∀ b, F ∣ v b - w b) :
    windowRemainder F n m v = windowRemainder F n m w := by
  rw [← sub_eq_zero, ← map_sub, windowRemainder_eq_zero_iff hF hm]
  exact h

omit hF hm

/-- Multiplication by `B`, from the slots `Fin n × Fin m` to the window of `G`: the row of
`(b, i)` is the class of `tⁱ B e_b`. -/
def windowMatrix (G : R[X]) (m m' : ℕ) (B : Matrix (Fin n) (Fin n) R[X]) :
    Matrix (Fin n × Fin m) (Fin n × Fin m') R :=
  Matrix.of fun p => windowRemainder G n m' (B *ᵥ Pi.single p.1 (X ^ (p.2 : ℕ)))

/-- A row of `windowMatrix`. -/
theorem row_windowMatrix (G : R[X]) (B : Matrix (Fin n) (Fin n) R[X]) (p : Fin n × Fin m) :
    (windowMatrix G m m' B).row p = windowRemainder G n m' (B *ᵥ Pi.single p.1 (X ^ (p.2 : ℕ))) :=
  rfl

/-- A vector times the matrix is the class of the product with its representative. -/
theorem vecMul_windowMatrix (G : R[X]) (B : Matrix (Fin n) (Fin n) R[X])
    (x : Fin n × Fin m → R) :
    x ᵥ* windowMatrix G m m' B = windowRemainder G n m' (B *ᵥ windowLift n m x) := by
  have h : windowRemainder G n m' ∘ₗ ((mulVecLin B).restrictScalars R ∘ₗ windowLift n m) =
      (windowMatrix G m m' B).vecMulLinear :=
    LinearMap.pi_ext' fun p => LinearMap.ext_ring <| by
      simp [windowLift_single, row_windowMatrix]
  exact (LinearMap.congr_fun h x).symm

variable (hG : G.Monic) (hm' : G.natDegree = m') (hK : K.Monic) (hm'' : K.natDegree = m'')

include hG hm' hK hm''

/-- Composition: if `C` takes the multiples of `G` into those of `K`, the matrices multiply. -/
theorem windowMatrix_mul (B C : Matrix (Fin n) (Fin n) R[X]) (h : ∀ a b, K ∣ G * C a b) :
    windowMatrix G m m' B * windowMatrix K m' m'' C = windowMatrix K m m'' (C * B) := by
  refine Matrix.ext fun p q => ?_
  have key : (windowMatrix G m m' B).row p ᵥ* windowMatrix K m' m'' C =
      (windowMatrix K m m'' (C * B)).row p := by
    rw [row_windowMatrix, row_windowMatrix, vecMul_windowMatrix,
      windowLift_windowRemainder hG hm', ← Matrix.mulVec_mulVec]
    set v := B *ᵥ Pi.single p.1 (X ^ (p.2 : ℕ))
    refine windowRemainder_congr hK hm'' fun b => ?_
    rw [← Pi.sub_apply, ← Matrix.mulVec_sub]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.dvd_sum fun c _ => ?_
    simp only [Pi.sub_apply, modByMonic_eq_sub_mul_div, sub_sub_cancel_left, mul_neg, dvd_neg]
    exact (h b c).trans (Dvd.intro (v c /ₘ G) (by ring))
  exact congrFun key q

omit hK hm''

/-- Multiplication by the identity from a window to itself. -/
theorem windowMatrix_one : windowMatrix G m' m' (1 : Matrix (Fin n) (Fin n) R[X]) = 1 := by
  refine Matrix.ext fun p q => ?_
  change windowRemainder G n m' _ q = _
  rw [Matrix.one_mulVec, ← windowLift_single p, windowRemainder_windowLift hG hm',
    Matrix.one_apply, Pi.single_apply]
  simp [eq_comm]

omit hm'

/-- Matrices congruent modulo `G` give the same map of windows. -/
theorem windowMatrix_congr (hG' : G.natDegree = m') {B C : Matrix (Fin n) (Fin n) R[X]}
    (h : ∀ a b, G ∣ B a b - C a b) : windowMatrix G m m' B = windowMatrix G m m' C := by
  refine Matrix.ext fun p q => congrFun (windowRemainder_congr hG hG' fun b => ?_) q
  rw [← Pi.sub_apply, ← Matrix.sub_mulVec, Matrix.mulVec_single]
  exact Dvd.dvd.mul_right (h b p.1) _

omit hG

/-- A class commutes with a change of rings. -/
theorem windowRemainder_map {S : Type*} [CommRing S] (φ : R →+* S) (hF : F.Monic)
    (v : Fin n → R[X]) (p : Fin n × Fin m) :
    windowRemainder (F.map φ) n m (fun b => (v b).map φ) p = φ (windowRemainder F n m v p) := by
  simp only [windowRemainder_apply, ← map_modByMonic φ hF, coeff_map]

/-- Multiplication commutes with a change of rings. -/
theorem windowMatrix_map {S : Type*} [CommRing S] (φ : R →+* S) (hG : G.Monic)
    (B : Matrix (Fin n) (Fin n) R[X]) :
    windowMatrix (G.map φ) m m' (B.map (Polynomial.map φ)) = (windowMatrix G m m' B).map φ := by
  refine Matrix.ext fun p q => ?_
  change windowRemainder (G.map φ) n m' _ q = φ (windowRemainder G n m' _ q)
  rw [← windowRemainder_map φ hG]
  refine congrArg (windowRemainder (G.map φ) n m' · q) (funext fun b => ?_)
  simp [Matrix.mulVec_single, Polynomial.map_mul, Polynomial.map_pow]

/-- The substitution `t ↦ t + s` on the slots: the row of `(b, i)` is that of `(t + s)ⁱ e_b`. -/
def windowTranslation (n m : ℕ) (s : R) : Matrix (Fin n × Fin m) (Fin n × Fin m) R :=
  Matrix.of fun p q => if p.1 = q.1 then (taylor s (X ^ (p.2 : ℕ))).coeff q.2 else 0

/-- A vector times the substitution. -/
theorem vecMul_windowTranslation (s : R) (x : Fin n × Fin m → R) (q : Fin n × Fin m) :
    (x ᵥ* windowTranslation n m s) q = (taylor s (windowLift n m x q.1)).coeff q.2 := by
  rw [windowLift_apply, map_sum, finsetSum_coeff, Matrix.vecMul, dotProduct,
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single q.1 (fun b _ hb => by simp [windowTranslation, hb])
    (fun h => absurd (Finset.mem_univ _) h)]
  rw [← C_mul_X_pow_eq_monomial, taylor_mul, taylor_C, coeff_C_mul]
  simp [windowTranslation]

/-- The representative of a substituted vector. -/
theorem windowLift_vecMul_windowTranslation (s : R) (x : Fin n × Fin m → R) :
    windowLift n m (x ᵥ* windowTranslation n m s) = fun b => taylor s (windowLift n m x b) := by
  funext b
  ext e
  rcases lt_or_ge e m with he | he
  · exact (coeff_windowLift _ b ⟨e, he⟩).trans (vecMul_windowTranslation s x (b, ⟨e, he⟩))
  · rw [coeff_eq_zero_of_degree_lt ((degree_windowLift_lt _ b).trans_le (by exact_mod_cast he)),
      coeff_eq_zero_of_degree_lt]
    rw [degree_taylor]
    exact (degree_windowLift_lt _ b).trans_le (by exact_mod_cast he)

/-- Substitutions compose by adding. -/
theorem windowTranslation_mul (s s' : R) :
    windowTranslation n m s * windowTranslation n m s' = windowTranslation n m (s' + s) := by
  refine Matrix.ext_iff_vecMul.2 fun x => funext fun q => ?_
  rw [← Matrix.vecMul_vecMul, vecMul_windowTranslation, windowLift_vecMul_windowTranslation,
    vecMul_windowTranslation, taylor_taylor]

/-- The trivial substitution. -/
theorem windowTranslation_zero : windowTranslation n m (0 : R) = 1 := by
  refine Matrix.ext_iff_vecMul.2 fun x => funext fun q => ?_
  rw [vecMul_windowTranslation, taylor_zero, coeff_windowLift, Matrix.vecMul_one]

/-- The substitution carries the class modulo `F` to the class modulo the substituted `F`. -/
theorem windowRemainder_vecMul_windowTranslation (hF : F.Monic) (hm : F.natDegree = m) (s : R)
    (v : Fin n → R[X]) :
    windowRemainder F n m v ᵥ* windowTranslation n m s =
      windowRemainder (taylor s F) n m (fun b => taylor s (v b)) := by
  refine funext fun q => ?_
  rw [vecMul_windowTranslation, windowLift_windowRemainder hF hm, windowRemainder_apply]
  have hTF : (taylor s F).Monic := Monic.comp_X_add_C hF s
  nontriviality R
  have h := (div_modByMonic_unique (f := taylor s (v q.1)) (taylor s (v q.1 /ₘ F))
    (taylor s (v q.1 %ₘ F)) hTF ⟨by rw [← taylor_mul, ← map_add, modByMonic_add_div], by
      rw [degree_taylor, degree_taylor]; exact degree_modByMonic_lt _ hF⟩).2
  rw [h]

/-- Multiplication commutes with substitutions. -/
theorem windowMatrix_taylor (hG : G.Monic) (hm' : G.natDegree = m') (s : R)
    (B : Matrix (Fin n) (Fin n) R[X]) :
    windowMatrix G m m' B * windowTranslation n m' s =
      windowTranslation n m s * windowMatrix (taylor s G) m m' (B.map (taylor s)) := by
  refine Matrix.ext_iff_vecMul.2 fun x => ?_
  rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, vecMul_windowMatrix, vecMul_windowMatrix,
    windowRemainder_vecMul_windowTranslation hG hm', windowLift_vecMul_windowTranslation]
  refine congrArg (windowRemainder (taylor s G) n m') (funext fun b => ?_)
  simp [Matrix.mulVec, dotProduct, taylor_mul]

end LanglandsSatake

end
