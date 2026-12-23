/-
Invertible maps whose powers have trace two.
-/
import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-!
# Traces of powers of an invertible map

An invertible map of a space of dimension `m ≥ 3` over a field of characteristic zero has a power
`f ^ k` with `1 ≤ k ≤ m` whose trace is not two: by Newton's identities the product of its
eigenvalues would vanish otherwise.  For the action on the first homology of a closed surface of
genus at least two this says that some iterate has a Lefschetz number other than zero.

## Main results

* `LinearMap.exists_trace_pow_ne_two`, `Matrix.exists_trace_pow_ne_two`.
-/

open Finset Module MvPolynomial

/-- A finite family of non-zero numbers cannot have all power sums up to its size equal to two,
if it has three members or more. -/
theorem Fintype.exists_sum_pow_ne_two {K ι : Type*} [Field K] [CharZero K] [Fintype ι]
    (hι : 3 ≤ Fintype.card ι) (x : ι → K) (hx : ∀ i, x i ≠ 0) :
    ∃ k ∈ Icc 1 (Fintype.card ι), ∑ i, x i ^ k ≠ 2 := by
  by_contra! hp
  let e : ℕ → K := fun k => MvPolynomial.eval x (esymm ι K k)
  let T : ℕ → K := fun k => ∑ a ∈ range k, (-1) ^ a * e a
  have hN : ∀ k ∈ Icc 1 (Fintype.card ι), (k : K) * ((-1) ^ k * e k) = -2 * T k := by
    intro k hk
    have h := congrArg (MvPolynomial.eval x) (mul_esymm_eq_sum ι K k)
    simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum] at h
    have hsum : ∑ a ∈ antidiagonal k with a.1 < k,
        (-1) ^ a.1 * e a.1 * MvPolynomial.eval x (psum ι K a.2) = 2 * T k := by
      rw [mul_sum]
      refine sum_nbij' (fun a => a.1) (fun a => (a, k - a)) ?_ ?_ ?_ ?_ ?_
      · intro a ha; simp at ha ⊢; omega
      · intro a ha; simp at ha ⊢; omega
      · intro a ha; simp at ha ⊢; exact Prod.ext rfl (by simp; omega)
      · intro a ha; rfl
      · intro a ha
        simp only [mem_filter, HasAntidiagonal.mem_antidiagonal] at ha
        have ha2 : a.2 ∈ Icc 1 (Fintype.card ι) := by simp at hk ⊢; omega
        have : MvPolynomial.eval x (psum ι K a.2) = ∑ i, x i ^ a.2 := by simp [psum]
        rw [this, hp _ ha2]
        ring
    rw [hsum] at h
    have hs : (-1 : K) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; simp
    linear_combination (-1 : K) ^ k * h - 2 * T k * hs
  have hT : ∀ k ∈ Icc 1 (Fintype.card ι), (k : K) * T (k + 1) = ((k : K) - 2) * T k := by
    intro k hk
    have : T (k + 1) = T k + (-1) ^ k * e k := sum_range_succ _ _
    linear_combination (k : K) * this + hN k hk
  have h1 : T 1 = 1 := by simp [T, e]
  have h0 : ∀ k, 3 ≤ k → k ≤ Fintype.card ι + 1 → T k = 0 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      have ha := hT 1 (by simp; omega)
      have hb := hT 2 (by simp; omega)
      norm_num [h1] at ha hb
      exact hb
    | succ k hk ih =>
      intro hk'
      have h := hT k (by simp; omega)
      rw [ih (by omega), mul_zero] at h
      exact (mul_eq_zero.1 h).resolve_left (by simp; omega)
  have h := hN (Fintype.card ι) (by simp; omega)
  rw [h0 _ hι (by omega), mul_zero, mul_eq_zero, mul_eq_zero] at h
  have he : e (Fintype.card ι) = ∏ i, x i := by
    simp only [e, esymm, map_sum, map_prod, eval_X]
    rw [← card_univ, powersetCard_self, sum_singleton]
  rw [he, prod_eq_zero_iff] at h
  rcases h with h | h | ⟨i, -, hi⟩
  · exact (show Fintype.card ι ≠ 0 by omega) (by exact_mod_cast h)
  · simp at h
  · exact hx i hi

namespace LinearMap

/-- The powers of an injective endomorphism of a space of dimension three or more over an
algebraically closed field of characteristic zero do not all have trace two. -/
theorem exists_trace_pow_ne_two {K V : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (f : End K V)
    (hf : Function.Injective f) (hm : 3 ≤ finrank K V) :
    ∃ k ∈ Icc 1 (finrank K V), LinearMap.trace K V (f ^ k) ≠ 2 := by
  classical
  have hint : DirectSum.IsInternal f.maxGenEigenspace :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top f.independent_maxGenEigenspace
      f.iSup_maxGenEigenspace_eq_top
  have hfin : {μ : K | f.maxGenEigenspace μ ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep f.independent_maxGenEigenspace
  set s := hfin.toFinset
  let ι := Σ μ : s, Fin (finrank K (f.maxGenEigenspace μ.1))
  have hmap : ∀ (k : ℕ) (μ : K), Set.MapsTo (f ^ k : End K V) (f.maxGenEigenspace μ)
      (f.maxGenEigenspace μ) := fun k μ =>
    Module.End.mapsTo_maxGenEigenspace_of_comm ((Commute.refl f).pow_right k) μ
  have htr : ∀ k, LinearMap.trace K V (f ^ k) = ∑ i : ι, i.1.1 ^ k := by
    intro k
    rw [trace_eq_sum_trace_restrict' hint hfin (hmap k), Fintype.sum_sigma, ← sum_coe_sort]
    refine sum_congr rfl fun μ _ => ?_
    simp only [sum_const, card_univ, Fintype.card_fin]
    have h₁ : Set.MapsTo f (f.maxGenEigenspace μ.1) (f.maxGenEigenspace μ.1) := by
      simpa using hmap 1 μ.1
    let g : End K (f.maxGenEigenspace μ.1) := f.restrict h₁
    have hg : IsNilpotent (g - algebraMap K _ μ.1) := by
      obtain ⟨N, hN⟩ := Module.End.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap f μ.1
      refine ⟨N, ?_⟩
      convert hN using 2
      ext v
      simp [g, Algebra.algebraMap_eq_smul_one]
      rfl
    have hnil : IsNilpotent (g ^ k - algebraMap K _ μ.1 ^ k) := by
      rw [← (Algebra.commute_algebraMap_right μ.1 g).mul_geom_sum₂]
      exact Commute.isNilpotent_mul_right (Commute.sum_right _ _ _ fun i _ =>
        (((Commute.refl g).sub_left (Algebra.commute_algebraMap_left μ.1 g)).pow_right i).mul_right
          ((Algebra.commute_algebraMap_right μ.1 g).sub_left
            (Commute.refl _) |>.pow_right _)) hg
    have h := (isNilpotent_trace_of_isNilpotent hnil).eq_zero
    rw [map_sub, sub_eq_zero, ← map_pow, Algebra.algebraMap_eq_smul_one, map_smul, trace_one]
      at h
    rw [show (f ^ k).restrict (hmap k μ.1) = g ^ k from (Module.End.pow_restrict k h₁ _).symm, h,
      nsmul_eq_mul, smul_eq_mul, mul_comm]
  have hx : ∀ i : ι, i.1.1 ≠ 0 := by
    rintro ⟨⟨μ, hμ⟩, j⟩ (rfl : μ = 0)
    refine (hfin.mem_toFinset.1 hμ) ?_
    refine Submodule.eq_bot_iff _ |>.2 fun v hv => ?_
    obtain ⟨N, hN⟩ := (Module.End.mem_maxGenEigenspace f 0 v).1 hv
    rw [zero_smul, sub_zero] at hN
    exact (hf.iterate N) (by rw [← Module.End.coe_pow, hN, map_zero])
  have hcard : Fintype.card ι = finrank K V := by
    have h := htr 0
    rw [pow_zero, trace_one] at h
    simpa using h.symm
  obtain ⟨k, hk, hne⟩ := Fintype.exists_sum_pow_ne_two (hcard ▸ hm) (fun i : ι => i.1.1) hx
  exact ⟨k, hcard ▸ hk, by rwa [htr]⟩

end LinearMap

namespace Matrix

/-- The powers of an invertible matrix of size three or more over a field of characteristic zero do
not all have trace two. -/
theorem exists_trace_pow_ne_two {K n : Type*} [Field K] [CharZero K] [Fintype n] [DecidableEq n]
    (A : Matrix n n K) (hA : IsUnit A) (hn : 3 ≤ Fintype.card n) :
    ∃ k ∈ Finset.Icc 1 (Fintype.card n), (A ^ k).trace ≠ 2 := by
  let L := AlgebraicClosure K
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  let B : Matrix n n L := (algebraMap K L).mapMatrix A
  have hB : Function.Injective (B.toLin' : End L (n → L)) := by
    rw [Matrix.toLin'_apply']
    exact mulVec_injective_of_isUnit (hA.map _)
  obtain ⟨k, hk, hne⟩ := LinearMap.exists_trace_pow_ne_two B.toLin' hB (by simpa using hn)
  refine ⟨k, by simpa using hk, fun h => hne ?_⟩
  rw [← Matrix.toLin'_pow, trace_toLin'_eq, ← map_pow, RingHom.mapMatrix_apply,
    ← AddMonoidHom.map_trace, h, map_ofNat]

end Matrix
