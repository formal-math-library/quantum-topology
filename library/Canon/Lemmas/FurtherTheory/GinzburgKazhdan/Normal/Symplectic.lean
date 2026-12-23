import Canon.AlgebraicGeometry.Hamiltonian.Variety
import Canon.Lemmas.RingTheory.AffineDimension.Basic
import Canon.Lemmas.RingTheory.RegularLocal.Smooth
import Canon.Lemmas.RingTheory.RegularLocal.SmoothOfRegular
import Canon.Lemmas.Unicity.Density
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Generically symplectic normal varieties from functions with invertible brackets

On an affine complex variety of dimension at most `d` let `d` functions have a matrix of brackets
with non-zero determinant.  Where the determinant does not vanish at a smooth point, their
differentials are independent, so they are a basis of the cotangent space, and the bracket is
nondegenerate.

## Main results

* `FurtherTheory.GinzburgKazhdan.isNondegenerateAt_of_det_notMem`: nondegeneracy at a smooth point.
* `FurtherTheory.GinzburgKazhdan.isGenericallySymplecticNormalVariety_of_det_ne_zero`: the normal
  variety is generically symplectic, of dimension `d`.
-/

noncomputable section

open IsLocalRing Matrix

namespace FurtherTheory.GinzburgKazhdan

variable {A : Type} [CommRing A] [Algebra ℂ A] (P : PoissonAlgebra ℂ A)

/-- The bracket with a function maps the square of a maximal ideal into the ideal. -/
theorem bracket_mem_of_mem_sq {m : Ideal A} {z : A} (hz : z ∈ m ^ 2) (b : A) :
    P.bracket b z ∈ m := by
  rw [pow_two] at hz
  induction hz using Submodule.mul_induction_on' with
  | mem_mul_mem u hu v hv =>
    rw [P.leibniz]
    exact add_mem (m.mul_mem_left _ hv) (m.mul_mem_right _ hu)
  | add u _ v _ hu hv =>
    rw [map_add]
    exact add_mem hu hv

/-- The bracket is skew. -/
theorem bracket_skew (a b : A) : P.bracket a b = -P.bracket b a := by
  have h := P.bracket_self (a + b)
  simp only [map_add, LinearMap.add_apply, P.bracket_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left (by rw [← h, add_comm])

variable [IsDomain A] [Algebra.FiniteType ℂ A] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- At a smooth closed point of an affine variety of dimension at most `d`, off the zeros of the
determinant of the brackets of `d` functions, the bracket is nondegenerate; and the dimension
is `d`. -/
theorem isNondegenerateAt_of_det_notMem (hd : ringKrullDim A ≤ Fintype.card ι) (t : ι → A)
    (m : Ideal A) [hm : m.IsMaximal] (hreg : IsRegularLocalRing (Localization.AtPrime m))
    (hdet : (Matrix.of fun i j ↦ P.bracket (t i) (t j)).det ∉ m) :
    P.IsNondegenerateAt m ∧ ringKrullDim A = Fintype.card ι := by
  obtain ⟨χ, rfl⟩ := Unicity.exists_algHom_ker_eq (k := ℂ) m
  set m := RingHom.ker χ with hmdef
  let L := Localization.AtPrime m
  -- classes of functions in the cotangent space
  have hmem : ∀ a, algebraMap A L a ∈ maximalIdeal L ↔ a ∈ m := fun a ↦
    IsLocalization.AtPrime.to_map_mem_maximal_iff L m a
  have hsq : ∀ a ∈ m, algebraMap A L a ∈ maximalIdeal L ^ 2 → a ∈ m ^ 2 := by
    intro a ha h
    rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow,
      IsLocalization.algebraMap_mem_map_algebraMap_iff m.primeCompl] at h
    obtain ⟨s, hs, hsa⟩ := h
    obtain ⟨r, i, hi, hri⟩ := hm.exists_inv hs
    have hia : i * a ∈ m ^ 2 := by
      rw [pow_two]
      exact Ideal.mul_mem_mul hi ha
    have := add_mem (Ideal.mul_mem_left _ r hsa) hia
    rwa [← mul_assoc, ← add_mul, hri, one_mul] at this
  let M := Matrix.of fun i j ↦ χ (P.bracket (t i) (t j))
  have hM : M.det ≠ 0 := by
    have : M.det = χ (Matrix.of fun i j ↦ P.bracket (t i) (t j)).det := by
      rw [AlgHom.map_det]
      rfl
    rw [this]
    exact fun h ↦ hdet h
  let t' : ι → A := fun i ↦ t i - algebraMap ℂ A (χ (t i))
  have ht' : ∀ i, t' i ∈ m := fun i ↦ by simp [t', hmdef, RingHom.mem_ker]
  -- brackets with constants vanish
  have hconst : ∀ (c : ℂ) (b : A), P.bracket (algebraMap ℂ A c) b = 0 := fun c b ↦ by
    have h1 : P.bracket b 1 = 0 := by simpa using P.leibniz b 1 1
    rw [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply, bracket_skew, h1, neg_zero,
      smul_zero]
  -- a combination of the functions in the square of the ideal is zero
  have key : ∀ (a : A) (c : ι → ℂ), (∀ b, P.bracket a b ∈ m) →
      a - ∑ i, algebraMap ℂ A (c i) * t' i ∈ m ^ 2 → c = 0 := by
    intro a c ha hc
    by_contra hne
    refine (exists_vecMul_eq_zero_iff.not.2 hM) ⟨c, hne, funext fun j ↦ ?_⟩
    have h := bracket_mem_of_mem_sq P hc (t j)
    have h' : χ (P.bracket (t j) (a - ∑ i, algebraMap ℂ A (c i) * t' i)) = 0 := h
    have haj : χ (P.bracket (t j) a) = 0 := by
      rw [bracket_skew, map_neg, RingHom.mem_ker.1 (ha (t j)), neg_zero]
    simp only [map_sub, map_sum, haj, zero_sub, neg_eq_zero, ← Algebra.smul_def, map_smul] at h'
    simp only [M, vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [← neg_eq_zero, ← Finset.sum_neg_distrib, ← h']
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [bracket_skew P (t i) (t j), map_neg, mul_neg, neg_neg, smul_eq_mul]
    congr 2
    have := hconst (χ (t i)) (t j)
    simp only [t', map_sub]
    rw [bracket_skew P (t j) (algebraMap ℂ A _), this, neg_zero, sub_zero]
  -- complex numbers represent the residue field
  have hres : ∀ r : ResidueField L, ∃ c : ℂ,
      algebraMap L (ResidueField L) (algebraMap A L (algebraMap ℂ A c)) = r := by
    intro r
    obtain ⟨x, rfl⟩ := residue_surjective r
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq m.primeCompl x
    have hs : χ s ≠ 0 := fun h ↦ s.2 h
    refine ⟨χ a / χ s, ?_⟩
    rw [← sub_eq_zero]
    change residue L _ - residue L _ = 0
    rw [← map_sub, residue_eq_zero_iff]
    have hs' : IsUnit (algebraMap A L s) := IsLocalization.map_units L s
    rw [← Ideal.unit_mul_mem_iff_mem _ hs', mul_sub, IsLocalization.mk'_spec', ← map_mul,
      ← map_sub, hmem]
    simp [hmdef, RingHom.mem_ker, hs, mul_div_cancel₀]
  let v : ι → CotangentSpace L := fun i ↦
    (maximalIdeal L).toCotangent ⟨algebraMap A L (t' i), (hmem _).2 (ht' i)⟩
  have hcomb : ∀ (a : A) (ha : a ∈ m) (c : ι → ℂ),
      (maximalIdeal L).toCotangent ⟨algebraMap A L a, (hmem a).2 ha⟩ =
        ∑ i, algebraMap L (ResidueField L) (algebraMap A L (algebraMap ℂ A (c i))) • v i →
      a - ∑ i, algebraMap ℂ A (c i) * t' i ∈ m ^ 2 := by
    intro a ha c h
    refine hsq _ (sub_mem ha (Ideal.sum_mem _ fun i _ ↦ m.mul_mem_left _ (ht' i))) ?_
    simp only [v, algebraMap_smul, ← map_smul, ← map_sum] at h
    rw [Ideal.toCotangent_eq] at h
    convert h using 1
    simp [Algebra.smul_def, IsScalarTower.algebraMap_apply ℂ A L]
  have hv : LinearIndependent (ResidueField L) v := by
    refine Fintype.linearIndependent_iff.2 fun r hr ↦ ?_
    choose c hc using fun i ↦ hres (r i)
    have h0 := key 0 c (by simp) (hcomb 0 m.zero_mem c (by
      simp only [hc, hr]
      exact (Ideal.toCotangent_eq_zero _ _).2 (by simp)))
    intro i
    rw [← hc i, h0]
    simp
  have hfin := (IsRegularLocalRing.iff_finrank_cotangentSpace L).1 hreg
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height m L,
    Algebra.FiniteType.height_eq_ringKrullDim_of_isMaximal ℂ m] at hfin
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  have : IsNoetherianRing L := IsLocalization.isNoetherianRing m.primeCompl L inferInstance
  have hle : Module.finrank (ResidueField L) (CotangentSpace L) ≤ Fintype.card ι := by
    rw [← hfin] at hd
    exact_mod_cast hd
  have hge : Fintype.card ι ≤ Module.finrank (ResidueField L) (CotangentSpace L) :=
    hv.fintype_card_le_finrank
  have hcard := le_antisymm hge hle
  refine ⟨fun a ha hab ↦ ?_, by rw [← hfin, ← hcard]⟩
  have hspan := hv.span_eq_top_of_card_eq_finrank' hcard
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun (ResidueField L)).1
    (hspan ▸ Submodule.mem_top :
      (maximalIdeal L).toCotangent ⟨algebraMap A L a, (hmem a).2 ha⟩ ∈ _)
  choose c hc using fun i ↦ hres (r i)
  have h1 := hcomb a ha c (by simp only [hc, hr])
  have h0 := key a c hab h1
  simpa [h0] using h1

/-- An affine normal complex variety of dimension at most `d` with `d` functions whose matrix of
brackets has non-zero determinant is generically symplectic, and its dimension is `d`. -/
theorem isGenericallySymplecticNormalVariety_of_det_ne_zero [IsIntegrallyClosed A]
    (hd : ringKrullDim A ≤ Fintype.card ι) (t : ι → A)
    (hdet : (Matrix.of fun i j ↦ P.bracket (t i) (t j)).det ≠ 0) :
    P.IsGenericallySymplecticNormalVariety ∧ ringKrullDim A = Fintype.card ι := by
  set q := (Matrix.of fun i j ↦ P.bracket (t i) (t j)).det
  have : Algebra.FinitePresentation ℂ A := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  let U : Set (PrimeSpectrum A) := Algebra.smoothLocus ℂ A ∩ PrimeSpectrum.basicOpen q
  have hU : IsOpen U := Algebra.isOpen_smoothLocus.inter (PrimeSpectrum.basicOpen q).2
  have hgen : (⊥ : PrimeSpectrum A) ∈ U := by
    refine ⟨?_, hdet⟩
    have : Ring.KrullDimLE 0 (Localization.AtPrime (⊥ : PrimeSpectrum A).asIdeal) :=
      Ring.KrullDimLE.of_isLocalization _ (by
        rw [IsDomain.minimalPrimes_eq_singleton_bot A]
        rfl) _
    let _ := Ring.KrullDimLE.isField_of_isReduced.toField
      (R := Localization.AtPrime (⊥ : PrimeSpectrum A).asIdeal)
    exact Algebra.mem_smoothLocus_of_isRegularLocalRing ℂ _
  have hpoint : ∀ (m : Ideal A) [hm : m.IsMaximal], (⟨m, hm.isPrime⟩ : PrimeSpectrum A) ∈ U →
      IsRegularLocalRing (Localization.AtPrime m) ∧ P.IsNondegenerateAt m ∧
        ringKrullDim A = Fintype.card ι := by
    intro m hm h
    have hreg := Algebra.isRegularLocalRing_of_mem_smoothLocus ℂ _ h.1
    exact ⟨hreg, isNondegenerateAt_of_det_notMem P hd t m hreg h.2⟩
  refine ⟨⟨inferInstance, inferInstance, fun m _ ↦ inferInstance, fun m _ ↦
    isIntegrallyClosed_of_isLocalization _ m.primeCompl m.primeCompl_le_nonZeroDivisors, U, hU,
    hU.dense ⟨_, hgen⟩, fun m _ h ↦ ⟨(hpoint m h).1, (hpoint m h).2.1⟩⟩, ?_⟩
  obtain ⟨_, ⟨f, rfl⟩, hf, hfU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hgen hU
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := ℂ)
  have hj : f ∉ (⊥ : Ideal A).jacobson := by
    rw [IsJacobsonRing.out inferInstance (Ideal.isPrime_bot (α := A)).isRadical]
    exact hf
  simp only [Ideal.jacobson, Ideal.mem_sInf, not_forall] at hj
  obtain ⟨m, ⟨-, hm⟩, hfm⟩ := hj
  exact (hpoint m (hfU hfm)).2.2

end FurtherTheory.GinzburgKazhdan
