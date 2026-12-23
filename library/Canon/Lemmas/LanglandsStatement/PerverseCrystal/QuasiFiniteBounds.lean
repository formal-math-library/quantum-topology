import Canon.Lemmas.DerivedGeometry.ReducedPoints.KoszulDiscrete
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.RegularBounds
import Canon.Lemmas.RingTheory.AffineDimension.Basic
import Canon.Lemmas.RingTheory.RegularLocal.Smooth
import Canon.Lemmas.SatakeTheory.Values.FiniteFibreDimension

/-!
# Bounds along quasi-finite maps of smooth varieties

A quasi-finite map of smooth affine varieties has flat dimension at most its codimension: if a
module has no homology above `m - a` over the variety of dimension `a`, its base change to the one
of dimension `b` has none above `m - b`.

## Main results

* `LanglandsTheory.ExactAbove.of_quasiFinite`: the bound for a complex of free modules.
* `DerivedGeometry.homologyVanishes_baseChange_of_quasiFinite`: the bound for a semifree module.
-/

universe u w

open CommDGAlgCat LanglandsTheory

namespace LanglandsTheory

variable {A : Type u} [CommRing A] {ι : Type w} {c : ι → ι →₀ A} {deg : ι → ℤ} {m : ℤ}
  {R : Type u} [CommRing R] [Algebra A R]

/-- Exactness above a degree passes to localisations. -/
theorem ExactAbove.of_isLocalization (S : Submonoid A) [IsLocalization S R]
    (h : ExactAbove c deg m A) : ExactAbove c deg m R := by
  intro n hn z hz hdz
  obtain ⟨s, hs, y, hy, hyz⟩ := exists_mapRange_eq_smul S hz
  obtain ⟨t, ht, h0⟩ := exists_smul_eq_zero S (R := R) (y := coeffDiff c A y) (by
    rw [← coeffDiff_mapRange, hyz, coeffDiff_smul, hdz, smul_zero])
  obtain ⟨w, hw, hdw⟩ := h n hn (t • y) (smul_mem_degPart t hy) (by rw [coeffDiff_smul, h0])
  obtain ⟨r, hr⟩ := (IsLocalization.map_units R (⟨t * s, mul_mem ht hs⟩ : S)).exists_left_inv
  refine ⟨r • Finsupp.mapRange.linearMap (Algebra.linearMap A R) w,
    smul_mem_degPart r (mapRange_mem hw), ?_⟩
  rw [coeffDiff_smul, coeffDiff_mapRange, hdw, map_smul, hyz, smul_smul,
    ← algebraMap_smul R (t * s) z, smul_smul, hr, one_smul]

/-- The differential with coefficients in a module over an algebra is that of the matrix over the
algebra. -/
theorem coeffDiff_mapRange_algebraMap {N : Type u} [AddCommGroup N] [Module A N] [Module R N]
    [IsScalarTower A R N] (z : ι →₀ N) :
    coeffDiff (fun i => (c i).mapRange (algebraMap A R) (map_zero _)) N z = coeffDiff c N z := by
  induction z using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single i x => simp [coeffDiff_single, Finsupp.sum_mapRange_index]

variable {k B : Type u} [Field k] [IsAlgClosed k] [IsDomain A] [Algebra k A] [Algebra.Smooth k A]
  [CommRing B] [IsDomain B] [Algebra k B] [Algebra.Smooth k B] [Algebra A B] [IsScalarTower k A B]

/-- **Quasi-finite maps of smooth varieties have flat dimension at most the codimension.** -/
theorem ExactAbove.of_quasiFinite (hd : ∀ i, coeffDiff c A (c i) = 0)
    (hdeg : ∀ i j, c i j ≠ 0 → deg j = deg i - 1)
    (hfin : ∀ g : A →ₐ[k] k, Finite {x : B →ₐ[k] k // x.comp (IsScalarTower.toAlgHom k A B) = g})
    {a b : ℕ} (ha : ringKrullDim A = a) (hb : ringKrullDim B = b)
    (h : ExactAbove c deg (m - a) A) :
    ExactAbove (fun i => (c i).mapRange (algebraMap A B) (map_zero _)) deg (m - b) B := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  have hreg (C : Type u) [CommRing C] [Algebra k C] [Algebra.Smooth k C] (Q : PrimeSpectrum C) :
      IsRegularLocalRing (Localization.AtPrime Q.asIdeal) :=
    Algebra.isRegularLocalRing_of_mem_smoothLocus k Q
      ((Algebra.smoothLocus_eq_univ (R := k) (A := C)).symm ▸ Set.mem_univ Q)
  refine exactAbove_of_residueField_height (fun i => ?_) (fun i j hij => hdeg i j fun h0 => hij ?_)
    (hreg B) fun Q t hQ => ?_
  · have := coeffDiff_mapRange (c := c) (Algebra.linearMap A B) (c i)
    rw [hd, map_zero] at this
    exact (coeffDiff_mapRange_algebraMap _).trans this
  · rw [Finsupp.mapRange_apply, h0, map_zero]
  let P : PrimeSpectrum A := PrimeSpectrum.comap (algebraMap A B) Q
  have := hreg A P
  let κ := Q.asIdeal.ResidueField
  let f : Localization.AtPrime P.asIdeal →+* κ :=
    IsLocalization.lift (M := P.asIdeal.primeCompl) (g := algebraMap A κ) fun x =>
      isUnit_iff_ne_zero.2 fun h0 => x.2 ((Ideal.algebraMap_residueField_eq_zero (I := Q.asIdeal)).1
        ((IsScalarTower.algebraMap_apply A B κ x).symm.trans h0))
  let _ := f.toAlgebra
  have : IsScalarTower A (Localization.AtPrime P.asIdeal) κ :=
    .of_algebraMap_eq fun x => (IsLocalization.lift_eq _ x).symm
  obtain ⟨u, hu⟩ := ENat.ne_top_iff_exists.1 (P.asIdeal.height_ne_top P.isPrime.ne_top)
  have key := ExactAbove.of_isRegularLocalRing (R := Localization.AtPrime P.asIdeal) (N := κ) hd
    hdeg ((IsLocalization.AtPrime.ringKrullDim_eq_height P.asIdeal _).trans (congrArg _ hu.symm))
    (h.of_isLocalization P.asIdeal.primeCompl)
  suffices hle : (u + b : ℤ) ≤ a + t by
    simp only [ExactAbove, coeffDiff_mapRange_algebraMap, Finsupp.mem_supported] at key ⊢
    exact fun n hn => key n (by omega)
  have hA := Algebra.FiniteType.height_add_ringKrullDim_quotient k P.asIdeal
  have hB := Algebra.FiniteType.height_add_ringKrullDim_quotient k Q.asIdeal
  have hle : (u + b : WithBot ℕ∞) ≤ a + t := by
    rw [← ha, ← hb, ← hA, ← hB, ← hu, hQ, add_right_comm, add_assoc]
    exact add_le_add le_rfl (add_le_add le_rfl
      (SatakeTheory.ringKrullDim_quotient_le_of_finite_rationalFibres _ hfin Q.asIdeal))
  exact_mod_cast hle

end LanglandsTheory

namespace DerivedGeometry

namespace SemifreeModule

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Algebra k A]
  (M : SemifreeModule (ofAlgebra k A).obj)

/-- Over an ordinary algebra the differential is that of a matrix. -/
theorem extendD_eq_coeffDiff (z : M.basis →₀ A) :
    extendD (ofAlgebra k A).obj M.differential z = coeffDiff (A := A) M.differential A z := by
  let D : (M.basis →₀ A) →+ (M.basis →₀ A) := extendD (ofAlgebra k A).obj M.differential
  change D z = _
  induction z using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single i x =>
    have h : Twist.twist (ofAlgebra k A).obj x = x :=
      (Twist.twist_apply (mem_degreeZeroDeg_zero x)).trans (by simp)
    rw [coeffDiff_single]
    refine (extendD_single (A := (ofAlgebra k A).obj) _ i x).trans ?_
    rw [h]
    refine (add_eq_right.2 (Finsupp.single_zero i)).trans ?_
    conv_lhs => rw [← (M.differential i).sum_single]
    rw [Finsupp.smul_sum]
    refine Finsupp.sum_congr fun j _ => ?_
    exact (Finsupp.smul_single _ _ _).trans (congrArg _ (mul_comm _ _))

/-- Over an ordinary algebra a combination has degree `n` when its generators have. -/
theorem mem_degSubgroup_iff {n : ℤ} (z : M.basis →₀ A) :
    z ∈ M.degSubgroup n ↔ z ∈ degPart (A := A) M.degree A n := by
  refine Iff.trans (forall_congr' fun i => ?_) (Finsupp.mem_supported' A z).symm
  refine ⟨fun h hi => eq_zero_of_mem_degreeZeroDeg (k := k) (fun e => hi ?_) h, fun h => ?_⟩
  · exact (sub_eq_zero.1 e).symm
  · by_cases hi : M.degree i = n
    · rw [hi, sub_self]
      exact mem_degreeZeroDeg_zero _
    · rw [h hi]
      exact zero_mem _

/-- Over an ordinary algebra homology vanishes above a degree where the matrix is exact. -/
theorem exactAbove_iff {m : ℤ} : ExactAbove (A := A) M.differential M.degree m A ↔
    ∀ n, m < n → M.toDGModule.HomologyVanishes n := by
  refine forall₂_congr fun n _ => ⟨fun h z ⟨hz, hdz⟩ => ?_, fun h z hz hdz => ?_⟩
  · obtain ⟨w, hw, hdw⟩ := h z ((M.mem_degSubgroup_iff z).1 hz)
      ((M.extendD_eq_coeffDiff z).symm.trans hdz)
    exact ⟨w, (M.mem_degSubgroup_iff w).2 hw, (M.extendD_eq_coeffDiff w).trans hdw⟩
  · obtain ⟨w, hw, hdw⟩ := h ⟨(M.mem_degSubgroup_iff z).2 hz, (M.extendD_eq_coeffDiff z).trans hdz⟩
    exact ⟨w, (M.mem_degSubgroup_iff w).1 hw, (M.extendD_eq_coeffDiff w).symm.trans hdw⟩

end SemifreeModule

variable {k : Type u} [Field k] [IsAlgClosed k] {A B : Type u} [CommRing A] [IsDomain A]
  [Algebra k A] [Algebra.Smooth k A] [CommRing B] [IsDomain B] [Algebra k B] [Algebra.Smooth k B]

/-- **A module without homology above `m - a` on a smooth variety of dimension `a`** has none above
`m - b` on a smooth variety of dimension `b` that is quasi-finite over it. -/
theorem homologyVanishes_baseChange_of_quasiFinite (f : A →ₐ[k] B)
    (hfin : ∀ g : A →ₐ[k] k, Finite {x : B →ₐ[k] k // x.comp f = g}) {a b : ℕ}
    (ha : ringKrullDim A = a) (hb : ringKrullDim B = b) (M : SemifreeModule (ofAlgebra k A).obj)
    {m : ℤ} (hM : ∀ n, m - a < n → M.toDGModule.HomologyVanishes n) {n : ℤ} (hn : m - b < n) :
    (M.baseChange (ofAlgebraMap f).hom).toDGModule.HomologyVanishes n := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq fun x => (f.commutes x).symm
  refine (SemifreeModule.exactAbove_iff _).1 (LanglandsTheory.ExactAbove.of_quasiFinite
    (c := M.differential) (fun i => ?_) (fun i j hij => ?_) hfin ha hb (M.exactAbove_iff.2 hM)) n hn
  · exact (M.extendD_eq_coeffDiff _).symm.trans (M.differential_sq i)
  · by_contra hne
    exact hij (eq_zero_of_mem_degreeZeroDeg (k := k) (fun e => hne (by omega))
      (M.differential_mem i j))

end DerivedGeometry
