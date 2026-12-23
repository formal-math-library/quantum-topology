import Canon.Lemmas.FloerLinks.Webster.DerivedClass
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer

/-!
# A derived functor on Euler characteristics

Over a domain a vector that is orthogonal to the kernel of a matrix is, up to a denominator, a
combination of its rows. So a left derived functor acts linearly on Euler characteristics as soon
as the projective modules are, up to denominators, combinations of finitely many of them and no
relation between the graded dimensions of these is broken by the functor.

## Main results

* `FloerLinks.Webster.exists_ne_zero_mul_eq_sum`
* `FloerLinks.Webster.eulerSeries_obj_eq_sum`
-/

universe u v

open CategoryTheory

namespace FloerLinks.Webster

open KLR KLR.CupCap QuantumGroup FoamCat.Webster

/-- Over a domain, a vector orthogonal to the kernel of a matrix is a combination of the rows up
to a nonzero factor. -/
theorem exists_ne_zero_mul_eq_sum {R : Type*} [CommRing R] [IsDomain R] {ι κ : Type*} [Fintype ι]
    [Fintype κ] (G : ι → κ → R) (φ : κ → R)
    (hker : ∀ a : κ → R, (∀ u, ∑ t, a t * G u t = 0) → ∑ t, a t * φ t = 0) :
    ∃ d : R, d ≠ 0 ∧ ∃ c : ι → R, ∀ t, d * φ t = ∑ u, c u * G u t := by
  classical
  let K := FractionRing R
  let f : R →+* K := algebraMap R K
  let M : (κ → K) →ₗ[K] ι → K := Matrix.mulVecLin (Matrix.of fun u t => f (G u t))
  let ψ : (κ → K) →ₗ[K] K := ∑ t, f (φ t) • LinearMap.proj t
  have hψ : ψ ∈ (LinearMap.ker M).dualAnnihilator := by
    refine (Submodule.mem_dualAnnihilator _).2 fun a ha => ?_
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) a
    choose a' ha' using hb
    have hb0 : f (b : R) ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
    have ha'' : ∀ t, f (a' t) = f b * a t := fun t => (ha' t).trans (Algebra.smul_def _ _)
    have h0 := hker a' fun u => IsFractionRing.injective R K ?_
    · have h1 : f (∑ t, a' t * φ t) = f b * ψ a := by
        simp only [ψ, map_sum, map_mul, ha'', LinearMap.sum_apply, LinearMap.smul_apply,
          LinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by ring
      rw [h0, map_zero] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_left hb0
    · have h1 : M a u = 0 := congrFun (LinearMap.mem_ker.1 ha) u
      simp only [M, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply] at h1
      show f (∑ t, a' t * G u t) = f 0
      rw [map_zero, map_sum]
      simp only [map_mul, ha'', mul_assoc, ← Finset.mul_sum]
      rw [show ∑ t, a t * f (G u t) = ∑ t, f (G u t) * a t from
        Finset.sum_congr rfl fun t _ => mul_comm _ _, h1, mul_zero]
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker, LinearMap.mem_range] at hψ
  obtain ⟨g, hg⟩ := hψ
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R)
    fun u => g (Pi.single u 1)
  choose c hc using hb
  refine ⟨b, nonZeroDivisors.ne_zero b.2, c, fun t => IsFractionRing.injective R K ?_⟩
  have hc' : ∀ u, f (c u) = f b * g (Pi.single u 1) := fun u => (hc u).trans (Algebra.smul_def _ _)
  have h1 : g (M (Pi.single t 1)) = f (φ t) := by
    rw [← LinearMap.dualMap_apply, hg]
    simp [ψ, LinearMap.sum_apply, Pi.single_apply]
  have h2 : M (Pi.single t 1) = fun u => f (G u t) := by
    funext u
    simp [M, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [map_mul, map_sum]
  simp only [map_mul]
  refine Eq.trans (b := ∑ u, f b * g (Pi.single u 1) * f (G u t)) ?_
    (Finset.sum_congr rfl fun u _ => congrArg (· * f (G u t)) (hc' u).symm)
  show f b * f (φ t) = _
  rw [← h1, h2, ← Finset.univ_sum_single (fun u => f (G u t)), map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [show (Pi.single u (f (G u t)) : ι → K) = f (G u t) • Pi.single u 1 by
    rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul]
  ring

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)] [NeZero D]
  {l l' : ℕ} {ls : Fin l → I → ℕ} {ls' : Fin l' → I → ℕ} {ν ν' : Multiset I}
  {F : Mod C Q D ls ν ⥤ Mod C Q D ls' ν'} [F.Additive] {hF : IsDegreeBounded C Q D F}
  {Φ : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'}

/-- A left derived functor acts on Euler characteristics by the values of the functor on finitely
many modules of which the projectives are combinations up to denominators, when no relation
between their graded dimensions is broken by the functor. -/
theorem eulerSeries_obj_eq_sum (h : HasUpperResolutions C Q D ls ν)
    (hΦ : IsLeftDerived F hF Φ) (s : StendhalTriple ls' ν')
    (T : StendhalTriple ls ν → Mod C Q D ls ν)
    (hspan : ∀ P : Mod C Q D ls ν, Projective P → ∃ d : QSeries, d ≠ 0 ∧
      ∃ a : StendhalTriple ls ν → QSeries,
        (∀ u, d * pieceSeries u P = ∑ t, a t * pieceSeries u (T t)) ∧
          d * pieceSeries s (F.obj P) = ∑ t, a t * pieceSeries s (F.obj (T t)))
    (hker : ∀ a : StendhalTriple ls ν → QSeries, (∀ u, ∑ t, a t * pieceSeries u (T t) = 0) →
      ∑ t, a t * pieceSeries s (F.obj (T t)) = 0)
    (X : ScaledDerivedCategory C Q D ls ν) (a : StendhalTriple ls ν → QSeries)
    (ha : ∀ u, eulerSeries u X = ∑ t, a t * pieceSeries u (T t)) :
    eulerSeries s (Φ.obj X) = ∑ t, a t * pieceSeries s (F.obj (T t)) := by
  have : IsDomain QSeries := inferInstanceAs (IsDomain (LaurentSeries ℤ))
  obtain ⟨d, hd, c, hc⟩ := exists_ne_zero_mul_eq_sum
    (fun u t => pieceSeries u (T t)) (fun t => pieceSeries s (F.obj (T t))) hker
  have key : ∀ b : StendhalTriple ls ν → QSeries,
      ∑ u, c u * ∑ t, b t * pieceSeries u (T t) = d * ∑ t, b t * pieceSeries s (F.obj (T t)) := by
    intro b
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [mul_left_comm d, hc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => mul_left_comm _ _ _
  refine mul_left_cancel₀ hd ?_
  rw [mul_eulerSeries_obj_eq h hΦ s d c (fun P hP => ?_) X, ← key a]
  · exact Finset.sum_congr rfl fun u _ => congrArg (c u * ·) (ha u)
  · obtain ⟨e, he, b, hb, hb'⟩ := hspan P hP
    refine mul_left_cancel₀ he ?_
    rw [mul_left_comm e d, hb', ← key b, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by rw [mul_left_comm e, hb]

end FloerLinks.Webster
