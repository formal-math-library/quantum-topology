import Canon.Export.TQFT.StandardStateSpace
import Canon.Lemmas.Skein.Bracket.Free
import Canon.Lemmas.Skein.Threading
import Canon.Lemmas.Links2.BHMV.SkeinAction

/-!
# The state space at a sixth root of unity

If `A + A⁻¹ = 1`, then all framed links of space have the bracket `1`.  So the state space of the
surface that bounds the standard handlebodies is spanned by the vector of the empty link, and a
framed link coloured by polynomials has the vector of the empty link times the product of the values
of the polynomials at `1`.

## Main results

* `Published2.GilmerMasbaum.ofLink_eq_ofLink_empty`: all framed links have the same vector.
* `Published2.GilmerMasbaum.skeinVector_threadFamily`: the vector of a coloured framed link.
-/

open Polynomial
open scoped Manifold

noncomputable section

namespace Published2.GilmerMasbaum

open Export Skein BHMV

variable {genera : List ℕ} {R : Type*} [CommRing R] {A : Rˣ}

/-- If `A + A⁻¹ = 1`, then all framed links of a manifold go to `1` under one linear form on the
skein module. -/
theorem exists_linearMap_mk_eq_one (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) :
    ∃ f : SkeinModule (Manifold.Orientation.euclidean 3) R A →ₗ[R] R,
      ∀ L, f (SkeinModule.mk _ R A L) = 1 := by
  have h2 : -((A : R) * A + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) = 1 := by
    have h := congrArg (fun x => x * x) hA
    have h1 := A.mul_inv
    linear_combination -h + 2 * h1
  exact ⟨SkeinModule.lift _ R A (fun _ => 1) (fun _ _ _ => rfl)
    (fun _ _ _ _ => by rw [smul_eq_mul, smul_eq_mul, mul_one, mul_one, hA])
    (fun _ _ _ => by rw [smul_eq_mul, mul_one, h2]), fun L => SkeinModule.lift_mk _ _ _ _ _ _ _ L⟩

/-- If `A + A⁻¹ = 1`, then all framed links of space have the same class. -/
theorem mk_eq_mk_empty (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1)
    (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    SkeinModule.mk (Manifold.Orientation.euclidean 3) R A L =
      SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ∅ := by
  obtain ⟨f, hf⟩ := exists_linearMap_mk_eq_one hA
  have h := hf L
  rw [SkeinModule.mk_eq_bracket_smul, map_smul, hf, smul_eq_mul, mul_one] at h
  rw [SkeinModule.mk_eq_bracket_smul, h, one_smul]

/-- If `A + A⁻¹ = 1`, then all framed links of the handlebodies have the same vector. -/
theorem ofLink_eq_ofLink_empty (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1)
    (L : FramedLink (𝓡 3) (standardHandlebodies genera)) :
    StandardStateSpace.ofLink R A L = StandardStateSpace.ofLink R A ∅ := by
  refine (Submodule.Quotient.eq _).2 ?_
  simp only [StandardStateSpace.radical, Submodule.mem_iInf, LinearMap.mem_ker]
  intro V hV
  rw [map_sub, StandardStateSpace.pairing_mk, StandardStateSpace.pairing_mk, mk_eq_mk_empty hA,
    mk_eq_mk_empty hA (StandardStateSpace.linkWith genera V hV ∅), sub_self]

/-- If `A + A⁻¹ = 1`, then different multiples of the vector of the empty link are different. -/
theorem smul_ofLink_empty_injective (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) :
    Function.Injective fun c : R =>
      c • StandardStateSpace.ofLink R A (∅ : FramedLink (𝓡 3) (standardHandlebodies genera)) := by
  intro c c' h
  obtain ⟨f, hf⟩ := exists_linearMap_mk_eq_one hA
  have h1 : c • SkeinModule.mk (standardHandlebodiesOrientation genera) R A ∅ -
      c' • SkeinModule.mk (standardHandlebodiesOrientation genera) R A ∅ ∈
        StandardStateSpace.radical genera R A := (Submodule.Quotient.eq _).1 h
  simp only [StandardStateSpace.radical, Submodule.mem_iInf, LinearMap.mem_ker] at h1
  have h2 := congrArg f (h1 ∅ (by simp))
  rwa [map_sub, map_smul, map_smul, StandardStateSpace.pairing_mk, map_sub, map_smul, map_smul, hf,
    map_zero, smul_eq_mul, smul_eq_mul, mul_one, mul_one, sub_eq_zero] at h2

/-- If `A + A⁻¹ = 1`, then a framed link coloured by polynomials has the vector of the empty link
times the product of their values at `1`. -/
theorem skeinVector_threadFamily (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) {n : ℕ}
    (P : Fin n → R[X]) (b : Fin n → ℝ × ℝ → standardHandlebodies genera) :
    skeinVector genera R A (threadFamily (standardHandlebodiesOrientation genera) A P b) =
      (∏ i, (P i).eval 1) • StandardStateSpace.ofLink R A ∅ := by
  rw [map_thread]
  refine Eq.trans ?_ (threadSum_pow_sum_smul P 1 (StandardStateSpace.ofLink R A ∅))
  refine congrArg (threadSum P) (funext fun k => ?_)
  rw [one_pow, one_smul]
  exact ofLink_eq_ofLink_empty hA _

end Published2.GilmerMasbaum

end
