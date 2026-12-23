/-
The parity of a handle system, from duality on a kernel.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.EvenLattice
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.KernelGenerators
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.KernelPairing
import Mathlib.RingTheory.ZMod

/-!
# The parity of a handle system, from duality on a kernel

Let classes `a i`, `b i` in the kernel of a map of degree one, with coefficients in a system of
signs, have two times an integral matrix as their intersection numbers, which is modulo two that of
a symplectic basis.  If these classes generate the kernel modulo two, then the sum of the products
of the halves of the squares of the `a i` and the `b i` is even.

## Main results

* `LinearMap.even_sum_mul_of_away_two`: the algebra.
* `HandleCalculus.Gompf.even_sum_mul_of_kernel`: the case of a kernel.
-/

open Submodule Set

/-- **Theorem** (for handle systems). Let `K` be a finitely generated module over `ℤ[1/2]` with a
bilinear form for which every functional is the product with an element. Let `2 * A` be the Gram
matrix of a family that spans `K` up to torsion, where `A` is a symmetric integer matrix that is
modulo `2` the Gram matrix of a symplectic basis and has the diagonal entries `2 k i` and `2 l i`.
Then the sum of the products `k i * l i` is even. -/
theorem LinearMap.even_sum_mul_of_away_two {ι R K : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [Algebra ℤ R] [IsLocalization.Away (2 : ℤ) R] [AddCommGroup K]
    [Module R K] [Module.Finite R K] [Fintype ι] [DecidableEq ι] (h : LinearMap.BilinForm R K)
    (hh : ∀ φ : K →ₗ[R] R, ∃ z, ∀ x, h x z = φ x) (x : ι ⊕ ι → K)
    {A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ} (hA : A.IsSymm) {k l : ι → ℤ}
    (hk : ∀ i, A (.inl i) (.inl i) = 2 * k i) (hl : ∀ i, A (.inr i) (.inr i) = 2 * l i)
    (haa : ∀ i j, Even (A (.inl i) (.inl j))) (hbb : ∀ i j, Even (A (.inr i) (.inr j)))
    (hab : ∀ i j, Odd (A (.inl i) (.inr j)) ↔ i = j) (hx : ∀ i j, h (x i) (x j) = 2 * A i j)
    (hspan : ∀ z, ∃ r : R, r ≠ 0 ∧ r • z ∈ span R (Set.range x)) : Even (∑ i, k i * l i) := by
  obtain ⟨u, hu⟩ : ∃ u : R, u * 2 = 1 := by
    obtain ⟨u, hu⟩ := (IsLocalization.Away.algebraMap_isUnit (S := R) (2 : ℤ)).exists_left_inv
    exact ⟨u, by simpa using hu⟩
  refine QuadraticForm.even_sum_mul_of_isSquare_det hA hk hl haa hbb hab
    (LinearMap.isSquare_abs_det_of_away_two (u • h) (fun φ => ?_) x
      (QuadraticForm.odd_det_of_symplectic hA haa hbb hab) (fun i j => ?_) hspan)
  · obtain ⟨z, hz⟩ := hh φ
    exact ⟨(2 : R) • z, fun x => by
      rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hz, smul_smul, mul_comm, hu,
        one_smul]⟩
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, hx, smul_eq_mul, ← mul_assoc, hu, one_mul]

open Canon Canon.EdgeTwist
open HandleCalculus.Wall (ClosedFour)
open Published2.Links.LocalCoefficients (edgeTwist_ext)

noncomputable section

namespace HandleCalculus.Gompf

variable {M N : ClosedFour} {f : C(M.carrier, N.carrier)} {h : M.carrier ≃ₜ N.carrier}
  {W : Set N.carrier} {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Algebra ℤ R]
  [IsLocalization.Away (2 : ℤ) R]

/-- **The parity of a handle system.**  Here `x` are the classes `a i` and `b i` in the kernel. -/
theorem even_sum_mul_of_kernel (hf : f.Homotopic (h : C(M.carrier, N.carrier))) (hW : IsOpen W)
    {θ : EdgeTwist W ℤ} (hθ : θ = θ.inv)
    (hfin : Module.Finite ℤ (LinearMap.ker (pushHomology θ (f.restrictPreimage W) 2)))
    {θ' : EdgeTwist W R} (hθ' : θ.mapRing (algebraMap ℤ R) = θ')
    (hfin' : Module.Finite R
      (LinearMap.ker (pushHomology θ' (f.restrictPreimage W) 2)))
    (hends : ∀ φ, (θ'.comap (f.restrictPreimage W)).coboundary 2 φ = 0 →
      ∃ ψ, θ'.coboundary 2 ψ ∈
        locallyZero R ⟨Subtype.val, continuous_subtype_val⟩ Wᶜ 3 ∧
      ∃ ξ, φ - (fun σ => ψ ((f.restrictPreimage W).comp σ)) -
        (θ'.comap (f.restrictPreimage W)).coboundary 1 ξ ∈
        locallyZero R ⟨Subtype.val, continuous_subtype_val⟩ (f ⁻¹' W)ᶜ 2)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι ⊕ ι → LinearMap.ker (pushHomology θ (f.restrictPreimage W) 2)}
    (hx : ⊤ ≤ span (ZMod 2) (range
      (kernelMapRing θ (f.restrictPreimage W) (Int.castRingHom (ZMod 2)) 2 ∘ x)))
    {A : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ} {k l : ι → ℤ}
    (hk : ∀ i, A (.inl i) (.inl i) = 2 * k i) (hl : ∀ i, A (.inr i) (.inr i) = 2 * l i)
    (haa : ∀ i j, Even (A (.inl i) (.inl j))) (hbb : ∀ i j, Even (A (.inr i) (.inr j)))
    (hab : ∀ i j, Odd (A (.inl i) (.inr j)) ↔ i = j)
    (hθf : θ.comap (f.restrictPreimage W) = (θ.comap (f.restrictPreimage W)).inv)
    (hA : ∀ i j, twistedForm (hW.preimage f.continuous) hθf (x i).1 (x j).1 = 2 * A i j) :
    Even (∑ i, k i * l i) := by
  subst hθ'
  set φ := algebraMap ℤ R with hφ
  have h1 : θ.mapRing φ = (θ.mapRing φ).inv :=
    (congrArg (fun κ => κ.mapRing φ) hθ).trans (edgeTwist_ext fun _ => map_inv _ _)
  have h2 : (θ.mapRing φ).comap (f.restrictPreimage W) =
      ((θ.mapRing φ).comap (f.restrictPreimage W)).inv :=
    congrArg (fun κ => κ.comap (f.restrictPreimage W)) h1
  let B : LinearMap.BilinForm R
      (LinearMap.ker (pushHomology (θ.mapRing φ) (f.restrictPreimage W) 2)) :=
    (twistedForm (hW.preimage f.continuous) h2).compl₁₂ (Submodule.subtype _) (Submodule.subtype _)
  obtain ⟨s, hs⟩ := exists_rightInverse_of_homotopic hf hW θ (k := 2) (by norm_num)
  have hB : ∀ g : LinearMap.ker (pushHomology (θ.mapRing φ) (f.restrictPreimage W) 2) →ₗ[R] R,
      ∃ z, ∀ y, B y z = g y := fun g => by
    have h3 := exists_twistedForm_eq_of_homotopic (θ := θ.mapRing φ) (η := θ.mapRing φ) hf hW h1 h2
      hends g
    exact h3.elim fun z hz =>
      ⟨⟨z, hz.1⟩, fun y => (twistedForm_symm _ h2 h2 y.1 z).trans (hz.2 y)⟩
  refine LinearMap.even_sum_mul_of_away_two B hB
    (kernelMapRing θ (f.restrictPreimage W) φ 2 ∘ x) ?_ hk hl haa hbb hab (fun i j => ?_)
    (exists_smul_mem_span_kernelMapRing θ (f.restrictPreimage W) (φ := φ) (a := 2)
      (ψ := Int.castRingHom (ZMod 2)) ?_ ?_ two_ne_zero ?_ ?_ ?_ hs hx)
  · refine Matrix.IsSymm.ext fun i j => ?_
    have h3 := (hA j i).symm.trans ((twistedForm_symm _ hθf hθf _ _).trans (hA i j))
    linarith
  · refine (twistedForm_mapRing (hW.preimage f.continuous) hθf φ h2 (x i).1 (x j).1).trans ?_
    rw [hA, map_mul]
    simp [φ]
  · exact ZMod.intCast_surjective
  · exact ZMod.ker_intCastRingHom 2
  · exact fun h => by simpa using Int.isUnit_iff.1 h
  · exact IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors two_ne_zero)
  · intro y
    obtain ⟨⟨a, s, hs⟩, hy⟩ := IsLocalization.surj (Submonoid.powers (2 : ℤ)) y
    exact ⟨a, s, nonZeroDivisors.ne_zero (powers_le_nonZeroDivisors_of_noZeroDivisors two_ne_zero
      hs), (mul_comm _ _).trans hy⟩

end HandleCalculus.Gompf
