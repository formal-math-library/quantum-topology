/-
Homomorphisms of the skein of the annulus given by the degrees of the components.
-/
import Canon.Homfly.FramedAnnulus
import Canon.Lemmas.Homfly.FramedSkein.AnnulusDegree

/-!
# Degrees around the core in the skein of the annulus

## Main results

* `Homfly.FramedAnnulus.hasDegree_braidBands`: the degree of a component of a closed braid.
* `Homfly.FramedAnnulus.exists_degree_algHom`: at `(a, z, δ) = (1, 0, g 0)` the product of a
  function `g` of the degrees is a homomorphism of algebras.
-/

noncomputable section

namespace Homfly.FramedAnnulus

open scoped Manifold ContDiff
open Skein Braid Braid.ClosedBraid

variable {R : Type*} [CommRing R] (a z δ : R) {n : ℕ}

/-- The degree around the core of a component of a closed braid is the length of its cycle. -/
theorem hasDegree_braidBands (w : List (Fin (n - 1) × Bool)) (c : Fin (numCycles (strandPerm w))) :
    HasDegree (fun u => (braidBands w c (u, 0)).1.1)
      (Function.minimalPeriod (strandPerm w) (cycleMin (strandPerm w) c)) := by
  refine ⟨fun u => ClosedBraidBand.angle w (cycleMin (strandPerm w) c) u, ?_, fun u => rfl,
    fun u => ?_⟩
  · unfold ClosedBraidBand.angle
    fun_prop
  · simp only [ClosedBraidBand.angle]
    push_cast
    ring

/-- A function of the degrees around the core gives a homomorphism on the skein at
`(a, z, δ) = (1, 0, g 0)`. -/
theorem exists_degree_algHom (g : ℤ → R) (ha : a = 1) (hz : z = 0) (hδ : δ = g 0) :
    ∃ Φ : FramedSkeinAlgebra Skein.annulusOrientation a z δ →ₐ[R] R,
      ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → (Circle × ℝ) × ℝ)
        (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b) (d : Fin n → ℤ),
        (∀ i, HasDegree (fun u => (b i (u, 0)).1.1) (d i)) →
          Φ (FramedSkein.mk _ a z δ b hb) = ∏ i, g (d i) := by
  subst ha hz hδ
  obtain ⟨Ψ, hΨ⟩ := FramedSkein.exists_degree_functional
    (o := thickenedOrientation Skein.annulusOrientation) (p := fun x => x.1.1)
    (continuous_fst.comp continuous_fst) g
  refine ⟨AlgHom.ofLinearMap Ψ ((hΨ 0 _ _ Fin.elim0 fun i => i.elim0).trans (by simp)) ?_,
    fun n b hb d hd => hΨ n b hb d hd⟩
  intro x y
  have key : (FramedSkeinAlgebra.mul Skein.annulusOrientation 1 0 (g 0)).compr₂ Ψ =
      (LinearMap.mul R R).compl₁₂ Ψ Ψ := by
    refine FramedSkein.hom_ext fun n b hb => FramedSkein.hom_ext fun m c hc => ?_
    choose d hd using fun i => exists_hasDegree_band
      (p := fun x : (Circle × ℝ) × ℝ => x.1.1) (continuous_fst.comp continuous_fst) hb i
    choose d' hd' using fun i => exists_hasDegree_band
      (p := fun x : (Circle × ℝ) × ℝ => x.1.1) (continuous_fst.comp continuous_fst) hc i
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply']
    rw [FramedSkeinAlgebra.mul_mk, hΨ _ _ _ (Fin.append d d') fun i => ?_, hΨ _ _ _ d hd,
      hΨ _ _ _ d' hd', Fin.prod_univ_add]
    · simp
    · induction i using Fin.addCases with
      | left i => simpa using hd i
      | right i => simpa using hd' i
  exact LinearMap.congr_fun (LinearMap.congr_fun key x) y

/-- The values on the core, run either way. -/
theorem prod_degree_core (g : ℤ → R) :
    (∏ c : Fin (numCycles (strandPerm ([] : List (Fin (1 - 1) × Bool)))),
        g (Function.minimalPeriod (strandPerm ([] : List (Fin (1 - 1) × Bool)))
          (cycleMin (strandPerm ([] : List (Fin (1 - 1) × Bool))) c))) = g 1 ∧
      (∏ c : Fin (numCycles (strandPerm ([] : List (Fin (1 - 1) × Bool)))),
        g (-(Function.minimalPeriod (strandPerm ([] : List (Fin (1 - 1) × Bool)))
          (cycleMin (strandPerm ([] : List (Fin (1 - 1) × Bool))) c) : ℤ))) = g (-1) := by
  have hp : ∀ k, Function.minimalPeriod (strandPerm ([] : List (Fin (1 - 1) × Bool))) k = 1 :=
    fun k => Function.minimalPeriod_eq_one_iff_isFixedPt.2 (Subsingleton.elim _ _)
  have hn : numCycles (strandPerm ([] : List (Fin (1 - 1) × Bool))) = 1 := by decide
  simp only [hp, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hn, pow_one,
    Nat.cast_one]
  exact ⟨trivial, trivial⟩

end Homfly.FramedAnnulus
