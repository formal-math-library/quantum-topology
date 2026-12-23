/-
Velocities of families of homomorphisms.
-/
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.LevelTangent
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Velocities of families of homomorphisms

For a family of homomorphisms to a Lie group whose values on generators depend differentiably on
a parameter, the right logarithmic derivatives of the values form a twisted cocycle, fixed by its
values on the generators; the velocity of a point of `G` under conjugation is a coboundary.

## Main results

* `LieGroup.mdifferentiableAt_hom_apply`, `LieGroup.rightMomentDeriv_hom_mul`.
* `LieGroup.eq_of_cocycle_of_generators`: cocycles agreeing on generators agree.
* `LieGroup.rightMomentDeriv_conj`: the velocity of conjugation.
* `LieGroup.eq_of_rightMomentDeriv_eq`: the right logarithmic derivative fixes the derivative.
-/

open Set Function
open scoped Manifold ContDiff

universe u v w

noncomputable section

namespace LieGroup

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {F K : Type w} {M : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} [TopologicalSpace M] [ChartedSpace K M]
  {π : Type*} [Group π] {α : Type*} {s : α → π}

/-- The values of a family of homomorphisms are differentiable when those on generators are. -/
theorem mdifferentiableAt_hom_apply {φ : M → π →* G} {x : M}
    (hs : Surjective (FreeGroup.lift s))
    (hφ : ∀ i, MDifferentiableAt J I (fun y => φ y (s i)) x) (γ : π) :
    MDifferentiableAt J I (fun y => φ y γ) x := by
  obtain ⟨w, rfl⟩ := hs γ
  have hinv : ∀ {f : M → G}, MDifferentiableAt J I f x → MDifferentiableAt J I f⁻¹ x :=
    fun hf => ((contMDiffAt_id.inv).mdifferentiableAt (n := ∞) (by simp)).comp x hf
  induction w using FreeGroup.induction_on with
  | C1 => simpa using mdifferentiableAt_const (c := (1 : G))
  | of i => simpa using hφ i
  | inv_of i hi =>
    have e : (fun y => φ y (FreeGroup.lift s (FreeGroup.of i)⁻¹)) =
        (fun y => φ y (FreeGroup.lift s (FreeGroup.of i)))⁻¹ := funext fun y => by simp
    exact e ▸ hinv hi
  | mul p q hp hq =>
    have e : (fun y => φ y (FreeGroup.lift s (p * q))) =
        fun y => φ y (FreeGroup.lift s p) * φ y (FreeGroup.lift s q) := funext fun y => by simp
    exact e ▸ ((contMDiff_mul I ∞).mdifferentiableAt (by simp)).comp x (hp.prodMk hq)

/-- The velocities of a family of homomorphisms form a cocycle. -/
theorem rightMomentDeriv_hom_mul {φ : M → π →* G} {x : M}
    (hφ : ∀ γ, MDifferentiableAt J I (fun y => φ y γ) x) (v : TangentSpace J x) (γ δ : π) :
    rightMomentDeriv I J (fun y => φ y (γ * δ)) x v =
      rightMomentDeriv I J (fun y => φ y γ) x v +
        adjointEquiv I (φ x γ) (rightMomentDeriv I J (fun y => φ y δ) x v) := by
  rw [show (fun y => φ y (γ * δ)) = (fun y => φ y γ) * fun y => φ y δ from
    funext fun y => map_mul _ _ _]
  exact rightMomentDeriv_mul (hφ γ) (hφ δ) v

/-- Twisted cocycles that agree on generators agree. -/
theorem eq_of_cocycle_of_generators {ψ : π →* G} (hs : Surjective (FreeGroup.lift s))
    {U V : π → E} (hU : ∀ γ δ, U (γ * δ) = U γ + adjointEquiv I (ψ γ) (U δ))
    (hV : ∀ γ δ, V (γ * δ) = V γ + adjointEquiv I (ψ γ) (V δ)) (h : ∀ i, U (s i) = V (s i))
    (γ : π) : U γ = V γ := by
  have hU1 := Goldman.cocycle_one (ρ := (adjointModelRep G I).comp ψ) hU
  have hV1 := Goldman.cocycle_one (ρ := (adjointModelRep G I).comp ψ) hV
  obtain ⟨w, rfl⟩ := hs γ
  induction w using FreeGroup.induction_on with
  | C1 => rw [map_one, hU1, hV1]
  | of i => simpa using h i
  | inv_of i hi =>
    rw [map_inv, Goldman.cocycle_inv (ρ := (adjointModelRep G I).comp ψ) hU, hi,
      ← Goldman.cocycle_inv (ρ := (adjointModelRep G I).comp ψ) hV]
  | mul p q hp hq => rw [map_mul, hU, hV, hp, hq]

/-- The velocity of `h ↦ h y h⁻¹` along `ξ` is `ξ - Ad y ξ`. -/
theorem rightMomentDeriv_conj [FiniteDimensional ℝ E] (y : G) (ξ : E) :
    rightMomentDeriv I I (id : G → G) y (mfderiv I I (fun h : G => h * y * h⁻¹) 1 ξ) =
      ξ - adjointEquiv I y ξ := by
  let a : MulAction G G := MulAction.compHom G (ConjAct.toConjAct (G := G)).toMonoidHom
  let _ : SMul G G := a.toSMul
  have : ContMDiffSMul I I ∞ G G :=
    ⟨((contMDiff_fst (I := I) (J := I)).mul contMDiff_snd).mul contMDiff_fst.inv⟩
  exact rightMomentDeriv_infinitesimalAt (Φ := id) (x := y) mdifferentiableAt_id (fun g => rfl) ξ

/-- The right logarithmic derivative of a map fixes its derivative. -/
theorem eq_of_rightMomentDeriv_eq {Φ : M → G} {x : M} (hΦ : MDifferentiableAt J I Φ x)
    {u : TangentSpace J x} {z : TangentSpace I (Φ x)}
    (h : rightMomentDeriv I J Φ x u = rightMomentDeriv I I (id : G → G) (Φ x) z) :
    mfderiv J I Φ x u = z := by
  have h' : rightMomentDeriv I I (id : G → G) (Φ x) (mfderiv J I Φ x u - z) = 0 := by
    rw [map_sub, sub_eq_zero, ← h]
    exact (rightMomentDeriv_comp (Φ := id) (f := Φ) mdifferentiableAt_id hΦ u).symm
  rw [rightMomentDeriv_eq_zero_iff, mfderiv_id] at h'
  exact sub_eq_zero.1 h'

end LieGroup

end
