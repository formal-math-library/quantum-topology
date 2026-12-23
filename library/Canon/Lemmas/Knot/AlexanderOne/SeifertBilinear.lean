/-
The Seifert form as a bilinear form on classes, and its value on paired curves.
-/
import Canon.Lemmas.Knot.SeifertUnimodular
import Canon.Lemmas.Surface.PairedCurves.Basic
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm

/-!
# The Seifert form on classes

Read in the basis of the classes of the curves `a i`, a Seifert matrix `S` is a bilinear form on
the first homology.  The linking numbers of smooth closed curves with push-offs are its values on
their classes, and `S - Sᵀ` is a standard symplectic form, up to signs, on paired curves.

## Main results

* `Knot.eventually_curveLinkingNumber_eq_toLinearMap₂`: the linking numbers of a family.
* `Knot.exists_signs_toLinearMap₂_sub_transpose`: the shape on paired curves.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Knot

variable {F C : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- **The Seifert form on classes.**  The linking number of one of finitely many smooth closed
curves with the push-off of another is the value of the matrix `S` on their classes. -/
theorem eventually_curveLinkingNumber_eq_toLinearMap₂ (hF : IsCompact F)
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p)
    (hν : ContDiff ℝ ∞ ν) (hunit : ∀ p ∈ F, ‖ν p‖ = 1)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0)
    {x₀ : F} {r : ℕ} (a : Fin r → C(Circle, F)) (γ : Fin r → FundamentalGroup F x₀)
    (hrep : ∀ i, FundamentalGroup.RepresentsLoop (γ i) (a i))
    (hsm : ∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (b : Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup F x₀))))
    (hb : ∀ i, b i = Additive.ofMul (Abelianization.of (γ i)))
    (S : Matrix (Fin r) (Fin r) ℤ)
    (hS : IsSeifertMatrix.OfCurves ν
      (fun i t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) S)
    {ι : Type*} [Fintype ι] (c : ι → C(Circle, F)) (u : ι → FundamentalGroup F x₀)
    (hu : ∀ x, FundamentalGroup.RepresentsLoop (u x) (c x))
    (hc : ∀ x, ContDiff ℝ ∞ fun t : ℝ => (c x (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x y,
      curveLinkingNumber (fun t => (c x (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
          (IsSeifertMatrix.pushOff ν ε
            fun t => (c y (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) =
        Matrix.toLinearMap₂ b b S (Additive.ofMul (Abelianization.of (u x)))
          (Additive.ofMul (Abelianization.of (u y))) := by
  classical
  let e := Fintype.equivFin ι
  set P : Matrix (Fin r) (Fin (Fintype.card ι)) ℤ :=
    fun j i => b.repr (Additive.ofMul (Abelianization.of (u (e.symm i)))) j with hP
  have key := eventually_curveLinkingNumber_eq_sum hF hint hedge hν hunit ho a γ hrep hsm
    (fun i => c (e.symm i)) (fun i => u (e.symm i)) (fun i => hu _) (fun i => hc _) P fun i => by
      simp only [hP, ← hb]
      exact (b.sum_repr _).symm
  filter_upwards [key, hS] with ε hε hSε x y
  have h := hε (e x) (e y)
  simp only [Equiv.symm_apply_apply] at h
  refine h.trans ?_
  rw [Matrix.toLinearMap₂_apply]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  rw [hSε j l]
  simp only [hP, Equiv.symm_apply_apply, smul_eq_mul]
  unfold IsSeifertMatrix.pushOff
  ring

/-- **The antisymmetrised Seifert form on paired curves** is the standard symplectic form, up to
a sign on each pair. -/
theorem exists_signs_toLinearMap₂_sub_transpose (hF : IsCompact F)
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p)
    (hν : ContDiff ℝ ∞ ν) (hunit : ∀ p ∈ F, ‖ν p‖ = 1)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0)
    {x₀ : F} {r : ℕ} (a : Fin r → C(Circle, F)) (γ : Fin r → FundamentalGroup F x₀)
    (hrep : ∀ i, FundamentalGroup.RepresentsLoop (γ i) (a i))
    (hsm : ∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (b : Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup F x₀))))
    (hb : ∀ i, b i = Additive.ofMul (Abelianization.of (γ i)))
    (S : Matrix (Fin r) (Fin r) ℤ)
    (hS : IsSeifertMatrix.OfCurves ν
      (fun i t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) S)
    {g : ℕ} (c : Fin g ⊕ Fin g → C(Circle, F))
    (hc : Surface.IsPairedCurves 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) fun x =>
      (⟨Subtype.val, continuous_subtype_val⟩ : C(F, EuclideanSpace ℝ (Fin 3))).comp (c x))
    (u : Fin g ⊕ Fin g → FundamentalGroup F x₀)
    (hu : ∀ x, FundamentalGroup.RepresentsLoop (u x) (c x)) :
    ∃ σ : Fin g → ℤ, (∀ k, σ k = 1 ∨ σ k = -1) ∧ ∀ x y,
      Matrix.toLinearMap₂ b b (S - S.transpose) (Additive.ofMul (Abelianization.of (u x)))
          (Additive.ofMul (Abelianization.of (u y))) =
        (Matrix.fromBlocks 0 (Matrix.diagonal σ) (-Matrix.diagonal σ) 0 :
          Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) x y := by
  have hcsm : ∀ x, ContDiff ℝ ∞ fun t : ℝ => (c x (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) :=
    fun x => (hc.contMDiff x).contDiff
  have hcross : ∀ k, ∃ s₀ t₀ : ℝ,
      (c (.inl k) (Circle.exp s₀) : EuclideanSpace ℝ (Fin 3)) = c (.inr k) (Circle.exp t₀) ∧
      (∀ s t : ℝ, (c (.inl k) (Circle.exp s) : EuclideanSpace ℝ (Fin 3)) =
          c (.inr k) (Circle.exp t) →
        (∃ m : ℤ, s = s₀ + m * (2 * Real.pi)) ∧ ∃ n : ℤ, t = t₀ + n * (2 * Real.pi)) ∧
      LinearIndependent ℝ
        ![deriv (fun t : ℝ => (c (.inl k) (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) s₀,
          deriv (fun t : ℝ => (c (.inr k) (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) t₀] := by
    intro k
    obtain ⟨s₀, t₀, h, honly, hli⟩ := hc.cross k
    refine ⟨s₀, t₀, h, fun s t hst => ?_, ?_⟩
    · obtain ⟨hs, ht⟩ := honly _ _ hst
      exact ⟨Circle.exp_eq_exp.1 hs, Circle.exp_eq_exp.1 ht⟩
    · rwa [Surface.circleVelocity_normedSpace, Surface.circleVelocity_normedSpace] at hli
  obtain ⟨σ, hσ, hev⟩ := exists_eventually_pushOff_sub_eq_fromBlocks hF hint hedge hν hunit ho
    (α := fun k => c (.inl k)) (β := fun k => c (.inr k)) (fun k => hcsm _) (fun k => hcsm _)
    hcross fun k l hkl z w =>
      ⟨hc.disjoint (.inl k) (.inl l) hkl z w, hc.disjoint (.inl k) (.inr l) hkl z w,
        hc.disjoint (.inr k) (.inr l) hkl z w⟩
  have hlk := eventually_curveLinkingNumber_eq_toLinearMap₂ hF hint hedge hν hunit ho a γ hrep
    hsm b hb S hS c u hu hcsm
  obtain ⟨ε, h1, h2⟩ := (hev.and hlk).exists
  refine ⟨σ, hσ, fun x y => ?_⟩
  have hcc : Sum.elim (fun k => c (.inl k)) (fun k => c (.inr k)) = c := Sum.elim_comp_inl_inr c
  rw [← h1 x y, hcc, h2 x y, h2 y x]
  simp only [map_sub, LinearMap.sub_apply, Matrix.toLinearMap₂_apply, Matrix.transpose_apply]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => smul_comm _ _ _

end Knot
