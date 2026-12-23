/-
The linking numbers of curves with curves pushed off a surface, as a bilinear form.
-/
import Canon.Knot.SeifertMatrix
import Canon.Lemmas.Knot.HandcuffGenus
import Canon.Lemmas.Knot.SeifertForm
import Canon.Lemmas.Knot.SeifertMatrixHandle
import Canon.Lemmas.Knot.SeifertMatrixPushOff
import Canon.Lemmas.Surface.TypeCompact
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# The bilinear form of a Seifert surface

The linking number of a closed curve of an oriented Seifert surface with the push-off of another
one is the value of a bilinear form at their classes in the first homology.
-/

open scoped Manifold ContDiff Topology

namespace Published2.SeifertForm

open Knot

variable {n r : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {x₀ : F}

/-- If smooth closed curves of an oriented Seifert surface represent a basis of its first homology,
there is a bilinear form on the first homology whose value at the classes of two smooth closed
curves is the linking number of the first with the push-off of the second. -/
theorem exists_bilinForm (h : IsSeifertMatrix.IsOrientedSurface L F ν) (a : Fin r → C(Circle, F))
    (b : Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup F x₀))))
    (hsm : ∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (hrep : ∀ i, ∃ g : FundamentalGroup F x₀, FundamentalGroup.RepresentsLoop g (a i) ∧
      b i = Additive.ofMul (Abelianization.of g)) :
    ∃ V : LinearMap.BilinForm ℤ (Additive (Abelianization (FundamentalGroup F x₀))),
      ∀ (a₁ a₂ : C(Circle, F)) (g₁ g₂ : FundamentalGroup F x₀),
        ContDiff ℝ ∞ (fun t : ℝ => (a₁ (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) →
        ContDiff ℝ ∞ (fun t : ℝ => (a₂ (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) →
        FundamentalGroup.RepresentsLoop g₁ a₁ → FundamentalGroup.RepresentsLoop g₂ a₂ →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          V (Additive.ofMul (Abelianization.of g₁)) (Additive.ofMul (Abelianization.of g₂)) =
            curveLinkingNumber (fun t => a₁ (Circle.exp t))
              (IsSeifertMatrix.pushOff ν ε fun t => a₂ (Circle.exp t)) := by
  choose g hg hb using hrep
  obtain ⟨⟨k, hk⟩, hint, hedge, hν, hunit, hperp⟩ := id h
  have hc : CompactSpace F := hk.compactSpace
  have hoff : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ F, p + ε • ν p ∉ F :=
    eventually_forall_add_smul_notMem (isCompact_iff_compactSpace.2 hc) hint hedge
      hν.continuous.continuousOn hunit fun γ w hγ hw => (hperp γ w hγ hw).1
  choose m hm using fun i j => exists_eventually_curveLinkingNumber_add_smul_eq hν hoff
    (hsm i) (hsm j) (fun t => by simp only [Circle.periodic_exp t])
    (fun t => by simp only [Circle.periodic_exp t]) (fun t => (a i (Circle.exp t)).2)
    (fun t => (a j (Circle.exp t)).2)
  refine ⟨Matrix.toBilin b (Matrix.of m), fun a₁ a₂ g₁ g₂ h₁ h₂ hg₁ hg₂ => ?_⟩
  let a' : Fin 2 → C(Circle, F) := ![a₁, a₂]
  let g' : Fin 2 → FundamentalGroup F x₀ := ![g₁, g₂]
  have hrep' : ∀ i, FundamentalGroup.RepresentsLoop (g' i) (a' i) :=
    Fin.forall_fin_two.2 ⟨hg₁, hg₂⟩
  have hsm' : ∀ i, ContDiff ℝ ∞ fun t : ℝ => (a' i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) :=
    Fin.forall_fin_two.2 ⟨h₁, h₂⟩
  let P : Matrix (Fin r) (Fin 2) ℤ := fun j i =>
    b.repr (Additive.ofMul (Abelianization.of (g' i))) j
  have hP : ∀ i, Additive.ofMul (Abelianization.of (g' i)) =
      ∑ j, P j i • Additive.ofMul (Abelianization.of (g j)) := fun i => by
    simp only [← hb, P]
    exact (b.sum_repr _).symm
  have hall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j, curveLinkingNumber
      (fun t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
      (fun t => (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) + ε • ν (a j (Circle.exp t))) =
        m i j := Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => hm i j
  filter_upwards [hall, eventually_curveLinkingNumber_eq_sum (isCompact_iff_compactSpace.2 hc) hint
    hedge hν hunit (fun γ w hγ hw => (hperp γ w hγ hw).1) a g hg hsm a' g' hrep' hsm' P hP]
    with ε hε hε'
  refine Eq.trans ?_ (hε' 0 1).symm
  rw [Matrix.toBilin_apply]
  simp only [hε]
  rfl

/-- The torus with one hole is an oriented Seifert surface of the unknot. -/
theorem isOrientedSurface_handleSurface :
    IsSeifertMatrix.IsOrientedSurface unknot handleSurface handleNormal :=
  ⟨Handcuff.isSeifertSurface_unknot_handleSurface.1,
    Handcuff.isSeifertSurface_unknot_handleSurface.2.1,
    Handcuff.isSeifertSurface_unknot_handleSurface.2.2, contDiff_handleNormal,
    fun _ hp => norm_handleNormal hp.1, fun _ _ hγ hw => handleSurface_velocity hγ hw⟩

end Published2.SeifertForm
