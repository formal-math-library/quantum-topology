/-
The derivative of the left multiplication of the fibres of the trivial bundle of a group of units
by a smooth map from the base to the group.
-/
import Canon.Lemmas.Gauge.LieGaugeTransform
import Canon.Lemmas.Gauge.TrivialUnitsBundle

/-!
# Left multiplication of the fibres of the trivial bundle of a group of units

Let `R` be a complete normed algebra over the real numbers, `B` a normed space and `g` a smooth
map from `B` to the group of units `Rˣ`.  The map `(b, a) ↦ (b, g b * a)` of the total space
`B × Rˣ` of the trivial bundle covers the identity of `B` and commutes with the action of `Rˣ` on
the right.

* `PrincipalBundle.mfderiv_gauge_trivialUnits`: the derivative of this map at the point `(b, 1)`
  of the unit section takes the vector `(u, 0)` to `(u, dg u)`.
-/

open scoped Manifold ContDiff

namespace PrincipalBundle

universe u

variable {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {R : Type u} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- The derivative of the map `(b, a) ↦ (b, g b * a)` of the trivial bundle of the units, for a
smooth map `g` from the base to the group, at the point `(b, 1)` takes the horizontal vector
`(u, 0)` to `(u, dg u)`. -/
theorem mfderiv_gauge_trivialUnits {g : B → Rˣ} (hg : ContMDiff 𝓘(ℝ, B) 𝓘(ℝ, R) ∞ g) (b u : B) :
    (mfderiv (𝓘(ℝ, B).prod 𝓘(ℝ, R)) (𝓘(ℝ, B).prod 𝓘(ℝ, R))
      (fun q : B × Rˣ ↦ (q.1, g q.1 * q.2)) (b, 1) ((u, 0) : B × R) : B × R) =
      (u, fderiv ℝ (fun x : B ↦ (g x : R)) b u) := by
  have hg1 : MDifferentiableAt (𝓘(ℝ, B).prod 𝓘(ℝ, R)) 𝓘(ℝ, R) (fun q : B × Rˣ ↦ g q.1)
      ((b, 1) : B × Rˣ) :=
    (hg.comp contMDiff_fst).mdifferentiableAt (by simp)
  have hs : MDifferentiableAt (𝓘(ℝ, B).prod 𝓘(ℝ, R)) 𝓘(ℝ, R) (fun q : B × Rˣ ↦ q.2)
      ((b, 1) : B × Rˣ) :=
    (contMDiff_snd : ContMDiff (𝓘(ℝ, B).prod 𝓘(ℝ, R)) 𝓘(ℝ, R) ∞
      (Prod.snd : B × Rˣ → Rˣ)).mdifferentiableAt (by simp)
  have hmul : MDifferentiableAt (𝓘(ℝ, B).prod 𝓘(ℝ, R)) 𝓘(ℝ, R)
      (fun q : B × Rˣ ↦ g q.1 * q.2) ((b, 1) : B × Rˣ) :=
    ((hg.comp contMDiff_fst).mul (contMDiff_snd : ContMDiff (𝓘(ℝ, B).prod 𝓘(ℝ, R)) 𝓘(ℝ, R) ∞
      (Prod.snd : B × Rˣ → Rˣ))).mdifferentiableAt (by simp)
  have h2 := (hasMFDerivAt_fst (I := 𝓘(ℝ, B)) (I' := 𝓘(ℝ, R)) ((b, 1) : B × Rˣ)).prodMk
    hmul.hasMFDerivAt
  rw [h2.mfderiv]
  refine Prod.ext rfl ?_
  have key := LieGroup.mfderiv_mul_apply (J := 𝓘(ℝ, B).prod 𝓘(ℝ, R)) (I := 𝓘(ℝ, R))
    (g := fun q : B × Rˣ ↦ g q.1) (h := fun q : B × Rˣ ↦ q.2) (x := ((b, 1) : B × Rˣ)) hg1 hs
    ((u, 0) : B × R)
  have e2 : (mfderiv (𝓘(ℝ, B).prod 𝓘(ℝ, R)) 𝓘(ℝ, R) (fun q : B × Rˣ ↦ q.2)
      ((b, 1) : B × Rˣ) ((u, 0) : B × R) : R) = 0 := by
    rw [show (fun q : B × Rˣ ↦ q.2) = Prod.snd from rfl, mfderiv_snd]
    rfl
  have e1 : (mfderiv (𝓘(ℝ, B).prod 𝓘(ℝ, R)) 𝓘(ℝ, R) (fun q : B × Rˣ ↦ g q.1)
      ((b, 1) : B × Rˣ) ((u, 0) : B × R) : R) = (mfderiv 𝓘(ℝ, B) 𝓘(ℝ, R) g b u : R) := by
    have hc := mfderiv_comp (I := 𝓘(ℝ, B).prod 𝓘(ℝ, R)) (I' := 𝓘(ℝ, B)) (I'' := 𝓘(ℝ, R))
      ((b, 1) : B × Rˣ) (g := g) (f := Prod.fst) (hg.mdifferentiableAt (by simp))
      mdifferentiableAt_fst
    rw [show (fun q : B × Rˣ ↦ g q.1) = g ∘ Prod.fst from rfl, hc, mfderiv_fst]
    rfl
  have e3 : ∀ w : R, (mfderiv 𝓘(ℝ, R) 𝓘(ℝ, R) (fun a : Rˣ ↦ a * (1 : Rˣ)) (g b) w : R) = w := by
    intro w
    have h := Units.mfderiv_mul_mul_apply (𝕜 := ℝ) (1 : Rˣ) 1 (g b) w
    rw [show (fun k : Rˣ ↦ 1 * k * 1) = fun a : Rˣ ↦ a * (1 : Rˣ) from
      funext fun k ↦ by rw [one_mul]] at h
    exact h.trans
      (show ((1 : Rˣ) : R) * w * ((1 : Rˣ) : R) = w by rw [Units.val_one, one_mul, mul_one])
  have e4 : (mfderiv 𝓘(ℝ, B) 𝓘(ℝ, R) g b u : R) = fderiv ℝ (fun x : B ↦ (g x : R)) b u := by
    exact (Units.mfderiv_val_comp_apply (hg.mdifferentiableAt (by simp)) u).trans
      (congrArg (fun L : B →L[ℝ] R ↦ L u) mfderiv_eq_fderiv)
  exact key.trans ((congrArg₂ (· + ·) ((e3 _).trans (e1.trans e4))
    ((congrArg (fun y : R ↦ (mfderiv 𝓘(ℝ, R) 𝓘(ℝ, R) (fun c : Rˣ ↦ g b * c) (1 : Rˣ) y : R))
      e2).trans (map_zero _))).trans (add_zero _))

end PrincipalBundle
