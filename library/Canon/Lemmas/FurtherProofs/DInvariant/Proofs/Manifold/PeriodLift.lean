import Canon.Manifold.Period
import Mathlib.Topology.Homotopy.Lifting

/-!
# Maps to the circle of class zero

A map `F` from a path connected, locally path connected space to the unit circle whose class in
`H¹(X; ℤ) = Hom(H₁(X), ℤ)` is zero is `exp (2 π i g)` for a continuous real function `g`: the
loops of the space lift to loops of the line, so the map lifts through the covering of the
circle by the line.  Hence two maps of the same class differ by such a factor.

## Main results

* `FurtherProofs.DInvariant.AlgebraicTopology.exists_real_lift_of_isWindingHom_zero`: a map of
  class zero is `exp (2 π i g)`.
-/

universe u

open CategoryTheory

namespace FurtherProofs.DInvariant.AlgebraicTopology

open _root_.AlgebraicTopology

variable {X : Type u} [TopologicalSpace X]
  {α₁ α₂ : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) →+ ℤ}

/-- A map to the unit circle of class zero, on a path connected and locally path connected
space, is `exp (2 π i g)` for a continuous real function `g`. -/
theorem exists_real_lift_of_isWindingHom_zero [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] {F : X → ℂ}
    (h : IsWindingHom F (0 : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) →+ ℤ)) :
    ∃ g : C(X, ℝ), ∀ x, F x = Complex.exp (2 * Real.pi * g x * Complex.I) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  let f : C(X, Circle) :=
    ⟨fun x => ⟨F x, mem_sphere_zero_iff_norm.2 (h.2.1 x)⟩, h.1.subtype_mk _⟩
  obtain ⟨a₀⟩ : Nonempty X := inferInstance
  -- two lifts of paths with the same ends have the same end
  have key : ∀ γ γ' : C(unitInterval, X), ∀ Γ Γ' : C(unitInterval, ℝ), γ 0 = a₀ → γ' 0 = a₀ →
      Γ 0 = Complex.arg (f a₀) → Γ' 0 = Complex.arg (f a₀) → Circle.exp ∘ Γ = f.comp γ →
      Circle.exp ∘ Γ' = f.comp γ' → γ 1 = γ' 1 → Γ 1 = Γ' 1 := by
    intro γ γ' Γ Γ' hγ hγ' hΓ hΓ' hl hl' h1
    have hexp : Circle.exp (Γ 1 - Γ' 1) = 1 := by
      have e1 : Circle.exp (Γ 1) = f (γ 1) := congrFun hl 1
      have e2 : Circle.exp (Γ' 1) = f (γ' 1) := congrFun hl' 1
      rw [sub_eq_add_neg, Circle.exp_add, Circle.exp_neg, e1, e2, h1, mul_inv_cancel]
    let p : Path a₀ (γ 1) := ⟨γ, hγ, rfl⟩
    let p' : Path a₀ (γ 1) := ⟨γ', hγ', h1.symm⟩
    let q : Path (Complex.arg (f a₀)) (Γ 1) := ⟨Γ, hΓ, rfl⟩
    let q' : Path (Complex.arg (f a₀) + (Γ 1 - Γ' 1)) (Γ 1) :=
      ⟨⟨fun t => Γ' t + (Γ 1 - Γ' 1), Γ'.continuous.add continuous_const⟩,
        by show Γ' 0 + (Γ 1 - Γ' 1) = _; rw [hΓ'],
        by show Γ' 1 + (Γ 1 - Γ' 1) = _; ring⟩
    have hlift : ∀ t, f ((p.trans p'.symm) t) = Circle.exp ((q.trans q'.symm) t) := by
      intro t
      rw [Path.trans_apply, Path.trans_apply]
      split_ifs with ht
      · exact (congrFun hl _).symm
      · show f (γ' _) = Circle.exp (Γ' _ + (Γ 1 - Γ' 1))
        rw [Circle.exp_add, hexp, mul_one]
        exact (congrFun hl' _).symm
    let e := stdSimplexHomeomorphUnitInterval
    let σ : C(stdSimplex ℝ (Fin 2), X) :=
      ⟨fun s => (p.trans p'.symm) (e s), (p.trans p'.symm).continuous.comp e.continuous⟩
    let θ : C(stdSimplex ℝ (Fin 2), ℝ) :=
      ⟨fun s => (q.trans q'.symm) (e s) / (2 * Real.pi),
        ((q.trans q'.symm).continuous.comp e.continuous).div_const _⟩
    have e0 : e (stdSimplex.vertex 0) = 0 := rfl
    have e1 : e (stdSimplex.vertex 1) = 1 := rfl
    have hσ : σ (stdSimplex.vertex 0) = σ (stdSimplex.vertex 1) := by
      show (p.trans p'.symm) (e _) = (p.trans p'.symm) (e _)
      rw [e0, e1, Path.source, Path.target]
    have hθ : ∀ s, F (σ s) = Complex.exp (2 * Real.pi * θ s * Complex.I) := by
      intro s
      have h2 : (f ((p.trans p'.symm) (e s)) : ℂ) =
          Complex.exp (((q.trans q'.symm) (e s) : ℝ) * Complex.I) := by
        rw [hlift (e s), Circle.coe_exp]
      show (f ((p.trans p'.symm) (e s)) : ℂ) = Complex.exp
        (2 * Real.pi * (((q.trans q'.symm) (e s) / (2 * Real.pi) : ℝ) : ℂ) * Complex.I)
      rw [h2]
      congr 1
      push_cast
      field_simp
    have h3 := h.2.2 σ θ hσ hθ
    have h5 : θ (stdSimplex.vertex 1) - θ (stdSimplex.vertex 0) =
        (Γ 1 - Γ' 1) / (2 * Real.pi) := by
      show (q.trans q'.symm) (e _) / (2 * Real.pi) - (q.trans q'.symm) (e _) / (2 * Real.pi) = _
      rw [e0, e1, Path.source, Path.target]
      ring
    have h6 : (Γ 1 - Γ' 1) / (2 * Real.pi) = 0 := h5.symm.trans (h3.symm.trans Int.cast_zero)
    have h7 : Γ 1 - Γ' 1 = 0 := by
      rcases div_eq_zero_iff.1 h6 with h8 | h8
      · exact h8
      · exact absurd h8 (by positivity)
    linarith
  obtain ⟨G, ⟨-, hG⟩, -⟩ := isLocalHomeomorph_circleExp.existsUnique_continuousMap_lifts f a₀
    (Complex.arg (f a₀)) (Circle.exp_arg _) (fun γ hγ => by
      obtain ⟨Γ, hΓ, hΓ0⟩ := Circle.isCoveringMap_exp.exists_path_lifts (f.comp γ)
        (Complex.arg (f a₀)) (by rw [ContinuousMap.comp_apply, hγ, Circle.exp_arg])
      exact ⟨Γ, hΓ0, hΓ⟩) key
  refine ⟨⟨fun x => G x / (2 * Real.pi), G.continuous.div_const _⟩, fun x => ?_⟩
  have h2 : (f x : ℂ) = Complex.exp ((G x : ℝ) * Complex.I) := by
    rw [← congrFun hG x]
    exact Circle.coe_exp _
  show (f x : ℂ) = Complex.exp (2 * Real.pi * ((G x / (2 * Real.pi) : ℝ) : ℂ) * Complex.I)
  rw [h2]
  congr 1
  push_cast
  field_simp

end FurtherProofs.DInvariant.AlgebraicTopology
