/-
The algebra of Ginzburg and Kazhdan with two legs is a cotangent bundle.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Algebra
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Covariants.CotangentBundle
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Gradient.Involution
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Section.InvariantSection
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Slice.Opposite

/-!
# The algebra with two legs

Let `S` be the Kostant slice of a principal triple and `θ` its involution.  The balanced functions
on `G² × S` are the functions on `T*G`, with the second leg read through `θ`; the functions on the
base are those of `g 0 * θ (g 1)⁻¹`, whose brackets vanish.

## Main results

* `FurtherTheory.GinzburgKazhdan.isCotangent_balancedAlgebra`: the statement above.
-/

noncomputable section

open ComplexAlgebraicGroup HopfAlgebra GarsideBaxter.MooreTachikawa LieAlgebra WithConv

namespace FurtherTheory.GinzburgKazhdan

variable {G : ComplexAlgebraicGroup} [IsSemisimple ℂ G.LieAlg] [Algebra.Smooth ℂ G.functions]
  {e h f : G.LieAlg} (hehf : IsPrincipalSl2Triple e h f) {θ : GroupInvolution G}

/-- The two brackets of functions of `g * θ (g')⁻¹` in one variable are opposite. -/
theorem bundlePoisson_quotient_add (hθf : θ.lie f = -f)
    (hθ : ∀ s ∈ kostantSlice hehf, ∀ x, s (θ.lie x) = -s x) (φ φ' : G.functions)
    (g g' : PointGroup G) (s : kostantSlice hehf) :
    ((bundlePoisson hehf).bracket
        (bundleMap _ (baseFunction (rightShift (pointHom θ g')⁻¹.ofConv φ)))
        (bundleMap _ (baseFunction (rightShift (pointHom θ g')⁻¹.ofConv φ')))).1 (g, s) +
      ((bundlePoisson hehf).bracket
        (bundleMap _ (baseFunction (θ.hom (antipode ℂ (leftShift g.ofConv φ)))))
        (bundleMap _ (baseFunction
          (θ.hom (antipode ℂ (leftShift g.ofConv φ')))))).1 (g', s) = 0 := by
  have key : ∀ (φ : G.functions) y, (unitDerivative y fun h ↦
      (g' * h).ofConv (θ.hom (antipode ℂ (leftShift g.ofConv φ)))) =
        -unitDerivative (θ.lie y) fun h ↦
          (g * h).ofConv (rightShift (pointHom θ g')⁻¹.ofConv φ) := fun φ y ↦ by
    rw [unitDerivative_mul g, unitDerivative_eq (f := θ.hom (antipode ℂ
      (leftShift g.ofConv (rightShift (pointHom θ g')⁻¹.ofConv φ)))) fun h ↦ ?_]
    · rw [← θ.toForm_lie, PointDerivation.toForm_antipode]
      rfl
    · change ((pointHom θ (g' * h))⁻¹).ofConv (leftShift g.ofConv φ) =
        ((pointHom θ h)⁻¹).ofConv (leftShift g.ofConv (rightShift (pointHom θ g')⁻¹.ofConv φ))
      rw [apply_leftShift, apply_leftShift, apply_rightShift]
      simp [mul_assoc]
  exact bundlePoisson_add_eq_zero hehf hθf hθ (key φ) (key φ') s

variable [ConnectedSpace (PrimeSpectrum G.functions)]

/-- **The algebra with two legs is a cotangent bundle** when the second leg acts through the
involution of the triple. -/
theorem isCotangent_balancedAlgebra (hθf : θ.lie f = -f)
    (hθF : ∀ F ∈ (lieAdjointRepresentation ℂ G.functions).polynomialInvariantFunctions,
      ∀ x, F (θ.lie x) = F (-x))
    (hθ : ∀ s ∈ kostantSlice hehf, ∀ x, s (θ.lie x) = -s x) {u : Unit ⊕ Unit ≃ Fin 2}
    (hu : u (.inl ()) = 0) :
    (twist θ ((balancedAlgebra hehf (Fin 2)).reindex u) Sum.isRight).split.IsCotangent := by
  obtain ⟨N, x, hx, hS⟩ := KostantSection.exists_isInvariantSection hehf
  have hθS (s : kostantSlice hehf) (y : G.LieAlg) (hy : ∀ z, s.1 ⁅y, z⁆ = 0) : θ.lie y = -y :=
    lie_eq_neg_of_mem_kostantSlice hehf hθF hθ s.2 hy
  have h0 (φ : G.functions) (g : Fin 2 → PointGroup G) (s : kostantSlice hehf) :
      legFunction hehf 0 0 g s (cotangentEquiv hx hS hθS (baseFunction φ)) =
          bundleMap _ (baseFunction (rightShift (pointHom θ (g 1))⁻¹.ofConv φ)) ∧
        legFunction hehf 0 1 g s (cotangentEquiv hx hS hθS (baseFunction φ)) =
          bundleMap _ (baseFunction (θ.hom (antipode ℂ (leftShift (g 0).ofConv φ)))) := by
    refine ⟨Subtype.ext (funext fun y ↦ ?_), Subtype.ext (funext fun y ↦ ?_)⟩
    · rw [legFunction_self, coe_cotangentEquiv, cotangentHom_base, bundleMap_apply,
        cotangentEval_baseFunction, apply_rightShift]
      simp
    · rw [legFunction_of_ne hehf one_ne_zero, coe_cotangentEquiv, cotangentHom_base,
        bundleMap_apply, cotangentEval_baseFunction]
      change _ = ((pointHom θ y.1)⁻¹).ofConv (leftShift (g 0).ofConv φ)
      rw [apply_leftShift]
      simp
  refine isCotangent_of_algEquiv (X := balancedAlgebra hehf (Fin 2)) hx hS hθS (fun s ↦ hθ s s.2)
    AlgEquiv.refl (fun a g ↦ balancedAlgebra_act_apply hehf a (toConv g))
    (fun a ξ ↦ funext₂ (balancedAlgebra_comoment_apply hehf a ξ))
    (fun φ φ' ↦ Subtype.ext (funext₂ fun g s ↦ ?_)) hu
  refine (balancedPoisson_apply hehf 0 (cotangentEquiv hx hS hθS (baseFunction φ))
    (cotangentEquiv hx hS hθS (baseFunction φ')) g s).trans ?_
  rw [Fin.sum_univ_two, (h0 φ g s).1, (h0 φ g s).2, (h0 φ' g s).1, (h0 φ' g s).2]
  exact bundlePoisson_quotient_add hehf hθf hθ φ φ' (g 0) (g 1) s

end FurtherTheory.GinzburgKazhdan

end
