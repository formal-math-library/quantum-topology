/-
Derived tensor products through a zigzag inside a box.
-/
import Canon.Lemmas.FloerLinks.Webster.Moves.AppendedComposite
import Canon.Lemmas.FloerLinks.Webster.Moves.DerivedRegular

/-!
# A zigzag inside a box, on derived categories

If a cut resolution of a box tensored with a module of the box has, as its only homology, a line
at the cut `t` spanned by an element of degree `-a`, then the derived tensor products with the two
bimodules of a zigzag through this box compose to the shift `(a)[t]`.

## Main results

* `FloerLinks.Webster.BoxBeside.nonempty_zigzag_comp_shift_iso`
-/

universe u v

open CategoryTheory MulOpposite
open RightGradedModuleCat RightGradedModuleCat.GradedBimodule

noncomputable section

namespace FloerLinks.Webster

attribute [local instance] tensorLeftModule tensorRightModule

open KLR KLR.CupCap QuantumGroup FoamCat.Webster

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {l l' : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I} {ls' : Fin l' → I → ℕ} {ν' : Multiset I}
  {P : Type max u v} [Ring P] [Algebra k P] {𝒟 : ℤ → Submodule k P} [GradedAlgebra 𝒟]
  {ι : P →ₙₐ[k] TensorProductAlgebra Q ls' ν'} {L : RightGradedModuleCat 𝒟 ℤ}
  {M : GradedModuleCatB 𝒟}
  {X : GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ}
  {Y : GradedBimodule (grading C Q D ls' ν') (grading C Q D ls ν) ℤ}

namespace BoxBeside

/-- **A zigzag inside a box is a shift.** -/
theorem nonempty_zigzag_comp_shift_iso (hX : BoxBeside ι L X)
    (hY : CrossBeside ι (unitBox k (TensorProductAlgebra Q ls ν)) (pointBimodule M) Y)
    (hι : ∀ n, ∀ p ∈ 𝒟 n, ι p ∈ grading C Q D ls' ν' n)
    [Module.Projective P (BesideStrip ι)]
    (hrest : ∀ x : TensorProductAlgebra Q ls ν, ∃ c, (∀ p, c * ι p = ι p * c) ∧
      (∀ m, x • hX.pr m = op c • hX.pr m) ∧
      ∀ m, c • hY.κ m = op x • hY.κ m)
    {t : ℕ} (Q₀ : RightCutResolution L t)
    (hTor : IsTorAcyclic P (Q₀.term t) (pointBimodule M).carrier)
    (hex : Q₀.IsExactBelow (pointBimodule M).carrier)
    (z₀ : BalancedTensorProduct P (Q₀.term t) (pointBimodule M).carrier) (hz₀ : z₀ ≠ 0) (a : ℤ)
    (hdeg : z₀ ∈ tensorDeg (pointBimodule M) (Q₀.term t) (-a))
    (hcyc : ∀ y, y ∈ Q₀.cycles (pointBimodule M).carrier t ↔
      ∃ c : (ULift.{u} k)ᵐᵒᵖ, c • z₀ = y)
    (hres : HasUpperResolutions C Q D ls ν) (hres' : HasUpperResolutions C Q D ls' ν')
    {KX : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'}
    {KY : ScaledDerivedCategory C Q D ls' ν' ⥤ ScaledDerivedCategory C Q D ls ν}
    (hKX : IsDerivedTensor X KX) (hKY : IsDerivedTensor Y KY) :
    Nonempty (KX ⋙ KY ≅ shift C Q D ls ν a t) := by
  classical
  have := finite_block C Q ls ν
  obtain ⟨e⟩ := hX.nonempty_derivedTensor_comp_shift_iso (unitBoxBeside _) hY hι unitBox_mem
    (fun x => (hrest x).elim fun c h => exists_isRestPair_unitBox hX hY h.1 h.2.1 h.2.2) Q₀ hTor
    hex a (lineMap z₀) (lineMap_injective hz₀) (range_lineMap hcyc)
    (fun n r hr => by rw [sub_eq_add_neg]; exact lineMap_mem hdeg n r hr) hres hres' hKX hKY
    (isDerivedTensor_regularBimodule hres)
  exact ⟨e ≪≫ Functor.leftUnitor _⟩

end BoxBeside

end FloerLinks.Webster

end
