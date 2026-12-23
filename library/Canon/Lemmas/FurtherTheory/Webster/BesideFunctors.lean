/-
Derived tensor products with strands beside a crossing.
-/
import Canon.Lemmas.FloerLinks.Webster.Moves.BesideTensor
import Canon.Lemmas.FloerLinks.Webster.Moves.BraidingProductIso

/-!
# Strands beside a crossing

If a bimodule `Y` below strands beside a box is a crossing `B` of the box followed by strands beside
it, the derived tensor products commute: the strands and then `Y` are `B` and then the strands.

## Main results

* `FurtherTheory.Webster.nonempty_comp_iso_of_crossBeside`: the functors commute.
-/

universe u v

open CategoryTheory MulOpposite BalancedTensorProduct
open RightGradedModuleCat (GradedBimodule)

noncomputable section

namespace FurtherTheory.Webster

open FloerLinks.Webster

attribute [local instance] tensorLeftModule tensorRightModule

section Iso

variable {k : Type v} [Field k] {P P' R R' : Type u} [Ring P] [Algebra k P] [Ring P'] [Algebra k P']
  [Ring R] [Algebra k R] [Ring R'] [Algebra k R'] {𝒟 : ℤ → Submodule k P}
  {𝒟' : ℤ → Submodule k P'} {ℛ : ℤ → Submodule k R} {ℛ' : ℤ → Submodule k R'} [GradedAlgebra 𝒟]
  [GradedAlgebra 𝒟'] [GradedAlgebra ℛ] [GradedAlgebra ℛ'] {ι : P →ₙₐ[k] R} {ι' : P' →ₙₐ[k] R'}
  {B : GradedBimodule 𝒟 𝒟' ℤ} {Y : GradedBimodule ℛ ℛ' ℤ} (hY : CrossBeside ι ι' B Y)
  (hι : ∀ n, ∀ a ∈ 𝒟 n, ι a ∈ ℛ n) (hι' : ∀ n, ∀ a ∈ 𝒟' n, ι' a ∈ ℛ' n)

/-- The crossing followed by the strands beside it, as a map of graded bimodules. -/
def placedHom : prodBimodule B (besideBimodule ι' hι') ⟶ prodBimodule (besideBimodule ι hι) Y :=
  ⟨hY.placed.toAddMonoidHom, fun a x => hY.placed.map_smul a x, fun b x =>
      (congrArg (tmulHom R _ Y.carrier (BesideStrip.one ι)) (boxTensor_op_smul b x)).trans
        (RightGradedModuleCat.GradedBimodule.rightAct_tmul _ _ _).symm,
    fun z x hx => by
      refine (AddSubgroup.closure_le
        (((prodBimodule (besideBimodule ι hι) Y).deg z).comap hY.placed.toAddMonoidHom)).2 ?_ hx
      rintro _ ⟨a, c, b, hb, j, hj, rfl, rfl⟩
      refine AddSubgroup.subset_closure ⟨0, a + c, BesideStrip.one ι, ?_, op j.val • hY.κ b, ?_, ?_,
        rfl⟩
      · exact hι 0 1 SetLike.GradedOne.one_mem
      · have h := Y.op_smul_mem (b := j.val) hj (hY.κ_mem a b hb)
        rwa [Int.cast_id] at h
      · exact zero_add _⟩

end Iso

section Functors

open KLR KLR.CupCap QuantumGroup FoamCat.Webster

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {n n' l l' : ℕ} {lt : Fin n → I → ℕ} {lt' : Fin n' → I → ℕ} {ls : Fin l → I → ℕ}
  {ls' : Fin l' → I → ℕ} {μ μ' ν ν' : Multiset I}
  {ι : TensorProductAlgebra Q lt μ →ₙₐ[k] TensorProductAlgebra Q ls ν}
  {ι' : TensorProductAlgebra Q lt' μ' →ₙₐ[k] TensorProductAlgebra Q ls' ν'}
  {B : GradedBimodule (grading C Q D lt μ) (grading C Q D lt' μ') ℤ}
  {Y : GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ}

/-- **Strands beside a crossing**: tensoring with the strands and then with `Y` is tensoring with
the crossing and then with the strands. -/
theorem nonempty_comp_iso_of_crossBeside (hY : CrossBeside ι ι' B Y)
    (hι : ∀ n, ∀ a ∈ grading C Q D lt μ n, ι a ∈ grading C Q D ls ν n)
    (hι' : ∀ n, ∀ a ∈ grading C Q D lt' μ' n, ι' a ∈ grading C Q D ls' ν' n)
    [Module.Projective (TensorProductAlgebra Q lt' μ') (BesideStrip ι')]
    (hμ : HasUpperResolutions C Q D lt μ) (hμ' : HasUpperResolutions C Q D lt' μ')
    (hν : HasUpperResolutions C Q D ls ν)
    {F : ScaledDerivedCategory C Q D lt μ ⥤ ScaledDerivedCategory C Q D ls ν}
    (hF : IsDerivedTensor (besideBimodule ι hι) F)
    {F' : ScaledDerivedCategory C Q D lt' μ' ⥤ ScaledDerivedCategory C Q D ls' ν'}
    (hF' : IsDerivedTensor (besideBimodule ι' hι') F')
    {K : ScaledDerivedCategory C Q D lt μ ⥤ ScaledDerivedCategory C Q D lt' μ'}
    (hK : IsDerivedTensor B K)
    {L : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'}
    (hL : IsDerivedTensor Y L) : Nonempty (F ⋙ L ≅ K ⋙ F') := by
  obtain ⟨_, -⟩ := id hF
  obtain ⟨_, -⟩ := id hL
  have : Module.Finite k (RestrictScalars k (TensorProductAlgebra Q lt μ)
    (prodBimodule (besideBimodule ι hι) Y).carrier) := finite_tensorOver _ _
  obtain ⟨Θ, hΘ⟩ := exists_isDerivedTensor C Q D hμ (prodBimodule (besideBimodule ι hι) Y)
  have h₁ : IsTorAcyclic (TensorProductAlgebra Q ls ν) (BesideStrip ι) Y.carrier :=
    isTorAcyclic_of_projective_left
  have h₂ : IsTorAcyclic (TensorProductAlgebra Q lt' μ') B.carrier (BesideStrip ι') :=
    isTorAcyclic_of_projective_right
  obtain ⟨e₁⟩ := nonempty_derivedTensor_comp_iso hμ hν h₁ (Iso.refl _) hF hL hΘ
  obtain ⟨e₂⟩ := nonempty_derivedTensor_comp_iso hμ hμ' h₂
    (bimoduleIsoOfBijective (placedHom hY hι hι') hY.placed_bijective) hK hF' hΘ
  exact ⟨e₁ ≪≫ e₂.symm⟩

end Functors

end FurtherTheory.Webster

end
