/-
The weights of the duals of a graded fusion category.
-/
import Canon.Lemmas.Bimod.SeparableOfFusion
import Canon.Lemmas.GaloisPresentation.BimodProj
import Canon.Lemmas.GaloisPresentation.MonOfMonHom
import Canon.Lemmas.FurtherProofs.StrongFrobenius.BimodComponent
import Canon.Lemmas.FurtherProofs.StrongFrobenius.BimodWeight
import Canon.Lemmas.FurtherProofs.StrongFrobenius.DegreeOnePart
import Canon.Lemmas.FurtherProofs.StrongFrobenius.EquivalenceWeight

/-!
# The weights of the duals of a graded fusion category

Let `D` be a fusion category with a faithful grading by a finite group.  If the bimodules over every
connected special Frobenius algebra of the component of degree `1` have integral weights, so have
the bimodules over every connected special Frobenius algebra `B` of `D`
(`hasIntegralWeights_of_isAlgebraDual`).  Indeed the part `B₀` of degree `1` of `B` is such an
algebra, the bimodules over `B₀` are graded, `B` is an algebra of them whose part of degree `1` is
the unit object, and its bimodules are those of `B`.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj Module TensorCat

attribute [local instance] Bimod.homZero Bimod.homAdd Bimod.homNeg Bimod.homSub Bimod.homNSMul
  Bimod.homZSMul Bimod.bimodAddCommGroup Bimod.bimodPreadditive Bimod.homSMul Bimod.bimodLinear

namespace FurtherProofs.StrongFrobenius

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {D : Type (max u v)} [Category.{v} D]
  [Preadditive D] [Linear k D] [MonoidalCategory D] [IsFusion k D]

/-- Let `D` be a fusion category with a faithful grading by a finite group.  If all duals of the
component of degree `1` have integral weights, so have all duals of `D`. -/
theorem hasIntegralWeights_of_isAlgebraDual {G : Type} [Group G] [Finite G] (γ : Grading G D)
    (hγ : γ.IsFaithful)
    (h : ∀ (E : Type (max u v)) [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
      [IsFusion k E], IsAlgebraDual k E (γ.component 1).FullSubcategory → HasIntegralWeights k E)
    {E : Type (max u v)} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
    [IsFusion k E] (hE : IsAlgebraDual k E D) : HasIntegralWeights k E := by
  classical
  obtain ⟨_, _, _, _, _, B, hB, hB1, hfus, e⟩ := hE
  refine HasIntegralWeights.of_isTensorEquivalent ?_ e
  have hic : IsIdempotentComplete D := by
    let := IsLocallyFinite.toAbelian k D
    infer_instance
  -- the bimodules over the part of degree `1` of the algebra
  obtain ⟨B₀, ι, π, hB₀, hιπ, hπι⟩ := γ.exists_mon_proj_one B
  obtain ⟨hfrob₀, hconn₀⟩ := isSpecialFrobenius_of_proj_one k γ hB hB1 ι π hιπ hπι
  obtain ⟨hfus₀, γ', hγ', hfaith, hdual⟩ := exists_grading_bimodCatB k γ hγ hB₀ hfrob₀ hconn₀
  have hadd := IsMultitensor.monoidalPreadditiveB (k := k) (C := BimodCatB B₀)
  have hlin := IsMultitensor.monoidalLinear (k := k) (C := BimodCatB B₀)
  have hco := IsMultitensor.hasCoequalizers k (BimodCatB B₀)
  have hL := IsMultitensor.preservesColimits_tensorLeft k (C := BimodCatB B₀)
  have hR := IsMultitensor.preservesColimits_tensorRight k (C := BimodCatB B₀)
  have hfus₁ : IsFusion k (γ'.component 1).FullSubcategory :=
    IsThickMonoidal.isFusion_fullSubcategory k (γ'.component 1)
  -- the algebra, as an algebra of these bimodules
  have he : IsTensorEquivalent k (BimodCatB (Bimod.monOfMonHom ι)) (BimodCatB B) :=
    BimodCatB.isTensorEquivalent_monOfMonHom k ι hfus₀
  have hfus' : IsFusion k (BimodCatB (Bimod.monOfMonHom ι)) := he.symm.isFusion
  have hconn := finrank_unit_hom_monOfMonHom k ι hB1
  let r : (Bimod.monOfMonHom ι).X ⟶ 𝟙_ (BimodCatB B₀) :=
    { hom := π
      left_act_hom := γ.retraction_mul_left ι π hB₀ hιπ hπι
      right_act_hom := γ.retraction_mul_right ι π hB₀ hιπ hπι }
  refine HasIntegralWeights.of_isTensorEquivalent ?_ he.symm
  exact hasIntegralWeights_bimodCatB_of_proj_one k γ' hfaith (h _ hdual)
    (isSpecialFrobenius_of_isFusion_bimodCat k _ hfus' hconn) hconn (ε₀ := r)
    (Bimod.hom_ext _ _ hιπ) (Bimod.hom_ext _ _
      ((BimodCatB.proj_hom γ B₀ hB₀ γ' hγ' 1 (Bimod.monOfMonHom ι).X).trans hπι.symm))

end FurtherProofs.StrongFrobenius
