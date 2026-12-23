import Canon.Lemmas.LanglandsSpectral.HK.ComparisonOpen
import Canon.Lemmas.LanglandsSpectral.HK.DiscStages
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunRepFamily
import Canon.ClassicalLanglands.TorsorMap

/-!
# The comparison of sections along the identity of a torsor

Along the identity of a torsor the comparison of sections of an associated bundle to a smaller
open is restriction.

## Main results

* `LanglandsTheory.comparisonHom_eq_res`
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor ClassicalLanglands
open LanglandsStatement
open LanglandsSpectral hiding comparisonHom_le_rfl

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Y : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor (hopfGroup k H) Y} (V : FDComod.{u, u} k H)

/-- **Along the identity the comparison is restriction.** -/
theorem comparisonHom_eq_res {f : Y ⟶ Y} (hf : f = 𝟙 Y) (m : MapOver f P P) (hm : m.hom = 𝟙 P.tot)
    {U U' : Y.left.Opens} (h : U' ≤ f.left ⁻¹ᵁ U) (h' : U' ≤ U)
    (s : Γ(P.associatedBundle V, U)) :
    LanglandsSpectral.comparisonHom m V h s = (P.associatedBundle V).res h' s := by
  subst hf
  obtain ⟨hom, hpb, hact⟩ := m
  dsimp only at hm
  subst hm
  rw [← res_comparisonHom_le (U' := (𝟙 Y : Y ⟶ Y).left ⁻¹ᵁ U) _ V le_rfl h,
    LanglandsSpectral.comparisonHom_le_rfl]
  refine congrArg ((P.associatedBundle V).res h') ?_
  refine Subtype.ext ?_
  show (totalPullback Y.hom Y.hom P.proj.left P.proj.left _ _ _ _ U).toLinearMap.rTensor V
    (Subtype.val (p := fun z => z ∈ equivariantSections Y.hom P.proj.left P.schemeAct
      P.schemeAct_proj V U) s) = _
  have e : ∀ hg hq, totalPullback Y.hom Y.hom P.proj.left P.proj.left (𝟙 Y : Y ⟶ Y).left hg
      (𝟙 P.tot : P.tot ⟶ P.tot).left hq U = AlgHom.id k (totalSections Y.hom P.proj.left U) :=
    fun _ _ => AlgHom.ext fun a => overMap_id a
  exact (congrArg (fun ψ : totalSections Y.hom P.proj.left U →ₐ[k]
      totalSections Y.hom P.proj.left U => ψ.toLinearMap.rTensor V (Subtype.val
        (p := fun z => z ∈ equivariantSections Y.hom P.proj.left P.schemeAct P.schemeAct_proj V U)
        s)) (e _ _)).trans (LinearMap.rTensor_id_apply _ _ _)

end LanglandsTheory

end
