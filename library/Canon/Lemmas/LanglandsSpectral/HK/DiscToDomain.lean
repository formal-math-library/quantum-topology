import Canon.Lemmas.LanglandsSpectral.HK.DiscGraphs
import Canon.LanglandsStatement.GlobalChain

/-!
# Punctured discs map to the parts of the curve

For a smooth projective curve a punctured disc over a map of algebras maps to the part of the
curve of a node whose punctured points go to punctured ones, by the inclusion of the disc.

## Main results

* `LanglandsSpectral.exists_discToDomain`
-/

noncomputable section

universe u w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsSpectral

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- A punctured disc maps to the part of the curve of a node by the inclusion of the disc, when
the punctured points of the node go to punctured points of the disc. -/
theorem exists_discToDomain {ρ : ModuleOperation.{w}} {R : CommAlgCat.{u} k}
    (x : Fin ρ.tgt.size → (testScheme R ⟶ X)) (m : GlobalNode ρ) (D : PuncturedDiscData X)
    (φ : R ⟶ D.algebra) (h : ∀ p ∈ m.puncturedPoints x, testHom φ ≫ p ∈ D.punctured) :
    ∃ g : testScheme (PuncturedDiscData.functionsFunctor.obj D) ⟶ m.domain x,
      IsDiscToCurve D φ (g ≫ graphsComplementι _) := by
  classical
  obtain ⟨i, hi⟩ := exists_isDiscInclusion_of_curve D.tuple
  let g₀ := (PuncturedDiscData.toDisc hi ≫ discTupleOverι i) ≫ X ◁ testHom φ
  let pts := fun p : {p // p ∈ m.puncturedPoints x} => p.1
  have hr : Set.range g₀.left ⊆ Set.range (graphsComplementι pts).left := by
    rintro _ ⟨y, rfl⟩
    refine (Set.ext_iff.1 (Scheme.Opens.range_ι _) _).2 ?_
    let z := (PuncturedDiscData.toDisc hi).left y
    change i z ∈ (X ◁ testHom φ).left ⁻¹ᵁ graphsComplementOpens pts
    rw [preimage_graphsComplementOpens, mem_graphsComplementOpens]
    rintro ⟨p, hp⟩
    have hz : z ∈ (PuncturedDiscData.toDisc hi).left.opensRange := ⟨y, rfl⟩
    rw [PuncturedDiscData.opensRange_toDisc, ← hi.preimage_graphsComplementOpens] at hz
    change i z ∈ graphsComplementOpens _ at hz
    rw [mem_graphsComplementOpens] at hz
    exact hz ⟨⟨testHom φ ≫ p, D.punctured_subset (h p hp)⟩, h p hp⟩
  let g : testScheme (PuncturedDiscData.functionsFunctor.obj D) ⟶ m.domain x :=
    Over.homMk (IsOpenImmersion.lift (graphsComplementι pts).left g₀.left hr)
      ((IsOpenImmersion.lift_fac_assoc _ _ _ _).trans (Over.w g₀))
  have hg : g ≫ graphsComplementι pts = g₀ :=
    Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
  refine ⟨g, i, hi, ?_⟩
  rw [hg, Over.comp_left, Over.comp_left, show (discTupleOverι i).left = i from rfl,
    show testMap (X := X) (testHom φ) = (X ◁ testHom φ).left from rfl]
  have hto : (puncturedAt D.tuple D.puncturedLabels).toSpecΓ ≫
      (PuncturedDiscData.toDisc hi).left = (puncturedAt D.tuple D.puncturedLabels).ι :=
    (hi.isAffineOpen_puncturedAt (I := {p // p ∈ D.points}) D.puncturedLabels).toSpecΓ_fromSpec
  simp only [← Category.assoc]
  exact congrArg (fun a => (a ≫ i) ≫ (X ◁ testHom φ).left) hto

end LanglandsSpectral
