import Canon.Lemmas.LanglandsTheory.Hecke.SegalSquare.ColourCuts
import Canon.Lemmas.LanglandsTheory.Hecke.SegalSquare.PartsCross

/-!
# Chains over one colour of the middle that is not kept glue

Let the first of two operations let no colour act and keep every Hecke colour that acts in the
second but one.  A chain over the second and an inner part at this colour that agree on the common
colour come from a chain over the composite, mapping compatibly to both.

## Main results

* `LanglandsTheory.SegalSquare.exists_colourChain`
-/

noncomputable section

universe u w

open CategoryTheory InfinityCat AlgebraicGeometry
open ClassicalLanglands LanglandsStatement LanglandsStatement.HeckeActionOperad LanglandsSpectral
open LanglandsTheory.Segal
open LanglandsTheory.HeckeSteps (IsKeptColour)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.SegalSquare

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {S T Z : HeckeActionOperad.{w}} (f : S ⟶ T) (g : T ⟶ Z)

/-- The points of a chain over the outer part are those of points over the composite. -/
theorem exists_points {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    {P : GlobalChain.{u, w} X G} (hP : P.operation = moduleOp g) :
    ∃ x : Fin (moduleOp (f ≫ g)).tgt.size → (testScheme P.algebra ⟶ X),
      ∀ i, P.points i = x (ModuleOperation.labelMap (toOuter f g ≫ eqToHom hP.symm) i) := by
  obtain ⟨op, R, x, t, r, r₁, r₂⟩ := P
  dsimp only at hP
  subst hP
  exact ⟨x, fun i => congrArg x (Fin.ext rfl)⟩

variable {b : Fin T.points.index.card} (hb : (g.act b).isSome)

include hb in
/-- Every two labels of an inner part at an acting colour are in one cluster. -/
theorem cluster_of_act {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    {B₀ : ColourChain.{u, w} X G} (hB₀ : B₀.operation = colourOp f b)
    (i j : FactorisationOperation.Label B₀.chain.operation) :
    (FactorisationOperation.colour B₀.chain.operation).cluster j i := by
  obtain ⟨τ, c, e⟩ := B₀
  obtain ⟨op, R, x, hx, t, r, r₁, r₂⟩ := c
  dsimp only at e hB₀
  subst e hB₀
  exact g.cluster_of_act b hb j i

variable [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]

/-- **Chains over one colour that is not kept glue.** -/
theorem exists_colourChain (hbk : (T.points.colour b).isHecke = true)
    (hk : ∀ x, (g.act x).isSome → (T.points.colour x).isHecke = true → x ≠ b → IsKeptColour f x)
    (hf : ∀ a, f.act a = none) {P : GlobalChain.{u, w} X (hopfGroup k H)}
    {B₀ E₀ : ColourChain.{u, w} X (hopfGroup k H)} (pc : CrossChain P E₀) (qc : B₀ ⟶ E₀)
    [IsIso pc.map] [IsIso (ChainPoint.Hom.map (ColourChain.Hom.chain qc))]
    (hP : P.operation = moduleOp g) (hB₀ : B₀.operation = colourOp f b)
    (hE₀ : E₀.operation = colourOp (𝟙 T) b)
    (hpc : pc.operation =
      ((outerToColour g hb).precomp (eqToHom hP)).postcomp (eqToHom hE₀.symm))
    (hqc : ColourChain.Hom.operation qc =
      eqToHom hB₀ ≫ innerToColour f b ≫ eqToHom hE₀.symm) :
    ∃ (C : GlobalChain.{u, w} X (hopfGroup k H)) (hC : C.operation = moduleOp (f ≫ g))
      (u₀ : GlobalChain.Hom C P) (vc₀ : CrossChain C B₀),
      u₀.operation = eqToHom hC ≫ toOuter f g ≫ eqToHom hP.symm ∧
      vc₀.operation = ((toInnerColour f g hb).precomp (eqToHom hC)).postcomp (eqToHom hB₀.symm) ∧
      IsIso u₀.map ∧ IsIso vc₀.map ∧ CrossChain.precomp u₀ pc = vc₀.postcomp qc := by
  have : IsIso (GlobalChain.Hom.map (𝟙 P)) := inferInstanceAs (IsIso (𝟙 P.algebra))
  have h := isCompositeOperation_colour hf (fun x h₁ h₂ h₃ => hk x h₁ h₃ h₂) hb hP hB₀ hE₀
    hpc hqc
  obtain ⟨x, hx⟩ := exists_points f g hP
  choose N t hN using fun c : GlobalCut (moduleOp (f ≫ g)) => exists_fits h hx c.1 c.2
  obtain ⟨vc, ho, hm, hsq⟩ := exists_toColourChain h hx hN ⟨hbk⟩ fun _ j ⟨i, hi⟩ =>
    ⟨i, hi, cluster_of_act f g hb hB₀ i j⟩
  refine ⟨partsChain h hx hN, rfl, toOuterChain h hx hN, vc, ?_, ?_,
      inferInstanceAs (IsIso (𝟙 P.algebra)), ?_, hsq⟩
  · exact (Category.id_comp _).symm
  · rw [ho, eqToHom_refl]
    exact congrArg (fun z => CrossMap.postcomp z (eqToHom hB₀.symm))
      (Category.id_comp (obj := InfinityCat.Operation HeckeActionOperad.toFinPtd.{w}) _).symm
  · rw [hm]
    show IsIso (𝟙 P.algebra ≫ pc.map ≫ inv (ChainPoint.Hom.map (ColourChain.Hom.chain qc)))
    infer_instance

end LanglandsTheory.SegalSquare

end
