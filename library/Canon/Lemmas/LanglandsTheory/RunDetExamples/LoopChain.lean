import Canon.Lemmas.LanglandsTheory.ChainSections.TranslatedFrame
import Canon.Lemmas.SatakeTheory.Chains.TwistedTrivial
import Canon.LanglandsStatement.SatakeFunctor.ChainSections

/-!
# Agreeing sections of a chain of one modification

For the chain of one modification of the trivial bundle by a loop, and a basis of the tangent
vectors of eigenvectors of the loop, the agreeing sections before and after the step are the
combinations whose coefficients differ by the eigenvalues off the point.

## Main definitions

* `LanglandsTheory.RunDetExamples.loopBasis`: the basis of the sections at a node of such a chain.

## Main results

* `LanglandsTheory.RunDetExamples.mem_agreeing_loopPoint_iff`
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry TensorProduct
  WithConv HopfAlgebra InfinityCat
open ClassicalLanglands hiding associatedBundle
open scoped MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.RunDetExamples

open LanglandsStatement FactorisationOperation SatakeTheory DiscSections
open LanglandsStatement.DiscSections (globalHom)

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X} (g : Loop.{u, w} (G := hopfGroup k H) x)
  {I : Type} [Fintype I] (b : Module.Basis I k (adjointComodule k H))

/-- The basis of the sections at a node from a basis of the tangent vectors. -/
abbrev loopBasis (L : Set (Label oneStep.{w})) (n : ChainNode oneStep.{w}) :
    Module.Basis I (PuncturedDiscData.functionsFunctor.obj ((loopPoint x g).discOn L))
      ((loopPoint x g).SectionsOn L n) :=
  frameBasis (D := (loopPoint x g).discOn L) (P := (loopPoint x g).torsor (n.around L)) (snd _ _)
    act_snd_trivialTorsor b

omit [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom] in
/-- A map that scales the frame sections of a basis scales the coefficients after restriction. -/
theorem repr_pullback {D D' : PuncturedDiscData X}
    {P : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D))}
    {P' : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D'))}
    {γ : P.tot ⟶ hopfGroup k H}
    (hγ : P.act ≫ γ = fst P.tot (hopfGroup k H) ≫ γ * snd P.tot (hopfGroup k H))
    {γ' : P'.tot ⟶ hopfGroup k H}
    (hγ' : P'.act ≫ γ' = fst P'.tot (hopfGroup k H) ≫ γ' * snd P'.tot (hopfGroup k H))
    (f : D ⟶ D') (e : SchemeTorsor.MapOver (functionsTestHom X f) P' P)
    (c : I → PuncturedDiscData.functionsFunctor.obj D')
    (hc : ∀ i, LanglandsStatement.DiscSections.pullback f e (frameSection γ hγ (b i)) =
      c i • frameBasis γ' hγ' b i)
    (v : LanglandsStatement.DiscSections D P) (i : I) :
    (frameBasis γ' hγ' b).repr (LanglandsStatement.DiscSections.pullback f e v) i =
      (PuncturedDiscData.functionsFunctor.map f).hom ((frameBasis γ hγ b).repr v i) * c i := by
  have hu : LanglandsStatement.DiscSections.pullback f e v = ∑ j,
      ((PuncturedDiscData.functionsFunctor.map f).hom ((frameBasis γ hγ b).repr v j) * c j) •
        frameBasis γ' hγ' b j := by
    conv_lhs => rw [← (frameBasis γ hγ b).sum_repr v]
    refine (map_sum (LanglandsStatement.DiscSections.pullback f e) _ _).trans
      (Finset.sum_congr rfl fun j _ => ?_)
    rw [map_smulₛₗ, frameBasis_apply γ, hc, smul_smul]
    rfl
  rw [hu, Module.Basis.repr_sum_self]

/-- **Agreeing sections across a step by a loop**: in a basis of eigenvectors of the loop, the
coefficients differ by the eigenvalues off the point. -/
theorem mem_agreeing_loopPoint_iff
    (ψ : WithConv (H →ₐ[k] globalFunctions (testScheme
      (PuncturedDiscData.functionsFunctor.obj (offNode.{w}.disc fun _ => x)))))
    (hψ : g = globalPointsEquiv _ ψ)
    (χ : I → PuncturedDiscData.functionsFunctor.obj (offNode.{w}.disc fun _ => x))
    (hv : ∀ i, coefficientTwist (adjointComodule k H) (pointInverse ψ) (1 ⊗ₜ[k] b i) =
      (show globalFunctions (testScheme
          (PuncturedDiscData.functionsFunctor.obj (offNode.{w}.disc fun _ => x))) from
        globalHom (offNode.{w}.disc fun _ => x) (χ i)) ⊗ₜ[k] b i)
    {n n' : ChainNode oneStep.{w}} (hn : n.inputs = ∅) (hn' : n'.inputs.Nonempty)
    (h : ChainNode.AgreesOff n n' Set.univ) (s : (loopPoint x g).SectionsOn Set.univ n)
    (t : (loopPoint x g).SectionsOn Set.univ n') :
    (s, t) ∈ (loopPoint x g).agreeing h ↔
      ∀ i, (PuncturedDiscData.functionsFunctor.map
            (ChainNode.discHom (disjoint_point x) (n'.around_le_offPoints Set.univ))).hom
          ((loopBasis g b Set.univ n).repr s i) *
            (show PuncturedDiscData.functionsFunctor.obj
              ((n'.offPoints Set.univ).disc fun _ => x) from χ i) =
        (PuncturedDiscData.functionsFunctor.map
            (ChainNode.discHom (disjoint_point x) (n'.around_le_offPoints Set.univ))).hom
          ((loopBasis g b Set.univ n').repr t i) := by
  let D := (loopPoint x g).discOn Set.univ
  let D' := (n'.offPoints Set.univ).disc fun _ => x
  let f : D ⟶ D' := ChainNode.discHom (disjoint_point x) (n'.around_le_offPoints Set.univ)
  let S := testScheme (PuncturedDiscData.functionsFunctor.obj D')
  let G := hopfGroup k H
  let B' : Module.Basis I (PuncturedDiscData.functionsFunctor.obj D')
      (LanglandsStatement.DiscSections D' (trivialTorsor H D')) :=
    frameBasis (snd _ _) act_snd_trivialTorsor b
  have ht : transition g (n.around Set.univ) (n'.offPoints Set.univ) =
      globalPointsEquiv _ ψ := by
    rw [transition, frameAt, frameAt,
      if_neg (show ¬ (n.around Set.univ).inputs.Nonempty from hn ▸ Set.not_nonempty_empty),
      if_pos (show (n'.offPoints Set.univ).inputs.Nonempty from hn'), loopAt,
      dif_pos (show (n'.offPoints Set.univ).support ⊆ (n'.offPoints Set.univ).punctured from
        subset_rfl), ← hψ]
    exact ((congrArg (· * _) inv_one).trans (one_mul _)).trans ((congrArg (· ≫ g)
      (ChainPoint.Sanity.functionsTestHom_eq_id (D := D') (show D' ⟶ D' from
        ChainNode.discHom (n := offNode.{w}) (n' := n'.offPoints Set.univ)
          (disjoint_point x) (offNode_le subset_rfl)) rfl)).trans (Category.id_comp _))
  have ht₀ := congrArg (fun a : S ⟶ G => (fst S G ≫ a) * snd S G) ht
  have ht₁ := congrArg (fun a : S ⟶ G => (fst S G ≫ a) * snd S G)
    (transition_eq_one g (n := n'.around Set.univ) (n' := n'.offPoints Set.univ) rfl)
  let e₀ : SchemeTorsor.MapOver (functionsTestHom X f) (trivialTorsor H D')
      ((loopPoint x g).torsor (n.around Set.univ)) := (loopPoint x g).restrict h.around_le
  let e₁ : SchemeTorsor.MapOver (functionsTestHom X f) (trivialTorsor H D')
      ((loopPoint x g).torsor (n'.around Set.univ)) :=
    (loopPoint x g).restrict (n'.around_le_offPoints Set.univ)
  have k₀ : ∀ i, LanglandsStatement.DiscSections.pullback f e₀
      (frameSection (snd _ _) act_snd_trivialTorsor (b i)) =
        (show PuncturedDiscData.functionsFunctor.obj D' from χ i) • B' i := fun i => by
    rw [frameBasis_apply]
    exact pullback_frameSection_translate _ _ e₀ act_snd_trivialTorsor ψ
      ((lift_snd _ _).trans ht₀) _ _ (hv i)
  have k₁ : ∀ i, LanglandsStatement.DiscSections.pullback f e₁
      (frameSection (snd _ _) act_snd_trivialTorsor (b i)) =
        (1 : PuncturedDiscData.functionsFunctor.obj D') • B' i := fun i => by
    rw [frameBasis_apply, one_smul]
    refine pullback_frameSection _ _ e₁ act_snd_trivialTorsor ((lift_snd _ _).trans
      (ht₁.trans ?_)) _
    exact (congrArg (· * snd S G) (MonObj.comp_one _)).trans (one_mul _)
  have q₀ : ∀ i, B'.repr (LanglandsStatement.DiscSections.pullback f e₀ s) i = _ :=
    repr_pullback b (D := (loopPoint x g).discOn Set.univ)
      (P := (loopPoint x g).torsor (n.around Set.univ)) (γ := snd _ _) act_snd_trivialTorsor _ f
      e₀ _ k₀ s
  have q₁ : ∀ i, B'.repr (LanglandsStatement.DiscSections.pullback f e₁ t) i = _ := fun i =>
    (repr_pullback b (D := (loopPoint x g).discOn Set.univ)
      (P := (loopPoint x g).torsor (n'.around Set.univ)) (γ := snd _ _) act_snd_trivialTorsor _
      f e₁ _ k₁ t i).trans (mul_one _)
  have hmem : (s, t) ∈ (loopPoint x g).agreeing h ↔
      LanglandsStatement.DiscSections.pullback f e₀ s =
        LanglandsStatement.DiscSections.pullback f e₁ t := Iff.rfl
  rw [hmem, ← B'.repr.injective.eq_iff, Finsupp.ext_iff]
  refine forall_congr' fun i => ?_
  exact iff_of_eq (congrArg₂ (· = ·) (q₀ i) (q₁ i))

end LanglandsTheory.RunDetExamples
