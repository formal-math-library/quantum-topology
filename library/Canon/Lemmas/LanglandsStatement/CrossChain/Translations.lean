import Canon.Lemmas.LanglandsStatement.CrossChain.Inclusions
import Canon.Lemmas.LanglandsStatement.UnpuncturedDisc
import Canon.Lemmas.SatakeTheory.Chains.CosetMorphisms

/-!
# Translations of trivial bundles on the disc of a colour with one label

At a point of a smooth projective curve every element of the group over the disc gives maps from
trivial bundles on the discs of the nodes of a colour with one label to those on the curve.  For the
multiplicative group there are different elements.

## Main results

* `LanglandsStatement.CrossChainSanity.translate_square`: these maps commute with restriction.
* `LanglandsStatement.CrossChainSanity.exists_arc_ne`: different elements.
-/

noncomputable section

namespace LanglandsStatement.CrossChainSanity

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  InfinityCat SatakeTheory

open scoped MonObj LaurentPolynomial

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

section

variable {G : Over (Spec (CommRingCat.of k))} [GrpObj G] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom] {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X}

/-- Translations by an element over the disc commute with restriction. -/
theorem translate_square (a : Arc.{u, w} (G := G) x) {n n' : ChainNode oneStep.{w}} (h : n ≤ n')
    {Y Y' : Over (Spec (CommRingCat.of k))}
    {b : testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc fun _ => x)) ⟶ Y}
    {b' : testScheme (PuncturedDiscData.functionsFunctor.obj (n'.disc fun _ => x)) ⟶ Y'}
    {r : Y' ⟶ Y}
    (e : functionsTestHom X (ChainNode.discHom (disjoint_point x) h) ≫ b = b' ≫ r) :
    (ChainPoint.Sanity.trivialMap (G := G)
        (functionsTestHom X (ChainNode.discHom (disjoint_point x) h))).hom ≫
        (translateMap b (arcAt a n)).hom =
      (translateMap b' (arcAt a n')).hom ≫ (ChainPoint.Sanity.trivialMap r).hom := by
  rw [← translateMap_one, ← translateMap_one, translateMap_comp_eq_iff e.symm, mul_one,
    comp_arcAt rfl, MonObj.comp_one, one_mul]

end

/-- The multiplicative group has different points over every algebra other than zero. -/
theorem exists_point_ne [IsAlgClosed k] (F : CommAlgCat.{u} k) [Nontrivial F] :
    ∃ b b' : testScheme F ⟶ (GroupScheme.multiplicativeGroupOver k).X, b ≠ b' := by
  classical
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset k)
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  obtain ⟨ha, ha'⟩ := ha
  let p : kˣ → (testScheme F ⟶ (GroupScheme.multiplicativeGroupOver k).X) := fun a =>
    testHom (CommAlgCat.ofHom ((Algebra.ofId k F).comp (GroupScheme.evalUnit a)) :
      CommAlgCat.of k k[T;T⁻¹] ⟶ F)
  refine ⟨p (Units.mk0 a ha), p 1, fun e => ha' ?_⟩
  have e₁ := Spec.map_injective (congrArg CommaMorphism.left e)
  have e₂ : algebraMap k F (GroupScheme.evalUnit (Units.mk0 a ha) (LaurentPolynomial.T 1)) =
      algebraMap k F (GroupScheme.evalUnit 1 (LaurentPolynomial.T 1)) :=
    congrArg (fun φ => φ.hom (LaurentPolynomial.T 1)) e₁
  rw [GroupScheme.evalUnit_T, GroupScheme.evalUnit_T] at e₂
  simpa using (algebraMap k F).injective e₂

/-- Over the disc of a rational point the multiplicative group has different elements. -/
theorem exists_arc_ne [IsAlgClosed k] (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    ∃ b b' : Arc.{u, w} (G := (GroupScheme.multiplicativeGroupOver k).X) x, b ≠ b' := by
  have h : (diskNode.{w}.disc fun _ => x).punctured = ∅ :=
    Finset.eq_empty_of_forall_notMem fun q hq => by
      obtain ⟨_, hi, -⟩ := (ChainNode.mem_pointsAt _).1 hq
      exact hi
  have : Nontrivial (diskNode.{w}.disc fun _ => x).algebra := inferInstanceAs (Nontrivial k)
  have := UnpuncturedDisc.nontrivial_functions h
    ⟨x, (ChainNode.mem_pointsAt _).2 ⟨(0 : Fin 1), trivial, rfl⟩⟩
  exact exists_point_ne _

end LanglandsStatement.CrossChainSanity

end
