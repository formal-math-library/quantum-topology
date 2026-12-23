import Canon.Lemmas.LanglandsTheory.Translations.Cocharacters
import Canon.Lemmas.LanglandsTheory.Translations.MoveDifference
import Canon.Lemmas.LanglandsTheory.Translations.Valuation

/-!
# Translation chains are separated by their sums

If translation chains at one unit map to one chain over one map of algebras, their unit sections at
one node have one inverse image there and the unit becomes a coordinate, then the sums of their
cocharacters between that node and any other agree: chains with different steps are different.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 2.1.

## Main results

* `LanglandsTheory.Translations.stepsSum_eq_of_pushSection_eq`
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  ClassicalLanglands InfinityCat LanglandsStatement FactorisationOperation
open LanglandsTheory.ChainMoves

open scoped MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.Translations

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {ρ : FactorisationOperation.{w}} {hρ : (colour ρ).isHecke = true} [Subsingleton (Label ρ)]
  {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X}
  {v : (PuncturedDiscData.functionsFunctor.obj ((offNode hρ).disc fun _ => x) : Type u)ˣ}
  {C : ChainPoint.{u, w} X (hopfGroup k H)} {l l' : Fin ρ.src.index.card → (Λ →+ ℤ)}

omit [IsAlgClosed k] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] in
/-- The unit section is a section. -/
theorem unitSectionAt_proj {g : Set (Fin ρ.src.index.card) → Loop (G := hopfGroup k H) hρ x}
    (n : ChainNode ρ) : unitSectionAt (G := hopfGroup k H) (x := x) n ≫
      ((loopsChain hρ x g).torsor n).proj = 𝟙 _ :=
  lift_fst _ _

instance subsingleton_label_loopsChain
    (g : Set (Fin ρ.src.index.card) → Loop (G := hopfGroup k H) hρ x) :
    Subsingleton (Label (loopsChain hρ x g).operation) :=
  ‹Subsingleton (Label ρ)›

/-- The value at a node of the image is that at the pushed unit. -/
theorem pushMap_comp_value (F : ChainPoint.Hom (loopsChain hρ x (cocharacterLoops P l v)) C)
    {N : ChainNode C.operation} (hN : (N.lift F.operation).support ⊆ (N.lift F.operation).punctured)
    (d : (offNode hρ).disc (fun _ => x) ⟶ N.disc C.points) (hd : d.map = F.map) (L : Λ →+ ℤ) :
    pushMap F N ≫ GrassmannianPoint.cocharacterPoint P L
        (Units.map (PuncturedDiscData.functionsFunctor.map (ChainNode.discHom (disjoint_point x)
          (offNode_le hρ hN))).hom.toRingHom.toMonoidHom v) =
      GrassmannianPoint.cocharacterPoint P L
        (Units.map (PuncturedDiscData.functionsFunctor.map d).hom.toRingHom.toMonoidHom v) := by
  have e : ChainNode.discHom (disjoint_point x) (offNode_le hρ hN) ≫
      ChainPoint.liftDiscHom F.operation F.map F.points_eq N = d :=
    PuncturedDiscData.Hom.ext ((Category.id_comp _).trans hd.symm)
  refine (cocharacterPoint_comp _ _ _).trans (congrArg _ (Units.ext ?_))
  have h := congrArg (fun f => (PuncturedDiscData.functionsFunctor.map f).hom v.val) e
  simp only [Functor.map_comp] at h
  exact h

/-- **Translation chains with one image have equal sums.** -/
theorem stepsSum_eq_of_pushSection_eq
    (F : ChainPoint.Hom (loopsChain hρ x (cocharacterLoops P l v)) C)
    (F' : ChainPoint.Hom (loopsChain hρ x (cocharacterLoops P l' v)) C)
    {n m N : ChainNode C.operation} (hn : n ≤ N) (hm : m ≤ N) (hN : N.support ⊆ N.punctured)
    (d : (offNode hρ).disc (fun _ => x) ⟶ N.disc C.points) (hd : d.map = F.map)
    (hd' : d.map = F'.map)
    (hi : Function.Injective (PuncturedDiscData.functionsFunctor.map
      (ChainNode.discHom C.disjoint hm)).hom)
    {ϖ : (PuncturedDiscData.functionsFunctor.obj (m.disc C.points) : Type u)} (hϖ : ¬ IsUnit ϖ)
    (hw : (PuncturedDiscData.functionsFunctor.map d).hom v.val =
      (PuncturedDiscData.functionsFunctor.map (ChainNode.discHom C.disjoint hm)).hom ϖ)
    (hstart : pushSection F (unitSectionAt_proj (n.lift F.operation)) =
      pushSection F' (unitSectionAt_proj (n.lift F'.operation))) :
    stepsSum l (m.lift F.operation).inputs - stepsSum l (n.lift F.operation).inputs =
      stepsSum l' (m.lift F'.operation).inputs - stepsSum l' (n.lift F'.operation).inputs := by
  obtain ⟨a, ha⟩ := exists_moves_differ F F' (hn := hn) (hm := hm) hstart
    (isMove_cocharacterLoops P (ChainNode.lift_monotone F.operation hn)
      (ChainNode.lift_monotone F.operation hm) (Set.image_mono hN) _ (unitSectionAt_proj _))
    (isMove_cocharacterLoops P (ChainNode.lift_monotone F'.operation hn)
      (ChainNode.lift_monotone F'.operation hm) (Set.image_mono hN) _ (unitSectionAt_proj _))
  have h := (pushMap_comp_value F (Set.image_mono hN) d hd _).symm.trans
    (ha.trans (congrArg (· * (discMap hm ≫ a))
      (pushMap_comp_value F' (Set.image_mono hN) d hd' _)))
  refine sub_eq_zero.1 (eq_zero_of_cocharacterPoint_eq_comp (P := P) _ hi hϖ _ hw a
    (((inv_cocharacterPoint_mul P _ _ _).symm.trans (inv_mul_eq_iff_eq_mul.2 h)).symm))

end LanglandsTheory.Translations

end
