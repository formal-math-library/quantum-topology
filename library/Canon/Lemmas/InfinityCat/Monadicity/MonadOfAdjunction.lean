/-
The monad of a right adjoint, from the section of compatible pairs.
-/
import Canon.InfinityCat.Monad
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.Monadicity.PairSection

/-!
# Monads from final pairs

A final compatible pair `e` and a final vertex give a section of the relative nerve of the
compatible pairs.  Its image among endofunctors is a monad whose endofunctor is that of `e`.

## Main definitions and results

* `InfinityCat.Monadicity.pairSection`: the section, over `N(Δᵒᵖ)`.
* `InfinityCat.Monadicity.isDeltaAlg_pairAlgebra`: its image is an algebra.
* `InfinityCat.Monadicity.pairMonad`, `InfinityCat.Monadicity.monadEndofunctor_pairMonad`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

noncomputable section

namespace InfinityCat.Monadicity

open Export (RelativeNerveSimplex relativeNerve)

/-- A constant family of maps is the constant map at the vertex of the map. -/
theorem curry_fst_eq_const {O X Z : SSet.{u}} (π : O ⟶ X) :
    curry (fst O Z ≫ π) = SSet.const (homVertexEquiv O X π) := by
  refine Eq.trans (b := (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Z ⟶ Δ[0]) ≫
    curry (fst O Δ[0] ≫ π)) ?_ ?_
  · rw [← curry_natural_left, whiskerLeft_fst_assoc]
  · rw [← SSet.yonedaEquiv.symm_apply_apply (curry (fst O Δ[0] ≫ π)),
      ← homVertexEquiv_eq_yonedaEquiv, SSet.yonedaEquiv_symm_zero, comp_const]

/-- The map at a vertex of a transpose is the map there. -/
theorem homVertexEquiv_symm_curry_app {O X Z : SSet.{u}} (h : O ⊗ Z ⟶ X) (z : Z _⦋0⦌) :
    (homVertexEquiv O X).symm ((curry h).app _ z) = lift (𝟙 O) (SSet.const z) ≫ h := by
  refine (Equiv.symm_apply_eq _).2 ?_
  rw [homVertexEquiv_eq_yonedaEquiv]
  refine ((congrArg ((curry h).app _) (SSet.yonedaEquiv.apply_symm_apply z).symm).trans
    (SSet.yonedaEquiv_comp _ _).symm).trans (congrArg SSet.yonedaEquiv ?_)
  rw [SSet.yonedaEquiv_symm_zero, ← curry_natural_left, comp_lift_assoc, comp_const,
    Category.comp_id]
  refine congrArg curry (congrArg (· ≫ h) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)) <;> simp

/-- The image in `N(Δᵒᵖ)` of a morphism of the small copy of `Δᵒᵖ` is its edge. -/
theorem fromNDelta_edge (a : (NDelta.{u} 1) _⦋1⦌) :
    SmallDeltaOp.fromNDelta.app _ a = homEdge (AsSmall.up.map (ComposableArrows.hom a)) :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

variable {C D S : SSet.{u}} {p : S ⟶ (ihom D).obj C}
  {e : (compatiblePairs p : SSet.{u}) _⦋0⦌} {t : S _⦋0⦌}

/-- The chosen section of the nerve relative to compatible pairs through constant families. -/
def pairNerveSection (he : IsStronglyFinal e) (ht : IsStronglyFinal t) :
    nerve SmallDeltaOp.{u} ⟶ relativeNerve (pairDiagram p) :=
  (exists_section_of_isStronglyFinal (F := pairDiagram p) (fun X => constPairs e t X.len)
    fun X => isStronglyFinal_constPairs e t he ht X.len).choose

variable (he : IsStronglyFinal e) (ht : IsStronglyFinal t)

/-- It is a section. -/
theorem pairNerveSection_proj :
    pairNerveSection he ht ≫ Export.relativeNerve.proj (pairDiagram p) = 𝟙 _ :=
  (exists_section_of_isStronglyFinal (F := pairDiagram p) (fun X => constPairs e t X.len)
    fun X => isStronglyFinal_constPairs e t he ht X.len).choose_spec.1

/-- It passes through the constant families. -/
theorem pairNerveSection_objVertex (X : SmallDeltaOp.{u}) :
    (pairNerveSection he ht).app _ (objVertex X) =
      (valueIncl (pairDiagram p) X).app _ (constPairs e t X.len) :=
  (exists_section_of_isStronglyFinal (F := pairDiagram p) (fun X => constPairs e t X.len)
    fun X => isStronglyFinal_constPairs e t he ht X.len).choose_spec.2 X

/-- The section, on `N(Δᵒᵖ)`. -/
def pairSection : NDelta.{u} 1 ⟶ relativeNerve (pairDiagram p) :=
  SmallDeltaOp.fromNDelta ≫ pairNerveSection he ht

/-- It lies over the copy of `Δᵒᵖ`. -/
theorem pairSection_proj :
    pairSection he ht ≫ Export.relativeNerve.proj (pairDiagram p) = SmallDeltaOp.fromNDelta := by
  rw [pairSection, Category.assoc, pairNerveSection_proj, Category.comp_id]

/-- The image of the section among endofunctors. -/
def pairAlgebra : NDelta.{u} 1 ⟶ compositionTotal C :=
  pairSection he ht ≫ nerveMapNat (pairsToComposition p)

/-- The image lies over `N(Δᵒᵖ)` by the identity. -/
theorem pairAlgebra_comp : pairAlgebra he ht ≫ compositionMonoidal C = 𝟙 _ := by
  rw [pairAlgebra, compositionMonoidal, Category.assoc, nerveMapNat_proj_assoc,
    ← Category.assoc, pairSection_proj, SmallDeltaOp.fromNDelta_toNDelta]

/-- Its value at an object of `Δᵒᵖ` is the constant family of endofunctors. -/
theorem pairSection_vertex (v : (NDelta.{u} 1) _⦋0⦌) :
    (pairSection he ht).app _ v =
      (valueIncl (pairDiagram p) (AsSmall.up.obj (v.obj 0))).app _
        (constPairs e t (SmallDeltaOp.len (AsSmall.up.obj (v.obj 0)))) := by
  refine Eq.trans ?_ (pairNerveSection_objVertex he ht _)
  exact congrArg ((pairNerveSection he ht).app _) (ComposableArrows.ext₀ rfl)

/-- The image of the section is an algebra. -/
theorem isDeltaAlg_pairAlgebra [Quasicategory C] :
    IsDeltaAlg (𝟙 (NDelta.{u} 1)) (compositionMonoidal C) (pairAlgebra he ht) := by
  refine ⟨pairAlgebra_comp he ht, fun a _ ha => isCoCartesianEdge_comp_iso _ ?_⟩
  refine Eq.mpr (congrArg (fun b => IsCoCartesianEdge (Export.relativeNerve.proj _)
    ((pairNerveSection he ht ≫ nerveMapNat (pairsToComposition p)).app _ b))
    (fromNDelta_edge a)) ?_
  exact isCoCartesianEdge_section_nerveMapNat (pairNerveSection_proj he ht)
    (fun X => constPairs e t X.len) (pairNerveSection_objVertex he ht) _
    (quasicategory_compositionDiagram _) _ fun ε => isInvertibleEdge_entries e he
      (fun i => Prod.ext (barMap_const (M := EndofunctorSimplex C (op ⦋0⦌)) e.1.1 _ (ha 0) i)
        (barMap_const (M := EndofunctorSimplex S (op ⦋0⦌)) e.1.2 _ (ha 0) i))
      (fun _ => rfl) ε

/-- The monad given by a final pair. -/
def pairMonad [Quasicategory C] : (monads C) _⦋0⦌ :=
  ⟨homVertexEquiv _ _ (pairAlgebra he ht),
    (vertex_mem_fibre_iff _ _ _).2 (by
      rw [homVertexEquiv_eq_yonedaEquiv, ← SSet.yonedaEquiv_comp, ← curry_natural_right,
        Category.assoc, pairAlgebra_comp, ← homVertexEquiv_eq_yonedaEquiv]),
    (vertex_mem_fullSubcomplex_iff _).2 (by
      change IsDeltaAlg _ _ ((homVertexEquiv _ _).symm (homVertexEquiv _ _ _))
      rw [Equiv.symm_apply_apply]
      exact isDeltaAlg_pairAlgebra he ht)⟩

/-- The endofunctor of the monad is that of the pair. -/
theorem monadEndofunctor_pairMonad [Quasicategory C] :
    monadEndofunctor C (pairMonad he ht) = (homVertexEquiv C C).symm e.1.1 := by
  refine congrArg (homVertexEquiv C C).symm ?_
  let w : (compositionTotal C) _⦋0⦌ :=
    ((algebraForget (compositionMonoidal C)).app _ (pairMonad he ht)).1
  have h : w = (valueIncl (pairDiagram p) (AsSmall.up.obj ((NDelta.corolla.{u} 1).obj 0)) ≫
      nerveMapNat (pairsToComposition p)).app _ (constPairs e t _) := by
    refine (evalVertex_homVertexEquiv (pairAlgebra he ht) (NDelta.corolla 1)).trans ?_
    exact congrArg ((nerveMapNat (pairsToComposition p)).app _) (pairSection_vertex he ht _)
  have key : ∀ (s : (compositionTotal C) _⦋0⦌), s = w →
      ∀ (i : Fin (SmallDeltaOp.len
        ((show RelativeNerveSimplex (compositionDiagram C) ⦋0⦌ from s).chain.obj 0))),
      (show RelativeNerveSimplex (compositionDiagram C) ⦋0⦌ from s).family ⦋0⦌ (𝟙 _) i = e.1.1 := by
    intro s hs
    obtain rfl := hs.trans h
    intro i
    let X : SmallDeltaOp.{u} := AsSmall.up.obj ((NDelta.corolla.{u} 1).obj 0)
    exact congrArg (fun z : (pairPower p X.len : SSet.{u}) _⦋0⦌ => z.1.1 i)
      ((map_eqToHom_heq (pairDiagram p) rfl _).eq.trans
        ((pairPower p X.len : SSet.{u}).map_id_apply (op ⦋0⦌) (constPairs e t X.len)))
  exact key w rfl _

end InfinityCat.Monadicity
