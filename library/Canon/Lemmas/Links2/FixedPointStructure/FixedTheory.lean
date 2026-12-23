import Canon.HigherCat.SingularCompHom
import Canon.Lemmas.FusionFieldTheory.FixedPoints.ConstantFixedPoint
import Canon.Lemmas.HigherCat.MonoidalFunAction

/-!
# Theories fixed by a group

A natural transformation that is constant on the orbits of a group acting on its source gives a
symmetric monoidal functor that is fixed by all simplices of the group.  On the framed bordisms,
where the group is the orthogonal group, this is a homotopy fixed point of every structure group.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
open HigherBord

namespace Published2.FixedPointStructure

/-- A natural transformation that is constant on the orbits of the group gives a symmetric monoidal
functor whose degenerate simplices are fixed by the simplices of the group. -/
theorem smulApp_map_ofNatTrans {n : ℕ} (G : SSet.{0}) [GrpObj G]
    (A B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
    [∀ (m : SegalGamma) (k : (Fin n → SimplexCategory)ᵒᵖ), ModObj G ((A.obj m).obj k)]
    [∀ (m : SegalGamma) (k k' : (Fin n → SimplexCategory)ᵒᵖ) (g : k ⟶ k'),
      IsModHom G ((A.obj m).map g)]
    [∀ (m m' : SegalGamma) (f : m ⟶ m') (k : (Fin n → SimplexCategory)ᵒᵖ),
      IsModHom G ((A.map f).app k)] (F : A ⟶ B)
    (hF : ∀ (m : SegalGamma) (k : (Fin n → SimplexCategory)ᵒᵖ) (c : SimplexCategoryᵒᵖ)
      (g : G.obj c) (x : ((A.obj m).obj k).obj c),
      ((F.app m).app k).app c (smulApp G ((A.obj m).obj k) g x) = ((F.app m).app k).app c x)
    (c : SimplexCategoryᵒᵖ) (g : G.obj c) :
    smulApp G (symmMonoidalFun A B).core g
        ((symmMonoidalFun A B).core.map (c.unop.const ⦋0⦌ 0).op (symmMonoidalFun.ofNatTrans F)) =
      (symmMonoidalFun A B).core.map (c.unop.const ⦋0⦌ 0).op (symmMonoidalFun.ofNatTrans F) := by
  let _ : ∀ d, ModObj G ((Functor.uncurry.obj A ⊗
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{0} n).obj (op (zeroIndex n)).unop)).obj d) :=
    fun d => tensorLeftModObj G ((A.obj d.1).obj d.2) _
  let _ : ∀ (d d' : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (f : d ⟶ d'),
      IsModHom G ((Functor.uncurry.obj A ⊗
        (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
          (NUpleSimplicialSpace.cell.{0} n).obj (op (zeroIndex n)).unop)).map f) :=
    fun d d' f => isModHom_tensorHom G _ ((A.map f.1).app d.2 ≫ (A.obj d'.1).map f.2) _
  refine Subtype.ext ?_
  exact CoherentFamily.translate_ofNatTrans G (fst _ _ ≫ Functor.uncurry.map F)
    (fun d c g x => hF d.1 d.2 c g (Prod.fst x)) _

/-- A natural transformation from the framed bordisms that does not see the framings gives a field
theory that underlies a homotopy fixed point of every group with a homomorphism to the orthogonal
group. -/
theorem exists_forget_eq {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} {G : Type}
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    (χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) (F : PBordFrGamma n n ⟶ C)
    (hF : ∀ (m : SegalGamma) (k : (Fin n → SimplexCategory)ᵒᵖ) (c : SimplexCategoryᵒᵖ)
      (g : (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)).obj c)
      (x : (((PBordFrGamma n n).obj m).obj k).obj c),
      ((F.app m).app k).app c (smulApp (ContinuousMap.yonedaPresheaf extSimplexTop
        (Matrix.orthogonalGroup (Fin n) ℝ)) (((PBordFrGamma n n).obj m).obj k) g x) =
        ((F.app m).app k).app c x) :
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom n C χ
    ∃ h : (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
        (symmMonoidalFun (PBordFrGamma n n) C).core) _⦋0⦌,
      (homotopyFixedPoints.forget _ _).app (op ⦋0⦌) h = symmMonoidalFun.ofNatTrans F := by
  let := PBordFrGamma.symmMonoidalFunModObj.compHom n C χ
  have hfix := fun (c : SimplexCategoryᵒᵖ) (g : C(ExtSimplex c.unop.len, G)) =>
    smulApp_map_ofNatTrans
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
      (PBordFrGamma n n) C F hF c ((χ : C(G, Matrix.orthogonalGroup (Fin n) ℝ)).comp g)
  exact ⟨FusionFieldTheory.constantFixedPoint _ hfix,
    FusionFieldTheory.forget_constantFixedPoint (R := (symmMonoidalFun (PBordFrGamma n n) C).core)
      (symmMonoidalFun.ofNatTrans F) hfix⟩

end Published2.FixedPointStructure
