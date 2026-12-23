import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveFibre
import Canon.Lemmas.InfinityCat.RelativeNerveArrows
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

/-!
# The cylinder of strict arrows at one object

On the simplices of `P i`, inside the relative nerve over the object `i`, the cylinder of strict
arrows from `S` to `T` is the constant family at `T i` precomposed at the bottom with the given
simplices of maps from `S i` to `T i`.

## Main results

* `CoherentNerve.StrictArrows.nerveMap_eq_cylinder_value`
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite
open InfinityCat.Monadicity
open Export (RelativeNerveSimplex relativeNerve)

noncomputable section

namespace CoherentNerve

variable {C : Type (u + 1)} [Category.{u} C] [SimplicialCategory C]
  {I : Type (u + 1)} [SmallCategory I]

/-- The vertex of a functor to a coherent nerve at an object. -/
theorem nerveToCoherent_objVertex (F : I ⥤ C) (i : I) :
    (nerveToCoherent F).app (op ⦋0⦌) (objVertex i) = vertexOf (F.obj i) :=
  enrichedFunctor_ext_of_sigma fun ⟨a⟩ ⟨b⟩ d w => by
    refine Eq.trans ?_ (vertexOf_sigma (F.obj i) a b w).symm
    refine congrArg (fun z => (⟨F.obj i, F.obj i, z⟩ : Σ X Y : C, (sHom X Y).obj d)) ?_
    refine Eq.trans ?_ (constSimplex_id (F.obj i) d)
    exact congrArg (constSimplex · d) (F.map_id i)

namespace StrictArrows

variable {S T : I ⥤ C} {P : I ⥤ SSet.{u + 1}} (A : StrictArrows S T P)

/-- The value between two ends from the start to the end, with its source and target. -/
theorem sigma_endApp_zero_one {s t : Fin 2} (hs : s = 0) (ht : t = 1) (h : s ≤ t) {i j : I}
    (g : i ⟶ j) {d : SimplexCategoryᵒᵖ} (x : s = 0 → t = 1 → (P.obj j).obj d) :
    (⟨_, _, A.endApp s t h g x⟩ : Σ X Y : C, (sHom X Y).obj d) =
      ⟨S.obj i, T.obj j, sComp (constSimplex (S.map g) d)
        ((A.app j).app d (x hs ht)).down⟩ := by
  subst hs ht
  rfl

/-- The last elements before the crossing of an identity of the vertices give the simplex. -/
theorem crossValue_valueIncl (i : I) {n : SimplexCategoryᵒᵖ} (p : (P.obj i).obj n)
    (τ : Fin (n.unop.len + 1) →o Fin 2) {a b : ULift.{u} (Fin (n.unop.len + 1))}
    {d : SimplexCategoryᵒᵖ} (w : (Chains a b).obj d) (ha : τ a.down = 0) :
    crossValue (show RelativeNerveSimplex P n.unop from (valueIncl P i).app n p) τ w ha =
      (P.obj i).map (crossing τ ha w).op p := by
  change (P.map (𝟙 i)).app d ((P.map (𝟙 i)).app d ((P.obj i).map (crossing τ ha w).op p)) = _
  simp only [CategoryTheory.Functor.map_id]
  rfl

/-- **The cylinder on the simplices over one object is the precomposed constant family.** -/
theorem nerveMap_eq_cylinder_value (i : I)
    (H : BottomTransfer.IsConstantAtZero (fun _ : PUnit.{1} => T.obj i) ⟨⟩
      (fun _ => (SSet.const (vertexOf (T.obj i)) : P.obj i ⊗ Δ[1] ⟶ SimplicialNerve C))
      (snd (P.obj i) Δ[1])) :
    BottomAction.nerveMap (fst (P.obj i) Δ[1] ≫ A.app i) H =
      lift (snd _ _) (fst _ _ ≫ valueIncl P i) ≫ A.cylinder := by
  have hend (ε : Fin 2) (F : I ⥤ C)
      (hF : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm ε)) (𝟙 _) ≫ A.cylinder =
        Export.relativeNerve.proj P ≫ nerveToCoherent F)
      (d : SimplexCategoryᵒᵖ) (x : (P.obj i ⊗ Δ[1]).obj d)
      (hx : ∀ a, thr.{u, u + 1} (snd (P.obj i) Δ[1]) x a = ε) :
      (lift (snd _ _) (fst _ _ ≫ valueIncl P i) ≫ A.cylinder).app d x =
        (SimplicialNerve C).map (SimplexCategory.const d.unop ⦋0⦌ 0).op (vertexOf (F.obj i)) := by
    have hx' : x.2 = (SSet.const (X := P.obj i) (Y := (Δ[1] : SSet.{u + 1}))
        (SSet.stdSimplex.obj₀Equiv.symm ε)).app d x.1 :=
      SSet.stdSimplex.ext _ _ fun l => (hx ⟨l⟩).trans rfl
    refine Eq.trans ?_ (congrArg ((SimplicialNerve C).map _) (nerveToCoherent_objVertex F i))
    refine Eq.trans ?_ ((congr($(congr($(hF).app d)) ((valueIncl P i).app d x.1))).trans
      (NatTrans.naturality_apply (nerveToCoherent F) _ (objVertex i)))
    exact congrArg (fun t => A.cylinder.app d (t, (valueIncl P i).app d x.1)) hx'
  refine BottomAction.nerveMap_eq _ H _ (hend 0 S A.lift_zero_cylinder)
    (fun d x hx => ((hend 1 T A.lift_one_cylinder d x hx).trans rfl).symm) ?_
  intro d x a b ha hb d' w
  refine Eq.trans ?_ (A.sigma_endApp_zero_one (show SSet.stdSimplex.asOrderHom x.2 a.down = 0
    from ha) (show SSet.stdSimplex.asOrderHom x.2 b.down = 1 from hb) _ _ _).symm
  refine congrArg (fun z => (⟨S.obj i, T.obj i, z⟩ : Σ X Y : C, (sHom X Y).obj d')) ?_
  have hleg : (H.isBottomed x).leg ha hb w ⟨⟩ = sId (T.obj i) d' :=
    eq_of_heq ((Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 (mk_sCast _ _ _ |>.trans
      (vertexOf_sigma (T.obj i) _ _
        (Chains.push (SimplexCategory.const d.unop ⦋0⦌ 0).toOrderHom.uliftMap w)))).2)).2)
  refine (congrArg (sComp _) hleg).trans ((sComp_id _).trans ?_)
  refine Eq.trans ?_ (congrArg (sComp · _) ((congrArg (constSimplex · d')
    (show S.map (𝟙 i) = 𝟙 _ from S.map_id i)).trans (constSimplex_id _ _)).symm)
  refine Eq.trans ?_ (sId_comp _).symm
  refine congrArg ULift.down ?_
  refine congrArg ((A.app i).app d') (Eq.trans ?_
    (crossValue_valueIncl i x.1 (SSet.stdSimplex.asOrderHom x.2) w ha).symm)
  rfl

end StrictArrows

end CoherentNerve
