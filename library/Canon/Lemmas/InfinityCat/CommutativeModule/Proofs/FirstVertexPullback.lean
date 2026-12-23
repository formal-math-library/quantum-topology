import Canon.Lemmas.InfinityCat.CoCartesianEdgesEquivalentOver
import Canon.Lemmas.InfinityCat.FamilyTensor.Pairs
import Canon.Lemmas.InfinityCat.RelativeAdjoint.Initial
import Canon.Lemmas.FurtherNotions.ModuleFunctors.Models.Extension
import Canon.Lemmas.FurtherNotions.ModuleFunctors.Models.FirstObject

/-!
# Maps over a base from the pullback along the first vertex map

Let `s : M ⟶ B` and `t : N ⟶ B` be coCartesian fibrations over a quasicategory and let `P` be the
pullback of `M` along the first vertex map of `B`.  A map `P ⟶ N` over `B` that keeps coCartesian
edges comes from such a map `M ⟶ N`, and this is unique up to equivalence over `B`.

## Main results

* `InfinityCat.ModuleExistence.exists_map_of_firstVertex`
* `InfinityCat.ModuleExistence.areNaturallyEquivalentOver_of_firstVertex_pullback`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open CobordismGeneral.FirstVertex MonoidalClosed FurtherNotions

noncomputable section

namespace InfinityCat.ModuleExistence

section FirstVertices

variable {B : SSet.{u}}

/-- Two chains of simplices with operators between them that fix first vertices have the same
simplex of first vertices. -/
theorem firstVertex_app_eq_of_hom {l : SimplexCategoryᵒᵖ}
    {c c' : ComposableArrows B.Elements l.unop.len} (β : c ⟶ c')
    (hβ : ∀ i, (β.app i).1.unop.toOrderHom 0 = 0) :
    (firstVertex B).app l c = (firstVertex B).app l c' := by
  change B.map (vertexMap (l := l.unop) c).op (c.obj 0).2 =
    B.map (vertexMap (l := l.unop) c').op (c'.obj 0).2
  rw [← (β.app 0).2]
  refine Eq.trans ?_ (B.map_comp_apply _ _ _)
  refine congrArg (fun f => B.map f (c.obj 0).2) (Quiver.Hom.unop_inj ?_)
  ext i : 3
  have h := congrArg (fun f : c.obj 0 ⟶ c'.obj i => f.1.unop.toOrderHom 0)
    (β.naturality (homOfLE (Fin.zero_le i)))
  refine Eq.trans ?_ h
  exact congrArg (c.map (homOfLE (Fin.zero_le i))).1.unop.toOrderHom (hβ i).symm

/-- The homotopy of a transformation that fixes first vertices is constant on first vertices. -/
theorem nerveHomotopy_firstVertex {J : Type u} [Category.{0} J] {F G : J ⥤ B.Elements}
    (α : F ⟶ G) (hα : ∀ j, (α.app j).1.unop.toOrderHom 0 = 0) :
    nerveHomotopy α ≫ firstVertex B = fst _ _ ≫ nerveMap F ≫ firstVertex B := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun ⟨σ, θ⟩ => ?_
  let t := (SimplexCategory.toCat.map (stdSimplex.objEquiv θ)).toFunctor
  let t₀ : Fin (l.unop.len + 1) ⥤ Fin 2 := (Functor.const _).obj 0
  let τ : t₀ ⟶ t := { app := fun i => homOfLE (Fin.zero_le _) }
  have key : ∀ (a : Fin 2) (h : 0 ⟶ a) (j : J), ((transformationFunctor α).map
      (show ((0, j) : Fin 2 × J) ⟶ (a, j) from (h, 𝟙 j))).1.unop.toOrderHom 0 = 0 := by
    intro a h j
    match a, h with
    | 0, h =>
      obtain rfl : h = 𝟙 _ := Subsingleton.elim _ _
      exact congrArg (fun f : F.obj j ⟶ F.obj j => f.1.unop.toOrderHom 0)
        ((transformationFunctor α).map_id (0, j))
    | 1, h =>
      refine Eq.trans (congrArg (fun f : F.obj j ⟶ G.obj j => f.1.unop.toOrderHom 0) ?_) (hα j)
      exact (congrArg (α.app j ≫ ·) (G.map_id j)).trans (Category.comp_id _)
  exact Eq.symm (Eq.trans (congrArg ((firstVertex B).app l)
    (prod'_comp_transformationFunctor_zero α t₀ (fun _ => rfl) σ).symm)
      (firstVertex_app_eq_of_hom (Functor.whiskerRight (NatTrans.prod' τ (𝟙 σ)) _) fun i =>
        key _ (τ.app i) _))

variable (B) in
/-- The first simplex of a chain of simplices has the first vertices of the chain as a face. -/
def firstVertexFace : firstObject B.Elements ⟶ CategoryOfElements.map (firstVertex B) where
  app c := ⟨(vertexMap (l := c.1.unop) c.2).op, rfl⟩
  naturality := by
    rintro ⟨l, c⟩ ⟨l', c'⟩ ⟨θ, hθ⟩
    dsimp only at θ hθ
    change (nerve B.Elements).map θ c = c' at hθ
    subst hθ
    refine Subtype.ext (Quiver.Hom.unop_inj ?_)
    refine Eq.trans ?_ (vertexMap_whiskerLeft θ.unop c)
    exact congrArg (fun f : c.obj 0 ⟶ _ => _ ≫ f.1.unop) (Category.comp_id _)

/-- The first simplex of a chain has its first vertex as the first vertex of the face. -/
theorem firstVertexFace_app_zero (c : (nerve B.Elements).Elements) :
    ((firstVertexFace B).app c).1.unop.toOrderHom 0 = 0 :=
  congrArg (fun f : c.2.obj 0 ⟶ c.2.obj 0 => f.1.unop.toOrderHom 0) (c.2.map_id 0)

end FirstVertices

section Pullback

variable {B M N P : SSet.{u}} {s : M ⟶ B} {a : P ⟶ M} {p : P ⟶ nerve B.Elements}
  (sq : IsPullback a p s (firstVertex B))

/-- A chain of simplices of `M` gives an object of the pullback. -/
def ofElements : nerve M.Elements ⟶ P :=
  sq.lift (firstVertex M) (elementsMap s) (firstVertex_naturality s).symm

/-- The constant family of the first vertices and the first simplices of chains. -/
def firstVertexFamily : nerve P.Elements ⊗ Δ[1] ⟶ P :=
  sq.lift (fst _ _ ≫ firstVertex P ≫ a)
    (elementsMap p ▷ Δ[1] ≫ nerveHomotopy (firstVertexFace B)) (by
      rw [Category.assoc, Category.assoc, Category.assoc,
        nerveHomotopy_firstVertex _ firstVertexFace_app_zero, whiskerRight_fst_assoc,
        nerveMap_firstObject, reassoc_of% firstVertex_naturality p, sq.w])

/-- The family starts at the first vertices. -/
theorem ι₀_firstVertexFamily : ι₀ ≫ firstVertexFamily sq = firstVertex P := by
  refine sq.hom_ext ?_ ?_
  · rw [firstVertexFamily, Category.assoc, sq.lift_fst, ι₀_fst_assoc]
  · rw [firstVertexFamily, Category.assoc, sq.lift_snd, ι₀_comp_assoc, ι₀_nerveHomotopy,
      nerveMap_firstObject, firstVertex_naturality]

/-- The family ends at the chains of simplices of `M`. -/
theorem ι₁_firstVertexFamily : ι₁ ≫ firstVertexFamily sq = elementsMap a ≫ ofElements sq := by
  refine sq.hom_ext ?_ ?_
  · rw [firstVertexFamily, ofElements, Category.assoc, Category.assoc, sq.lift_fst, sq.lift_fst,
      ι₁_fst_assoc, firstVertex_naturality]
  · rw [firstVertexFamily, ofElements, Category.assoc, Category.assoc, sq.lift_snd, sq.lift_snd,
      ι₁_comp_assoc, ι₁_nerveHomotopy]
    exact congrArg elementsMap sq.w.symm

/-- The components of the family are coCartesian. -/
theorem isCoCartesianEdge_firstVertexFamily [Quasicategory B] (hs : InnerFibration s)
    (x : (nerve P.Elements) _⦋0⦌) :
    IsCoCartesianEdge p
      (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ firstVertexFamily sq)) := by
  refine IsCoCartesianEdge.of_isPullback sq ?_
  rw [← SSet.yonedaEquiv_comp, Category.assoc, firstVertexFamily, sq.lift_fst, component_fst_comp]
  exact isCoCartesianEdge_σ_zero' hs _

variable {N : SSet.{u}} {t : N ⟶ B} [Quasicategory B]

/-- **Existence.**  A map over the base from the pullback of a coCartesian fibration along the first
vertex map that keeps coCartesian edges comes from such a map on the fibration. -/
theorem exists_map_of_firstVertex (hs : IsCoCartesianFibration s) (ht : IsCoCartesianFibration t)
    (sq : IsPullback a p s (firstVertex B)) {Θ : P ⟶ N} (hΘ : Θ ≫ t = a ≫ s)
    (hΘc : ∀ e : P _⦋1⦌, IsCoCartesianEdge p e → IsCoCartesianEdge t (Θ.app _ e)) :
    ∃ F : M ⟶ N, F ≫ t = s ∧
      (∀ e : M _⦋1⦌, IsCoCartesianEdge s e → IsCoCartesianEdge t (F.app _ e)) ∧
      AreNaturallyEquivalentOver t (a ≫ F) Θ := by
  have ht' := isIsofibration_of_isCoCartesianFibration ht
  have := ht'.1
  have := ht.1
  have ha : ∀ e : (nerve M.Elements) _⦋1⦌,
      a.app _ ((ofElements sq).app _ e) = (firstVertex M).app _ e := fun e => by
    rw [← NatTrans.comp_app_apply, ofElements, sq.lift_fst]
  have hc : ∀ e : (nerve M.Elements) _⦋1⦌, IsCoCartesianEdge s ((firstVertex M).app _ e) →
      IsCoCartesianEdge t ((ofElements sq ≫ Θ).app _ e) := fun e he =>
    hΘc _ (IsCoCartesianEdge.of_isPullback sq ((congrArg _ (ha e)).mpr he))
  obtain ⟨F, hF, hFΘ⟩ := exists_descent ht' s (ofElements sq ≫ Θ) (fun e he => by
      obtain ⟨z, hz⟩ := firstVertex_app_of_fixesFirst he
      refine IsCoCartesianEdge.invStruct_of_degenerate
        (hc e (by rw [hz]; exact isCoCartesianEdge_σ_zero' hs.1 z)) (s := s.app _ z) ?_
      rw [← NatTrans.comp_app_apply, Category.assoc, hΘ, NatTrans.comp_app_apply,
        NatTrans.comp_app_apply, ha, hz, SSet.σ_naturality_apply])
    (by rw [Category.assoc, hΘ, ofElements, sq.lift_fst_assoc])
  refine ⟨F, hF, fun e he => ?_, areNaturallyEquivalentOver_of_firstVertex
    (by rw [Category.assoc, hF, hΘ]) ?_⟩
  · obtain ⟨e, rfl⟩ := exists_firstVertex_eq e
    exact (hFΘ.isCoCartesianEdge_app_iff ht e).2 (hc e he)
  · have h := CatTransfer.areNaturallyEquivalentOver_comp_left (elementsMap a) hFΘ
    rw [← Category.assoc, firstVertex_naturality, Category.assoc] at h
    refine LanglandsSpectral.areNaturallyEquivalentOver_trans h
      (LanglandsSpectral.areNaturallyEquivalentOver_symm ?_)
    refine areNaturallyEquivalentOver_of_transformation (firstVertexFamily sq ≫ Θ) ?_ ?_ ?_ ?_
    · rw [← Category.assoc, ι₀_firstVertexFamily]
    · rw [← Category.assoc, ι₁_firstVertexFamily, Category.assoc]
    · rw [Category.assoc, Category.assoc, hΘ, firstVertexFamily, sq.lift_fst_assoc, Category.assoc,
        Category.assoc]
    · intro x
      obtain ⟨I⟩ := (hΘc _ (isCoCartesianEdge_firstVertexFamily sq hs.1 x)).invStruct_of_degenerate
        (s := (firstVertex P ≫ a ≫ s).app _ x) (by
          rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc, hΘ,
            firstVertexFamily, sq.lift_fst_assoc, Category.assoc, Category.assoc,
            component_fst_comp])
      exact isInvertibleEdge_of_edge_eq (SSet.yonedaEquiv_comp _ _).symm
        ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

/-- **Uniqueness.**  Maps over the base that are equivalent over it on the pullback along the first
vertex map are equivalent over it. -/
theorem areNaturallyEquivalentOver_of_firstVertex_pullback [Quasicategory N]
    (sq : IsPullback a p s (firstVertex B)) {F G : M ⟶ N} (hF : F ≫ t = s) (hG : G ≫ t = s)
    (h : AreNaturallyEquivalentOver t (a ≫ F) (a ≫ G)) : AreNaturallyEquivalentOver t F G := by
  refine areNaturallyEquivalentOver_of_firstVertex (hF.trans hG.symm) ?_
  have := CatTransfer.areNaturallyEquivalentOver_comp_left (ofElements sq) h
  rwa [ofElements, sq.lift_fst_assoc, sq.lift_fst_assoc] at this

end Pullback

end InfinityCat.ModuleExistence
