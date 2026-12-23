import Canon.HigherCat.ExtendedSingular
import Canon.Lemmas.Bordism.ExtendedSimplexGeometry
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SingularSet

/-!
# Lemmas on extended singular complexes

Basic facts on the extended singular complex of a topological space `X`, the simplicial set
`ContinuousMap.yonedaPresheaf HigherCat.extSimplexTop X` of continuous maps from the extended
simplices to `X`: functoriality, its vertices and edges, the horn-filling property, and the
comparison with the singular simplicial set of Mathlib.

## Main results

* `HigherCat.extSing.kanComplex`: the extended singular complex of a space is a Kan complex.
* `HigherCat.extSing.vertexEquiv`: its vertices are the points of the space.
* `HigherCat.extSing.exists_edge_iff_joined`: two points are the ends of an edge exactly when
  they are joined by a path.
* `HigherCat.extSing.toSing`: the restriction map to `TopCat.toSSet`, surjective on simplices
  of each dimension.
* `HigherCat.extSing.prodIso`: the extended singular complex commutes with binary products.
* `HigherCat.extSing.functor_isRightAdjoint`: the extended singular complex functor has a left
  adjoint.
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat

open HigherBord

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The map of extended singular complexes induced by the identity is the identity. -/
theorem extSing.map_id : extSing.map (ContinuousMap.id X) = 𝟙
    (ContinuousMap.yonedaPresheaf extSimplexTop X) := by
  ext n σ
  rfl

/-- The map of extended singular complexes induced by a composite is the composite. -/
theorem extSing.map_comp (f : C(X, Y)) (g : C(Y, Z)) :
    extSing.map (g.comp f) = extSing.map f ≫ extSing.map g := by
  ext n σ
  rfl

section Vertices

/-- The vertices of the extended singular complex of a space are the points of the space: a
vertex is evaluated at the unique point of the extended `0`-simplex. -/
def extSing.vertexEquiv (X : Type u) [TopologicalSpace X] :
    (ContinuousMap.yonedaPresheaf extSimplexTop X) _⦋0⦌ ≃ X where
  toFun σ := (show C(ExtSimplex 0, X) from σ) (ExtSimplex.vertex 0)
  invFun x := ContinuousMap.const (ExtSimplex 0) x
  left_inv σ := ContinuousMap.ext fun s => by
    rw [ExtSimplex.eq_vertex_zero s]
    rfl
  right_inv _ := rfl

/-- The source of an edge of the extended singular complex, its face with index one, is the
value of the edge at the vertex `0` of the extended `1`-simplex. -/
theorem extSing_δ_one_edge (σ : C(ExtSimplex 1, X)) :
    SimplicialObject.δ (ContinuousMap.yonedaPresheaf extSimplexTop X) (1 : Fin 2) σ =
        ContinuousMap.const (ExtSimplex 0) (σ (ExtSimplex.vertex 0)) := by
  refine ContinuousMap.ext fun s => ?_
  rw [ExtSimplex.eq_vertex_zero s]
  exact congrArg σ (ExtSimplex.map_vertex _ _)

/-- The target of an edge of the extended singular complex, its face with index zero, is the
value of the edge at the vertex `1` of the extended `1`-simplex. -/
theorem extSing_δ_zero_edge (σ : C(ExtSimplex 1, X)) :
    SimplicialObject.δ (ContinuousMap.yonedaPresheaf extSimplexTop X) (0 : Fin 2) σ =
        ContinuousMap.const (ExtSimplex 0) (σ (ExtSimplex.vertex 1)) := by
  refine ContinuousMap.ext fun s => ?_
  rw [ExtSimplex.eq_vertex_zero s]
  exact congrArg σ (ExtSimplex.map_vertex _ _)

/-- Two points of a space are the values at the two vertices of an edge of its extended singular
complex exactly when they are joined by a path. -/
theorem extSing.exists_edge_iff_joined (x y : X) :
    (∃ σ : C(ExtSimplex 1, X), σ (ExtSimplex.vertex 0) = x ∧ σ (ExtSimplex.vertex 1) = y) ↔
      Joined x y := by
  constructor
  · rintro ⟨σ, rfl, rfl⟩
    exact ⟨⟨⟨fun t => σ (ExtSimplex.edgePoint t),
      σ.continuous.comp (ExtSimplex.continuous_edgePoint.comp continuous_subtype_val)⟩,
      congrArg σ ExtSimplex.edgePoint_zero, congrArg σ ExtSimplex.edgePoint_one⟩⟩
  · rintro ⟨γ⟩
    refine ⟨⟨fun s => γ.extend (s.1 1),
      γ.continuous_extend.comp ((continuous_apply 1).comp continuous_subtype_val)⟩, ?_, ?_⟩
    · show γ.extend ((ExtSimplex.vertex (0 : Fin 2)).1 1) = x
      simp [ExtSimplex.vertex]
    · show γ.extend ((ExtSimplex.vertex (1 : Fin 2)).1 1) = y
      simp [ExtSimplex.vertex]

end Vertices

section Kan

/-- The simplicial identity for the face maps of extended simplices. -/
theorem map_succAbove_map_succAbove {n : ℕ} (j k : Fin (n + 3)) (hjk : j < k)
    (w : ExtSimplex n) :
    ExtSimplex.map k.succAbove (ExtSimplex.map (j.castPred (Fin.ne_last_of_lt hjk)).succAbove w) =
      ExtSimplex.map j.succAbove
        (ExtSimplex.map (k.pred (Fin.ne_zero_of_lt hjk)).succAbove w) := by
  have h := SimplexCategory.δ_comp_δ' (n := n) (i := j.castPred (Fin.ne_last_of_lt hjk)) (j := k)
    (by simpa using hjk)
  have h2 := congrArg (fun θ => extSimplexMap θ w) h
  simp only [extSimplexMap_comp] at h2
  exact h2

/-- The extended singular complex of a topological space is a Kan complex: a horn is filled by
composing with a retraction of the extended simplex onto the extended horn. -/
instance extSing.kanComplex (X : Type u) [TopologicalSpace X] : SSet.KanComplex
    (ContinuousMap.yonedaPresheaf extSimplexTop X) := by
  rw [SSet.KanComplex.iff]
  intro n i f hf
  let σ : ∀ j : Fin (n + 2), j ≠ i → C(ExtSimplex n, X) := fun j hj => SSet.yonedaEquiv (f j hj)
  have key : ∀ (j k : Fin (n + 2)) (hj : j ≠ i) (hk : k ≠ i) (y : ExtSimplex (n + 1)), j < k →
      y.1 j = 0 → y.1 k = 0 →
      σ j hj (ExtSimplex.faceProj j y) = σ k hk (ExtSimplex.faceProj k y) := by
    intro j k hj hk y hjk hyj hyk
    obtain _ | n := n
    · exfalso
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
    · have hc := congrArg SSet.yonedaEquiv (hf j k hj hk hjk)
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp] at hc
      have hu := ExtSimplex.map_faceProj j y hyj
      have hu0 : (ExtSimplex.faceProj j y).1 (k.pred (Fin.ne_zero_of_lt hjk)) = 0 := by
        have := ExtSimplex.map_succAbove_val_succAbove j (ExtSimplex.faceProj j y)
          (k.pred (Fin.ne_zero_of_lt hjk))
        rw [hu, Fin.succAbove_pred_of_lt j k hjk] at this
        rw [← this, hyk]
      have hw := ExtSimplex.map_faceProj _ _ hu0
      set w := ExtSimplex.faceProj (k.pred (Fin.ne_zero_of_lt hjk)) (ExtSimplex.faceProj j y)
      have hk' : ExtSimplex.faceProj k y =
          ExtSimplex.map (j.castPred (Fin.ne_last_of_lt hjk)).succAbove w := by
        rw [← ExtSimplex.faceProj_map k
          (ExtSimplex.map (j.castPred (Fin.ne_last_of_lt hjk)).succAbove w),
          map_succAbove_map_succAbove j k hjk w, hw, hu]
      rw [hk', ← hw]
      exact congrArg (fun τ : C(ExtSimplex n, X) => τ w) hc
  have hσ : ∀ (j k : Fin (n + 2)) (hj : j ≠ i) (hk : k ≠ i) (y : ExtSimplex (n + 1)),
      y.1 j = 0 → y.1 k = 0 →
      σ j hj (ExtSimplex.faceProj j y) = σ k hk (ExtSimplex.faceProj k y) := by
    intro j k hj hk y hyj hyk
    rcases lt_trichotomy j k with h | rfl | h
    · exact key j k hj hk y h hyj hyk
    · rfl
    · exact (key k j hk hj y h hyk hyj).symm
  obtain ⟨τ, hτ⟩ := ExtSimplex.exists_horn_filler i σ hσ
  let τ' : (ContinuousMap.yonedaPresheaf extSimplexTop X) _⦋n + 1⦌ := τ
  refine ⟨SSet.yonedaEquiv.symm τ', fun j hj => ?_⟩
  refine (SSet.stdSimplex.δ_comp_yonedaEquiv_symm τ' j).trans ?_
  rw [Equiv.symm_apply_eq]
  exact ContinuousMap.ext fun z => hτ j hj z

end Kan

section Comparison

/-- The inclusion of the standard simplex into the extended simplex, as a continuous map. -/
def stdSimplexIncl (l : ℕ) : C(stdSimplex ℝ (Fin (l + 1)), ExtSimplex l) :=
  ⟨ExtSimplex.ofStdSimplex, ExtSimplex.continuous_ofStdSimplex⟩

/-- A simplicial operator acts on a simplex of the singular simplicial set of a space, seen as
a continuous map on the standard simplex, by precomposition with the induced affine map. -/
theorem toSSet_map_apply (W : TopCat.{u}) {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m)
    (τ : (TopCat.toSSet.obj W).obj n) (x : stdSimplex ℝ (Fin (m.unop.len + 1))) :
    W.toSSetObjEquiv m ((TopCat.toSSet.obj W).map θ τ) x =
      W.toSSetObjEquiv n τ (stdSimplex.map θ.unop.toOrderHom x) :=
  rfl

/-- The comparison map from the extended singular complex of a space to its singular simplicial
set: a simplex, a continuous map on the extended simplex, is restricted to the standard
simplex. -/
noncomputable def extSing.toSing (X : Type u) [TopologicalSpace X] :
    ContinuousMap.yonedaPresheaf extSimplexTop X ⟶ TopCat.toSSet.obj (TopCat.of X) where
  app n := ↾fun σ => ((TopCat.of X).toSSetObjEquiv n).symm (σ.comp (stdSimplexIncl n.unop.len))
  naturality n m θ := by
    ext (σ : C(ExtSimplex n.unop.len, X))
    show ((TopCat.of X).toSSetObjEquiv m).symm
        ((σ.comp (extSimplexMap θ.unop)).comp (stdSimplexIncl m.unop.len)) =
      (TopCat.toSSet.obj (TopCat.of X)).map θ
        (((TopCat.of X).toSSetObjEquiv n).symm (σ.comp (stdSimplexIncl n.unop.len)))
    apply ((TopCat.of X).toSSetObjEquiv m).injective
    rw [Equiv.apply_symm_apply]
    ext x
    rw [toSSet_map_apply, Equiv.apply_symm_apply]
    exact congrArg σ (ExtSimplex.map_ofStdSimplex _ x)

/-- The comparison map to the singular simplicial set restricts a simplex to the standard
simplex. -/
theorem extSing.toSing_app_apply (n : SimplexCategoryᵒᵖ) (σ : C(ExtSimplex n.unop.len, X))
    (x : stdSimplex ℝ (Fin (n.unop.len + 1))) :
    (TopCat.of X).toSSetObjEquiv n ((extSing.toSing X).app n σ) x =
      σ (ExtSimplex.ofStdSimplex x) :=
  congrArg (fun τ : C(stdSimplex ℝ (Fin (n.unop.len + 1)), X) => τ x)
    (Equiv.apply_symm_apply ((TopCat.of X).toSSetObjEquiv n) _)

/-- Every singular simplex of a space is the restriction of a simplex of its extended singular
complex: the comparison map is surjective in each dimension. -/
theorem extSing.toSing_app_surjective (X : Type u) [TopologicalSpace X]
    (n : SimplexCategoryᵒᵖ) : Function.Surjective ((extSing.toSing X).app n) := by
  intro τ
  let σ : C(ExtSimplex n.unop.len, X) := ((TopCat.of X).toSSetObjEquiv n τ).comp
    ⟨ExtSimplex.toStdSimplex, ExtSimplex.continuous_toStdSimplex⟩
  refine ⟨σ, ?_⟩
  apply ((TopCat.of X).toSSetObjEquiv n).injective
  ext x
  rw [extSing.toSing_app_apply]
  exact congrArg ((TopCat.of X).toSSetObjEquiv n τ) (ExtSimplex.toStdSimplex_ofStdSimplex x)

end Comparison

section Product

open MonoidalCategory CartesianMonoidalCategory

/-- The extended singular complex of a product of two spaces is the product of the extended
singular complexes: a simplex of the product is a pair of simplices of the factors. -/
def extSing.prodIso (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] :
    ContinuousMap.yonedaPresheaf extSimplexTop (X × Y) ≅ ContinuousMap.yonedaPresheaf extSimplexTop
        X ⊗ ContinuousMap.yonedaPresheaf extSimplexTop Y where
  hom := lift (extSing.map ContinuousMap.fst) (extSing.map ContinuousMap.snd)
  inv :=
    { app := fun n => ↾fun p => ContinuousMap.prodMk p.1 p.2
      naturality := fun n m θ => by
        ext p
        rfl }
  hom_inv_id := by
    ext n σ
    rfl
  inv_hom_id := by
    ext n p
    · rfl
    · rfl

end Product

section Adjoint

/-- The cosimplicial space of extended simplices lifted to an arbitrary universe. -/
def extSimplexTopULift : SimplexCategory ⥤ TopCat.{u} where
  obj n := TopCat.of (ULift.{u} (ExtSimplex n.len))
  map θ := TopCat.ofHom ⟨fun s => ULift.up (extSimplexMap θ s.down),
    continuous_uliftUp.comp ((extSimplexMap θ).continuous.comp continuous_uliftDown)⟩
  map_id n := by
    ext s
    simp [extSimplexMap_id]
  map_comp θ τ := by
    ext s
    simp [extSimplexMap_comp]

/-- A simplex of the extended singular complex of a space is a morphism of topological spaces
out of the corresponding extended simplex. -/
def extSing.levelEquiv (X : TopCat.{u}) (n : SimplexCategoryᵒᵖ) :
    C(ExtSimplex n.unop.len, X) ≃ ULift.{0} (extSimplexTopULift.{u}.obj n.unop ⟶ X) where
  toFun σ := ULift.up (TopCat.ofHom (σ.comp ⟨ULift.down, continuous_uliftDown⟩))
  invFun f := f.down.hom.comp ⟨ULift.up, continuous_uliftUp⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The extended singular complex functor is the nerve functor attached to the cosimplicial
space of extended simplices. -/
def extSing.functorIso :
    extSing.functor.{u} ≅ Presheaf.restrictedULiftYoneda.{0} extSimplexTopULift.{u} :=
  NatIso.ofComponents (fun X => NatIso.ofComponents
    (fun n => Equiv.toIso (extSing.levelEquiv X n)) (by
      intro n m θ
      ext σ
      rfl)) (by
    intro X Y f
    ext n σ
    rfl)

set_option backward.isDefEq.respectTransparency false in
/-- The extended singular complex functor has a left adjoint, the realisation of a simplicial
set by extended simplices. -/
instance extSing.functor_isRightAdjoint : extSing.functor.{u}.IsRightAdjoint :=
  have : (Presheaf.restrictedULiftYoneda.{0} extSimplexTopULift.{u}).IsRightAdjoint :=
    (Presheaf.uliftYonedaAdjunction
      (SSet.stdSimplex.{u}.leftKanExtension extSimplexTopULift)
      (SSet.stdSimplex.{u}.leftKanExtensionUnit extSimplexTopULift)).isRightAdjoint
  Functor.isRightAdjoint_of_iso extSing.functorIso.symm

end Adjoint

end HigherCat
