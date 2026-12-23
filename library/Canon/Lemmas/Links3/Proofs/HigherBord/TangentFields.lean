/-
Frames of tangent vectors and restriction of structured bordisms, as proofs about bordisms have
them.
-/
import Canon.CobordismLow.Structured.Proofs.Continuous.Comparison
import Canon.Geometry.Manifold.Instances.Grassmannian
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.RestrictFields

/-!
# Bordisms with tangent fields

Proofs about bordisms with a tangential structure use families of bordisms over topological
simplices with a field of values attached to the tangent spaces.  For fields of `r` independent
vectors the values at a subspace are its `r`-frames.  The structure maps of the official space of
structured bordisms turn into restrictions of such families, along the affine map of simplices and
to the selected intervals.

## Main results

* `Published3.Links.TangentFields.exists_homeomorph_stiefelManifold`
* `Published3.Links.TangentFields.strToFields_structureMap`
-/

open CategoryTheory Opposite Bundle HigherBord Canon Canon.Bordism CobordismLow

namespace Published3.Links.TangentFields

variable {n : ℕ}

/-- **The values of a field of `r` vectors at a subspace are the points of the Stiefel manifold of
the subspace**, and a linear map moves them vector by vector. -/
theorem exists_homeomorph_stiefelManifold (r : ℕ) (W : Submodule ℝ (Ambient n)) :
    ∃ e : StiefelManifold ℝ W r ≃ₜ {v : (frameType n r).Value // (frameType n r).IsAdmissible W v},
      ∀ v (L : Ambient n →ₗ[ℝ] Ambient n), (frameType n r).map L (e v) = fun i => L (v.1 i) := by
  let e : StiefelManifold ℝ W r ≃
      {v : (frameType n r).Value // (frameType n r).IsAdmissible W v} :=
    { toFun v := ⟨fun i => v.1 i, v.2.map' W.subtype W.ker_subtype, fun i => (v.1 i).2⟩
      invFun v := ⟨fun i => ⟨v.1 i, v.2.2 i⟩, v.2.1.of_comp W.subtype⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  have h₁ : Continuous e := Continuous.subtype_mk (continuous_pi fun i =>
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val)) _
  have h₂ : Continuous (Subtype.val :
      {v : (frameType n r).Value // (frameType n r).IsAdmissible W v} → (frameType n r).Value) :=
    continuous_subtype_val
  have h₃ : Continuous e.symm := Continuous.subtype_mk (continuous_pi fun i =>
    Continuous.subtype_mk ((continuous_apply i).comp h₂) _) _
  exact ⟨⟨e, h₁, h₃⟩, fun _ _ => rfl⟩

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- **The structure maps of the space of structured bordisms are restrictions**: the family of a
tuple of structured bordisms, moved along a map `f` of simplices and a selection `g` of intervals,
is the restriction of the family of the tuple along the affine map of `f` to the selected
intervals. -/
theorem strToFields_structureMap {m : HigherCat.SegalGamma} {K K' : (Fin n → SimplexCategory)ᵒᵖ}
    (g : K ⟶ K') {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (p : (((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).obj m).obj K).obj L) :
    strToFields (a := L'.unop)
      ((((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).obj m).map g).app L'
        ((((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).obj m).obj K).map f p)) =
      (strToFields (a := L.unop) p).restrict (TopologicalSimplex.map f.unop)
        ((strToFields (a := L.unop) p).family.intervals.reindex
          (fun i => (g.unop i).toOrderHom) f.unop)
        ((strToFields (a := L.unop) p).family.intervals.refines_reindex _ _) := by
  refine (strToFields_reindex _ _).trans ((congrArg (fun σ => StructuredFamily.reindex σ some _ _)
    (strToFields_spatial f.unop p)).trans ?_)
  refine (StructuredFamily.reindex_reindex _ _ _ _ _ _ _).trans ?_
  rw [← StructuredFamily.reindex_eq_restrict]
  rfl

end Published3.Links.TangentFields
