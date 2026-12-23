import Canon.Lemmas.FurtherNotions.LevinWen.NetCoord
import Canon.StringNet.SplitEdge

/-!
# The matrix of the amplitudes of a loop

The string nets of the labellings of the links, with a frame vector at every vertex, are a basis. In
this basis the matrix elements of a plaquette operator of string nets are the amplitudes of a loop
around the plaquette. So these are the matrix elements of commuting orthogonal projections.

## Main definitions

* `FurtherNotions.LevinWen.indexBasis`: the basis.

## Main results

* `FurtherNotions.LevinWen.toMatrix_plaquette`: the matrix.
* `FurtherNotions.LevinWen.isStarProjection_toMatrix_plaquette`: it is an orthogonal projection.
-/

universe v u

namespace FurtherNotions.LevinWen

open CategoryTheory MonoidalCategory TensorCat StringNet FurtherTheory.StringNet
open scoped Classical

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsFusion ℂ C] [DaggerCategory C] [IsUnitarySphericalFusion C]
  {D V E F : Type} [Fintype D] [Fintype V] [Fintype E]
  {Γ : CombinatorialMapB D V E F} {o : Orientation Γ.dual}
  {first : {a : V → D // ∀ v, Γ.vert (a v) = v}}
  (B : {B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W) //
    ∀ W, IsOrthonormalFamily (B W)})

/-- The string nets of the labellings with a frame vector at every vertex. -/
noncomputable def indexBasis : Module.Basis (NetIndex C Γ o first) ℂ
    (space ℂ C Γ.dual o fun v => Γ.flip (first.1 v)) :=
  (netBasis B.1 (scalarDim_re_pos IsUnitarySphericalFusion.isUnitaryPivotal)
    fun W => linearIndependent_of_comp_dagger (B.1 W) (B.2 W)).reindex (netEquiv C Γ o first).symm

theorem indexBasis_apply (q : NetIndex C Γ o first) :
    indexBasis B q = netState Γ o first B.1 (configOfIndex q) :=
  (Module.Basis.reindex_apply _ _ _).trans (netBasis_apply _ _ _ _)

/-- The string net of a labelling, weighted by the roots of the dimensions. -/
theorem indexBasis_eq (q : NetIndex C Γ o first) : indexBasis B q =
    (∏ e, (Real.sqrt (PivotalCategoryB.scalarDim ℂ (q.1 e).out).re : ℂ)) •
      mk ℂ Γ.dual o _ (fun e => (q.1 e).out) fun v => B.1 _ (q.2 v) := by
  rw [indexBasis, netBasis, Module.Basis.reindex_apply, Module.Basis.reindex_apply,
    Module.Basis.map_apply, Equiv.symm_symm, Equiv.symm_apply_apply, stateBasis_apply,
    LinearEquiv.ofBijective_apply, weightedDualGraphMap_labelIncl_labelTprod,
    finprod_eq_prod_of_fintype]
  rfl

variable [Fintype (SimpleClass C)]

/-- The matrix of the plaquette operator of string nets. -/
theorem toMatrix_plaquette_apply (p : F) (q q' : NetIndex C Γ o first) :
    LinearMap.toMatrix (indexBasis B) (indexBasis B) (plaquette ℂ Γ.dual o _ p) q' q =
      plaquetteColumn Γ o first B.1 (scalarDim_re_pos IsUnitarySphericalFusion.isUnitaryPivotal)
        (fun W => linearIndependent_of_comp_dagger (B.1 W) (B.2 W)) p (configOfIndex q)
        (configOfIndex q') := by
  rw [LinearMap.toMatrix_apply, indexBasis_apply, ← netCoord_plaquette, indexBasis,
    Module.Basis.repr_reindex_apply]
  rfl

/-- **The matrix elements are the amplitudes of a loop.** -/
theorem toMatrix_plaquette (p : F) (q q' : NetIndex C Γ o first) :
    LinearMap.toMatrix (indexBasis B) (indexBasis B) (plaquette ℂ Γ.dual o _ p) q' q =
      if h : (∀ e, ¬ PlaquetteHasLink Γ p e → q'.1 e = q.1 e) ∧
          ∀ v, ¬ PlaquetteHasVertex Γ p v → (q'.2 v : ℕ) = q.2 v then
        loopAmplitude Γ o first p q.1 q'.1 h.1 (fun v => B.1 _ (q.2 v)) fun v => B.1 _ (q'.2 v)
      else 0 := by
  rw [toMatrix_plaquette_apply, plaquetteColumn_configOfIndex]
  refine dite_congr (propext (and_congr_right fun hl => forall_congr' fun v =>
    imp_congr_right fun hv => ?_)) (fun _ => rfl) fun _ => rfl
  have h : (fun d : {d : D // Γ.vert d = v} => q'.1 (Γ.edge d.1)) = fun d => q.1 (Γ.edge d.1) :=
    funext fun d => hl _ fun hd => hv (d.2 ▸ plaquetteHasVertex_of_plaquetteHasLink d.1 hd)
  refine (configOfIndex_vertex_iff q q' v ((vertexWord_edge q.1 v).symm.trans
    ((congrArg (vertexWord C Γ o first v) h.symm).trans (vertexWord_edge q'.1 v))) h).trans ?_
  exact Fin.ext_iff.trans eq_comm

/-- **The matrix is an orthogonal projection.** -/
theorem isStarProjection_toMatrix_plaquette (p : F) : IsStarProjection
    (LinearMap.toMatrix (indexBasis (Γ := Γ) (o := o) (first := first) B) (indexBasis B)
      (plaquette ℂ Γ.dual o _ p)) where
  isIdempotentElem := (isIdempotentElem_plaquette ℂ Γ.dual o _ dual_face_first p).map
    (LinearMap.toMatrixAlgEquiv (indexBasis B))
  isSelfAdjoint := Matrix.ext fun q' q => by
    rw [Matrix.star_apply, toMatrix_plaquette_apply, toMatrix_plaquette_apply]
    exact conj_plaquetteColumn IsUnitarySphericalFusion.isUnitaryPivotal B.1 B.2 p _ _

end FurtherNotions.LevinWen
