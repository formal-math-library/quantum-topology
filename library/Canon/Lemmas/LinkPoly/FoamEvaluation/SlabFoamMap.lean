/-
The maps of state spaces of slab foams between dual webs.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.IntegralSplittingDual
import Canon.Lemmas.LinkPoly.FoamEvaluation.LatticeCriterion

/-!
# Maps of slab foams between dual webs

Between dual webs the colour matrix of a slab foam is a map of state spaces over the integers.
These maps compose as the foams stack, agree when the matrices agree on colourings, and are the
maps of the foams for foams between webs.

* `GlFoam.SlabFoam.map`: the map.
* `GlFoam.SlabFoam.map_stack`: the map of a stack is the composite.
* `GlFoam.SlabFoam.map_comp_eq_map_comp`: composites with equal products of matrices are equal.
* `GlFoam.SlabFoam.map_classOfVector_eq_zero_iff`: the kernel, read on vectors.
-/

namespace GlFoam

variable {N : ℕ} {Γ Γ' Γ'' : PlaneWeb}

namespace SlabFoam

/-- The map of state spaces of a slab foam between dual webs. -/
noncomputable def map (W : SlabFoam Γ Γ') (hΓ : IsDualWeb N Γ) (hΓ' : IsDualWeb N Γ') :
    StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ' :=
  StateSpace.matrixMap hΓ.separate (colourMatrix N W)
    (W.carriesLattice_colourMatrix hΓ'.latticeIsDual hΓ.isFillable hΓ'.isFillable)

variable (hΓ : IsDualWeb N Γ) (hΓ' : IsDualWeb N Γ') (hΓ'' : IsDualWeb N Γ'')

/-- The map on the class of a vector. -/
theorem map_classOfVector (W : SlabFoam Γ Γ') (x : colourLattice N Γ) :
    W.map hΓ hΓ' (classOfVector N Γ x) = classOfVector N Γ'
      ⟨Matrix.vecMul x.1 (colourMatrix N W),
        (W.carriesLattice_colourMatrix hΓ'.latticeIsDual hΓ.isFillable
          hΓ'.isFillable).vecMul_mem x.2⟩ :=
  StateSpace.matrixMap_classOfVector _ _ x

/-- A class is sent to zero exactly when its vector times the matrix is zero. -/
theorem map_classOfVector_eq_zero_iff (W : SlabFoam Γ Γ') (x : colourLattice N Γ) :
    W.map hΓ hΓ' (classOfVector N Γ x) = 0 ↔ Matrix.vecMul x.1 (colourMatrix N W) = 0 := by
  rw [map_classOfVector, map_eq_zero_iff _ hΓ'.separate.classOfVector_injective, Subtype.ext_iff,
    ZeroMemClass.coe_zero]

/-- Slab foams whose matrices agree between colourings have the same map. -/
theorem map_congr {W W' : SlabFoam Γ Γ'}
    (e : ∀ γ γ', Γ.IsColouring γ → Γ'.IsColouring γ' →
      colourMatrix N W γ γ' = colourMatrix N W' γ γ') :
    W.map hΓ hΓ' = W'.map hΓ hΓ' := by
  classical
  refine StateSpace.matrixMap_congr _ _ _ fun F => vecMul_eq_of_colourBlock_eq
    (fun _ _ _ h => colourMatrix_eq_zero W fun hh => h hh.2)
    (fun _ _ _ h => colourMatrix_eq_zero W' fun hh => h hh.2) ?_
    fun γ hγ => FoamBetween.colourVector_eq_zero F fun h => hγ h.isColouring
  ext a b
  exact e a.1 b.1 (Finset.mem_filter.1 a.2).2 (Finset.mem_filter.1 b.2).2

/-- The map of a foam between webs is the map of the foam. -/
theorem map_toSlab (W : FoamBetween Γ Γ') :
    W.toSlab.map hΓ hΓ' = StateSpace.foamMap N ℤ W := by
  rw [← StateSpace.matrixMap_colourMatrix hΓ.separate W]
  refine StateSpace.matrixMap_congr _ _ _ fun F => ?_
  rw [colourMatrix_toSlab W hΓ.isFillable hΓ'.isFillable]

/-- **The map of a stack is the composite.** -/
theorem map_stack (W : SlabFoam Γ Γ') (W' : SlabFoam Γ' Γ'') :
    (W.stack W').map hΓ hΓ'' = (W'.map hΓ' hΓ'').comp (W.map hΓ hΓ') := by
  refine Eq.trans ?_ (StateSpace.matrixMap_mul hΓ.separate hΓ'.separate
    (W.carriesLattice_colourMatrix hΓ'.latticeIsDual hΓ.isFillable hΓ'.isFillable)
    (W'.carriesLattice_colourMatrix hΓ''.latticeIsDual hΓ'.isFillable hΓ''.isFillable))
  refine StateSpace.matrixMap_congr _ _ _ fun F => ?_
  rw [colourMatrix_stack W W' hΓ'.isFillable]

/-- **Composites compare as products of matrices.** -/
theorem map_comp_eq_map_comp {Δ : PlaneWeb} (hΔ : IsDualWeb N Δ) {W : SlabFoam Γ Γ'}
    {W' : SlabFoam Γ' Γ''} {V : SlabFoam Γ Δ} {V' : SlabFoam Δ Γ''}
    (e : colourMatrix N W * colourMatrix N W' =
      colourMatrix N V * colourMatrix N V') :
    (W'.map hΓ' hΓ'').comp (W.map hΓ hΓ') = (V'.map hΔ hΓ'').comp (V.map hΓ hΔ) := by
  rw [← map_stack hΓ hΓ' hΓ'', ← map_stack hΓ hΔ hΓ'']
  refine map_congr hΓ hΓ'' fun γ γ'' _ _ => ?_
  rw [colourMatrix_stack W W' hΓ'.isFillable, colourMatrix_stack V V' hΔ.isFillable, e]

/-- A slab foam whose matrix is the identity between colourings has the identity as map. -/
theorem map_eq_id {W : SlabFoam Γ Γ}
    (e : ∀ γ γ', Γ.IsColouring γ → Γ.IsColouring γ' →
      colourMatrix N W γ γ' = if γ = γ' then 1 else 0) :
    W.map hΓ hΓ = LinearMap.id := by
  classical
  refine StateSpace.linearMap_ext fun F => ?_
  rw [← classOfVector_colourVector, map_classOfVector, LinearMap.id_apply]
  congr 1
  refine Subtype.ext ((vecMul_eq_of_colourBlock_eq
    (fun _ _ _ h => colourMatrix_eq_zero W fun hh => h hh.2)
    (M' := (1 : Matrix (Fin Γ.numEdges → Finset (Fin N)) _ _))
    (fun γ γ' hγ h => Matrix.one_apply_ne fun hh : γ = γ' => h (hh ▸ hγ)) ?_
    fun γ hγ => FoamBetween.colourVector_eq_zero F fun h => hγ h.isColouring).trans
      (Matrix.vecMul_one _))
  ext a b
  show colourMatrix N W a.1 b.1 = _
  rw [e a.1 b.1 (Finset.mem_filter.1 a.2).2 (Finset.mem_filter.1 b.2).2]
  exact Matrix.one_apply.symm

/-- The map of a slab foam of weight degree `d` shifts the degree by `d`. -/
theorem map_mem_part {W : SlabFoam Γ Γ'} {d : ℤ} (hW : HasWeightDegree N W d) {j : ℤ}
    {x : StateSpace N ℤ Γ} (hx : x ∈ StateSpace.part N ℤ Γ j) :
    W.map hΓ hΓ' x ∈ StateSpace.part N ℤ Γ' (j + d) :=
  StateSpace.matrixMap_slab_mem_part hΓ.separate hW hΓ.isFillable hΓ'.isFillable _ hx

end SlabFoam

end GlFoam
