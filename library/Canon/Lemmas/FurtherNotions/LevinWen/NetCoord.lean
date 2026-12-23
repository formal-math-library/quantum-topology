import Canon.Lemmas.FurtherTheory.SplitEdgeLocal.Agreement

/-!
# The coefficients of a string net

The string nets of the configurations without defects are a basis, so every string net has a
coefficient at each of them. A loop around a plaquette leads only to labels that the labels of the
links contain after the loop has been merged into them.

## Main definitions

* `FurtherNotions.LevinWen.netCoord`: the coefficient of a string net at a configuration.

## Main results

* `FurtherNotions.LevinWen.netCoord_plaquette`: the matrix of the plaquette operator.
* `FurtherNotions.LevinWen.netCoord_loops_eq_zero`: a loop does not lead to other labels.
-/

universe v u t

namespace FurtherNotions.LevinWen

open CategoryTheory MonoidalCategory TensorCat StringNet FurtherTheory.StringNet
open scoped Classical

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsFusion ℂ C] [DaggerCategory C] [IsUnitarySphericalFusion C]
  {D V E F : Type t} [Fintype D] [Fintype V] [Fintype E]
  {Γ : CombinatorialMapB D V E F} {o : Orientation Γ.dual}
  {first : {a : V → D // ∀ v, Γ.vert (a v) = v}}
  (B : {B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W) //
    ∀ W, IsOrthonormalFamily (B W)})

/-- The coefficient of a string net at a labelling with indices at the vertices. -/
noncomputable def netCoord (q : NetIndex C Γ o first) :
    space ℂ C Γ.dual o (fun v => Γ.flip (first.1 v)) →ₗ[ℂ] ℂ :=
  (netBasis (Γ := Γ) (o := o) (first := first) B.1
    (scalarDim_re_pos IsUnitarySphericalFusion.isUnitaryPivotal)
    (fun W => linearIndependent_of_comp_dagger (B.1 W) (B.2 W))).coord
      ⟨configOfIndex q, isNet_configOfIndex q⟩

/-- The coefficients of the string net of a configuration. -/
theorem netCoord_netState (q : NetIndex C Γ o first)
    (c : ∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s) :
    netCoord B q (netState Γ o first B.1 c) = if c = configOfIndex q then 1 else 0 := by
  by_cases hc : IsNet c
  · rw [netCoord, ← netBasis_apply B.1 (scalarDim_re_pos IsUnitarySphericalFusion.isUnitaryPivotal)
      (fun W => linearIndependent_of_comp_dagger (B.1 W) (B.2 W)) ⟨c, hc⟩]
    simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
      Subtype.ext_iff]
  · have hne : c ≠ configOfIndex q := fun e => hc (by rw [e]; exact isNet_configOfIndex q)
    rw [netState, dif_neg hc, map_zero, if_neg hne]

omit [Fintype E] in
/-- The coefficients determine a string net. -/
theorem ext_netCoord {x y : space ℂ C Γ.dual o (fun v => Γ.flip (first.1 v))}
    (h : ∀ q, netCoord B q x = netCoord B q y) : x = y :=
  (netBasis (Γ := Γ) (o := o) (first := first) B.1
    (scalarDim_re_pos IsUnitarySphericalFusion.isUnitaryPivotal)
    (fun W => linearIndependent_of_comp_dagger (B.1 W) (B.2 W))).ext_elem fun c => by
      obtain ⟨q, rfl⟩ := (netEquiv C Γ o first).surjective c
      exact h q

/-- The matrix of the plaquette operator of string nets. -/
theorem netCoord_plaquette (p : F) (q : NetIndex C Γ o first)
    (c : ∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s) :
    netCoord B q (plaquette ℂ Γ.dual o _ p (netState Γ o first B.1 c)) =
      plaquetteColumn Γ o first B.1 (scalarDim_re_pos IsUnitarySphericalFusion.isUnitaryPivotal)
        (fun W => linearIndependent_of_comp_dagger (B.1 W) (B.2 W)) p c (configOfIndex q) := by
  rw [← (sum_plaquetteColumn_smul_netState B.1 _ _ p c).2, map_sum,
    Finset.sum_eq_single (configOfIndex q) (fun c' _ hc => by
      rw [map_smul, netCoord_netState, if_neg hc, smul_zero]) (fun h =>
        (h (Finset.mem_univ _)).elim),
    map_smul, netCoord_netState, if_pos rfl, smul_eq_mul, mul_one]

/-- A loop does not lead to a label that the label of the link does not contain after the loop has
been merged into it. -/
theorem netCoord_loops_eq_zero (p : F) (q q' : NetIndex C Γ o first) (i : SimpleClass C)
    {e : E} (he : Module.finrank ℂ
      (loopColour o (loopAt p i.out) (fun e => (q.1 e).out) e ⟶ (q'.1 e).out) = 0) :
    netCoord B q' (loops ℂ Γ.dual o _ (loopAt p i.out) (netState Γ o first B.1 (configOfIndex q))) =
      0 := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  let _ := Fintype.ofFinite (SimpleClass C)
  have hnet : netState Γ o first B.1 (configOfIndex q) = (∏ e, rootDim (q.1 e)) •
      mk ℂ Γ.dual o _ (fun e => (q.1 e).out) fun v => B.1 _ (q.2 v) := by
    have h1 := weightedDualGraphMap_stateVec_indexOfConfig B.1 ((netEquiv C Γ o first) q)
    have h2 : indexOfConfig ((netEquiv C Γ o first) q) = q :=
      (netEquiv C Γ o first).left_inv q
    rw [h2, stateVec, weightedDualGraphMap_labelIncl_labelTprod,
      finprod_eq_prod_of_fintype] at h1
    exact h1.symm
  rw [hnet, map_smul, map_smul, loops_loopAt_mk, map_sum, Finset.sum_eq_zero, smul_zero]
  intro l' _
  split_ifs with hl
  · rw [map_smul, map_sum, Finset.sum_eq_zero, smul_zero]
    intro s _
    by_cases hll : l' = q'.1
    · subst hll
      exact (Fin.cast he (s e)).elim0
    · rw [mk_eq_sum_netState B, map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_smul, netCoord_netState B, if_neg fun e' => hll ?_, smul_zero]
      exact congrArg Sigma.fst ((netEquiv C Γ o first).injective
        (a₁ := ⟨l', j⟩) (a₂ := q') (Subtype.ext e'))
  · exact map_zero _

end FurtherNotions.LevinWen
