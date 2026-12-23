import Canon.Lemmas.FurtherTheory.SplitEdgeLocal.Agreement
import Canon.Lemmas.TensorCat.PositiveSpherical

/-!
# The diagonal of a plaquette operator

On a configuration without defects whose labels every loop of a non-unit colour must change, only
the loop of the unit colour contributes to the diagonal of the plaquette operator.

## Main results

* `FurtherTheory.StringNet.plaquetteColumn_self_of_forall_finrank_eq_zero`: the diagonal is `D⁻¹`.
-/

universe v u t

namespace FurtherTheory.StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat _root_.StringNet
open scoped Classical

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsFusion ℂ C] [DaggerCategory C] [IsUnitarySphericalFusion C]
  {D V E F : Type t} [Fintype D] [Fintype V] [Fintype E]
  {Γ : CombinatorialMapB D V E F} {o : Orientation Γ.dual}
  {first : {a : V → D // ∀ v, Γ.vert (a v) = v}}
  (B : {B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W) //
    ∀ W, IsOrthonormalFamily (B W)})

/-- The coordinate of the string net of a configuration at a configuration without defects. -/
private theorem coord_netState (q : NetIndex C Γ o first)
    (c : ∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s) :
    (netBasis (Γ := Γ) (o := o) (first := first) B.1
        (scalarDim_re_pos IsUnitarySphericalFusion.isUnitaryPivotal)
        (fun W => linearIndependent_of_comp_dagger (B.1 W) (B.2 W))).coord
      ⟨configOfIndex q, isNet_configOfIndex q⟩ (netState Γ o first B.1 c) =
      if c = configOfIndex q then 1 else 0 := by
  by_cases hc : IsNet c
  · rw [← netBasis_apply B.1 (scalarDim_re_pos IsUnitarySphericalFusion.isUnitaryPivotal)
      (fun W => linearIndependent_of_comp_dagger (B.1 W) (B.2 W)) ⟨c, hc⟩]
    simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
      Subtype.ext_iff]
  · have hne : c ≠ configOfIndex q := fun e => hc (by rw [e]; exact isNet_configOfIndex q)
    rw [netState, dif_neg hc, map_zero, if_neg hne]

/-- A loop whose colour changes the label of a link contributes nothing to the diagonal. -/
private theorem coord_loops_eq_zero (p : F) (q : NetIndex C Γ o first) (i : SimpleClass C)
    {e : E} (he : Module.finrank ℂ
      (loopColour o (loopAt p i.out) (fun e => (q.1 e).out) e ⟶ (q.1 e).out) = 0) :
    (netBasis (Γ := Γ) (o := o) (first := first) B.1
        (scalarDim_re_pos IsUnitarySphericalFusion.isUnitaryPivotal)
        (fun W => linearIndependent_of_comp_dagger (B.1 W) (B.2 W))).coord
      ⟨configOfIndex q, isNet_configOfIndex q⟩
      (loops ℂ Γ.dual o _ (loopAt p i.out) (netState Γ o first B.1 (configOfIndex q))) = 0 := by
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
    by_cases hll : l' = q.1
    · subst hll
      exact (Fin.cast he (s e)).elim0
    · rw [mk_eq_sum_netState B, map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_smul, coord_netState B, if_neg fun e' => hll ?_, smul_zero]
      exact congrArg Sigma.fst ((netEquiv C Γ o first).injective
        (a₁ := ⟨l', j⟩) (a₂ := q) (Subtype.ext e'))
  · exact map_zero _

/-- If every loop around `p` of a colour other than the unit changes the label of some link, the
diagonal matrix element of the plaquette operator is `D⁻¹`. -/
theorem plaquetteColumn_self_of_forall_finrank_eq_zero (p : F) (q : NetIndex C Γ o first)
    (h : ∀ i, i ≠ SimpleClass.unit ℂ C → ∃ e, Module.finrank ℂ
      (loopColour o (loopAt p i.out) (fun e => (q.1 e).out) e ⟶ (q.1 e).out) = 0) :
    plaquetteColumn Γ o first B.1 (scalarDim_re_pos IsUnitarySphericalFusion.isUnitaryPivotal)
        (fun W => linearIndependent_of_comp_dagger (B.1 W) (B.2 W)) p
        (configOfIndex q) (configOfIndex q) =
      (∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim ℂ i.out ^ 2)⁻¹ := by
  let hd := scalarDim_re_pos (C := C) IsUnitarySphericalFusion.isUnitaryPivotal
  let hB := fun W => linearIndependent_of_comp_dagger (B.1 W) (B.2 W)
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  let _ := Fintype.ofFinite (SimpleClass C)
  let b := netBasis (Γ := Γ) (o := o) (first := first) B.1 hd hB
  let φ := b.coord ⟨configOfIndex q, isNet_configOfIndex q⟩
  have hφ : ∀ c, φ (netState Γ o first B.1 c) = if c = configOfIndex q then 1 else 0 :=
    coord_netState B q
  let x := netState Γ o first B.1 (configOfIndex q)
  have hx : φ x = 1 := by rw [hφ, if_pos rfl]
  have hloop : ∀ i : SimpleClass C, φ (loops ℂ Γ.dual o (fun v => Γ.flip (first.1 v))
      (loopAt p i.out) x) = if i = SimpleClass.unit ℂ C then 1 else 0 := by
    intro i
    split_ifs with hi
    · subst hi
      obtain ⟨u⟩ := SimpleClass.nonempty_unit_out_iso ℂ (C := C)
      rw [loops_congr_iso o _ (loopAt p (SimpleClass.unit ℂ C).out) (fun _ : F => 𝟙_ C) fun w => by
        by_cases hw : w = p
        · exact ⟨eqToIso (loopAt_of_eq hw _) ≪≫ u⟩
        · exact ⟨eqToIso (loopAt_of_ne hw _)⟩, loops_unit, LinearMap.id_apply, hx]
    · obtain ⟨e, he⟩ := h i hi
      exact coord_loops_eq_zero B p q i he
  have h2 := congrArg φ (sum_plaquetteColumn_smul_netState B.1 hd hB p (configOfIndex q)).2
  simp only [map_sum, map_smul, hφ, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h2
  rw [h2]
  simp only [plaquette, finsum_eq_sum_of_fintype, LinearMap.smul_apply, LinearMap.sum_apply,
    map_smul, map_sum, smul_eq_mul]
  simp only [x, hloop, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true] at hloop ⊢
  rw [scalarDim_unit_out, mul_one]

end FurtherTheory.StringNet
