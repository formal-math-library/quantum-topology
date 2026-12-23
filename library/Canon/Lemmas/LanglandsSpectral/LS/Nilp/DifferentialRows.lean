import Canon.Lemmas.AffineGroup.TorsorLifting.AdjointRows
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.CoadjointRestriction
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.Along
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.CechModel.Connections

/-!
# Adjoint rows along a map of groups

Along a map `f` of torsors over a map `π` of groups an adjoint row of the target has one adjoint
row of the source with the same form after `π`: its image by the differential.

## Main definitions

* `LanglandsSpectral.HomAlong.differentialRows`.

## Main results

* `LanglandsSpectral.HomAlong.apply_formOfRow_differentialRows`;
* `LanglandsSpectral.HomAlong.differentialRows_eq_of_apply`;
* `LanglandsSpectral.HomAlong.apply_rowDerivation`.
-/

noncomputable section

universe u

open TensorProduct RightComodule
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode conjugatedForm)

namespace LanglandsSpectral

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] [Algebra.FiniteType k H] {π : H →ₐc[k] H'}

omit [Algebra.FiniteType k H] in
/-- A map of groups commutes with the inverse conjugations. -/
theorem inverseConjugation_bialgHom_apply (h : H) :
    HopfAlgebra.inverseConjugation (k := k) ((π : H →ₐ[k] H') h) =
      Algebra.TensorProduct.map (π : H →ₐ[k] H') (π : H →ₐ[k] H')
        (HopfAlgebra.inverseConjugation (k := k) h) := by
  simp only [HopfAlgebra.inverseConjugation, AlgHom.comp_apply,
    conjugationAlgHom_bialgHom_apply]
  generalize HopfAlgebra.conjugationAlgHom k H h = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    exact congrArg (_ ⊗ₜ ·) (antipode_bialgHom_apply π y)

namespace HomAlong

variable {B : Type u} [CommRing B] [Algebra k B] {T : AffineTorsor k H B}
  {T' : AffineTorsor k H' B} (f : HomAlong π (AlgHom.id k B) T T') {n n' : ℕ}
  {d : Fin n → Fin n → H} {b : Module.Basis (Fin n) k (PointDerivation k H)}
  {d' : Fin n' → Fin n' → H'} {b' : Module.Basis (Fin n') k (PointDerivation k H')}

variable [Algebra.FiniteType k H'] (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)
  (hb' : ∀ j, adjointCoact k H' (b' j) = ∑ i, b' i ⊗ₜ d' i j)

include hb hb' in
/-- The form of a row of the target after the map of groups is that of a row along it. -/
theorem exists_mem_rows_comp (v' : T'.rows (fun i l ↦ antipode k (d' l i))) :
    ∃ w : T'.rows (fun i l ↦ (π : H →ₐ[k] H') (antipode k (d l i))), ∀ h,
      formOfRow b (w : Fin n → T'.A) h =
        formOfRow b' (v' : Fin n' → T'.A) ((π : H →ₐ[k] H') h) := by
  have hη : IsAlgebraCoaction.IsPointedDerivation
      (formOfRow b' (v' : Fin n' → T'.A) ∘ₗ (π : H →ₐ[k] H').toLinearMap) := fun x y ↦ by
    have hc : ∀ z, Coalgebra.counit (R := k) ((π : H →ₐ[k] H') z) = Coalgebra.counit z :=
      fun z ↦ CoalgHomClass.counit_comp_apply π z
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul,
      isPointedDerivation_formOfRow b' (v' : Fin n' → T'.A) ((π : H →ₐ[k] H') x), hc]
  obtain ⟨w, hw, -⟩ := exists_formOfRow_eq b hη
  have hwh : ∀ h, formOfRow b w h = formOfRow b' (v' : Fin n' → T'.A) ((π : H →ₐ[k] H') h) :=
    fun h ↦ LinearMap.congr_fun hw h
  refine ⟨⟨w, (IsAlgebraCoaction.mem_equivariantRows _ _).2 fun j ↦ ?_⟩, hwh⟩
  have hv' := (coact_formOfRow_iff b' hb' T'.coaction (v' : Fin n' → T'.A)).2
    fun j ↦ (IsAlgebraCoaction.mem_equivariantRows _ _).1 v'.2 j
  have key : ∀ h, T'.coaction.coact (formOfRow b w h) =
      ∑ l, PointDerivation.toForm k H (b l) h •
        ∑ i, w i ⊗ₜ[k] (π : H →ₐ[k] H') (antipode k (d l i)) := fun h ↦ by
    rw [hwh, hv', inverseConjugation_bialgHom_apply]
    have hsum : ∀ z : H ⊗[k] H, (formOfRow b' (v' : Fin n' → T'.A)).rTensor H'
        (Algebra.TensorProduct.map (π : H →ₐ[k] H') (π : H →ₐ[k] H') z) =
          ∑ i, w i ⊗ₜ[k] (π : H →ₐ[k] H')
            (TensorProduct.lid k H ((PointDerivation.toForm k H (b i)).rTensor H z)) := fun z ↦ by
      induction z with
      | zero => simp
      | tmul x y =>
        rw [Algebra.TensorProduct.map_tmul, LinearMap.rTensor_tmul, ← hwh]
        simp [formOfRow_apply, sum_tmul, smul_tmul]
      | add x y hx hy => simp only [map_add, tmul_add, Finset.sum_add_distrib, hx, hy]
    simp only [hsum, HopfAlgebra.lid_rTensor_toForm_inverseConjugation,
      HopfAlgebra.conjugatedForm_basis b hb, map_sum, map_smul, tmul_sum, tmul_smul,
      Finset.smul_sum]
    exact Finset.sum_comm
  classical
  obtain ⟨a, ha⟩ := HopfAlgebra.exists_dual_elements_fin b
  have := key (a j)
  rwa [formOfRow_apply, Finset.sum_eq_single j (fun i _ hi ↦ by simp [ha, hi]) (by simp),
    Finset.sum_eq_single j (fun i _ hi ↦ by simp [ha, hi]) (by simp), ha, if_pos rfl, one_smul,
    one_smul] at this

include hb hb' in
/-- The rows of the target along the map of groups, linearly. -/
theorem exists_rowsComp :
    ∃ g : T'.rows (fun i l ↦ antipode k (d' l i)) →ₗ[B]
        T'.rows (fun i l ↦ (π : H →ₐ[k] H') (antipode k (d l i))),
      ∀ v h, formOfRow b (g v : Fin n → T'.A) h =
        formOfRow b' (v : Fin n' → T'.A) ((π : H →ₐ[k] H') h) := by
  choose g hg using fun v ↦ exists_mem_rows_comp (π := π) (T' := T') (b := b) hb hb' v
  refine ⟨⟨⟨g, fun x y ↦ Subtype.ext (formOfRow_injective b (LinearMap.ext fun h ↦ ?_))⟩,
    fun r x ↦ Subtype.ext (formOfRow_injective b (LinearMap.ext fun h ↦ ?_))⟩, hg⟩
  · rw [hg, Submodule.coe_add, Submodule.coe_add, map_add, map_add, LinearMap.add_apply,
      LinearMap.add_apply, hg, hg]
  · show formOfRow b (g (r • x) : Fin n → T'.A) h = formOfRow b (r • (g x : Fin n → T'.A)) h
    rw [hg, formOfRow_apply, formOfRow_apply]
    have := hg x h
    rw [formOfRow_apply, formOfRow_apply] at this
    simp only [SetLike.val_smul, Pi.smul_apply, smul_comm _ r, ← Finset.smul_sum, this]

variable (hd : FDComod.IsComatrix (k := k) fun i l ↦ antipode k (d l i))

/-- **The image by the differential** of adjoint rows of the target. -/
def differentialRows : T'.rows (fun i l ↦ antipode k (d' l i)) →ₗ[B]
    T.rows (fun i l ↦ antipode k (d l i)) :=
  (LinearEquiv.ofBijective (f.mapRows (c := fun i l ↦ antipode k (d l i)))
    (f.bijective_mapRows hd)).symm.toLinearMap ∘ₗ
      (exists_rowsComp (π := π) (T' := T') hb hb').choose

/-- Its form goes to the form of the row after the map of groups. -/
theorem apply_formOfRow_differentialRows (v : T'.rows (fun i l ↦ antipode k (d' l i))) (h : H) :
    f.toAlgHom (formOfRow b (f.differentialRows hb hb' hd v : Fin n → T.A) h) =
      formOfRow b' (v : Fin n' → T'.A) ((π : H →ₐ[k] H') h) := by
  refine ((LinearMap.congr_fun (comp_formOfRow b f.toAlgHom _) h).trans ?_).trans
    ((exists_rowsComp (π := π) (T' := T') hb hb').choose_spec v h)
  exact congrArg (fun w : Fin n → T'.A ↦ formOfRow b w h) (congrArg Subtype.val
    ((LinearEquiv.ofBijective (f.mapRows (c := fun i l ↦ antipode k (d l i)))
      (f.bijective_mapRows hd)).apply_symm_apply _))

/-- It is the only row with that form. -/
theorem differentialRows_eq_of_apply {v : T'.rows (fun i l ↦ antipode k (d' l i))}
    {w : T.rows (fun i l ↦ antipode k (d l i))}
    (hw : ∀ h, f.toAlgHom (formOfRow b (w : Fin n → T.A) h) =
      formOfRow b' (v : Fin n' → T'.A) ((π : H →ₐ[k] H') h)) :
    f.differentialRows hb hb' hd v = w := by
  refine (f.bijective_mapRows hd).1 (Subtype.ext (formOfRow_injective b (LinearMap.ext fun h ↦ ?_)))
  refine (LinearMap.congr_fun (comp_formOfRow b f.toAlgHom _) h).symm.trans ?_
  exact ((f.apply_formOfRow_differentialRows hb hb' hd v h).trans (hw h).symm).trans
    (LinearMap.congr_fun (comp_formOfRow b f.toAlgHom _) h)

/-- **Vertical derivations of rows with one form commute with the map.** -/
theorem apply_rowDerivation {w : T.rows (fun i l ↦ antipode k (d l i))}
    {v : T'.rows (fun i l ↦ antipode k (d' l i))}
    (hw : ∀ h, f.toAlgHom (formOfRow b (w : Fin n → T.A) h) =
      formOfRow b' (v : Fin n' → T'.A) ((π : H →ₐ[k] H') h)) (a : T.A) :
    f.toAlgHom (T.rowDerivation hb w a) = T'.rowDerivation hb' v (f.toAlgHom a) := by
  rw [AffineTorsor.rowDerivation_apply, AffineTorsor.rowDerivation_apply, f.coact_apply]
  induction T.coaction.coact a with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x h => simp [hw]

end HomAlong

end LanglandsSpectral

end
