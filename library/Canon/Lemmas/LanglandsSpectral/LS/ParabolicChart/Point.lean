import Canon.Lemmas.AffineGroup.Torsor.Model
import Canon.Lemmas.AffineGroup.Torsor.Trivial
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.OrbitChart
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.Shear

/-!
# Orbit points of a torsor

An orbit point of a torsor is an equivariant map from the functions on the affine scheme of an
orbit chart, with the functions cutting out the boundary generating the unit ideal.  A reduction
to the subgroup gives one.

## Main definitions and results

* `LanglandsSpectral.OrbitChart.coaction`: the regular coaction on the functions of the chart.
* `LanglandsSpectral.OrbitChart.IsPoint`: orbit points.
* `LanglandsSpectral.OrbitChart.exists_isPoint`: reductions give orbit points.
-/

noncomputable section

universe u

open TensorProduct Coalgebra RightComodule RightComodule.IsAlgebraCoaction HopfAlgebra

namespace LanglandsSpectral.OrbitChart

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {π : H →ₐc[k] H'} (O : OrbitChart π)

/-- The regular coaction maps the functions of the chart to their tensors with the group. -/
theorem comul_mem_range (x : O.Q) : (RightComodule.self k H).coact (O.Q.val x) ∈
    (Algebra.TensorProduct.map O.Q.val (AlgHom.id k H)).range := by
  obtain ⟨w, hw⟩ := O.isStable _ x.2
  refine ⟨w, ?_⟩
  rw [show (RightComodule.self k H).coact (O.Q.val x) =
    (RightComodule.self k H).coact (x : H) from rfl, ← hw]
  clear hw
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul a c => rfl

/-- The regular coaction on the functions of the chart. -/
def coaction : RightComodule k H O.Q :=
  (exists_coaction_of_injective (isAlgebraCoaction_regular (k := k) (H := H)) (j := O.Q.val)
    Subtype.val_injective O.comul_mem_range).choose

/-- It is an algebra coaction. -/
theorem isAlgebraCoaction : O.coaction.IsAlgebraCoaction :=
  (exists_coaction_of_injective (isAlgebraCoaction_regular (k := k) (H := H)) (j := O.Q.val)
    Subtype.val_injective O.comul_mem_range).choose_spec.1

/-- It is the restriction of the regular coaction. -/
theorem comul_coe (x : O.Q) :
    comul (R := k) (x : H) = O.Q.val.toLinearMap.rTensor H (O.coaction.coact x) :=
  ((exists_coaction_of_injective (isAlgebraCoaction_regular (k := k) (H := H)) (j := O.Q.val)
    Subtype.val_injective O.comul_mem_range).choose_spec.2.apply x).symm

/-- The functions of the chart are constant on the subgroup. -/
theorem map_eq_counit (x : O.Q) : π (x : H) = algebraMap k H' (counit (R := k) (x : H)) := by
  have h : (x : H) - algebraMap k H (counit (x : H)) ∈ RingHom.ker (π : H →ₐ[k] H') := by
    rw [O.ker_eq]
    exact Ideal.subset_span ⟨x, rfl⟩
  rw [RingHom.mem_ker, map_sub, sub_eq_zero, AlgHom.commutes] at h
  exact h

/-- An orbit point of a torsor. -/
structure IsPoint {B : Type u} [CommRing B] [Algebra k B] (T : AffineTorsor k H B)
    (ψ : O.Q →ₐ[k] T.A) : Prop where
  isEquivariant : O.coaction.IsEquivariant T.coaction ψ.toLinearMap
  span_eq_top : Ideal.span (Set.range fun j ↦ ψ (O.q j)) = ⊤

/-- The image of an orbit point under a map of torsors is an orbit point. -/
theorem IsPoint.comp {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']
    {χ : B →ₐ[k] B'} {T : AffineTorsor k H B} {T' : AffineTorsor k H B'} {ψ : O.Q →ₐ[k] T.A}
    (hψ : O.IsPoint T ψ) (h : AffineTorsor.Hom χ T T') :
    O.IsPoint T' (h.toAlgHom.comp ψ) := by
  refine ⟨LinearMap.ext fun x ↦ ?_, ?_⟩
  · simp only [LinearMap.comp_apply, AlgHom.comp_toLinearMap, LinearMap.rTensor_comp_apply]
    rw [hψ.isEquivariant.apply, h.isEquivariant.apply]
  · have e := congrArg (Ideal.map h.toAlgHom) hψ.span_eq_top
    rw [Ideal.map_span, Ideal.map_top, ← Set.range_comp] at e
    exact e

/-- The value of a reduction at the orbit point it gives is constant. -/
theorem map_eq_counit_of_shearHom {B : Type u} [CommRing B] [Algebra k B] {T : AffineTorsor k H B}
    {U : AffineTorsor k H' B} {r : HomAlong π (AlgHom.id k B) T U} {a : T.A} {x : H}
    (h : r.shearHom a = (1 : U.A) ⊗ₜ[k] x) :
    r.toAlgHom a = algebraMap k U.A (counit (R := k) x) := by
  have h' := congrArg (fun z ↦ TensorProduct.rid k U.A
    ((counit (R := k) (A := H)).lTensor U.A z)) h
  simp only [HomAlong.shearHom_apply, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
    ← Algebra.algebraMap_eq_smul_one] at h'
  rw [← h']
  have hnat : ∀ z : T.A ⊗[k] H, TensorProduct.rid k U.A ((counit (R := k) (A := H)).lTensor U.A
      (r.toAlgHom.toLinearMap.rTensor H z)) =
      r.toAlgHom (TensorProduct.rid k T.A ((counit (R := k) (A := H)).lTensor T.A z)) := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul b c => simp
  rw [hnat]
  exact congrArg _ (T.coaction.rid_lTensor_counit_coact a).symm

/-- **A reduction gives an orbit point.** -/
theorem exists_isPoint {B : Type u} [CommRing B] [Algebra k B] {T : AffineTorsor k H B}
    {U : AffineTorsor k H' B} (r : HomAlong π (AlgHom.id k B) T U) :
    ∃ ψ : O.Q →ₐ[k] T.A, O.IsPoint T ψ ∧
      (∀ x : O.Q, r.toAlgHom (ψ x) = algebraMap k U.A (counit (R := k) (x : H))) ∧
      ∀ x : O.Q, r.shearHom (ψ x) = (1 : U.A) ⊗ₜ[k] (x : H) := by
  obtain ⟨ψ, hψ⟩ := r.exists_shearHom_eq O.Q O.isStable fun x hx ↦ O.map_eq_counit ⟨x, hx⟩
  refine ⟨ψ, ⟨LinearMap.ext fun x ↦ ?_, ?_⟩, fun x ↦ map_eq_counit_of_shearHom (hψ x), hψ⟩
  · refine Module.Flat.rTensor_preserves_injective_linearMap (M := H) r.shearHom.toLinearMap
      r.injective_shearHom ?_
    have h₁ : ∀ z : T.A ⊗[k] H, r.shearHom.toLinearMap.rTensor H z =
        (r.toAlgHom.toLinearMap.rTensor H).rTensor H (T.coaction.coact.rTensor H z) := fun z ↦ by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul a c => simp [HomAlong.shearHom_apply]
    have h₂ : ∀ z : T.A ⊗[k] H, (r.toAlgHom.toLinearMap.rTensor H).rTensor H
        ((TensorProduct.assoc k T.A H H).symm ((comul (R := k) (A := H)).lTensor T.A z)) =
        (TensorProduct.assoc k U.A H H).symm ((comul (R := k) (A := H)).lTensor U.A
          (r.toAlgHom.toLinearMap.rTensor H z)) := fun z ↦ by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul a c =>
        simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
        induction comul (R := k) c using TensorProduct.induction_on with
        | zero => simp
        | add u v hu hv => simp only [map_add, tmul_add, hu, hv]
        | tmul d e => simp
    have h₃ : T.coaction.coact.rTensor H (T.coaction.coact (ψ x)) =
        (TensorProduct.assoc k T.A H H).symm
          ((comul (R := k) (A := H)).lTensor T.A (T.coaction.coact (ψ x))) := by
      rw [← T.coaction.assoc_rTensor_coact, LinearEquiv.symm_apply_apply]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        h₁ (T.coaction.coact _),
      h₃, h₂, ← HomAlong.shearHom_apply, hψ, LinearMap.lTensor_tmul, O.comul_coe]
    clear h₃
    induction O.coaction.coact x using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, tmul_add, hu, hv]
    | tmul y c =>
      simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, hψ,
        TensorProduct.assoc_symm_tmul]
      rfl
  · let _ : Algebra T.A (U.A ⊗[k] H) := r.shearHom.toRingHom.toAlgebra
    have : Module.FaithfullyFlat T.A (U.A ⊗[k] H) := r.faithfullyFlat_shearHom
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := U.A ⊗[k] H)
      (Ideal.span (Set.range fun j ↦ ψ (O.q j))), Ideal.comap_eq_top_iff, Ideal.map_span,
      ← Set.range_comp]
    have e := congrArg (Ideal.map (Algebra.TensorProduct.includeRight : H →ₐ[k] U.A ⊗[k] H))
      O.span_q
    rw [Ideal.map_span, Ideal.map_top, ← Set.range_comp] at e
    refine Eq.trans (congrArg (fun s ↦ Ideal.span (Set.range s)) (funext fun j ↦ ?_)) e
    exact hψ (O.q j)

end LanglandsSpectral.OrbitChart
