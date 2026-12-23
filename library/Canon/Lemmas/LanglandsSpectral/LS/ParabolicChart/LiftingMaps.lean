import Canon.Lemmas.AffineGroup.Torsor.Isom
import Canon.Lemmas.AffineGroup.TorsorLifting.Thickening

/-!
# Maps of torsors under a smooth group lift along thickenings

For a smooth group the scheme of isomorphisms of two torsors is smooth over the base, so an
isomorphism of their reductions along a nilpotent thickening lifts, and so do maps into the
reduction of a torsor.  No reductivity is used.

## Main results

* `LanglandsSpectral.smooth_isomAlgebra`: the isomorphisms form a smooth scheme.
* `LanglandsSpectral.exists_hom_lift_of_smooth`: maps into a reduction lift.
-/

noncomputable section

universe u

open TensorProduct RightComodule RightComodule.IsAlgebraCoaction HopfAlgebra

namespace LanglandsSpectral

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]

/-- The algebra of isomorphisms of two torsors of a smooth group is smooth. -/
theorem smooth_isomAlgebra {B : Type u} [CommRing B] [Algebra k B] (T T' : AffineTorsor k H B) :
    Algebra.Smooth B (T.isTorsor.isomAlgebra T'.isTorsor) :=
  have := T.isTorsor.faithfullyFlat
  have := T'.isTorsor.smooth
  have : Algebra.Smooth T.A (T.A ⊗[B] T.isTorsor.isomAlgebra T'.isTorsor) :=
    .of_equiv (T.isTorsor.isomTrivialization T'.isTorsor).symm
  .of_smooth_tensorProduct_of_faithfullyFlat T.A

variable {B B₀ : Type u} [CommRing B] [Algebra k B] [CommRing B₀] [Algebra k B₀]
  {π : B →ₐ[k] B₀}

/-- Maps over the same base into the reduction of a torsor lift. -/
theorem exists_hom_lift_same_base {U T : AffineTorsor k H B} {T₀ : AffineTorsor k H B₀}
    (q : AffineTorsor.Hom π T T₀) (g : AffineTorsor.Hom π U T₀) (hπ : Function.Surjective π)
    (hnil : IsNilpotent (RingHom.ker π.toRingHom)) :
    ∃ f : AffineTorsor.Hom (AlgHom.id k B) U T, ∀ a, q.toAlgHom (f.toAlgHom a) = g.toAlgHom a := by
  let hU := U.isTorsor
  let hT := T.isTorsor
  let E := hU.isomAlgebra hT
  let tot := U.isAlgebraCoaction.relTensor hU.isInvariantOver T.isAlgebraCoaction
    hT.isInvariantOver
  -- the product of the two maps to the reduction
  let _ : Algebra B T₀.A := ((algebraMap B₀ T₀.A).comp π.toRingHom).toAlgebra
  have : IsScalarTower k B T₀.A := .of_algebraMap_eq fun x ↦ by
    show algebraMap k T₀.A x = algebraMap B₀ T₀.A (π (algebraMap k B x))
    rw [π.commutes, ← IsScalarTower.algebraMap_apply]
  let g' : U.A →ₐ[B] T₀.A := { g.toAlgHom.toRingHom with commutes' := g.map_algebraMap }
  let q' : T.A →ₐ[B] T₀.A := { q.toAlgHom.toRingHom with commutes' := q.map_algebraMap }
  let L : U.A ⊗[B] T.A →ₐ[B] T₀.A :=
    Algebra.TensorProduct.lift g' q' fun _ _ ↦ Commute.all _ _
  have hLl : ∀ a : U.A, L (a ⊗ₜ 1) = g.toAlgHom a := fun a ↦ by simp [L, g']
  have hLr : ∀ y : T.A, L (1 ⊗ₜ y) = q.toAlgHom y := fun y ↦ by simp [L, q']
  have hLeq : tot.IsEquivariant T₀.coaction (L.restrictScalars k).toLinearMap := by
    refine isEquivariant_of_relTensor U.isAlgebraCoaction _ T.isAlgebraCoaction _
      T₀.isAlgebraCoaction _ ?_ ?_
    · exact IsTorsor.isEquivariant_congr g.isEquivariant hLl
    · exact IsTorsor.isEquivariant_congr q.isEquivariant hLr
  have hmem : ∀ e : E, L (e : U.A ⊗[B] T.A) ∈
      (IsScalarTower.toAlgHom k B₀ T₀.A).range := fun e ↦ by
    obtain ⟨b, hb⟩ := T₀.isTorsor.mem_range_algebraMap
      (hLeq.map_mem_invariants (m := (e : U.A ⊗[B] T.A)) e.2)
    exact ⟨b, hb⟩
  have := T₀.isTorsor.faithfullyFlat
  have hinj : Function.Injective (IsScalarTower.toAlgHom k B₀ T₀.A) :=
    FaithfulSMul.algebraMap_injective B₀ T₀.A
  let eB := AlgEquiv.ofInjective (IsScalarTower.toAlgHom k B₀ T₀.A) hinj
  let e₀k : E →ₐ[k] B₀ := eB.symm.toAlgHom.comp
    (((L.restrictScalars k).comp (E.val.restrictScalars k)).codRestrict _ hmem)
  have he₀ : ∀ e : E, algebraMap B₀ T₀.A (e₀k e) = L (e : U.A ⊗[B] T.A) := fun e ↦
    congrArg Subtype.val (eB.apply_symm_apply ⟨L (e : U.A ⊗[B] T.A), hmem e⟩)
  -- lift the point of the isomorphisms
  let _ : Algebra B B₀ := π.toRingHom.toAlgebra
  let e₀ : E →ₐ[B] B₀ :=
    { e₀k.toRingHom with
      commutes' := fun b ↦ hinj (by
        show algebraMap B₀ T₀.A (e₀k _) = algebraMap B₀ T₀.A (π b)
        rw [he₀]
        exact L.commutes b) }
  have := smooth_isomAlgebra U T
  let π' : B →ₐ[B] B₀ := Algebra.ofId B B₀
  let e : E →ₐ[B] B := Algebra.FormallySmooth.liftOfSurjective e₀ π' hπ hnil
  have he : ∀ z, π (e z) = e₀k z := fun z ↦
    DFunLike.congr_fun (Algebra.FormallySmooth.comp_liftOfSurjective e₀ π' hπ hnil) z
  -- the isomorphism it gives
  let Φ : U.A ⊗[B] E →ₐ[B] U.A := Algebra.TensorProduct.lift (AlgHom.id B U.A)
    ((Algebra.ofId B U.A).comp e) fun _ _ ↦ Commute.all _ _
  let tr := (hU.isomTrivialization hT).restrictScalars k
  have hΦ : (hU.constTensor E).IsEquivariant U.coaction (Φ.restrictScalars k).toLinearMap := by
    refine isEquivariant_of_relTensor U.isAlgebraCoaction _ isAlgebraCoaction_trivialAlgebra _
      U.isAlgebraCoaction _ ?_ ?_
    · exact IsTorsor.isEquivariant_congr (f := LinearMap.id)
        (by simp [RightComodule.IsEquivariant]) fun a ↦ by simp [Φ]
    · refine LinearMap.ext fun z ↦ ?_
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
        AlgHom.restrictScalars_apply, Algebra.TensorProduct.includeRight_apply]
      rw [show Φ (1 ⊗ₜ z) = algebraMap B U.A (e z) by simp [Φ]]
      refine Eq.trans ?_ (mem_invariants.mp (hU.isInvariantOver (e z))).symm
      show LinearMap.rTensor H _ (z ⊗ₜ[k] (1 : H)) = _
      simp [Φ]
  let j : AffineTorsor.Hom (AlgHom.id k B) T U :=
    { toAlgHom := ((Φ.restrictScalars k).comp tr.symm.toAlgHom).comp
        ((Algebra.TensorProduct.includeRight : T.A →ₐ[B] U.A ⊗[B] T.A).restrictScalars k)
      isEquivariant := by
        refine LinearMap.ext fun y ↦ ?_
        simp only [LinearMap.comp_apply, AlgHom.comp_toLinearMap, LinearMap.rTensor_comp_apply]
        rw [(U.isAlgebraCoaction.isEquivariant_relIncludeRight hU.isInvariantOver
            T.isAlgebraCoaction hT.isInvariantOver).apply,
          (isEquivariant_symm (hU.isEquivariant_isomTrivialization hT)).apply, hΦ.apply]
      map_algebraMap := fun b ↦ by
        simp only [AlgHom.comp_apply, AlgHom.id_apply, AlgHom.restrictScalars_apply, tr]
        rw [AlgHom.commutes]
        show Φ ((hU.isomTrivialization hT).symm (algebraMap B _ b)) = _
        rw [IsScalarTower.algebraMap_apply B U.A (U.A ⊗[B] T.A), AlgEquiv.commutes,
          ← IsScalarTower.algebraMap_apply]
        exact Φ.commutes b }
  have hkey : ∀ z : U.A ⊗[B] E,
      g.toAlgHom (Φ z) = L (hU.isomTrivialization hT z) := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul a z =>
      rw [IsTorsor.isomTrivialization_tmul, map_mul, hLl,
        show Φ (a ⊗ₜ z) = a * algebraMap B U.A (e z) by simp [Φ], map_mul, g.map_algebraMap, he,
        he₀]
  refine ⟨j.inv fun _ ↦ rfl, fun a ↦ ?_⟩
  have hj : ∀ y, g.toAlgHom (j.toAlgHom y) = q.toAlgHom y := fun y ↦ by
    refine (hkey _).trans ?_
    show L ((hU.isomTrivialization hT) ((hU.isomTrivialization hT).symm (1 ⊗ₜ y))) = _
    rw [AlgEquiv.apply_symm_apply, hLr]
  exact (hj _).symm.trans (congrArg g.toAlgHom (AffineTorsor.Hom.apply_inv_apply _ j a))

/-- **A map into the reduction of a torsor lifts to the torsor.** -/
theorem exists_hom_lift_of_smooth {T : AffineTorsor k H B} {T₀ : AffineTorsor k H B₀}
    (q : AffineTorsor.Hom π T T₀) (hπ : Function.Surjective π)
    (hnil : IsNilpotent (RingHom.ker π.toRingHom)) {S : Type u} [CommRing S] [Algebra k S]
    {U : AffineTorsor k H S} {χ : S →ₐ[k] B} {χ₀ : S →ₐ[k] B₀} (hχ : ∀ s, χ₀ s = π (χ s))
    (g : AffineTorsor.Hom χ₀ U T₀) :
    ∃ f : AffineTorsor.Hom χ U T, ∀ a, q.toAlgHom (f.toAlgHom a) = g.toAlgHom a := by
  let g' := (U.baseChangeHom χ).extend (χ := π) (χ' := χ₀) hχ g
  obtain ⟨f, hf⟩ := exists_hom_lift_same_base q g' hπ hnil
  refine ⟨f.comp (U.baseChangeHom χ) fun _ ↦ rfl, fun a ↦ ?_⟩
  refine (hf ((U.baseChangeHom χ).toAlgHom a)).trans ?_
  exact AffineTorsor.Hom.extend_apply _ _ _ a

end LanglandsSpectral

end
