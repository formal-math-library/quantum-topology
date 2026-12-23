import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.LocalRigidification
import Canon.Lemmas.InfinityCat.UniqueLiftsFromStart

/-!
# Equivalences to discrete left fibrations

Into a strictly discrete left fibration a homotopy over the base is constant.  A map to one from
a left fibration is therefore a left fibration, and it is a trivial fibration as soon as it is
an equivalence.

## Main results

* `InfinityCat.IsDiscreteLeftFibration.cylinder_eq`: homotopies over the base are constant.
* `InfinityCat.IsDiscreteLeftFibration.leftFibrations_of_comp`: maps are left fibrations.
* `InfinityCat.IsDiscreteLeftFibration.rlp_monomorphisms_of_isEquivalence`: equivalences are
  trivial fibrations.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
open SSet.modelCategoryQuillen

noncomputable section

namespace InfinityCat.IsDiscreteLeftFibration

variable {X S : SSet.{u}} {p : X ⟶ S}

/-- A homotopy to a discrete left fibration over a constant homotopy of the base is constant. -/
theorem cylinder_eq (hp : IsDiscreteLeftFibration p) {Z : SSet.{u}} (Φ : Z ⊗ Δ[1] ⟶ X)
    {h : Z ⟶ S} (hΦ : Φ ≫ p = fst Z Δ[1] ≫ h) : Φ = fst Z Δ[1] ≫ ι₀ ≫ Φ := by
  refine hp.hom_ext (by rw [Category.assoc, Category.assoc, hΦ, ι₀_fst_assoc]) fun v => ?_
  obtain ⟨z, t⟩ := v
  let f : (Z ⊗ Δ[1] : SSet.{u}) _⦋1⦌ :=
    (Z.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z,
      stdSimplex.objMk ⟨![0, stdSimplex.obj₀Equiv t], fun a b hab => by
        fin_cases a <;> fin_cases b <;> simp_all⟩)
  have hz : ∀ i : Fin 2, Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op
      (Z.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z) = z := fun i => by
    rw [← Functor.map_comp_apply, ← op_comp,
      show _ ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
      Functor.map_id_apply]
  have h1 : vertexOf f (1 : Fin 2) = (z, t) :=
    Prod.ext (hz 1) (stdSimplex.obj₀Equiv.injective rfl)
  have h0 : vertexOf f (0 : Fin 2) = (z, stdSimplex.obj₀Equiv.symm 0) :=
    Prod.ext (hz 0) (stdSimplex.obj₀Equiv.injective rfl)
  have hend := hp.end_eq_start (f := Φ.app _ f) (v := h.app _ z)
    ((ConcreteCategory.congr_hom (NatTrans.congr_app hΦ (op ⦋1⦌)) f).trans
      (NatTrans.naturality_apply h (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z))
  rw [vertexOf_app, vertexOf_app, h1, h0] at hend
  refine hend.trans (congrArg (Φ.app (op ⦋0⦌)) (Prod.ext rfl ?_))
  exact (const_app_vertex _ z).symm

/-- A map from a left fibration to a discrete one over the base is a left fibration. -/
theorem leftFibrations_of_comp (hp : IsDiscreteLeftFibration p) {Y : SSet.{u}} {e : Y ⟶ X}
    {q : Y ⟶ S} (he : e ≫ p = q) (hq : leftFibrations q) : leftFibrations e := by
  rintro _ _ j ⟨i, hi⟩
  refine ⟨fun {top bot} sq => ?_⟩
  have := hq _ (leftHornInclusions.intro i hi)
  have sq' : CommSq top (Λ[_, i] : (Δ[_] : SSet.{u}).Subcomplex).ι q (bot ≫ p) :=
    ⟨by rw [← he, reassoc_of% sq.w]⟩
  refine ⟨⟨⟨sq'.lift, sq'.fac_left, SSet.yonedaEquiv.injective (hp.simplex_ext ?_ ?_)⟩⟩⟩
  · rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, Category.assoc, he, sq'.fac_right]
  · have hv : stdSimplex.obj₀Equiv.symm 0 ∈
        (Λ[_, i] : (Δ[_] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
      refine (mem_horn_iff _ _).2 fun h => ?_
      rcases Set.eq_univ_iff_forall.1 h (Fin.last _) with ⟨j, hj⟩ | hl
      · exact Fin.last_pos'.ne hj
      · exact hi.ne hl.symm
    rw [vertexOf_yonedaEquiv, vertexOf_yonedaEquiv]
    exact (congrArg (e.app (op ⦋0⦌)) (congrArg (fun φ => φ.app (op ⦋0⦌) ⟨_, hv⟩) sq'.fac_left)).trans
      (congrArg (fun φ => φ.app (op ⦋0⦌) ⟨_, hv⟩) sq.w)

/-- **An equivalence to a discrete left fibration is a trivial fibration.** -/
theorem rlp_monomorphisms_of_isEquivalence [Quasicategory S] (hp : IsDiscreteLeftFibration p)
    (hpl : leftFibrations p) {Y : SSet.{u}} {e : Y ⟶ X} {q : Y ⟶ S} (he : e ≫ p = q)
    (hq : leftFibrations q) (h : IsEquivalence e) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp e :=
  pathFibreProduct.rlp_monomorphisms_of_isEquivalenceOver (hp.leftFibrations_of_comp he hq) hpl
    (h.isEquivalenceOver (leftFibrations.isCoCartesianFibration hq)
      (leftFibrations.isCoCartesianFibration hpl) he)

end InfinityCat.IsDiscreteLeftFibration

end
