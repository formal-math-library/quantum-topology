/-
Propagation of vacua on compact Riemann surfaces which need not be connected.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Components.Propagation
import Canon.Lemmas.FurtherProofs.LevelVacua.Propagation.Blocks

/-!
# Propagation of vacua, componentwise

On a compact Riemann surface a point of weight zero may be forgotten as soon as its component has
another marked point: the coinvariants are the tensor product of those of this component, on
which propagation is known, and of those of the other components.

## Main results

* `LevelVacua.exists_mapQ_insertNone_bijective`: on coinvariants.
* `LevelVacua.exists_dualAnnihilator_equiv_forgetNone`: on vacua.
-/

open Set Function FarTopology.ConformalBlocks
open scoped Manifold ContDiff TensorProduct

noncomputable section

attribute [local instance 1100] HahnSeries.instAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

namespace LevelVacua

open CFT CFT.Propagation LieAlgebra

variable (D : LevelData) {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [RiemannSurface X] [CompactSpace X] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Propagation of vacua on coinvariants.**  Inserting the highest vector of weight zero at a
point whose component has another marked point identifies the coinvariants. -/
theorem exists_mapQ_insertNone_bijective (P : InsertionData X (Option ι))
    (lab : Option ι → D.Label)
    (h0 : (lab none).1 = 0) (hsome : ∃ i, P.point (some i) ∈ connectedComponent (P.point none)) :
    ∃ h : conformalRelations P.forgetNone (fun i => D.rep (lab (some i))) ≤
        (conformalRelations P fun j => D.rep (lab j)).comap
          (insertNone (H := fun j => D.module (lab j)) (D.highestVector (lab none))),
      Bijective (Submodule.mapQ _ _ _ h) := by
  classical
  have := ChartedSpace.locallyConnectedSpace ℂ X
  let U : TopologicalSpace.Opens X :=
    ⟨connectedComponent (P.point none), isOpen_connectedComponent⟩
  let V : TopologicalSpace.Opens X :=
    ⟨(connectedComponent (P.point none))ᶜ, isClosed_connectedComponent.isOpen_compl⟩
  have hUV : IsCompl (U : Set X) V := isCompl_compl
  have : ConnectedSpace U := Subtype.connectedSpace isConnected_connectedComponent
  have : CompactSpace U := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  let p : ι → Prop := fun i => P.point (some i) ∈ U
  have : Nonempty {i // p i} := hsome.elim fun i hi => ⟨⟨i, hi⟩⟩
  let e₀ : {i // p i} ⊕ {i // ¬p i} ≃ ι := Equiv.sumCompl p
  let e₁ : Option {i // p i} ⊕ {i // ¬p i} ≃ Option ι := optionSumCompl p
  have hU₀ : ∀ k, P.forgetNone.point (e₀ (.inl k)) ∈ U := fun k => k.2
  have hV₀ : ∀ k, P.forgetNone.point (e₀ (.inr k)) ∈ V := fun k => k.2
  have hU₁ : ∀ k, P.point (e₁ (.inl k)) ∈ U := fun k =>
    match k with
    | none => mem_connectedComponent
    | some k => k.2
  have hV₁ : ∀ k, P.point (e₁ (.inr k)) ∈ V := fun k => k.2
  obtain ⟨e, he⟩ := exists_equiv_forgetNone D (leftPart U P e₁ hU₁)
    (fun j => lab (e₁ (.inl j))) h0
  have hb := exists_mapQ_bijective_of_equiv
    (p := conformalRelations (leftPart U P e₁ hU₁).forgetNone fun i =>
      D.rep (lab (e₁ (.inl (some i)))))
    (q := conformalRelations (leftPart U P e₁ hU₁) fun j => D.rep (lab (e₁ (.inl j))))
    (insertNone (H := fun j => D.module (lab (e₁ (.inl j))))
      (D.highestVector (lab (e₁ (.inl none))))) e he
  rw [conformalRelations_eq_tupleRelations, conformalRelations_eq_tupleRelations] at hb
  obtain ⟨hle, hbij⟩ := hb
  refine exists_mapQ_bijective_of_split _
    (coinvariantsSplitEquiv U P.forgetNone V hUV e₀ hU₀ hV₀ fun i => D.rep (lab (some i)))
    (coinvariantsSplitEquiv U P V hUV e₁ hU₁ hV₁ fun j => D.rep (lab j))
    (Submodule.mapQ _ _ _ hle) hbij (PiTensorProduct.ext <| MultilinearMap.ext fun v => ?_)
  let v' : ∀ j, D.module (lab j) :=
    withNone (H := fun j => D.module (lab j)) (D.highestVector (lab none)) v
  have mid : insertNone (H := fun j => D.module (lab (e₁ (.inl j))))
      (D.highestVector (lab (e₁ (.inl none))))
      (PiTensorProduct.tprod ℂ fun k => v (e₀ (.inl k))) =
        PiTensorProduct.tprod ℂ fun k => v' (e₁ (.inl k)) :=
    (insertNone_tprod _ _).trans (congrArg (PiTensorProduct.tprod ℂ)
      (funext fun k => by cases k <;> rfl))
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Submodule.mkQ_apply, insertNone_tprod]
  refine (coinvariantsSplitEquiv_mk U P V hUV e₁ hU₁ hV₁ _ v').trans ?_
  rw [coinvariantsSplitEquiv_mk, ← mid]
  rfl

/-- **Propagation of vacua on a compact Riemann surface.**  A point of weight zero in a component
with another marked point may be forgotten: inserting its highest vector identifies the forms
killed by the functions regular off all the points with those at the other points. -/
theorem exists_dualAnnihilator_equiv_forgetNone (P : InsertionData X (Option ι))
    (lab : Option ι → D.Label)
    (h0 : (lab none).1 = 0) (hsome : ∃ i, P.point (some i) ∈ connectedComponent (P.point none)) :
    ∃ e : (conformalRelations P fun j => D.rep (lab j)).dualAnnihilator ≃ₗ[ℂ]
        (conformalRelations P.forgetNone fun i => D.rep (lab (some i))).dualAnnihilator,
      ∀ ψ t, (e ψ).1 t = ψ.1 (insertNone (H := fun j => D.module (lab j))
        (D.highestVector (lab none)) t) := by
  obtain ⟨h, hb⟩ := exists_mapQ_insertNone_bijective D P lab h0 hsome
  exact exists_equiv_of_mapQ_bijective _ h hb

end LevelVacua

end
