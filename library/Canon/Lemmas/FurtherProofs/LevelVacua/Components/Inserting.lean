/-
Propagation of vacua to several new points at once.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Components.Inserting
import Canon.Lemmas.FurtherProofs.LevelVacua.Components.Propagation

/-!
# Inserting several points

On a compact Riemann surface any number of points of weight zero may be forgotten, as long as
every component keeps a point: the forms at all the points are those at the points kept, by the
values at highest vectors.

## Main results

* `LevelVacua.exists_dualAnnihilator_equiv_reindex`: relabelling.
* `LevelVacua.exists_dualAnnihilator_equiv_insert`: propagation to several points.
-/

open Set Filter Function Topology FarTopology.ConformalBlocks
open scoped Manifold ContDiff TensorProduct

noncomputable section

attribute [local instance 1100] HahnSeries.instAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

namespace LevelVacua

open CFT CFT.Propagation LieAlgebra

section Insert

variable (D : LevelData) {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [RiemannSurface X] [CompactSpace X]

omit [CompactSpace X] in
/-- Relabelling identifies the forms killed by the functions regular off the points. -/
theorem exists_dualAnnihilator_equiv_reindex {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (P : InsertionData X ι) (u : ι' ≃ ι)
    (lab : ι → D.Label) :
    ∃ e : (conformalRelations P fun i => D.rep (lab i)).dualAnnihilator ≃ₗ[ℂ]
        (conformalRelations (P.reindex u) fun k => D.rep (lab (u k))).dualAnnihilator,
      ∀ ψ (v : ∀ i, D.module (lab i)),
        (e ψ).1 (PiTensorProduct.tprod ℂ fun k => v (u k)) = ψ.1 (PiTensorProduct.tprod ℂ v) := by
  set R := PiTensorProduct.reindex ℂ (fun i => D.module (lab i)) u.symm
  have hmap : (conformalRelations (P.reindex u) fun k => D.rep (lab (u k))).map
      R.symm.toLinearMap = conformalRelations P fun i => D.rep (lab i) := by
    have h := map_reindex_tupleRelations (fun i => D.rep (lab i)) u
      (E := P.expansions) (E' := (P.reindex u).expansions) fun c => P.mem_expansions_reindex u
    rw [conformalRelations_eq_tupleRelations, conformalRelations_eq_tupleRelations, ← h,
      ← Submodule.map_comp]
    refine (congrArg (fun F => Submodule.map F _) ?_).trans (Submodule.map_id _)
    exact LinearMap.ext fun t => R.symm_apply_apply t
  obtain ⟨e, he⟩ := exists_equiv_of_mapQ_bijective R.symm.toLinearMap
    (Submodule.map_le_iff_le_comap.1 hmap.le)
    (Submodule.Quotient.equiv _ _ R.symm hmap).bijective
  refine ⟨e, fun ψ v => (he ψ _).trans (congrArg ψ.1 ?_)⟩
  rw [LinearEquiv.coe_coe, R.symm_apply_eq]
  exact (PiTensorProduct.reindex_tprod (R := ℂ) (s := fun i => D.module (lab i)) u.symm v).symm

/-- **Propagation of vacua to several points.**  The points kept meet every component; the others
have weight zero.  Forms at all the points are then the same as forms at the points kept, by the
values on the tensors with highest vectors at the others. -/
theorem exists_dualAnnihilator_equiv_insert {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (P : InsertionData X ι') (f : ι ↪ ι')
    (lab : ι' → D.Label)
    (h0 : ∀ k ∉ range f, (lab k).1 = 0)
    (hcov : ∀ k, ∃ i, P.point (f i) ∈ connectedComponent (P.point k)) :
    ∃ e : (conformalRelations P fun k => D.rep (lab k)).dualAnnihilator ≃ₗ[ℂ]
        (conformalRelations (pullPoints P f) fun i => D.rep (lab (f i))).dualAnnihilator,
      ∀ ψ (u : ∀ i, D.module (lab (f i))) (u' : ∀ k, D.module (lab k)),
        (∀ i, u' (f i) = u i) → (∀ k ∉ range f, u' k = D.highestVector (lab k)) →
          (e ψ).1 (PiTensorProduct.tprod ℂ u) = ψ.1 (PiTensorProduct.tprod ℂ u') := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card ι' = Fintype.card ι + n :=
    Nat.exists_eq_add_of_le (Fintype.card_le_of_embedding f)
  induction n generalizing ι' with
  | zero =>
    have hb : Bijective f := (Fintype.bijective_iff_injective_and_card f).2 ⟨f.injective, hn.symm⟩
    obtain ⟨e, he⟩ := exists_dualAnnihilator_equiv_reindex D P (Equiv.ofBijective f hb) lab
    refine ⟨e, fun ψ u u' hu _ => ?_⟩
    obtain rfl : (fun i => u' (f i)) = u := funext hu
    exact he ψ u'
  | succ n ih =>
    obtain ⟨a, ha⟩ : ∃ a, a ∉ range f := by
      by_contra h
      push Not at h
      have := Fintype.card_le_of_surjective f h
      omega
    let o : Option {k // k ≠ a} ≃ ι' := Equiv.optionSubtypeNe a
    let f₀ : ι ↪ {k // k ≠ a} :=
      ⟨fun i => ⟨f i, fun h => ha ⟨i, h⟩⟩, fun i i' h => f.injective (congrArg Subtype.val h)⟩
    have hcard : Fintype.card {k // k ≠ a} = Fintype.card ι + n := by
      have := Fintype.card_congr o
      rw [Fintype.card_option] at this
      omega
    obtain ⟨e₂, he₂⟩ := exists_dualAnnihilator_equiv_reindex D P o lab
    obtain ⟨e₁, he₁⟩ := exists_dualAnnihilator_equiv_forgetNone D (P.reindex o)
      (fun k => lab (o k)) (h0 a ha) ((hcov a).imp' f₀ fun i hi => hi)
    obtain ⟨e₀, he₀⟩ := ih (P.reindex o).forgetNone f₀ (fun k => lab (o (some k)))
      (fun k hk => h0 k.1 fun ⟨i, hi⟩ => hk ⟨i, Subtype.ext hi⟩) (fun k => hcov k.1) hcard
    refine ⟨e₂.trans (e₁.trans e₀), fun ψ u u' hu hnew => ?_⟩
    refine (he₀ (e₁ (e₂ ψ)) u (fun k => u' (o (some k))) hu
      fun k hk => hnew k.1 fun ⟨i, hi⟩ => hk ⟨i, Subtype.ext hi⟩).trans ((he₁ (e₂ ψ) _).trans ?_)
    refine (congrArg (e₂ ψ).1 (insertNone_tprod _ _)).trans ?_
    refine Eq.trans (congrArg (fun v => (e₂ ψ).1 (PiTensorProduct.tprod ℂ v)) (funext fun k => ?_))
      (he₂ ψ u')
    cases k with
    | none => exact (hnew a ha).symm
    | some k => rfl

end Insert

end LevelVacua

end
