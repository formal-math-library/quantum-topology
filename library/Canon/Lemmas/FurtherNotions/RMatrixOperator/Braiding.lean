import Canon.Lemmas.Export.FiniteType.BraidingUnique
import Canon.Lemmas.FurtherNotions.RMatrixOperator.FiniteDimensional
import Canon.Lemmas.FurtherNotions.RMatrixOperator.Operator

/-!
# The braiding given by the universal R-matrix is the flip after its operator

For a Cartan datum of finite type the properties in `QuantumGroup.IsRMatrixBraiding` hold for one
map only, the map `v ⊗ w ↦ flip (R (v ⊗ w))` with `R = R₀ Θ` the operator of the universal
R-matrix. For quantum `sl₂`, where `Θ` is a series in `E ^ n ⊗ F ^ n`, see
`FurtherNotions.RMatrixBraiding.isRMatrixBraiding_slTwo_iff`.

## Main results

* `FurtherNotions.RMatrixOperator.isRMatrixBraiding_iff`: a linear map is the braiding given by the
  universal R-matrix exactly when it is the flip after `R`.
* `FurtherNotions.RMatrixOperator.existsUnique_isRMatrixBraiding`: so there is exactly one for modules
  of finite dimension and type 1.
-/

open scoped TensorProduct

namespace FurtherNotions.RMatrixOperator

open QuantumGroup RMatrixBraiding

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k] {s : kˣ}
  {V W : Type*} [AddCommGroup V] [Module k V]
  [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V]
  [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V]
  [AddCommGroup W] [Module k W] [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W]
  [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W]
  (hC : C.IsFiniteType) (hs : ∀ n : ℕ, n ≠ 0 → s ^ n ≠ 1)

/-- **The braiding given by the universal R-matrix is the flip after the operator `R = R₀ Θ`.** -/
theorem isRMatrixBraiding_iff
    (hV : Submodule.span (Uq k (s ^ C.index) (RootDatum.rootLattice C)) {v : V |
      (∃ x, v ∈ vectors C s V x) ∧
        ∀ i, Uq.E k (s ^ C.index) (RootDatum.rootLattice C) i • v = 0} = ⊤)
    (hW : DirectSum.IsInternal (vectors C s W)) {c : V ⊗[k] W →ₗ[k] W ⊗[k] V} :
    IsRMatrixBraiding C s c ↔
      c = (TensorProduct.comm k V W).toLinearMap ∘ₗ rMatrix hC hV hs hW :=
  have h := isRMatrixBraiding_comm_comp_rMatrix hC hV hs hW
  ⟨fun hc => Export.RMatrixUnique.eq_of_isRMatrixBraiding hc h, fun hc => hc ▸ h⟩

include hC hs in
/-- **Two modules of finite dimension and type 1 have exactly one braiding given by the universal
R-matrix.** -/
theorem existsUnique_isRMatrixBraiding [FiniteDimensional k V] (h2 : (2 : k) ≠ 0)
    (hV : IsTypeOne (s ^ C.index) (RootDatum.rootLattice C) V)
    (hW : IsTypeOne (s ^ C.index) (RootDatum.rootLattice C) W) :
    ∃! c : V ⊗[k] W →ₗ[k] W ⊗[k] V, IsRMatrixBraiding C s c :=
  have h := fun c => isRMatrixBraiding_iff (c := c) hC hs (span_singular_eq_top h2 hC hs hV)
    (isInternal_vectors (C.index_ne_zero hC) hs (iSup_vectors_eq_top_iff.2 hW))
  ⟨_, (h _).2 rfl, fun c hc => (h c).1 hc⟩

end FurtherNotions.RMatrixOperator
