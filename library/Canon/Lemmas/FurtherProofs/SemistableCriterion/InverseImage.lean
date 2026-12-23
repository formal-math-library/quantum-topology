/-
Inverse images of subbundles and quotients on the curve of a finite extension.
-/
import Canon.Lemmas.FurtherProofs.SemistableCriterion.Cover
import Canon.Lemmas.FurtherProofs.SemistableCriterion.Restrict

/-!
# Inverse images of subbundles and quotients

On the curve of a finite extension of a curve field the inverse image of a subbundle is a subbundle
of the inverse image, with the inverse image of the quotient as its quotient.

## Main definitions

* `CurveField.subspaceMap`, `CurveField.quotientMap`: the maps to the inverse images.

## Main results

* `CurveField.pull_restrict`, `CurveField.pull_quotient`.
-/

open AlgebraicSet Module

namespace IsBaseChange

variable {K K' V V' n : Type*} [Field K] [Field K'] [Algebra K K'] [AddCommGroup V] [Module K V]
  [AddCommGroup V'] [Module K V'] [Module K' V'] [IsScalarTower K K' V'] [Fintype n]
  {ι : V →ₗ[K] V'}

/-- A map that sends a basis to a basis is an extension of scalars. -/
theorem of_basis_apply (b : Basis n K V) (b' : Basis n K' V') (h : ∀ i, ι (b i) = b' i) :
    IsBaseChange K' ι := by
  convert (of_fintype_basis K b').comp_equiv b.equivFun _ using 1
  refine b.ext fun i ↦ ?_
  classical
  simp [h, Fintype.linearCombination_apply, Finsupp.single_apply]

/-- The determinant of two bases after an extension of scalars. -/
theorem det_basis [DecidableEq n] (hι : IsBaseChange K' ι) (b b' : Basis n K V) :
    (hι.basis b).det (hι.basis b') = algebraMap K K' (b.det b') := by
  rw [Basis.det_apply, Basis.det_apply, RingHom.map_det]
  congr 1
  ext i j
  simp [Basis.toMatrix_apply, hι.basis_apply, hι.basis_repr_comp_apply]

end IsBaseChange

namespace CurveField

variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] {V V' : Type*} [AddCommGroup V]
  [Module K V] [AddCommGroup V'] [Module K V'] [Module K' V'] [IsScalarTower K K' V']
  {ι : V →ₗ[K] V'}

/-- The inverse image of an adapted basis is adapted. -/
theorem IsAdapted.basis {m n : Type*} [Fintype m] [Fintype n] {W : Submodule K V}
    {b : Basis (m ⊕ n) K V} (h : IsAdapted W b) (hι : IsBaseChange K' ι) :
    IsAdapted (Submodule.span K' (ι '' W)) (hι.basis b) := fun v ↦ by
  refine ⟨fun hv j ↦ ?_, fun hv ↦ ?_⟩
  · induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨w, hw, rfl⟩ := hv
      rw [hι.basis_repr_comp_apply, (h w).1 hw, map_zero]
    | zero => simp
    | add v w _ _ hv hw => simp [hv, hw]
    | smul c v _ hv => simp [hv]
  · rw [← (hι.basis b).sum_repr v, Fintype.sum_sum_type]
    refine add_mem (sum_mem fun i _ ↦ ?_) (sum_mem fun j _ ↦ by simp [hv])
    rw [hι.basis_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h.inl_mem i, rfl⟩)

variable (K') in
/-- The map from a subspace to its inverse image. -/
def subspaceMap (ι : V →ₗ[K] V') (W : Submodule K V) : W →ₗ[K] Submodule.span K' (ι '' W) where
  toFun w := ⟨ι w, Submodule.subset_span ⟨w, w.2, rfl⟩⟩
  map_add' _ _ := Subtype.ext (map_add ι _ _)
  map_smul' _ _ := Subtype.ext (map_smul ι _ _)

/-- The inverse image of a subspace is an extension of scalars. -/
theorem isBaseChange_subspaceMap [FiniteDimensional K V] (hι : IsBaseChange K' ι)
    (W : Submodule K V) : IsBaseChange K' (subspaceMap K' ι W) := by
  have h := isAdapted_sumQuot (finBasis K W) (finBasis K (V ⧸ W))
  exact IsBaseChange.of_basis_apply h.subBasis (h.basis hι).subBasis fun i ↦ Subtype.ext <| by
    rw [IsAdapted.coe_subBasis, hι.basis_apply, ← h.coe_subBasis]
    rfl

variable (K') in
/-- The map from a quotient to its inverse image. -/
def quotientMap (ι : V →ₗ[K] V') (W : Submodule K V) :
    V ⧸ W →ₗ[K] V' ⧸ Submodule.span K' (ι '' W) :=
  W.liftQ ((Submodule.mkQ _).restrictScalars K ∘ₗ ι) fun w hw ↦
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨w, hw, rfl⟩)

/-- The inverse image of a quotient is an extension of scalars. -/
theorem isBaseChange_quotientMap [FiniteDimensional K V] (hι : IsBaseChange K' ι)
    (W : Submodule K V) : IsBaseChange K' (quotientMap K' ι W) := by
  have h := isAdapted_sumQuot (finBasis K W) (finBasis K (V ⧸ W))
  exact IsBaseChange.of_basis_apply h.quotBasis (h.basis hι).quotBasis fun i ↦ by
    rw [h.quotBasis_apply, IsAdapted.quotBasis_apply, hι.basis_apply]
    rfl

section Lattice

variable {k : Type*} [Field k] [Algebra k K] [Algebra k K'] [IsScalarTower k K K']
  [IsCurveField k K] [FiniteDimensional K K'] [IsAlgClosed k] [Module k V] [IsScalarTower k K V]
  [Module k V'] [IsScalarTower k K' V'] [FiniteDimensional K V] {L : Place k K → Submodule k V}

/-- The inverse image of a subbundle. -/
theorem pull_restrict (hL : IsLatticeFamily L) (hι : IsBaseChange K' ι) (W : Submodule K V) :
    pull (subspaceMap K' ι W) (restrict L W) =
      restrict (pull ι L : Place k K' → Submodule k V') (Submodule.span K' (ι '' W)) := by
  funext y
  obtain ⟨b, hb, hbx⟩ := hL.exists_isAdapted W (below K y)
  have h := isBaseChange_subspaceMap hι W
  rw [pull_eq_basisLattice h (restrict_eq_basisLattice hb hbx),
    restrict_eq_basisLattice (hb.basis hι) (pull_eq_basisLattice hι hbx)]
  congr 1
  refine Basis.eq_of_apply_eq fun i ↦ Subtype.ext ?_
  rw [h.basis_apply, IsAdapted.coe_subBasis, hι.basis_apply, ← hb.coe_subBasis]
  rfl

/-- The inverse image of a quotient bundle. -/
theorem pull_quotient (hL : IsLatticeFamily L) (hι : IsBaseChange K' ι) (W : Submodule K V) :
    pull (quotientMap K' ι W) (quotient L W) =
      quotient (pull ι L : Place k K' → Submodule k V') (Submodule.span K' (ι '' W)) := by
  funext y
  obtain ⟨b, hb, hbx⟩ := hL.exists_isAdapted W (below K y)
  have h := isBaseChange_quotientMap hι W
  rw [pull_eq_basisLattice h (quotient_eq_basisLattice hb hbx),
    quotient_eq_basisLattice (hb.basis hι) (pull_eq_basisLattice hι hbx)]
  congr 1
  refine Basis.eq_of_apply_eq fun i ↦ ?_
  rw [h.basis_apply, hb.quotBasis_apply, IsAdapted.quotBasis_apply, hι.basis_apply]
  rfl

end Lattice

end CurveField
