/-
Serre duality for the vector bundles on a curve.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.Duality.Basic
import Canon.Lemmas.Links3.FunctionField.ResidueTheorem
import Canon.Published3.FunctionField.Duality
import Canon.Published3.FunctionField.LatticeFamily

/-!
# Serre duality

By the residue theorem the residue pairing of a section of the Serre dual with an adele depends on
the class of the adele alone.  Over an algebraically closed field of characteristic zero it is a
duality between the sections of the Serre dual and the first cohomology.

## Main results

* `Published3.FunctionField.dualityPairing_mk`: the pairing with the class of an adele.
* `Published3.FunctionField.residue_eq_placeResidue`: residues over an algebraically closed field.
* `Published3.FunctionField.regularForms_eq`: regular differentials in characteristic zero.
* `Published3.FunctionField.bijective_dualityPairing`: Serre duality.
-/

open AlgebraicSet KaehlerDifferential Module

namespace Published3.FunctionField

variable {k K V : Type*} [Field k] [Field K] [Algebra k K] [AddCommGroup V] [Module k V]
  [Module K V] [IsScalarTower k K V]

section Pairing

variable [IsFunctionField k K] (L : Place k K → Submodule k V)

/-- The bounded and the constant adeles pair to zero with the sections of the Serre dual. -/
theorem trivialAdeles_le_ker : trivialAdeles L ≤ LinearMap.ker (adelePairing L) := by
  refine sup_le (fun r hr => LinearMap.ext fun φ => ?_) fun r hr => LinearMap.ext fun φ => ?_
  · exact (finsum_congr fun x => residue_eq_zero_of_mem
      ((Submodule.mem_iInf _).1 φ.2 x _ (hr x (Set.mem_univ x)))).trans finsum_zero
  · obtain ⟨v, hv⟩ := hr
    refine (finsum_congr fun x => ?_).trans (finsum_residue_eq_zero (k := k) (φ.1 v)).2
    rw [← show v = r.1 x from congrFun hv x]

variable {L}

/-- The duality pairing with the class of an adele is the residue pairing. -/
theorem dualityPairing_mk (φ : dualForms L) (r : adeles L) :
    dualityPairing L φ (Submodule.Quotient.mk r) = formPairing φ.1 r.1 := by
  rw [dualityPairing, dif_pos (trivialAdeles_le_ker L)]
  rfl

end Pairing

section LatticeFamily

/-- The lattice of a basis consists of the vectors with regular coordinates. -/
theorem basisLattice_eq {ι : Type*} (b : Basis ι K V) (x : Place k K) :
    basisLattice b x = CurveField.basisLattice b x := by
  ext v
  exact Submodule.mem_iInf _

/-- The vector bundles are the lattice families. -/
theorem isLatticeFamily_iff {L : Place k K → Submodule k V} :
    IsLatticeFamily L ↔ CurveField.IsLatticeFamily L := by
  simp only [IsLatticeFamily, basisLattice_eq]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

end LatticeFamily

section AlgClosed

variable [IsAlgClosed k] [CurveField.IsCurveField k K]

/-- The residue at a place over an algebraically closed field. -/
theorem residue_eq_placeResidue (x : Place k K) : residue x = CurveField.placeResidue x := by
  have : IsFunctionField k K := isFunctionField
  refine LinearMap.ext fun ω => ?_
  have h : ω ∈ Submodule.span K (Set.range (D k K)) := by
    rw [span_range_derivation]
    exact Submodule.mem_top
  induction h using Submodule.closure_induction with
  | zero => simp
  | add ω η _ _ h1 h2 => rw [map_add, map_add, h1, h2]
  | smul_mem f _ h =>
    obtain ⟨g, rfl⟩ := h
    rw [residue_smul_D, CurveField.placeResidue_smul_D]
    rfl

variable [CharZero k]

/-- The differentials that are regular at a place have residue zero there, with all their multiples
by regular elements. -/
theorem regularForms_eq (x : Place k K) : regularForms x = CurveField.regularForms x := by
  refine le_antisymm (Submodule.span_le.2 ?_) fun ω hω => ?_
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    exact CurveField.smul_mem_regularForms ha (CurveField.D_mem_regularForms hb)
  · obtain ⟨π, -, hπ⟩ := CurveField.exists_ord_eq_one x
    obtain ⟨f, rfl⟩ := CurveField.exists_smul_eq_of_ne_zero
      (CurveField.D_ne_zero_of_ord_eq_one x hπ) ω
    exact Submodule.subset_span ⟨f, (CurveField.smul_D_mem_regularForms_iff x hπ f).1 hω, π,
      CurveField.mem_ring_of_ord_nonneg x (by omega), rfl⟩

omit [IsScalarTower k K V] in
/-- The sections of the Serre dual. -/
theorem dualForms_eq (L : Place k K → Submodule k V) : dualForms L = CurveField.dualForms L := by
  ext φ
  refine (Submodule.mem_iInf _).trans (forall_congr' fun x => ?_)
  rw [← regularForms_eq]
  rfl

/-- **Serre duality.** -/
theorem bijective_dualityPairing {L : Place k K → Submodule k V} (hL : IsLatticeFamily L) :
    Function.Bijective (dualityPairing L) := by
  have : IsFunctionField k K := isFunctionField
  have hL' := isLatticeFamily_iff.1 hL
  let e : H1 L ≃ₗ[k] CurveField.H1 L := Submodule.quotEquivOfEq _ _
    (Submodule.submoduleOf_sup_of_le (CurveField.boundedAdeles_le_adeles L) (by
      rintro _ ⟨v, rfl⟩
      exact CurveField.diag_mem_adeles hL' v)).symm
  let d : dualForms L ≃ₗ[k] CurveField.dualForms L := LinearEquiv.ofEq _ _ (dualForms_eq L)
  have h (φ) : dualityPairing L φ = e.dualMap (CurveField.dualityPairing hL' (d φ)) := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun r => ?_)
    refine (dualityPairing_mk φ r).trans (finsum_congr fun x => ?_)
    rw [residue_eq_placeResidue]
    rfl
  rw [show ⇑(dualityPairing L) = e.dualMap ∘ CurveField.dualityPairing hL' ∘ d from funext h]
  exact e.dualMap.bijective.comp ((CurveField.bijective_dualityPairing hL').comp d.bijective)

end AlgClosed

end Published3.FunctionField
