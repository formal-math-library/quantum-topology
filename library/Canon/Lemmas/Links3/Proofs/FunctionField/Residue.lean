import Canon.Lemmas.ClassicalLanglands.CurveField.Duality.Scalar
import Canon.Lemmas.Links3.Proofs.FunctionField.Cohomology
import Canon.Published3.FunctionField.Divisor
import Canon.Published3.FunctionField.Duality

/-!
# Residues and the adeles of a function field

The residue of a differential at a place of a curve over an algebraically closed field, as it is
used in the proofs, is the official one.  So are the functional that a differential gives on the
adeles of the field, and the space of the adeles that are zero in the cohomology of a divisor.

## Main results

* `Published3.Links.FunctionField.residue_eq_tateResidue`,
  `Published3.Links.FunctionField.placeResidue_eq`: the residues.
* `Published3.Links.FunctionField.mulAdele_eq_restrict`: the multiplication of adeles by functions.
* `Published3.Links.FunctionField.map_principalAdeles_eq_map_trivialAdeles`,
  `Published3.Links.FunctionField.map_principalAdeles`: the adeles that are zero in the cohomology
  of a divisor.
* `Published3.Links.FunctionField.residuePairing_eq`: the functional of a differential.
-/

namespace Published3.Links.FunctionField

open AlgebraicSet KaehlerDifferential
open scoped LinearMap.FiniteRangeSetoid

section Tate

variable {k : Type*} [Field k] {R : Type*} [CommRing R] [Algebra k R]
  {V : Type*} [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V]
  {A : Submodule k V}

/-- **Tate's residue** of `f dg`. -/
theorem residue_eq_tateResidue (hA : CurveField.IsNearlyStable R A) (f g : R) :
    CurveField.residue A f g = Published3.tateResidue hA (f • D k R g) :=
  (CurveField.residue_congr hA
    (Setoid.symm (CurveField.compress_equiv hA (Published3.projectionTo_coe A) f))
    (Setoid.symm (CurveField.compress_equiv hA (Published3.projectionTo_coe A) g))).trans
    (Published3.formOfDerivation_smul_D (Published3.commutatorTrace hA)
      (Published3.commutatorTrace_mul hA) f g).symm

/-- Tate's residue of a differential. -/
theorem residueForm_eq_tateResidue (hA : CurveField.IsNearlyStable R A) :
    CurveField.residueForm hA = Published3.tateResidue hA := by
  refine LinearMap.ext fun ω => ?_
  have h : ω ∈ Submodule.span R (Set.range (D k R)) := span_range_derivation k R ▸ trivial
  suffices ∀ r : R, CurveField.residueForm hA (r • ω) = Published3.tateResidue hA (r • ω) by
    simpa using this 1
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨g, rfl⟩ := h
    exact fun r => (CurveField.residueForm_smul_D hA r g).trans (residue_eq_tateResidue hA r g)
  | zero => simp
  | add x y _ _ hx hy => exact fun r => by rw [smul_add, map_add, map_add, hx, hy]
  | smul a x _ hx => exact fun r => by rw [smul_smul, hx]

end Tate

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The adeles of the field are the adeles of every divisor. -/
theorem adeles_regular_eq (E : Place k K →₀ ℤ) :
    CurveField.adeles (CurveField.regular : Place k K → Submodule k K) =
      CurveField.adeles (CurveField.divisorLattice E) :=
  CurveField.adeles_congr (E.hasFiniteSupport.subset fun x hx hE => hx (by
    rw [CurveField.divisorLattice, hE, neg_zero, CurveField.ordGE_zero]))

/-- **The adeles that are zero in the cohomology of a divisor**, as functions on the places. -/
theorem map_principalAdeles_eq_map_trivialAdeles (E : Place k K →₀ ℤ) :
    (CurveField.principalAdeles E).map (Submodule.subtype _) =
      (Published3.FunctionField.trivialAdeles (Published3.FunctionField.divisorLattice E)).map
        (Submodule.subtype _) := by
  rw [← submoduleOf_principalPart, CurveField.principalAdeles, Submodule.submoduleOf,
    Submodule.map_comap_subtype, Submodule.map_comap_subtype, adeles_regular_eq E]
  rfl

variable [IsAlgClosed k] [CurveField.IsCurveField k K]

/-- They are the sums of the bounded adeles of the divisor and the constant functions. -/
theorem map_principalAdeles (E : Place k K →₀ ℤ) :
    (CurveField.principalAdeles E).map (Submodule.subtype _) =
      (Published3.FunctionField.boundedAdeles (Published3.FunctionField.divisorLattice E)).map
        (Submodule.subtype _) ⊔
        LinearMap.range (LinearMap.pi fun _ => .id : K →ₗ[k] Place k K → K) := by
  rw [map_boundedAdeles, CurveField.principalAdeles, Submodule.map_comap_subtype,
    adeles_regular_eq E]
  exact inf_eq_right.2
    (CurveField.principalPart_le_adeles (CurveField.isLatticeFamily_divisorLattice E))

/-- **The multiplication of the adeles of the field by a function** is that of the values. -/
theorem mulAdele_eq_restrict (f : K) :
    CurveField.mulAdele f =
      ((Algebra.lsmul k k (Place k K → K) f).restrict fun _ =>
          CurveField.smul_mem_adeles_regular f :
        Published3.FunctionField.adeles (Published3.FunctionField.localRing (k := k) (K := K)) →ₗ[k]
          Published3.FunctionField.adeles Published3.FunctionField.localRing) :=
  rfl

/-- **The residue at a place.** -/
theorem placeResidue_eq (x : Place k K) :
    CurveField.placeResidue x = Published3.FunctionField.residue x :=
  (residueForm_eq_tateResidue _).trans (dif_pos (CurveField.isNearlyStable_regular x)).symm

/-- **The functional of a differential** on the adeles of the field. -/
theorem residuePairing_eq [CharZero k] (ω : Ω[K⁄k])
    (a : Published3.FunctionField.adeles (Published3.FunctionField.localRing (k := k) (K := K))) :
    CurveField.residuePairing ω a =
      Published3.FunctionField.formPairing (LinearMap.toSpanSingleton K _ ω) a.1 :=
  finsum_congr fun x => LinearMap.congr_fun (placeResidue_eq x) _

end Published3.Links.FunctionField
