/-
Representations of the surface group of genus two in SU(2) as quadruples of unit quaternions.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Quadruple
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Topology
import Canon.Lemmas.FurtherTheory.Faithful.Locus.VarietyCurve
import Canon.Lemmas.Gauge.QuaternionMatrixInverse
import Canon.Lemmas.Gauge.SeifertRigid.Pairs
import Canon.Lemmas.QuantumRep.SUnBlock

/-!
# Representations as quadruples of quaternions

The representations in `SU(2)` of the surface group of genus two are the quadruples of unit
quaternions on which the relator is `1`.

## Main definitions

* `FurtherTheory.Faithful.Tip.quad`: the quadruple of a representation.

## Main results

* `FurtherTheory.Faithful.Tip.exists_quad_eq`: the quadruples that occur.
-/

open Quaternion Filter Topology Matrix FlatConnection QuantumRep.SUn
open scoped ContDiff

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n}

/-- The value of a representation at the relator. -/
theorem lift_variety (ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d)) :
    FreeGroup.lift (fun x => ρ.1 (some x)) (FreeGroup.mk (surfaceWord g)) =
      (specialUnitaryCentre n d).1 := by
  have h := ρ.2.1 _ (Set.mem_insert _ _)
  have h3 : (FreeGroup.lift ρ.1).comp (FreeGroup.map some) =
      FreeGroup.lift fun x => ρ.1 (some x) :=
    FreeGroup.ext_hom _ _ fun x => by simp
  rwa [map_mul, map_inv, FreeGroup.lift_apply_of, ← MonoidHom.comp_apply, h3, mul_inv_eq_one,
    ρ.2.2] at h

/-- The tuples that come from representations. -/
theorem exists_variety {a : Tuple g n}
    (hr : FreeGroup.lift a (FreeGroup.mk (surfaceWord g)) = (specialUnitaryCentre n d).1) :
    ∃ ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d), ∀ x, ρ.1 (some x) = a x := by
  let ρ : Option (Fin g × Fin 2) → specialUnitaryGroup (Fin n) ℂ := fun o =>
    o.elim (specialUnitaryCentre n d).1 a
  have hm (w : FreeGroup (Fin g × Fin 2)) :
      FreeGroup.lift ρ (FreeGroup.map some w) = FreeGroup.lift a w :=
    DFunLike.congr_fun (FreeGroup.ext_hom ((FreeGroup.lift ρ).comp (FreeGroup.map some))
      (FreeGroup.lift a) fun x => by simp [ρ]) w
  refine ⟨⟨ρ, ?_, rfl⟩, fun x => rfl⟩
  rintro r (rfl | ⟨x, rfl⟩)
  · rw [map_mul, map_inv, hm, hr, FreeGroup.lift_apply_of]
    exact mul_inv_cancel _
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    show (specialUnitaryCentre n d).1 * a x * (specialUnitaryCentre n d).1⁻¹ * (a x)⁻¹ = 1
    rw [← Subgroup.mem_center_iff.1 (specialUnitaryCentre n d).2 (a x), mul_inv_cancel_right,
      mul_inv_cancel]

end FurtherTheory.Faithful

namespace FurtherTheory.Faithful.Tip

/-- The unit quaternion of a matrix in `SU(2)`. -/
def quat : specialUnitaryGroup (Fin 2) ℂ →* ℍ[ℝ] where
  toFun U := ofMatrixCLM U.1
  map_one' := toMatrix_injective (by
    rw [toMatrix_ofMatrixCLM (1 : specialUnitaryGroup (Fin 2) ℂ).2, map_one]; rfl)
  map_mul' U V := toMatrix_injective (by
    rw [toMatrix_ofMatrixCLM (U * V).2, map_mul, toMatrix_ofMatrixCLM U.2, toMatrix_ofMatrixCLM V.2]
    rfl)

theorem toMatrix_quat (U : specialUnitaryGroup (Fin 2) ℂ) : toMatrix (quat U) = U.1 :=
  toMatrix_ofMatrixCLM U.2

theorem norm_quat (U : specialUnitaryGroup (Fin 2) ℂ) : ‖quat U‖ = 1 := norm_ofMatrixCLM U.2

theorem quat_injective : Function.Injective quat := fun U V h =>
  Subtype.ext (by rw [← toMatrix_quat, h, toMatrix_quat])

theorem quat_inv (U : specialUnitaryGroup (Fin 2) ℂ) : quat U⁻¹ = star (quat U) :=
  toMatrix_injective (by rw [toMatrix_star, toMatrix_quat, toMatrix_quat]; rfl)

theorem exists_quat_eq {q : ℍ[ℝ]} (hq : ‖q‖ = 1) : ∃ U, quat U = q :=
  ⟨⟨toMatrix q, toMatrix_mem_specialUnitaryGroup hq⟩, ofMatrixCLM_toMatrix q⟩

/-- The representations of degree zero of the surface group of genus two in `SU(2)`. -/
abbrev Rep : Type := centralHolonomyVariety 2 (specialUnitaryGroup (Fin 2) ℂ)
  (specialUnitaryCentre 2 0)

/-- The quadruple of a representation. -/
def quad (ρ : Rep) : Quadruple := fun x => quat (ρ.1 (some x))

theorem isUnitary_quad (ρ : Rep) : IsUnitary (quad ρ) := fun _ => norm_quat _

/-- The relator at four elements of `SU(2)`. -/
theorem relator_quat (a : Tuple 2 2) : relator (fun x => quat (a x)) =
    quat (FreeGroup.lift a (FreeGroup.mk (surfaceWord 2))) := by
  rw [mk_surfaceWord, Goldman.commutatorPrefix_self]
  simp [commutatorElement_def, relator, quat_inv]

theorem relator_quad (ρ : Rep) : relator (quad ρ) = 1 := by
  rw [← map_one quat, ← QuantumRep.SUn.Deformation.centre_zero 2, ← lift_variety ρ]
  exact relator_quat _

/-- The quadruples of representations. -/
theorem exists_quad_eq {a : Quadruple} (ha : IsUnitary a) (hr : relator a = 1) :
    ∃ ρ : Rep, quad ρ = a := by
  choose U hU using fun x => exists_quat_eq (ha x)
  obtain ⟨ρ, hρ⟩ := exists_variety (g := 2) (n := 2) (d := 0) (a := U) (quat_injective (by
    rw [← relator_quat, QuantumRep.SUn.Deformation.centre_zero, map_one, ← hr]
    exact congrArg relator (funext hU)))
  exact ⟨ρ, funext fun x => by rw [quad, hρ, hU]⟩

/-- The quadruple of a conjugate representation. -/
theorem quad_smul (U : specialUnitaryGroup (Fin 2) ℂ) (ρ : Rep) :
    quad (ConjAct.toConjAct U • ρ) = conjQuad (quat U) (quad ρ) := funext fun x => by
  show quat (U * ρ.1 (some x) * U⁻¹) = _
  rw [map_mul, map_mul, quat_inv]
  rfl

theorem quad_injective : Function.Injective quad := fun ρ ρ' h => Subtype.ext (funext fun o => by
  cases o with
  | none => exact ρ.2.2.trans ρ'.2.2.symm
  | some x => exact quat_injective (congrFun h x))

/-- Representations are conjugate when their quadruples are. -/
theorem mk_eq_iff {ρ ρ' : Rep} :
    (Quotient.mk'' ρ : SpecialUnitaryModuli 2 2 0) = Quotient.mk'' ρ' ↔
      ∃ k : ℍ[ℝ], ‖k‖ = 1 ∧ conjQuad k (quad ρ) = quad ρ' := by
  constructor
  · intro h1
    obtain ⟨k, hk⟩ := Quotient.exact h1.symm
    refine ⟨quat (ConjAct.ofConjAct k), norm_quat _, ?_⟩
    rw [← quad_smul, ConjAct.toConjAct_ofConjAct, show k • ρ = ρ' from hk]
  · rintro ⟨k, hk, h1⟩
    obtain ⟨U, rfl⟩ := exists_quat_eq hk
    exact Eq.symm (Quotient.sound ⟨ConjAct.toConjAct U, quad_injective ((quad_smul U ρ).trans h1)⟩)

/-- **The irreducible representations** are those whose values do not commute. -/
theorem mk_mem_irreducibleModuli {ρ : Rep} :
    (Quotient.mk'' ρ : SpecialUnitaryModuli 2 2 0) ∈ irreducibleModuli 2 2 0 ↔
      ¬ IsCommuting (quad ρ) := by
  have hnone : ρ.1 none = 1 := ρ.2.2.trans (QuantumRep.SUn.Deformation.centre_zero 2)
  constructor
  · intro h hc
    have hirr := isIrreducible_of_mk_mem h
    have hs : ∀ o, ∃ μ : ℂ, (ρ.1 o).1 = μ • 1 := fun o => by
      cases o with
      | none => exact ⟨1, by rw [hnone, one_smul]; rfl⟩
      | some x =>
        refine exists_eq_smul_one hirr fun o => ?_
        cases o with
        | none => rw [hnone]; exact (one_mul _).trans (mul_one _).symm
        | some y =>
          have h1 : ρ.1 (some y) * ρ.1 (some x) = ρ.1 (some x) * ρ.1 (some y) :=
            quat_injective (by rw [map_mul, map_mul]; exact (hc y x).eq)
          exact congrArg Subtype.val h1
    obtain ⟨μ, hμ⟩ := exists_eq_smul_one hirr (Y := !![0, 1; -1, 0]) fun o => by
      obtain ⟨ν, hν⟩ := hs o
      rw [hν, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
    simpa using congrFun (congrFun hμ 0) 1
  · intro h
    refine ⟨ρ, ⟨two_pos, fun W hW => QuantumRep.SUn.eq_bot_or_eq_top_of_centraliser two_pos ρ.1
      (fun k hk => ?_) W hW⟩, rfl⟩
    simp only [IsCommuting, not_forall] at h
    obtain ⟨x, y, hxy⟩ := h
    have hq : ∀ z, Commute (quat k) (quad ρ z) := fun z => by
      rw [Commute, SemiconjBy, quad, ← map_mul, hk (some z), map_mul]
    have h1 := Quaternion.eq_coe_re_of_commute hxy (hq x) (hq y)
    refine Subgroup.mem_center_iff.2 fun U => quat_injective ?_
    rw [map_mul, map_mul, h1, Quaternion.coe_commutes]

attribute [local instance] compactSpace_variety

theorem continuous_quad : Continuous quad := continuous_pi fun x =>
  ofMatrixCLM.continuous.comp (continuous_subtype_val.comp
    ((continuous_apply (some x)).comp continuous_subtype_val))

/-- The topology of the representations is that of the quadruples. -/
theorem isInducing_quad : IsInducing quad :=
  (continuous_quad.isClosedEmbedding quad_injective).isInducing

/-- A curve of representations is smooth when its quadruples are. -/
theorem isSmoothCurve_of_quad {γ : ℝ → Rep} (h : ContDiff ℝ ∞ fun t => quad (γ t)) :
    IsSmoothCurve γ := fun x i j => by
  have h1 : (fun t => ((γ t).1 (some x)).1 i j) = fun t =>
      (LinearMap.toContinuousLinearMap ((Matrix.entryLinearMap ℝ ℂ i j).comp
        toMatrix.toLinearMap)) (quad (γ t) x) := funext fun t => by
    rw [← toMatrix_quat]
    rfl
  rw [h1]
  exact (ContinuousLinearMap.contDiff _).comp (contDiff_pi.1 h x)

end FurtherTheory.Faithful.Tip

end
