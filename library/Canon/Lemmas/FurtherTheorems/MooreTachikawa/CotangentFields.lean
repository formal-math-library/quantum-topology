/-
The identity correspondence is the cotangent bundle with its canonical symplectic form.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.CotangentFields
import Canon.Lemmas.LinearAlgebra.SymmetricAlgebraWeight
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.HamiltonianVariety
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.PlaneScaling

/-!
# The identity correspondence of a group

A correspondence from a group `G` to itself is the cotangent bundle in its left-invariant
trivialisation if and only if it is `T*G` with its canonical symplectic form, on which the two
copies of `G` act by left and right translations and `ℂ^×` scales the fibres.

## Main results

* `FurtherTheorems.MooreTachikawa.Correspondence.isCotangent_iff_canonicalForm`
-/

noncomputable section

open TensorProduct HopfAlgebra ComplexAlgebraicGroup
open HamiltonianAlgebra (IsCanonicalBracket isCotangentTrivialization_trans_iff)
open LaurentPolynomial (T)
open SymmetricAlgebra (ι)

namespace FurtherTheorems.MooreTachikawa.Correspondence

variable {G : ComplexAlgebraicGroup} {C : Correspondence G G}

/-- A trivialisation of a correspondence is one of its Hamiltonian algebra for which the scaling
fixes the functions on the group. -/
theorem isTrivialization_iff_toAlgebra {e : G.CotangentFunctions ≃ₐ[ℂ] C.carrier} :
    IsTrivialization C e ↔ C.toAlgebra.IsCotangentTrivialization e ∧
      ∀ t f, C.scaling.act t (e (baseFunction f)) = e (baseFunction f) := by
  refine ⟨fun h ↦ ⟨⟨h.bracket_base, h.bracket_fibre_base, h.bracket_fibre, h.source_base,
    h.source_fibre, h.target_base, h.target_fibre, h.source_comoment, h.target_comoment⟩,
    h.scaling_base⟩, fun ⟨h, hs⟩ ↦ ⟨h.bracket_base, h.bracket_fibre_base, h.bracket_fibre,
      h.act_left_base, h.act_left_fibre, h.act_right_base, h.act_right_fibre, h.comoment_left,
      h.comoment_right, hs, fun t η ↦ neg_injective ?_⟩⟩
  have hm : C.target.comoment η = -e (fibreFunction η) := h.comoment_right η
  rw [← map_neg, ← smul_neg, ← hm, C.scale_target_comoment]

/-- Functions of the weight of the symplectic form are linear along the fibres. -/
theorem exists_eq_ι_of_weight {e : SymmetricAlgebra G.functions G.VectorField ≃ₐ[ℂ] C.carrier}
    (hf : ∀ t f, C.scaling.act t (e (algebraMap G.functions _ f)) = e (algebraMap G.functions _ f))
    (hv : ∀ t v, C.scaling.act t (e (ι _ _ v)) = t (T 2) • e (ι _ _ v)) {x : C.carrier}
    (hx : ∀ t, C.scaling.act t x = t (T 2) • x) : ∃ v, x = e (ι _ _ v) := by
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨v, rfl⟩ := SymmetricAlgebra.exists_eq_ι (k := ℂ) (x := x) fun c hc ↦ by
    obtain ⟨r, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c two_pos
    have hr : r ≠ 0 := by
      rintro rfl
      simp at hc
    have hT : scalingPoint (Units.mk0 r hr) (T 2) = r ^ 2 := scalingPoint_T _ 2
    have key (y) : e (SymmetricAlgebra.lift (algebraMap ℂ G.functions (r ^ 2) • ι _ _) y) =
        C.scaling.act (scalingPoint (Units.mk0 r hr)) (e y) := by
      induction y using SymmetricAlgebra.induction with
      | algebraMap f => rw [AlgHom.commutes, hf]
      | ι v =>
        rw [hv, hT, SymmetricAlgebra.lift_ι_apply, LinearMap.smul_apply, algebraMap_smul, map_smul]
      | mul a b ha hb => rw [map_mul, map_mul, ha, hb, map_mul, map_mul]
      | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
    exact e.injective ((key x).trans ((hx _).trans (by rw [hT, ← map_smul, algebraMap_smul])))
  exact ⟨v, rfl⟩

/-- **The identity correspondence is the cotangent bundle** with its canonical symplectic form, on
which the two copies of the group act by left and right translations and `ℂ^×` scales the fibres. -/
theorem isCotangent_iff_canonicalForm {G : ComplexAlgebraicGroup} {C : Correspondence G G} :
    C.IsCotangent ↔
      ∃ e : SymmetricAlgebra G.functions (Derivation ℂ G.functions G.functions) ≃ₐ[ℂ] C.carrier,
        IsCanonicalBracket C.poisson e ∧
        (∀ g f, C.source.act g (e (algebraMap G.functions _ f)) =
          e (algebraMap G.functions _ (leftShift (pointInv g) f))) ∧
        (∀ g f, C.target.act g (e (algebraMap G.functions _ f)) =
          e (algebraMap G.functions _ (rightShift g f))) ∧
        (∀ t f, C.scaling.act t (e (algebraMap G.functions _ f)) = e (algebraMap G.functions _ f)) ∧
        ∀ t v, C.scaling.act t (e (ι _ _ v)) = t (T 2) • e (ι _ _ v) := by
  have := smooth_of_finiteType_of_charZero ℂ G.functions
  have eb (e : SymmetricAlgebra G.functions G.VectorField ≃ₐ[ℂ] C.carrier) (f) :
      G.polynomialEquiv.trans e (baseFunction f) = e (algebraMap G.functions _ f) :=
    congrArg e (polynomialEquiv_base f)
  refine ⟨fun ⟨e₀, h₀⟩ ↦ ?_, fun ⟨e, h, hl, hr, hf, hv⟩ ↦ ⟨G.polynomialEquiv.trans e,
    isTrivialization_iff_toAlgebra.2 ⟨isCotangentTrivialization_trans_iff.2 ⟨h, hl, hr,
      fun ξ ↦ exists_eq_ι_of_weight hf hv fun t ↦ C.scale_source_comoment t ξ,
      fun η ↦ exists_eq_ι_of_weight hf hv fun t ↦ C.scale_target_comoment t η⟩,
      fun t f ↦ by rw [eb, hf]⟩⟩⟩
  obtain ⟨e, rfl⟩ : ∃ e, e₀ = G.polynomialEquiv.trans e :=
    ⟨G.polynomialEquiv.symm.trans e₀, AlgEquiv.ext fun x ↦ by simp⟩
  obtain ⟨h, hl, hr, -⟩ :=
    isCotangentTrivialization_trans_iff.1 (isTrivialization_iff_toAlgebra.1 h₀).1
  have hf (t) (f : G.functions) : C.scaling.act t (e (algebraMap G.functions _ f)) =
      e (algebraMap G.functions _ f) := by
    rw [← eb, h₀.scaling_base]
  refine ⟨e, h, hl, hr, hf, fun t v ↦ ?_⟩
  induction v using field_induction with
  | h f η =>
    have := h₀.scaling_fibre t η
    rw [AlgEquiv.trans_apply, polynomialEquiv_fibre] at this
    rw [map_smul, Algebra.smul_def, map_mul, map_mul, hf, this, mul_smul_comm]
  | add v w hv hw => rw [map_add, map_add, map_add, hv, hw, smul_add]

end FurtherTheorems.MooreTachikawa.Correspondence

end
