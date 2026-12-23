/-
Traces and dimensions for the pivotal structure of a pivotal element on the finite-dimensional
representations of a Hopf algebra.
-/
import Canon.Hopf.FDRep.Pivotal
import Canon.Lemmas.Hopf.QuantumTrace
import Canon.Lemmas.TensorCat.EndScalar

/-!
# Traces in `Hopf.FDRep` for the pivotal structure of a pivotal element

Let `g` be a pivotal element of a Hopf algebra `A` over a field `k` and give `Hopf.FDRep k A` the
pivotal structure `Hopf.FDRep.pivotalCategory hg`. For an endomorphism `f` of a representation
`M`:

* the right trace is the quantum trace at `g`, `Tr (g ∘ f)` (`Hopf.FDRep.rightTrace_eq`);
* the left trace is the quantum trace at `g⁻¹ = S g`, `Tr (g⁻¹ ∘ f)` (`Hopf.FDRep.leftTrace_eq`);
* hence the category is spherical exactly when the two quantum traces agree on the
  endomorphisms of every representation (`Hopf.FDRep.isSpherical_iff`), which holds for a
  spherical element in the sense of Barrett and Westbury
  (`Hopf.FDRep.isSpherical_of_isSphericalElem`) and in particular for `g = 1` when the antipode
  is an involution (`Hopf.FDRep.isSpherical_of_isInvolutory`); then traces and dimensions are
  the ordinary ones (`Hopf.FDRep.scalarDim_one`).
-/

namespace Hopf

universe u v

open CategoryTheory TensorProduct MonoidalCategory HopfAlgebra

namespace FDRep

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] {g : A}

/-- The linear map under the pivotal isomorphism sends `m` to the evaluation at `g • m`. -/
theorem pivotalIso_hom_val (hg : IsPivotalElem k g) (M : FDRep k A) :
    (pivotalIso hg M).hom.1 = Module.Dual.eval k M.V ∘ₗ M.ρ g := rfl

/-- The inverse of the pivotal isomorphism sends the evaluation at `m` to `g⁻¹ • m`. -/
theorem pivotalIso_inv_val_comp_eval (hg : IsPivotalElem k g) (M : FDRep k A) :
    (pivotalIso hg M).inv.1 ∘ₗ Module.Dual.eval k M.V = M.ρ (antipode k g) := by
  refine LinearMap.ext fun m => ?_
  have h : Module.Dual.eval k M.V m = (pivotalIso hg M).hom.1 (M.ρ (antipode k g) m) := by
    rw [pivotalIso_hom_val, LinearMap.comp_apply, ← Module.End.mul_apply, ← map_mul,
      hg.mul_antipode_cancel, map_one, Module.End.one_apply]
  rw [LinearMap.comp_apply, h, ← LinearMap.comp_apply, ← comp_val, Iso.hom_inv_id, id_val,
    LinearMap.id_apply]

/-- The identity of the unit object of the category of representations is not zero. -/
theorem id_unit_ne_zero : 𝟙 (𝟙_ (FDRep k A)) ≠ 0 := fun h =>
  one_ne_zero (α := k) (LinearMap.congr_fun (congrArg Subtype.val h) (1 : k))

/-- The right trace of an endomorphism `f`, for the pivotal structure of `g`, is the quantum
trace `Tr (g ∘ f)`. -/
theorem rightTrace_eq (hg : IsPivotalElem k g) {M : FDRep k A} (f : M ⟶ M) :
    @PivotalCategoryB.rightTrace _ _ _ _ (pivotalCategory hg) M f =
      Hopf.quantumTraceB M.ρ g f.1 • 𝟙 (𝟙_ (FDRep k A)) :=
  quantumTrace_val (f ≫ (pivotalIso hg M).hom) (M.ρ g ∘ₗ f.1) rfl

/-- The left trace of an endomorphism `f`, for the pivotal structure of `g`, is the quantum
trace at the inverse of `g`, `Tr (S g ∘ f)`. -/
theorem leftTrace_eq (hg : IsPivotalElem k g) {M : FDRep k A} (f : M ⟶ M) :
    @PivotalCategoryB.leftTrace _ _ _ _ (pivotalCategory hg) M f =
      Hopf.quantumTraceB M.ρ (antipode k g) f.1 • 𝟙 (𝟙_ (FDRep k A)) := by
  refine (coevaluation_whiskerLeft_evaluation_val ((pivotalIso hg M).inv ≫ f)).trans ?_
  rw [comp_val, LinearMap.comp_assoc, pivotalIso_inv_val_comp_eval, Hopf.quantumTraceB,
    LinearMap.trace_comp_comm']

/-- The pivotal structure of `g` is spherical exactly when the quantum traces at `g` and at its
inverse agree on the endomorphisms of every finite-dimensional representation. -/
theorem isSpherical_iff (hg : IsPivotalElem k g) :
    @IsSpherical (FDRep k A) _ _ _ (pivotalCategory hg) ↔
      ∀ (M : FDRep k A) (f : M ⟶ M),
        Hopf.quantumTraceB M.ρ g f.1 = Hopf.quantumTraceB M.ρ (antipode k g) f.1 := by
  constructor
  · intro h M f
    have h1 := (@IsSpherical.leftTrace_eq_rightTrace _ _ _ _ (pivotalCategory hg) h M f)
    rw [leftTrace_eq, rightTrace_eq] at h1
    exact (TensorCat.smul_id_injective k id_unit_ne_zero h1).symm
  · intro h
    refine @IsSpherical.mk _ _ _ _ (pivotalCategory hg) fun {M} f => ?_
    rw [leftTrace_eq, rightTrace_eq, h M f]

/-- The pivotal structure of a spherical element, in the sense of Barrett and Westbury, is
spherical. -/
theorem isSpherical_of_isSphericalElem (hg : IsSphericalElem k g) :
    @IsSpherical (FDRep k A) _ _ _ (pivotalCategory hg.toIsPivotalElem) :=
  (isSpherical_iff _).2 fun M f => hg.quantumTrace_eq' M.ρ f.1 f.2

/-- When the antipode is an involution, the pivotal structure of `1` is spherical. -/
theorem isSpherical_of_isInvolutory (h : ∀ x : A, antipode k (antipode k x) = x) :
    @IsSpherical (FDRep k A) _ _ _ (pivotalCategory (isPivotalElem_one_iff.2 h)) :=
  (isSpherical_iff _).2 fun M f => by rw [antipode_one]

/-- For the pivotal structure of `1` on the representations of an involutory Hopf algebra, the
scalar trace of an endomorphism is the trace of its linear map. -/
theorem scalarTrace_one (h : ∀ x : A, antipode k (antipode k x) = x) {M : FDRep k A}
    (f : M ⟶ M) :
    @PivotalCategoryB.scalarTrace _ _ _ _ k _ _ _ (pivotalCategory (isPivotalElem_one_iff.2 h))
      M f = LinearMap.trace k M.V f.1 := by
  rw [PivotalCategoryB.scalarTrace, leftTrace_eq, TensorCat.endScalar_smul_id k id_unit_ne_zero,
    antipode_one, Hopf.quantumTrace_one_left]

/-- For the pivotal structure of `1` on the representations of an involutory Hopf algebra, the
dimension of a representation is the dimension of its underlying vector space, as an element of
the ground field. -/
theorem scalarDim_one (h : ∀ x : A, antipode k (antipode k x) = x) (M : FDRep k A) :
    @PivotalCategoryB.scalarDim _ _ _ _ k _ _ _ (pivotalCategory (isPivotalElem_one_iff.2 h)) M =
      (Module.finrank k M.V : k) := by
  have h1 := scalarTrace_one h (𝟙 M)
  rw [id_val] at h1
  exact h1.trans (LinearMap.trace_id k M.V)

end FDRep

end Hopf
