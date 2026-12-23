/-
Root vectors and `sl₂` triples of a split reductive Lie algebra with a diagonalisable torus.
-/
import Mathlib.Algebra.Lie.Weights.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Trace
import Canon.Lie.RootLength
import Canon.Lemmas.Lie.SplitReductive.Sl2Weights

/-!
# Split reductive data

A split reductive datum is a Lie algebra with an abelian subalgebra `H` that is its own
centraliser and acts diagonalisably, an invariant symmetric nondegenerate form and a faithful
representation in which `H` is diagonalisable; this is what the Lie algebra of a reductive group
provides.  The root vectors of opposite roots pair nondegenerately, no root is isotropic, and
every root vector extends to an `sl₂` triple with integral weights.

## Main results

* `Lie.SplitReductive.IsDatum.apply_self_ne_zero`: no root is isotropic.
* `Lie.SplitReductive.IsDatum.isSl2Triple`: the triple of a root vector.
* `Lie.SplitReductive.IsDatum.dualForm_eq`: the form on the dual, by the representing elements.
-/

attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

namespace Lie.SplitReductive

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The vectors on which a subalgebra acts through a linear form. -/
def rootVectors (H : LieSubalgebra ℂ g) (χ : Module.Dual ℂ H) : Submodule ℂ g :=
  ⨅ h : H, Module.End.eigenspace (LieAlgebra.ad ℂ g (h : g)) (χ h)

/-- A vector has weight `χ` when every element of the subalgebra scales it by `χ`. -/
theorem mem_rootVectors {H : LieSubalgebra ℂ g} {χ : Module.Dual ℂ H} {x : g} :
    x ∈ rootVectors H χ ↔ ∀ h : H, ⁅(h : g), x⁆ = χ h • x := by
  simp [rootVectors, Submodule.mem_iInf]

/-- The bracket adds weights. -/
theorem lie_mem_rootVectors {H : LieSubalgebra ℂ g} {χ ψ : Module.Dual ℂ H} {x y : g}
    (hx : x ∈ rootVectors H χ) (hy : y ∈ rootVectors H ψ) :
    ⁅x, y⁆ ∈ rootVectors H (χ + ψ) := by
  rw [mem_rootVectors] at hx hy ⊢
  intro h
  rw [leibniz_lie, hx, hy, smul_lie, lie_smul, LinearMap.add_apply, add_smul]

/-- A split reductive datum. -/
structure IsDatum (H : LieSubalgebra ℂ g) (κ : LinearMap.BilinForm ℂ g)
    (ρ : g →ₗ⁅ℂ⁆ Module.End ℂ V) : Prop where
  /-- The subalgebra is abelian. -/
  abelian : ∀ h h' : H, ⁅(h : g), (h' : g)⁆ = 0
  /-- The subalgebra is its own centraliser. -/
  centraliser : ∀ x : g, (∀ h : H, ⁅(h : g), x⁆ = 0) → x ∈ H
  /-- The subalgebra acts diagonalisably. -/
  span : ⨆ χ, rootVectors H χ = ⊤
  /-- The form is symmetric. -/
  symm : ∀ x y, κ x y = κ y x
  /-- The form is invariant. -/
  invariant : ∀ x y z, κ ⁅x, y⁆ z = κ x ⁅y, z⁆
  /-- The form is nondegenerate. -/
  nondegenerate : ∀ x, (∀ y, κ x y = 0) → x = 0
  /-- The representation is faithful. -/
  injective : Function.Injective ρ
  /-- The subalgebra is diagonalisable in the representation. -/
  diagonalisable : ∀ h : H, ⨆ μ, Module.End.eigenspace (ρ (h : g)) μ = ⊤

variable {H : LieSubalgebra ℂ g} {κ : LinearMap.BilinForm ℂ g} {ρ : g →ₗ⁅ℂ⁆ Module.End ℂ V}

/-- A diagonalisable commutator that commutes with both factors is zero. -/
theorem eq_zero_of_commute_commutator [Module.Finite ℂ V] {X Y : Module.End ℂ V}
    (hd : ⨆ μ, Module.End.eigenspace (X * Y - Y * X) μ = ⊤) (hX : Commute (X * Y - Y * X) X)
    (hY : Commute (X * Y - Y * X) Y) : X * Y - Y * X = 0 := by
  set t := X * Y - Y * X with ht
  refine LinearMap.ext fun v => ?_
  have hv : v ∈ ⨆ μ, Module.End.eigenspace t μ := by rw [hd]; trivial
  induction hv using Submodule.iSup_induction' with
  | mem μ w hw =>
    rw [Module.End.mem_eigenspace_iff.1 hw, LinearMap.zero_apply]
    by_cases hw0 : w = 0
    · rw [hw0, smul_zero]
    have hXE : ∀ u ∈ Module.End.eigenspace t μ, X u ∈ Module.End.eigenspace t μ :=
      Module.End.mapsTo_genEigenspace_of_comm hX μ 1
    have hYE : ∀ u ∈ Module.End.eigenspace t μ, Y u ∈ Module.End.eigenspace t μ :=
      Module.End.mapsTo_genEigenspace_of_comm hY μ 1
    have h0 : LinearMap.trace ℂ _ (X.restrict hXE * Y.restrict hYE -
        Y.restrict hYE * X.restrict hXE) = 0 := by
      rw [map_sub, LinearMap.trace_mul_comm, sub_self]
    have e : X.restrict hXE * Y.restrict hYE - Y.restrict hYE * X.restrict hXE =
        μ • (1 : Module.End ℂ (Module.End.eigenspace t μ)) := by
      refine LinearMap.ext fun u => Subtype.ext ?_
      exact Module.End.mem_eigenspace_iff.1 u.2
    rw [e, map_smul, LinearMap.trace_one, smul_eq_mul, mul_eq_zero] at h0
    have hfin : 0 < Module.finrank ℂ (Module.End.eigenspace t μ) :=
      Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨w, hw⟩, fun h => hw0 (congrArg Subtype.val h)⟩
    rw [h0.resolve_right (Nat.cast_ne_zero.2 hfin.ne'), zero_smul]
  | zero => simp
  | add a b _ _ ha hb => simp [map_add, ha, hb]

namespace IsDatum

section Basic

variable (S : IsDatum H κ ρ)
include S

/-- The subalgebra has weight zero. -/
theorem coe_mem_rootVectors_zero (h : H) : (h : g) ∈ rootVectors H 0 :=
  mem_rootVectors.2 fun h' => by rw [S.abelian, LinearMap.zero_apply, zero_smul]

/-- The vectors of weight zero lie in the subalgebra. -/
theorem mem_of_mem_rootVectors_zero {x : g} (hx : x ∈ rootVectors H 0) : x ∈ H :=
  S.centraliser x fun h => by
    rw [mem_rootVectors.1 hx h, LinearMap.zero_apply, zero_smul]

/-- Vectors of weights that do not cancel are orthogonal. -/
theorem apply_eq_zero_of_add_ne_zero {χ ψ : Module.Dual ℂ H} (hne : χ + ψ ≠ 0) {x y : g}
    (hx : x ∈ rootVectors H χ) (hy : y ∈ rootVectors H ψ) : κ x y = 0 := by
  obtain ⟨h, hh⟩ := DFunLike.ne_iff.1 hne
  have e := S.invariant x (h : g) y
  rw [← lie_skew x (h : g), mem_rootVectors.1 hx, mem_rootVectors.1 hy, map_neg, map_smul,
    LinearMap.neg_apply, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul] at e
  have e' : (χ h + ψ h) * κ x y = 0 := by linear_combination -e
  exact (mul_eq_zero.1 e').resolve_left hh

/-- Opposite weights pair nondegenerately. -/
theorem exists_apply_ne_zero {χ : Module.Dual ℂ H} {x : g} (hx : x ∈ rootVectors H χ)
    (hx0 : x ≠ 0) : ∃ y ∈ rootVectors H (-χ), κ x y ≠ 0 := by
  by_contra! hall
  refine hx0 (S.nondegenerate x fun y => ?_)
  have hy : y ∈ ⨆ ψ, rootVectors H ψ := by rw [S.span]; trivial
  induction hy using Submodule.iSup_induction' with
  | mem ψ z hz =>
    rcases eq_or_ne (χ + ψ) 0 with e | e
    · exact hall z (by rwa [neg_eq_of_add_eq_zero_right e])
    · exact S.apply_eq_zero_of_add_ne_zero e hx hz
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]

/-- The form identifies the subalgebra with its dual. -/
theorem bijective_restrict [Module.Finite ℂ g] :
    Function.Bijective (κ.compl₁₂ (H.incl : H →ₗ[ℂ] g) (H.incl : H →ₗ[ℂ] g)) := by
  have : FiniteDimensional ℂ H := inferInstanceAs (Module.Finite ℂ H.toSubmodule)
  have hinj : Function.Injective (κ.compl₁₂ (H.incl : H →ₗ[ℂ] g) (H.incl : H →ₗ[ℂ] g)) := by
    refine (injective_iff_map_eq_zero _).2 fun h hh => ?_
    by_contra h0
    obtain ⟨y, hy, hne⟩ := S.exists_apply_ne_zero (S.coe_mem_rootVectors_zero h)
      fun e => h0 (Subtype.ext e)
    rw [neg_zero] at hy
    exact hne (LinearMap.congr_fun hh ⟨y, S.mem_of_mem_rootVectors_zero hy⟩)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).1 hinj⟩

end Basic

variable [Module.Finite ℂ g] (S : IsDatum H κ ρ)

/-- The element that represents a linear form through the form. -/
def dualVec (χ : Module.Dual ℂ H) : H :=
  (LinearEquiv.ofBijective _ S.bijective_restrict).symm χ

include S

/-- The defining property of the representing element. -/
theorem apply_dualVec (χ : Module.Dual ℂ H) (h : H) : κ (S.dualVec χ : g) (h : g) = χ h :=
  LinearMap.congr_fun ((LinearEquiv.ofBijective _ S.bijective_restrict).apply_symm_apply χ) h

/-- The form induced on the dual, through the representing elements. -/
theorem dualForm_eq (χ ψ : Module.Dual ℂ H) : H.dualForm κ χ ψ = χ (S.dualVec ψ) := by
  rw [← S.apply_dualVec χ]
  unfold LieSubalgebra.dualForm LinearMap.BilinForm.dualForm
  rw [dif_pos S.bijective_restrict]
  rfl

/-- The form on the dual is symmetric. -/
theorem dualForm_comm (χ ψ : Module.Dual ℂ H) : H.dualForm κ χ ψ = H.dualForm κ ψ χ := by
  rw [S.dualForm_eq, S.dualForm_eq, ← S.apply_dualVec χ, ← S.apply_dualVec ψ, S.symm]

/-- Root vectors of opposite weights bracket to a multiple of the representing element. -/
theorem lie_eq {χ : Module.Dual ℂ H} {x y : g} (hx : x ∈ rootVectors H χ)
    (hy : y ∈ rootVectors H (-χ)) : ⁅x, y⁆ = κ x y • (S.dualVec χ : g) := by
  have hmem : ⁅x, y⁆ ∈ rootVectors H 0 := by simpa using lie_mem_rootVectors hx hy
  have e : (⟨⁅x, y⁆, S.mem_of_mem_rootVectors_zero hmem⟩ : H) = κ x y • S.dualVec χ := by
    refine S.bijective_restrict.1 (LinearMap.ext fun h => ?_)
    change κ ⁅x, y⁆ (h : g) = κ (κ x y • (S.dualVec χ : g)) (h : g)
    rw [map_smul, LinearMap.smul_apply, S.apply_dualVec, S.invariant, ← lie_skew, map_neg,
      mem_rootVectors.1 hy, map_smul, LinearMap.neg_apply, smul_eq_mul, smul_eq_mul]
    ring
  exact congrArg Subtype.val e

/-- **No root is isotropic.** -/
theorem apply_self_ne_zero [Module.Finite ℂ V] {χ : Module.Dual ℂ H} (hχ : χ ≠ 0) {x : g}
    (hx : x ∈ rootVectors H χ) (hx0 : x ≠ 0) : H.dualForm κ χ χ ≠ 0 := by
  intro h0
  rw [S.dualForm_eq] at h0
  obtain ⟨y, hy, hne⟩ := S.exists_apply_ne_zero hx hx0
  set z := κ x y • S.dualVec χ with hz
  have hxy : ⁅x, y⁆ = (z : g) := S.lie_eq hx hy
  have hzχ : χ z = 0 := by rw [hz, map_smul, h0, smul_zero]
  have hzx : ⁅(z : g), x⁆ = 0 := by rw [mem_rootVectors.1 hx, hzχ, zero_smul]
  have hzy : ⁅(z : g), y⁆ = 0 := by
    rw [mem_rootVectors.1 hy, LinearMap.neg_apply, hzχ, neg_zero, zero_smul]
  have hρ : ρ (z : g) = ρ x * ρ y - ρ y * ρ x := by rw [← hxy, LieHom.map_lie, Ring.lie_def]
  have hc : ∀ w : g, ⁅(z : g), w⁆ = 0 → Commute (ρ x * ρ y - ρ y * ρ x) (ρ w) := fun w hw => by
    have := congrArg ρ hw
    rw [LieHom.map_lie, map_zero, hρ, Ring.lie_def, sub_eq_zero] at this
    exact this
  have hd := S.diagonalisable z
  rw [hρ] at hd
  have hz0 : z = 0 := Subtype.ext (S.injective (by
    rw [hρ, eq_zero_of_commute_commutator hd (hc x hzx) (hc y hzy),
      ZeroMemClass.coe_zero, map_zero]))
  rw [hz, smul_eq_zero] at hz0
  refine hχ (LinearMap.ext fun h => ?_)
  rw [← S.apply_dualVec χ, hz0.resolve_left hne]
  simp

/-- The coroot of a linear form that is not isotropic. -/
def corootVec (χ : Module.Dual ℂ H) : H :=
  (2 / H.dualForm κ χ χ) • S.dualVec χ

/-- The value of a linear form on a coroot. -/
theorem apply_corootVec (χ ψ : Module.Dual ℂ H) :
    ψ (S.corootVec χ) = 2 * H.dualForm κ ψ χ / H.dualForm κ χ χ := by
  rw [corootVec, map_smul, ← S.dualForm_eq, smul_eq_mul]
  ring

/-- A linear form has the value `2` on its coroot. -/
theorem apply_corootVec_self {χ : Module.Dual ℂ H} (h : H.dualForm κ χ χ ≠ 0) :
    χ (S.corootVec χ) = 2 := by
  rw [S.apply_corootVec, mul_div_assoc, div_self h, mul_one]

/-- The coroot brackets a root vector by the value of its weight. -/
theorem lie_corootVec (χ ψ : Module.Dual ℂ H) {x : g} (hx : x ∈ rootVectors H ψ) :
    ⁅(S.corootVec χ : g), x⁆ = ψ (S.corootVec χ) • x :=
  mem_rootVectors.1 hx _

/-- Root vectors with the right normalisation form an `sl₂` triple. -/
theorem isSl2Triple {χ : Module.Dual ℂ H} (h : H.dualForm κ χ χ ≠ 0) {x y : g}
    (hx : x ∈ rootVectors H χ) (hy : y ∈ rootVectors H (-χ))
    (hxy : κ x y = 2 / H.dualForm κ χ χ) :
    IsSl2Triple (S.corootVec χ : g) x y where
  h_ne_zero h0 := by
    have h0' : S.corootVec χ = 0 := Subtype.ext h0
    have := S.apply_corootVec_self h
    rw [h0', map_zero] at this
    exact two_ne_zero this.symm
  lie_e_f := by
    rw [S.lie_eq hx hy, hxy]
    rfl
  lie_h_e_nsmul := by
    rw [S.lie_corootVec χ χ hx, S.apply_corootVec_self h, two_smul, two_nsmul]
  lie_h_f_nsmul := by
    rw [S.lie_corootVec χ (-χ) hy, LinearMap.neg_apply, S.apply_corootVec_self h, neg_smul,
      two_smul, two_nsmul]

omit [Module.Finite ℂ g] in
/-- Every root vector has a normalised opposite. -/
theorem exists_opposite {χ : Module.Dual ℂ H} {x : g}
    (hx : x ∈ rootVectors H χ) (hx0 : x ≠ 0) :
    ∃ y ∈ rootVectors H (-χ), κ x y = 2 / H.dualForm κ χ χ := by
  obtain ⟨y, hy, hne⟩ := S.exists_apply_ne_zero hx hx0
  refine ⟨(2 / H.dualForm κ χ χ / κ x y) • y, Submodule.smul_mem _ _ hy, ?_⟩
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne]

end IsDatum

end Lie.SplitReductive
