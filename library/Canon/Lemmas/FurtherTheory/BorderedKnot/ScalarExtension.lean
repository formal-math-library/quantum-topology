/-
Type DA bimodules onto the line without points, over polynomials.
-/
import Canon.Lemmas.FurtherTheory.BorderedKnot.EmptyLine

/-!
# Extension of scalars to polynomials

A type DA bimodule onto the line without points that has no operations of several inputs is a
differential module over the field with two elements.  We extend it to the polynomials in `v`, with
the same basis and constant coefficients.

## Main definitions

* `FurtherTheory.ScalarExtension.diff`, `FurtherTheory.ScalarExtension.act`: the differential and
  the action.

## Main results

* `FurtherTheory.ScalarExtension.act_assoc`, `FurtherTheory.ScalarExtension.act_leibniz`: the laws
  of a module.
-/

namespace FurtherTheory.ScalarExtension

open BorderedKnot SliceAlgebra Polynomial

variable {m k : ℕ} {S : Finset ℕ}

/-! ### Scalars -/

/-- An element of the algebra of the line without points, as a scalar. -/
noncomputable def scalar : SliceAlgebra 0 0 ∅ →ₗ[SliceField] SliceField :=
  extend fun _ => 1

theorem scalar_smul_one (c : SliceField) : scalar (c • 1) = c := by
  rw [map_smul, EmptyLine.one_eq ⟨∅, by decide⟩, scalar, extend_basisElem, smul_eq_mul, mul_one]

theorem eq_scalar_smul (u : SliceAlgebra 0 0 ∅) : u = scalar u • 1 := by
  refine LinearMap.congr_fun (f := LinearMap.id) (g := scalar.smulRight 1)
    (ext_basisElem fun p => ?_) u
  rw [LinearMap.smulRight_apply, scalar, extend_basisElem, one_smul,
    EmptyLine.one_eq ⟨∅, by decide⟩, LinearMap.id_apply, EmptyLine.eq_idem p ⟨∅, by decide⟩]

theorem scalar_mul (u v : SliceAlgebra 0 0 ∅) : scalar (u * v) = scalar u * scalar v := by
  rw [eq_scalar_smul u, eq_scalar_smul v, EmptyLine.smul_one_mul_smul_one, scalar_smul_one,
    scalar_smul_one, scalar_smul_one]

theorem scalar_eq_zero {u : SliceAlgebra 0 0 ∅} : scalar u = 0 ↔ u = 0 :=
  ⟨fun h => by rw [eq_scalar_smul u, h, zero_smul], fun h => by rw [h, map_zero]⟩

theorem differential_eq_zero (u : SliceAlgebra 0 0 ∅) : differential u = 0 := by
  rw [eq_scalar_smul u, EmptyLine.differential_smul_one]

theorem scalar_extend (f : PureElement m k S → SliceAlgebra 0 0 ∅) (u : SliceAlgebra m k S) :
    extend (fun a => scalar (f a)) u = scalar (extend f u) := by
  refine LinearMap.congr_fun (g := scalar.comp (extend f)) (ext_basisElem fun p => ?_) u
  rw [extend_basisElem, LinearMap.comp_apply, extend_basisElem]

/-! ### Constant coefficients -/

/-- A combination of basis vectors with constant coefficients. -/
noncomputable def constants {G : Type} [Finite G] (f : G → SliceField) :
    G →₀ Polynomial (ZMod 2) :=
  Finsupp.equivFunOnFinite.symm fun y => C (f y)

theorem constants_apply {G : Type} [Finite G] (f : G → SliceField) (y : G) :
    constants f y = C (f y) := rfl

theorem sum_constants {G : Type} [Fintype G] (f : G → SliceField) (g : G → G → SliceField) :
    ((constants f).sum fun y r => r • constants (g y)) = constants fun z => ∑ y, f y * g y z := by
  ext1 z
  rw [Finsupp.sum_fintype _ _ (by simp), Finsupp.finsetSum_apply, constants_apply, map_sum]
  exact Finset.sum_congr rfl fun y _ => by
    rw [Finsupp.smul_apply, constants_apply, constants_apply, smul_eq_mul, C_mul]

theorem extend_constants {G : Type} [Finite G] (f : PureElement m k S → G → SliceField)
    (u : SliceAlgebra m k S) :
    extend (fun a => constants (f a)) u = constants fun y => extend (f · y) u := by
  induction u using induction_linear with
  | zero => ext1; simp [constants_apply]
  | add u v hu hv => rw [map_add, hu, hv]; ext1; simp [constants_apply]
  | single p r =>
    ext1 y
    rw [map_smul, extend_basisElem, constants_apply, map_smul, extend_basisElem, Finsupp.smul_apply,
      constants_apply, smul_eq_mul, C_mul, ← smul_eq_C_mul]

/-! ### The module -/

variable (X : DAOperations 0 0 ∅ m k S)

/-- The differential over the polynomials. -/
noncomputable def diff (x : X.Gen) : X.Gen →₀ Polynomial (ZMod 2) :=
  constants fun y => scalar (X.op x [] y)

/-- The action over the polynomials. -/
noncomputable def act (x : X.Gen) (a : PureElement m k S) : X.Gen →₀ Polynomial (ZMod 2) :=
  constants fun y => scalar (X.op x [a] y)

variable {X}

theorem act_idem (hX : X.IsDABimodule) (x : X.Gen) :
    act X x (PureElement.idem (X.right x)) = Finsupp.single x 1 := by
  classical
  ext1 y
  rw [act, constants_apply, Finsupp.single_apply]
  split
  · subst_vars
    rw [hX.unit_self, ← EmptyLine.one_eq, ← one_smul SliceField 1, scalar_smul_one, C_1]
  · rw [hX.unit_other x y ‹_›, map_zero, C_0]

theorem act_assoc (hX : X.IsDABimodule) (hlong : ∀ x as y, 2 ≤ as.length → X.op x as y = 0)
    (x : X.Gen) (a b : PureElement m k S) :
    ((act X x a).sum fun y r => r • act X y b) =
      extend (act X x) (basisElem a * basisElem b) := by
  unfold act
  rw [sum_constants, extend_constants]
  congr 1
  ext1 z
  have h0 : ∀ u : SliceAlgebra m k S,
      extend (fun _ : PureElement m k S => (0 : SliceAlgebra 0 0 ∅)) u = 0 :=
    fun u => LinearMap.congr_fun (g := 0) (ext_basisElem fun p => extend_basisElem _ p) u
  have h := congrArg scalar (hX.structure_eq x [a, b] z)
  simp only [DAOperations.relation_pair, hlong _ [_, _] _ le_rfl, h0, map_zero, mul_zero,
    zero_mul, Finset.sum_const_zero, add_zero, zero_add, map_add, map_sum, scalar_mul] at h
  rw [scalar_extend]
  exact (CharTwo.add_eq_zero.1 h).symm

theorem diff_diff (hX : X.IsDABimodule) (x : X.Gen) :
    ((diff X x).sum fun y r => r • diff X y) = 0 := by
  unfold diff
  rw [sum_constants]
  ext1 z
  have h := congrArg scalar (hX.structure_eq x [] z)
  simp only [DAOperations.relation_nil, differential_eq_zero, zero_add, map_sum, scalar_mul,
    map_zero] at h
  rw [constants_apply, h, C_0, Finsupp.zero_apply]

theorem act_leibniz (hX : X.IsDABimodule) (x : X.Gen) (a : PureElement m k S) :
    ((diff X x).sum fun y r => r • act X y a) +
      extend (act X x) (differential (basisElem a)) = (act X x a).sum fun y r => r • diff X y := by
  unfold act diff
  rw [sum_constants, sum_constants, extend_constants]
  ext1 z
  have h := congrArg scalar (hX.structure_eq x [a] z)
  simp only [DAOperations.relation_single, differential_eq_zero, zero_add, map_add, map_sum,
    scalar_mul, map_zero] at h
  rw [Finsupp.add_apply, constants_apply, constants_apply, constants_apply, ← C_add, scalar_extend]
  congr 1
  rw [add_left_comm, ← add_assoc] at h
  exact CharTwo.add_eq_zero.1 h

/-- A coefficient is zero only where the operation vanishes. -/
theorem constants_scalar_eq_zero {G : Type} [Finite G] {f : G → SliceAlgebra 0 0 ∅} {y : G} :
    constants (fun y => scalar (f y)) y = 0 ↔ f y = 0 := by
  rw [constants_apply, C_eq_zero, scalar_eq_zero]

/-- The coefficients are constant. -/
theorem coeff_constants_scalar {G : Type} [Finite G] {f : G → SliceAlgebra 0 0 ∅} {y : G} {n : ℕ} :
    (constants (fun y => scalar (f y)) y).coeff n ≠ 0 ↔ n = 0 ∧ f y ≠ 0 := by
  rw [constants_apply, coeff_C]
  split <;> simp [*, scalar_eq_zero]

/-- An operation that does not vanish respects both gradings. -/
theorem gradings (hX : X.IsDABimodule) {x y : X.Gen} {as : List (PureElement m k S)}
    (h : X.op x as y ≠ 0) :
    X.maslov y = X.maslov x + (as.map PureElement.maslov).sum + as.length - 1 ∧
      X.alexander y = X.alexander x + (as.map PureElement.alexander).sum := by
  have hc : coeff (X.op x as y) (PureElement.idem ⟨∅, by decide⟩) ≠ 0 := by
    intro e
    refine h (Finsupp.ext (f := (X.op x as y : PureElement 0 0 ∅ →₀ ZMod 2)) (g := 0) fun p => ?_)
    rw [EmptyLine.eq_idem p ⟨∅, by decide⟩]
    exact e
  have hM := hX.maslov_op x as y _ hc
  have hA := hX.alexander_op x as y _ hc
  rw [(PureElement.idem_gradings _).1] at hM
  rw [(PureElement.idem_gradings _).2.1] at hA
  exact ⟨by linarith, by linarith⟩

end FurtherTheory.ScalarExtension
