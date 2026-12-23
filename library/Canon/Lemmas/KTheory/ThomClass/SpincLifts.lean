/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.Opposite
import Canon.Lemmas.KTheory.Spinors.DirectSum
import Canon.Lemmas.KTheory.Spinors.Lift
import Canon.Lemmas.LinearAlgebra.CliffordAlgebra.IsometryLifts

/-!
# Modules of spinors and lifts to `Spin^c`

A group `G` acts by isometries on a Euclidean space `V` of even dimension.  Irreducible modules over
the Clifford algebra of `V`, with a grading and a compatible action of `G`, are the same as
orientations of `V` together with lifts of the action to the group `Spin^c(V)`.

## Main definitions

* `KTheory.SpinorModule.cliffordAction`: the action of the complex Clifford algebra on spinors.
* `KTheory.SpinorModule.IsOrientedBy`: the orientation that the grading of the spinors gives.
* `KTheory.SpinorModule.IsIsomorphic`: isomorphisms of modules of spinors.
* `KTheory.SpinorModule.ofSpincLift`: the spinors with the action of `G` through a lift.

## Main results

* `KTheory.SpinorModule.exists_equiv_spincLifts`: modules of spinors up to isomorphism are pairs of
  an orientation and a continuous lift to `Spin^c(V)`.
* `KTheory.SpinorModule.nonempty_iff_exists_spincLift`: there are spinors exactly if the dimension
  is even and the action lifts.
-/

noncomputable section

open CliffordAlgebra InnerProductSpace InnerProductSpace.ComplexClifford Matrix Module
open scoped TensorProduct

namespace KTheory.SpinorModule

variable {G V : Type*} [Group G] [TopologicalSpace G] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [MulAction G V] (S : SpinorModule G V fun v => ‖v‖ ^ 2)

/-- **The action of the complex Clifford algebra on spinors**: a vector, whose square is negative in
the algebra, acts by `i` times its Clifford multiplication. -/
def cliffordAction : ℂ ⊗[ℝ] CliffordAlgebra (negNormSq V) →ₐ[ℂ]
    Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m)) ℂ :=
  Algebra.TensorProduct.lift (Algebra.ofId ℂ _)
    (CliffordAlgebra.lift (negNormSq V) ⟨Complex.I • S.clifford, fun v => by
      rw [LinearMap.smul_apply, smul_mul_smul_comm, Complex.I_mul_I, S.clifford_mul_self,
        Algebra.algebraMap_eq_smul_one, smul_smul, ← Complex.coe_smul]
      congr 1
      simp [negNormSq]⟩)
    fun r x => Algebra.commutes r _

/-- The action of a vector. -/
theorem cliffordAction_vec (v : V) : S.cliffordAction (vec v) = Complex.I • S.clifford v := by
  refine (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans ?_
  rw [map_one, one_mul]
  exact CliffordAlgebra.lift_ι_apply _ _ _

/-- The grading passes the action with the grading involution. -/
theorem gradingMatrix_mul_cliffordAction (x : ℂ ⊗[ℝ] CliffordAlgebra (negNormSq V)) :
    S.gradingMatrix * S.cliffordAction x = S.cliffordAction (involution x) * S.gradingMatrix := by
  induction x using induction_vec with
  | hone => rw [map_one, map_one, map_one, mul_one, one_mul]
  | hvec v =>
    rw [involution_vec, map_neg, cliffordAction_vec, mul_smul_comm, S.gradingMatrix_clifford,
      neg_mul, smul_mul_assoc, smul_neg]
  | hadd x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]
  | hmul x y hx hy => rw [map_mul, ← mul_assoc, hx, mul_assoc, hy, map_mul, map_mul, mul_assoc]
  | hsmul z x hx => rw [map_smul, mul_smul_comm, hx, map_smul, map_smul, smul_mul_assoc]

/-- The action of the inverse of an element that acts by a unitary map. -/
theorem cliffordAction_inv {x : (ℂ ⊗[ℝ] CliffordAlgebra (negNormSq V))ˣ}
    (hx : S.cliffordAction x.val ∈ Matrix.unitaryGroup (Fin (2 ^ S.m)) ℂ) :
    S.cliffordAction x⁻¹.val = (S.cliffordAction x.val)ᴴ := by
  have h1 := mem_unitaryGroup_iff'.1 hx
  have h2 : S.cliffordAction x.val * S.cliffordAction x⁻¹.val = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  rw [← one_mul (S.cliffordAction x⁻¹.val), ← h1, mul_assoc, h2, mul_one]
  rfl

/-- Elements of `Pin^c(V)` act by unitary maps. -/
theorem cliffordAction_mem_unitaryGroup {x : (ℂ ⊗[ℝ] CliffordAlgebra (negNormSq V))ˣ}
    (hx : x ∈ pinc V) : S.cliffordAction x.val ∈ Matrix.unitaryGroup (Fin (2 ^ S.m)) ℂ := by
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
    obtain ⟨z, hz, hx⟩ | ⟨v, hv, hx⟩ := hx
    · have h : S.cliffordAction x.val = z • 1 := by
        rw [hx, show z ⊗ₜ[ℝ] (1 : CliffordAlgebra (negNormSq V)) = z • 1 by
          rw [Algebra.TensorProduct.one_def, TensorProduct.smul_tmul', smul_eq_mul, mul_one],
          map_smul, map_one]
      rw [h, conjTranspose_smul, conjTranspose_one, smul_mul_smul_comm, mul_one, Complex.star_def,
        Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
      simp
    · rw [hx, ← vec_apply, cliffordAction_vec, conjTranspose_smul, S.clifford_conjTranspose,
        smul_mul_smul_comm, S.clifford_mul_self, hv]
      simp
  | one => rw [Units.val_one, map_one]; exact one_mem _
  | mul x y _ _ hx hy => rw [Units.val_mul, map_mul]; exact mul_mem hx hy
  | inv x _ hx =>
    rw [S.cliffordAction_inv hx]
    exact Unitary.star_mem hx

/-- The complex Clifford algebra acts by all matrices, and faithfully. -/
theorem cliffordAction_bijective : Function.Bijective S.cliffordAction := by
  have := S.finiteDimensional
  have hs : Function.Surjective S.cliffordAction := by
    rw [← AlgHom.range_eq_top, eq_top_iff, ← FurtherNotions.SpinorClifford.adjoin_range_clifford S]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨v, rfl⟩
    refine ⟨(-Complex.I) • vec v, ?_⟩
    show S.cliffordAction ((-Complex.I) • vec v) = _
    rw [map_smul, cliffordAction_vec, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  have hd : finrank ℂ (ℂ ⊗[ℝ] CliffordAlgebra (negNormSq V)) =
      finrank ℂ (Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m)) ℂ) := by
    rw [finrank_baseChange, FurtherNotions.SpinorClifford.finrank_cliffordAlgebra, S.finrank_eq,
      finrank_matrix]
    simp [pow_mul', sq]
  have : FiniteDimensional ℂ (Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m)) ℂ) := inferInstance
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := S.cliffordAction.toLinearMap) hd).2 hs, hs⟩

include S in
/-- The group acts by linear isometries. -/
theorem exists_isometry (g : G) : ∃ A : V ≃ₗᵢ[ℝ] V, ∀ v, A v = g • v := by
  have h0 : ∀ v, S.clifford v = 0 → v = 0 := fun v hv => by
    by_contra hne
    have h := S.clifford_mul_self v
    rw [hv, zero_mul, eq_comm, smul_eq_zero] at h
    rcases h with h | h
    · exact (S.form_pos v hne).ne' (Complex.ofReal_eq_zero.1 h)
    · exact one_ne_zero (congrFun (congrFun h ⟨0, Nat.two_pow_pos _⟩) ⟨0, Nat.two_pow_pos _⟩)
  have hu : IsUnit (S.rep g) := ⟨Unitary.toUnits ⟨_, S.rep_mem_unitary g⟩, rfl⟩
  let A : V →ₗ[ℝ] V :=
    { toFun := fun v => g • v
      map_add' := fun v w => sub_eq_zero.1 <| h0 _ <| hu.mul_left_inj.1 <| by
        rw [map_sub, map_add, zero_mul, sub_mul, add_mul, ← S.rep_clifford, ← S.rep_clifford,
          ← S.rep_clifford, map_add, mul_add, sub_self]
      map_smul' := fun r v => sub_eq_zero.1 <| h0 _ <| hu.mul_left_inj.1 <| by
        rw [map_sub, RingHom.id_apply, zero_mul, sub_mul, ← S.rep_clifford,
          map_smul S.clifford r v, map_smul S.clifford r (g • v), smul_mul_assoc, ← S.rep_clifford,
          mul_smul_comm, sub_self] }
  have hA : ∀ v, ‖A v‖ = ‖v‖ := fun v =>
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (S.form_smul g v)
  exact ⟨⟨LinearEquiv.ofBijective A ⟨fun v w h => MulAction.injective g h,
    fun v => ⟨g⁻¹ • v, smul_inv_smul g v⟩⟩, hA⟩, fun _ => rfl⟩

/-- Only scalars commute with the vectors. -/
theorem exists_eq_smul_one {X : Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m)) ℂ}
    (hX : ∀ v : V, X * S.cliffordAction (vec v) = S.cliffordAction (vec v) * X) :
    ∃ r : ℂ, X = r • 1 :=
  FurtherNotions.SpinorClifford.exists_eq_smul_one S fun v => by
    have h := hX v
    rw [cliffordAction_vec, mul_smul_comm, smul_mul_assoc] at h
    exact smul_right_injective _ Complex.I_ne_zero h

/-- **Every element of the group acts on the spinors by an element of `Spin^c(V)`** that covers its
action on `V`. -/
theorem exists_spinc (g : G) : ∃ x : spinc V, S.cliffordAction x.1.val = S.rep g ∧
    ∀ v, adSpinc V x v = g • v := by
  have := S.finiteDimensional
  obtain ⟨A, hA⟩ := S.exists_isometry g
  obtain ⟨y, hy, hy'⟩ := exists_ad_eq A
  set r := LinearMap.det (A.toLinearEquiv : V →ₗ[ℝ] V)
  set E := S.gradingMatrix with hE
  have hg : ∀ v, S.rep g * S.cliffordAction (vec v) = S.cliffordAction (vec (A v)) * S.rep g :=
    fun v => by
      rw [cliffordAction_vec, mul_smul_comm, S.rep_clifford, cliffordAction_vec, smul_mul_assoc, hA]
  -- the group element and `y` differ by a map `X` that passes vectors with the sign `r`
  set X := S.cliffordAction y.1⁻¹.val * S.rep g with hXdef
  have hyX : S.cliffordAction y.1.val * X = S.rep g := by
    rw [hXdef, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
  have hX : ∀ v, X * S.cliffordAction (vec v) = r • (S.cliffordAction (vec v) * X) := fun v => by
    have h1 := involution_mul_vec y v
    rw [hy, hy', smul_mul_assoc] at h1
    have h2 : y.1⁻¹.val * vec (A v) = r • (vec v * y.1⁻¹.val) := by
      calc y.1⁻¹.val * vec (A v) = y.1⁻¹.val * (vec (A v) * y.1.val * y.1⁻¹.val) := by
            rw [Units.mul_inv_cancel_right]
        _ = _ := by
            rw [← h1, smul_mul_assoc, mul_smul_comm, mul_assoc y.1.val, Units.inv_mul_cancel_left]
    rw [hXdef, mul_assoc, hg, ← mul_assoc, ← map_mul, h2, AlgHom.map_smul_of_tower, map_mul,
      smul_mul_assoc, mul_assoc]
  have hXu : X ∈ Matrix.unitaryGroup (Fin (2 ^ S.m)) ℂ :=
    mul_mem (S.cliffordAction_mem_unitaryGroup (inv_mem y.2)) (S.rep_mem_unitary g)
  have hne : (1 : Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m)) ℂ) ≠ 0 := fun h =>
    one_ne_zero (congrFun (congrFun h ⟨0, Nat.two_pow_pos _⟩) ⟨0, Nat.two_pow_pos _⟩)
  have hr : r = 1 ∨ r = -1 := det_eq_one_or_eq_neg_one A
  clear_value r
  rcases hr with rfl | rfl
  · -- an isometry that keeps the orientation
    obtain ⟨z, hz⟩ := S.exists_eq_smul_one fun v => by rw [hX, one_smul]
    have hz1 : ‖z‖ = 1 := by
      have h := mem_unitaryGroup_iff.1 hXu
      rw [hz, star_eq_conjTranspose, conjTranspose_smul, conjTranspose_one, smul_mul_smul_comm,
        mul_one, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
      have h' := congrFun (congrFun h ⟨0, Nat.two_pow_pos _⟩) ⟨0, Nat.two_pow_pos _⟩
      rw [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at h'
      have h'' : ‖z‖ ^ 2 = 1 := by exact_mod_cast h'
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).1 h''
    have hz0 : z ≠ 0 := fun h => by simp [h] at hz1
    let s : (ℂ ⊗[ℝ] CliffordAlgebra (negNormSq V))ˣ :=
      ⟨z • 1, z⁻¹ • 1, by rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ hz0, one_smul],
        by rw [smul_mul_smul_comm, mul_one, inv_mul_cancel₀ hz0, one_smul]⟩
    have hs : s ∈ pinc V := Subgroup.subset_closure <| .inl ⟨z, hz1, by
      show z • (1 : ℂ ⊗[ℝ] CliffordAlgebra (negNormSq V)) = _
      rw [Algebra.TensorProduct.one_def, TensorProduct.smul_tmul', smul_eq_mul, mul_one]⟩
    have hsy : (s * y.1).val = z • y.1.val := by
      rw [Units.val_mul]
      exact smul_one_mul z _
    have hev : involution (s * y.1).val = (s * y.1).val := by rw [hsy, map_smul, hy', one_smul]
    refine ⟨⟨s * y.1, mul_mem hs y.2, Units.ext hev⟩, ?_, fun v => ?_⟩
    · show S.cliffordAction (s * y.1).val = _
      rw [hsy, map_smul, ← hyX, hz, mul_smul_comm, mul_one]
    · have h := ad_eq (x := ⟨s * y.1, mul_mem hs y.2⟩) (A := A) fun v => by
        show involution (s * y.1).val * vec v = vec (A v) * (s * y.1).val
        rw [hsy, map_smul, smul_mul_assoc, involution_mul_vec, hy, mul_smul_comm]
      rw [← hA, ← h]
      rfl
  · -- an isometry that reverses the orientation does not lift to even maps
    exfalso
    have hEE : E * E = 1 := S.gradingMatrix_mul_self
    have hEy : E * S.cliffordAction y.1.val = -(S.cliffordAction y.1.val * E) := by
      rw [hE, gradingMatrix_mul_cliffordAction, hy', neg_one_smul, map_neg, neg_mul]
    have hER : S.rep g * E = E * S.rep g := S.rep_gradingMatrix g
    have hEX : X * E = -(E * X) := by
      refine (y.1.isUnit.map S.cliffordAction).mul_left_cancel ?_
      rw [← mul_assoc, hyX, hER, ← hyX, ← mul_assoc, hEy, neg_mul, mul_neg, mul_assoc]
    obtain ⟨z, hz⟩ := S.exists_eq_smul_one (X := E * X) fun v => by
      have h := S.gradingMatrix_mul_cliffordAction (vec v)
      rw [involution_vec, map_neg, neg_mul, ← hE] at h
      rw [mul_assoc, hX, neg_one_smul, mul_neg, ← mul_assoc, h, neg_mul, neg_neg, mul_assoc]
    have h1 : X * E = z • 1 := by
      calc X * E = E * (E * X) * E := by rw [← mul_assoc E, hEE, one_mul]
        _ = z • 1 := by rw [hz, mul_smul_comm, mul_one, smul_mul_assoc, hEE]
    have h2 : z • (1 : Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m)) ℂ) = 0 := by
      rw [hEX, hz, neg_eq_iff_add_eq_zero, ← two_smul ℂ, smul_eq_zero] at h1
      exact h1.resolve_left two_ne_zero
    have h3 : X = 0 := by
      rw [← mul_one X, ← hEE, ← mul_assoc, h1, h2, zero_mul]
    have h4 := mem_unitaryGroup_iff.1 hXu
    rw [h3, zero_mul] at h4
    exact hne h4.symm

/-- **A module of spinors lifts the action of the group to `Spin^c(V)`.** -/
theorem exists_spincLift [FiniteDimensional ℝ V] : ∃ φ : G →* spinc V, Continuous φ ∧
    (∀ g v, adSpinc V (φ g) v = g • v) ∧ ∀ g, S.rep g = S.cliffordAction (φ g).1.val := by
  choose x hx hx' using S.exists_spinc
  let φ : G →* spinc V := MonoidHom.mk' x fun g h => Subtype.ext <| Units.ext <|
    S.cliffordAction_bijective.1 <| by
      rw [hx, map_mul, ← hx, ← hx, ← map_mul]
      rfl
  let e := (LinearEquiv.ofBijective S.cliffordAction.toLinearMap
    S.cliffordAction_bijective).symm.toLinearMap.restrictScalars ℝ
  have he : Continuous e := LinearMap.continuous_of_finiteDimensional e
  have hex : ∀ y, e (S.cliffordAction y) = y := fun y =>
    (LinearEquiv.ofBijective S.cliffordAction.toLinearMap
      S.cliffordAction_bijective).symm_apply_apply y
  refine ⟨φ, continuous_induced_rng.2 (Units.continuous_iff.2 ⟨?_, ?_⟩), hx', fun g => (hx g).symm⟩
  · refine (he.comp S.continuous_rep).congr fun g => ?_
    show e (S.rep g) = (x g).1.val
    rw [← hx, hex]
  · refine (he.comp S.continuous_rep.matrix_conjTranspose).congr fun g => ?_
    show e (S.rep g)ᴴ = (x g).1⁻¹.val
    rw [← hx, ← S.cliffordAction_inv (S.cliffordAction_mem_unitaryGroup (x g).2.1), hex]

variable {K : Type*} [Group K] [TopologicalSpace K] [MulAction K V]

/-- The action on spinors of a group with a homomorphism to `Spin^c(V)`. -/
def spincRep (φ : K →* spinc V) : K →* Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m)) ℂ :=
  ((S.cliffordAction : _ →* Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m)) ℂ).comp (Units.coeHom _)).comp
    ((spinc V).subtype.comp φ)

/-- **Spinors with the action of a group that is given by a lift to `Spin^c(V)`.** -/
def ofSpincLift [FiniteDimensional ℝ V] (φ : K →* spinc V) (hφ : Continuous φ)
    (h : ∀ g v, adSpinc V (φ g) v = g • v) : SpinorModule K V fun v => ‖v‖ ^ 2 :=
  { S with
    rep := S.spincRep φ
    continuous_rep := by
      have h : Continuous (S.cliffordAction.toLinearMap.restrictScalars ℝ) :=
        IsModuleTopology.continuous_of_linearMap _
      exact h.comp (Units.continuous_val.comp (continuous_subtype_val.comp hφ))
    rep_mem_unitary := fun g => by
      show S.cliffordAction (φ g).1.val ∈ _
      exact S.cliffordAction_mem_unitaryGroup (φ g).2.1
    rep_even := fun g i j hij => by
      show S.cliffordAction (φ g).1.val i j = 0
      have h1 := S.gradingMatrix_mul_cliffordAction (φ g).1.val
      rw [show involution (φ g).1.val = (φ g).1.val from congrArg Units.val (φ g).2.2] at h1
      have h2 := congrFun (congrFun h1 i) j
      rw [gradingMatrix, diagonal_mul, mul_diagonal] at h2
      cases hi : S.even i <;> cases hj : S.even j <;> simp [hi, hj] at h2 hij
      · exact neg_eq_self.1 h2
      · exact self_eq_neg.1 h2
    rep_clifford := fun g v => by
      show S.cliffordAction (φ g).1.val * S.clifford v =
        S.clifford (g • v) * S.cliffordAction (φ g).1.val
      have h1 := congrArg S.cliffordAction (involution_mul_vec ⟨(φ g).1, (φ g).2.1⟩ v)
      rw [show involution (φ g).1.val = (φ g).1.val from congrArg Units.val (φ g).2.2,
        show ad V ⟨(φ g).1, (φ g).2.1⟩ v = g • v from h g v, map_mul, map_mul, cliffordAction_vec,
        cliffordAction_vec, mul_smul_comm, smul_mul_assoc] at h1
      exact smul_right_injective _ Complex.I_ne_zero h1 }

/-- **The orientation of a module of spinors**: the grading is the complex volume element of the
orthonormal bases with this orientation. -/
def IsOrientedBy (o : Orientation ℝ V (Fin (finrank ℝ V))) : Prop :=
  ∀ b : OrthonormalBasis (Fin (finrank ℝ V)) ℝ V,
    S.gradingMatrix = S.cliffordAction (volumeElement b) ↔ b.toBasis.orientation = o

/-- The grading is the complex volume element up to a sign. -/
theorem gradingMatrix_eq_or (b : OrthonormalBasis (Fin (finrank ℝ V)) ℝ V) :
    S.gradingMatrix = S.cliffordAction (volumeElement b) ∨
      S.gradingMatrix = -S.cliffordAction (volumeElement b) := by
  have hn : Even (finrank ℝ V) := ⟨S.m, by rw [S.finrank_eq, two_mul]⟩
  set P := S.cliffordAction (volumeElement b) with hP
  have hPP : P * P = 1 := by rw [hP, ← map_mul, volumeElement_mul_self, map_one]
  have hE := S.gradingMatrix_mul_self
  obtain ⟨z, hz⟩ := S.exists_eq_smul_one (X := S.gradingMatrix * P) fun v => by
    have h1 := S.gradingMatrix_mul_cliffordAction (vec v)
    have h2 : P * S.cliffordAction (vec v) = -(S.cliffordAction (vec v) * P) := by
      rw [hP, ← map_mul, volumeElement_mul_vec_of_even b hn, map_neg, map_mul]
    rw [involution_vec, map_neg, neg_mul] at h1
    rw [mul_assoc, h2, mul_neg, ← mul_assoc, h1, neg_mul, neg_neg, mul_assoc]
  have h1 : S.gradingMatrix = z • P := by
    rw [← mul_one S.gradingMatrix, ← hPP, ← mul_assoc, hz, smul_mul_assoc, one_mul]
  have h2 : z * z = 1 := by
    have h := hE
    rw [h1, smul_mul_smul_comm, hPP] at h
    have h' := congrFun (congrFun h ⟨0, Nat.two_pow_pos _⟩) ⟨0, Nat.two_pow_pos _⟩
    rwa [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at h'
  rcases mul_self_eq_one_iff.1 h2 with rfl | rfl
  · exact .inl (by rw [h1, one_smul])
  · exact .inr (by rw [h1, neg_one_smul])

/-- Exactly one of the two signs is right. -/
theorem gradingMatrix_eq_neg_iff (b : OrthonormalBasis (Fin (finrank ℝ V)) ℝ V) :
    S.gradingMatrix = -S.cliffordAction (volumeElement b) ↔
      S.gradingMatrix ≠ S.cliffordAction (volumeElement b) := by
  refine ⟨fun h h' => ?_, (S.gradingMatrix_eq_or b).resolve_left⟩
  have h1 : (2 : ℂ) • S.gradingMatrix = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h]
    rw [h', neg_add_cancel]
  have h2 := S.gradingMatrix_mul_self
  rw [(smul_eq_zero.1 h1).resolve_left two_ne_zero, zero_mul] at h2
  exact zero_ne_one (congrFun (congrFun h2 ⟨0, Nat.two_pow_pos _⟩) ⟨0, Nat.two_pow_pos _⟩)

/-- The grading is the complex volume element of all orthonormal bases with one orientation. -/
theorem gradingMatrix_eq_iff (b b' : OrthonormalBasis (Fin (finrank ℝ V)) ℝ V) :
    S.gradingMatrix = S.cliffordAction (volumeElement b') ↔
      (S.gradingMatrix = S.cliffordAction (volumeElement b) ↔
        b'.toBasis.orientation = b.toBasis.orientation) := by
  have hn : Even (finrank ℝ V) := ⟨S.m, by rw [S.finrank_eq, two_mul]⟩
  by_cases h : b'.toBasis.orientation = b.toBasis.orientation
  · rw [(volumeElement_eq_iff hn b b').2 h, iff_true_right h]
  · have h1 : volumeElement b' = -volumeElement b := by
      rw [volumeElement_eq_det_smul hn b b',
        b.det_to_matrix_orthonormalBasis_of_opposite_orientation b' fun h' => h h'.symm,
        neg_one_smul]
    rw [h1, map_neg, iff_false_right h, gradingMatrix_eq_neg_iff]

/-- **A module of spinors has exactly one orientation.** -/
theorem existsUnique_isOrientedBy : ∃! o, S.IsOrientedBy o := by
  have := S.finiteDimensional
  let b := stdOrthonormalBasis ℝ V
  have key : ∀ o, o ≠ b.toBasis.orientation ↔ o = -b.toBasis.orientation :=
    fun o => b.toBasis.orientation_ne_iff_eq_neg o
  refine existsUnique_of_exists_of_unique ?_ fun o o' ho ho' => ?_
  · by_cases h : S.gradingMatrix = S.cliffordAction (volumeElement b)
    · exact ⟨b.toBasis.orientation, fun b' => by rw [S.gradingMatrix_eq_iff b, iff_true_left h]⟩
    · exact ⟨-b.toBasis.orientation, fun b' => by
        rw [S.gradingMatrix_eq_iff b, iff_false_left h, ← key]⟩
  · have h : b.toBasis.orientation = o ↔ b.toBasis.orientation = o' := (ho b).symm.trans (ho' b)
    by_cases h' : o = b.toBasis.orientation
    · rw [h', h.1 h'.symm]
    · rw [(key o).1 h', (key o').1 fun h'' => h' (h.2 h''.symm).symm]

/-- The opposite spinors have the opposite orientation. -/
theorem IsOrientedBy.opposite {S : SpinorModule G V fun v => ‖v‖ ^ 2}
    {o : Orientation ℝ V (Fin (finrank ℝ V))} (h : S.IsOrientedBy o) :
    S.opposite.IsOrientedBy (-o) := fun b => by
  have hn : Even (finrank ℝ V) := ⟨S.m, by rw [S.finrank_eq, two_mul]⟩
  have h1 : ∀ x, S.opposite.cliffordAction x = S.cliffordAction (involution x) := fun x => by
    induction x using induction_vec with
    | hone => rw [map_one, map_one, map_one]
    | hvec v =>
      rw [cliffordAction_vec, involution_vec, map_neg, cliffordAction_vec]
      exact smul_neg _ _
    | hadd x y hx hy => rw [map_add, hx, hy, map_add, map_add]
    | hmul x y hx hy => rw [map_mul, hx, hy, map_mul, map_mul]
    | hsmul z x hx => rw [map_smul, hx, map_smul, map_smul]
  have h2 : involution (volumeElement b) = volumeElement b := by
    have h := volumeElement_mul_of_even b hn (volumeElement b)
    rw [volumeElement_mul_self] at h
    rw [← mul_one (involution _), ← volumeElement_mul_self b, ← mul_assoc, ← h, one_mul]
  have h3 : (S.opposite.gradingMatrix : Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m)) ℂ) =
      -S.gradingMatrix :=
    (congrArg diagonal (funext fun i => show (if !S.even i then (1 : ℂ) else -1) =
      -(if S.even i then 1 else -1) by cases S.even i <;> simp)).trans (diagonal_neg _).symm
  have h4 : ∀ x y : Orientation ℝ V (Fin (finrank ℝ V)), x = -y → y = -x := fun x y h => by
    rw [h]
    exact (neg_neg y).symm
  rw [h1, h2, h3, neg_eq_iff_eq_neg, gradingMatrix_eq_neg_iff, Ne, h b, eq_comm]
  exact (b.toBasis.orientation_ne_iff_eq_neg o).trans ⟨h4 _ _, h4 _ _⟩

/-- An **isomorphism of modules of spinors** is a unitary map that respects the grading, Clifford
multiplication and the action of the group. -/
def IsIsomorphic (S S' : SpinorModule G V fun v => ‖v‖ ^ 2) : Prop :=
  ∃ U : Matrix (Fin (2 ^ S'.m)) (Fin (2 ^ S.m)) ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
    S'.gradingMatrix * U = U * S.gradingMatrix ∧ (∀ v, S'.clifford v * U = U * S.clifford v) ∧
      ∀ g, S'.rep g * U = U * S.rep g

/-- A unitary map that respects Clifford multiplication respects the whole Clifford algebra. -/
theorem cliffordAction_mul_eq {S S' : SpinorModule G V fun v => ‖v‖ ^ 2}
    {U : Matrix (Fin (2 ^ S'.m)) (Fin (2 ^ S.m)) ℂ}
    (hU : ∀ v, S'.clifford v * U = U * S.clifford v)
    (x : ℂ ⊗[ℝ] CliffordAlgebra (negNormSq V)) :
    S'.cliffordAction x * U = U * S.cliffordAction x := by
  induction x using induction_vec with
  | hone => rw [map_one, map_one, Matrix.one_mul, Matrix.mul_one]
  | hvec v => rw [cliffordAction_vec, cliffordAction_vec, Matrix.smul_mul, hU, Matrix.mul_smul]
  | hadd x y hx hy => rw [map_add, map_add, Matrix.add_mul, hx, hy, Matrix.mul_add]
  | hmul x y hx hy =>
    rw [map_mul, map_mul, Matrix.mul_assoc, hy, ← Matrix.mul_assoc, hx, Matrix.mul_assoc]
  | hsmul z x hx => rw [map_smul, map_smul, Matrix.smul_mul, hx, Matrix.mul_smul]

/-- Spinors with the same orientation and the same lift are isomorphic. -/
theorem isIsomorphic_of_lift {S S' : SpinorModule G V fun v => ‖v‖ ^ 2}
    {o : Orientation ℝ V (Fin (finrank ℝ V))} (ho : S.IsOrientedBy o) (ho' : S'.IsOrientedBy o)
    {φ : G → ℂ ⊗[ℝ] CliffordAlgebra (negNormSq V)} (h : ∀ g, S.rep g = S.cliffordAction (φ g))
    (h' : ∀ g, S'.rep g = S'.cliffordAction (φ g)) : S.IsIsomorphic S' := by
  have := S.finiteDimensional
  obtain ⟨U, -, -, hU, hU', -, hc, -, -⟩ := FurtherNotions.exists_unitary_of_spinorModules S S'
  refine ⟨U, hU, hU', ?_, hc, fun g => by rw [h, h', cliffordAction_mul_eq hc]⟩
  let b := stdOrthonormalBasis ℝ V
  by_cases hb : b.toBasis.orientation = o
  · rw [(ho b).2 hb, (ho' b).2 hb, cliffordAction_mul_eq hc]
  · rw [(S.gradingMatrix_eq_neg_iff b).2 fun h => hb ((ho b).1 h),
      (S'.gradingMatrix_eq_neg_iff b).2 fun h => hb ((ho' b).1 h), Matrix.neg_mul,
      cliffordAction_mul_eq hc, Matrix.mul_neg]

/-- Isomorphic spinors have the same orientation. -/
theorem IsIsomorphic.isOrientedBy {S S' : SpinorModule G V fun v => ‖v‖ ^ 2}
    (h : S.IsIsomorphic S') {o : Orientation ℝ V (Fin (finrank ℝ V))} (ho : S.IsOrientedBy o) :
    S'.IsOrientedBy o := fun b => by
  obtain ⟨U, hU, hU', hg, hc, -⟩ := h
  rw [← ho b]
  constructor
  · intro h
    rw [← Matrix.one_mul S.gradingMatrix, ← hU, Matrix.mul_assoc, ← hg, h, cliffordAction_mul_eq hc,
      ← Matrix.mul_assoc, hU, Matrix.one_mul]
  · intro h
    rw [← Matrix.mul_one S'.gradingMatrix, ← hU', ← Matrix.mul_assoc, hg, h,
      ← cliffordAction_mul_eq hc, Matrix.mul_assoc, hU', Matrix.mul_one]

/-- Isomorphic spinors have the same lift. -/
theorem IsIsomorphic.rep_eq {S S' : SpinorModule G V fun v => ‖v‖ ^ 2} (h : S.IsIsomorphic S')
    {φ : G → ℂ ⊗[ℝ] CliffordAlgebra (negNormSq V)} (hφ : ∀ g, S.rep g = S.cliffordAction (φ g))
    (g : G) : S'.rep g = S'.cliffordAction (φ g) := by
  obtain ⟨U, hU, hU', -, hc, hr⟩ := h
  rw [← Matrix.mul_one (S'.rep g), ← hU', ← Matrix.mul_assoc, hr, hφ, ← cliffordAction_mul_eq hc,
    Matrix.mul_assoc, hU', Matrix.mul_one]

/-- Every lift to `Spin^c(V)` comes from spinors with a given orientation. -/
theorem exists_of_spincLift [FiniteDimensional ℝ V] (hV : Even (finrank ℝ V))
    (o : Orientation ℝ V (Fin (finrank ℝ V))) {φ : G →* spinc V} (hφ : Continuous φ)
    (h : ∀ g v, adSpinc V (φ g) v = g • v) : ∃ S : SpinorModule G V fun v => ‖v‖ ^ 2,
      S.IsOrientedBy o ∧ ∀ g, S.rep g = S.cliffordAction (φ g).1.val := by
  obtain ⟨m, hm⟩ := hV
  let b := (stdOrthonormalBasis ℝ V).reindex (finCongr (hm.trans (two_mul m).symm))
  let e : V ≃ₗ[ℝ] (Fin (2 * m) → ℝ) :=
    b.repr.toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ (Fin (2 * m) → ℝ))
  have he : ∀ v, ‖v‖ ^ 2 = e v ⬝ᵥ e v := fun v => by
    rw [← b.repr.norm_map v, EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => sq _
  let S : SpinorModule (⊥ : Subgroup G) V fun v => ‖v‖ ^ 2 :=
    Spinors.coveringSpinors e he 1 continuous_const (fun _ => one_mem _)
      (fun _ => Commute.one_left _) fun g v => by
        obtain rfl : g = 1 := Subsingleton.elim _ _
        rw [one_smul, MonoidHom.one_apply, one_mul, mul_one]
  obtain ⟨o', ho', -⟩ := S.existsUnique_isOrientedBy
  rcases o.eq_or_eq_neg o' (Fintype.card_fin _) with rfl | rfl
  · exact ⟨S.ofSpincLift φ hφ h, ho', fun g => rfl⟩
  · exact ⟨S.opposite.ofSpincLift φ hφ h, ho'.opposite, fun g => rfl⟩

/-- **Modules of spinors are lifts to `Spin^c`.**  For a group `G` that acts on a Euclidean space
`V` of even dimension, the modules of spinors up to isomorphism correspond to the pairs of an
orientation of `V` and a continuous homomorphism from `G` to `Spin^c(V)` that covers the action. -/
theorem exists_equiv_spincLifts [FiniteDimensional ℝ V] (hV : Even (finrank ℝ V)) :
    ∃ Φ : Quot (fun S S' : SpinorModule G V fun v => ‖v‖ ^ 2 => IsIsomorphic S S') ≃
        Orientation ℝ V (Fin (finrank ℝ V)) ×
          {φ : G →* spinc V // Continuous φ ∧ ∀ g v, adSpinc V (φ g) v = g • v},
      ∀ S o φ, Φ (Quot.mk _ S) = (o, φ) ↔
        S.IsOrientedBy o ∧ ∀ g, S.rep g = S.cliffordAction (φ.1 g).1.val := by
  choose o ho ho' using fun S : SpinorModule G V fun v => ‖v‖ ^ 2 => S.existsUnique_isOrientedBy
  choose φ hφ hφ' h using fun S : SpinorModule G V fun v => ‖v‖ ^ 2 => S.exists_spincLift
  have huniq : ∀ (S : SpinorModule G V fun v => ‖v‖ ^ 2) (ψ : G →* spinc V),
      (∀ g, S.rep g = S.cliffordAction (ψ g).1.val) → ψ = φ S := fun S ψ hψ =>
    MonoidHom.ext fun g => Subtype.ext <| Units.ext <| S.cliffordAction_bijective.1 <|
      (hψ g).symm.trans (h S g)
  let f : (SpinorModule G V fun v => ‖v‖ ^ 2) → Orientation ℝ V (Fin (finrank ℝ V)) ×
      {φ : G →* spinc V // Continuous φ ∧ ∀ g v, adSpinc V (φ g) v = g • v} :=
    fun S => (o S, ⟨φ S, hφ S, hφ' S⟩)
  have hf : ∀ S o φ, f S = (o, φ) ↔
      S.IsOrientedBy o ∧ ∀ g, S.rep g = S.cliffordAction (φ.1 g).1.val := fun S o₁ φ₁ => by
    refine ⟨fun h' => ?_, fun h' => Prod.ext (ho' S _ h'.1).symm <|
      Subtype.ext (huniq S _ h'.2).symm⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h'
    exact ⟨ho S, h S⟩
  refine ⟨Equiv.ofBijective (Quot.lift f fun S S' hS => ((hf S' _ _).2 ⟨hS.isOrientedBy (ho S),
    hS.rep_eq (h S)⟩).symm) ⟨?_, fun p => ?_⟩, hf⟩
  · rintro ⟨S⟩ ⟨S'⟩ h'
    obtain ⟨h1, h2⟩ := (hf S _ _).1 h'
    exact Quot.sound (isIsomorphic_of_lift h1 (ho S') h2 (h S'))
  · obtain ⟨S, hS, hS'⟩ := exists_of_spincLift hV p.1 p.2.2.1 p.2.2.2
    exact ⟨Quot.mk _ S, (hf S _ _).2 ⟨hS, hS'⟩⟩

/-- **A representation has spinors exactly if it lifts to `Spin^c`.** -/
theorem nonempty_iff_exists_spincLift [FiniteDimensional ℝ V] :
    Nonempty (SpinorModule G V fun v => ‖v‖ ^ 2) ↔ Even (finrank ℝ V) ∧
      ∃ φ : G →* spinc V, Continuous φ ∧ ∀ g v, adSpinc V (φ g) v = g • v := by
  refine ⟨fun ⟨S⟩ => ⟨⟨S.m, by rw [S.finrank_eq, two_mul]⟩, ?_⟩, fun ⟨hV, φ, hφ, h⟩ => ?_⟩
  · obtain ⟨φ, hφ, h, -⟩ := S.exists_spincLift
    exact ⟨φ, hφ, h⟩
  · obtain ⟨S, -⟩ := exists_of_spincLift hV (stdOrthonormalBasis ℝ V).toBasis.orientation hφ h
    exact ⟨S⟩

end KTheory.SpinorModule
