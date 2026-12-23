/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Topology.Algebra.MulAction

/-!
# Frames of the algebra of compact operators, and projective representations

The automorphisms `T ↦ w⁻¹ T w` of the algebra of the operators of a Hilbert space `H`, for the
unitary operators `w`, are the frames of the trivial bundle of algebras of compact operators;
they are the unitary operators up to scalars.  The unitary group acts on them from the right,
simply transitively up to the scalars.  A projective unitary representation `s` of a group `G`
on `H` consists of unitary operators `s g` with `s (g h) = z (s g) (s h)` for scalars `z` of
absolute value one; the group then acts on the frames over a space `X` on which it acts.
-/

noncomputable section

namespace KTheory

variable {G X H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- An operator of an inner product space that commutes with every compact operator is a
scalar. -/
theorem exists_eq_smul_one_of_forall_mul_comm (u : H →L[ℂ] H)
    (h : ∀ T : H →L[ℂ] H, IsCompactOperator T → T * u = u * T) :
    ∃ z : ℂ, u = z • (1 : H →L[ℂ] H) := by
  by_cases hH : ∀ x : H, x = 0
  · exact ⟨0, ContinuousLinearMap.ext fun x => by rw [hH x, map_zero, map_zero]⟩
  · obtain ⟨v, hv⟩ := not_forall.1 hH
    refine ⟨inner ℂ v (u v) / inner ℂ v v, ContinuousLinearMap.ext fun x => ?_⟩
    have hc : IsCompactOperator ((innerSL ℂ v).smulRight x : H →L[ℂ] H) :=
      (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ v)).clm_comp
        ((1 : ℂ →L[ℂ] ℂ).smulRight x)
    have hT := congrArg (fun S : H →L[ℂ] H => S v) (h ((innerSL ℂ v).smulRight x) hc)
    simp only [mul_apply_eq_comp, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, map_smul] at hT
    have hvv : inner ℂ v v ≠ 0 := inner_self_ne_zero.2 hv
    simp only [smul_apply, one_apply_eq_self]
    rw [div_eq_inv_mul, mul_smul, hT, smul_smul, inv_mul_cancel₀ hvv, one_smul]

/-- The frames of the trivial bundle of algebras of compact operators: the automorphisms
`T ↦ w⁻¹ T w` of the algebra of the operators of `H`, for the unitary operators `w`; they are
the unitary operators up to scalars. -/
def Frame (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    Type _ :=
  {ψ : (H →L[ℂ] H) → (H →L[ℂ] H) //
    ∃ w : unitary (H →L[ℂ] H), ∀ T, ψ T = star (w : H →L[ℂ] H) * T * w}

variable [CompleteSpace H]

/-- The topology of the frames is that of the convergence in norm at each compact operator: on
the projective unitary group it is the quotient of the strong topology of the unitary group. -/
instance : TopologicalSpace (Frame H) :=
  TopologicalSpace.induced
    (fun (ψ : Frame H) (K : {K : H →L[ℂ] H // IsCompactOperator K}) => ψ.1 K.1)
    Pi.topologicalSpace

/-- Conjugation by unitary operators that differ by a scalar is the same. -/
theorem star_mul_mul_eq_of_eq_smul {u v : unitary (H →L[ℂ] H)} {z : ℂ}
    (h : (u : H →L[ℂ] H) = z • (v : H →L[ℂ] H)) (T : H →L[ℂ] H) :
    star (u : H →L[ℂ] H) * T * u = star (v : H →L[ℂ] H) * T * v := by
  have hu : star (u : H →L[ℂ] H) * u = 1 := Unitary.star_mul_self_of_mem u.2
  have hv : star (v : H →L[ℂ] H) * v = 1 := Unitary.star_mul_self_of_mem v.2
  have hz : (star z * z) • (1 : H →L[ℂ] H) = 1 := by
    have h2 := hu
    rw [h, star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, hv] at h2
    exact h2
  calc star (u : H →L[ℂ] H) * T * u
      = ((star z * z) • (1 : H →L[ℂ] H)) * (star (v : H →L[ℂ] H) * T * v) := by
        rw [h, star_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul,
          smul_mul_assoc, one_mul]
    _ = star (v : H →L[ℂ] H) * T * v := by rw [hz, one_mul]

namespace Frame

/-- The frame of the identity automorphism. -/
def one : Frame H :=
  ⟨fun T => T, 1, fun T => by simp only [OneMemClass.coe_one, star_one, one_mul, mul_one]⟩

/-- The right action of a unitary operator `u` on the frames: `ψ ↦ (T ↦ u⁻¹ ψ(T) u)`. -/
def act (ψ : Frame H) (u : unitary (H →L[ℂ] H)) : Frame H :=
  ⟨fun T => star (u : H →L[ℂ] H) * ψ.1 T * u, by
    obtain ⟨w, hw⟩ := ψ.2
    refine ⟨w * u, fun T => ?_⟩
    change star (u : H →L[ℂ] H) * ψ.1 T * u = _
    rw [hw]
    simp only [Submonoid.coe_mul, star_mul, mul_assoc]⟩

/-- Composition of a frame with conjugation by a unitary operator `v`:
`ψ ↦ (T ↦ ψ (v⁻¹ T v))`. -/
def conj (ψ : Frame H) (v : unitary (H →L[ℂ] H)) : Frame H :=
  ⟨fun T => ψ.1 (star (v : H →L[ℂ] H) * T * v), by
    obtain ⟨w, hw⟩ := ψ.2
    refine ⟨v * w, fun T => ?_⟩
    change ψ.1 (star (v : H →L[ℂ] H) * T * v) = _
    rw [hw]
    simp only [Submonoid.coe_mul, star_mul, mul_assoc]⟩

/-- The identity operator acts trivially on the frames. -/
theorem act_one (ψ : Frame H) : ψ.act 1 = ψ :=
  Subtype.ext (funext fun T => by
    simp only [act, OneMemClass.coe_one, star_one, one_mul, mul_one])

/-- Acting by `u` and then by `v` is acting by the product `u * v`. -/
theorem act_mul (ψ : Frame H) (u v : unitary (H →L[ℂ] H)) : (ψ.act u).act v = ψ.act (u * v) :=
  Subtype.ext (funext fun T => by
    simp only [act, Submonoid.coe_mul, star_mul, mul_assoc])

/-- The unitary group acts transitively on the frames. -/
theorem exists_act_eq (ψ ψ' : Frame H) : ∃ u, ψ.act u = ψ' := by
  obtain ⟨w, hw⟩ := ψ.2
  obtain ⟨w', hw'⟩ := ψ'.2
  refine ⟨star w * w', Subtype.ext (funext fun T => ?_)⟩
  have h : (w : H →L[ℂ] H) * star (w : H →L[ℂ] H) = 1 := Unitary.mul_star_self_of_mem w.2
  simp only [act, hw, hw', Submonoid.coe_mul, Unitary.coe_star, star_mul, star_star]
  calc star (w' : H →L[ℂ] H) * (w : H →L[ℂ] H) * (star (w : H →L[ℂ] H) * T * w) *
        (star (w : H →L[ℂ] H) * w')
      = star (w' : H →L[ℂ] H) * ((w : H →L[ℂ] H) * star (w : H →L[ℂ] H)) * T *
        ((w : H →L[ℂ] H) * star (w : H →L[ℂ] H)) * w' := by simp only [mul_assoc]
    _ = star (w' : H →L[ℂ] H) * T * w' := by rw [h, mul_one, mul_one]

/-- A frame is surjective, as a map of the algebra of operators. -/
theorem surjective (ψ : Frame H) : Function.Surjective ψ.1 := by
  obtain ⟨w, hw⟩ := ψ.2
  intro S
  refine ⟨w * S * star (w : H →L[ℂ] H), ?_⟩
  have h : star (w : H →L[ℂ] H) * w = 1 := Unitary.star_mul_self_of_mem w.2
  rw [hw]
  calc star (w : H →L[ℂ] H) * ((w : H →L[ℂ] H) * S * star (w : H →L[ℂ] H)) * w
      = star (w : H →L[ℂ] H) * w * S * (star (w : H →L[ℂ] H) * w) := by simp only [mul_assoc]
    _ = S := by rw [h, one_mul, mul_one]

/-- A unitary operator fixes a frame exactly when it is a scalar. -/
theorem act_eq_self_iff (ψ : Frame H) (u : unitary (H →L[ℂ] H)) :
    ψ.act u = ψ ↔ ∃ z : ℂ, (u : H →L[ℂ] H) = z • (1 : H →L[ℂ] H) := by
  have h₁ : (u : H →L[ℂ] H) * star (u : H →L[ℂ] H) = 1 := Unitary.mul_star_self_of_mem u.2
  have h₂ : star (u : H →L[ℂ] H) * u = 1 := Unitary.star_mul_self_of_mem u.2
  constructor
  · intro h
    refine exists_eq_smul_one_of_forall_mul_comm _ fun S _ => ?_
    obtain ⟨T, rfl⟩ := ψ.surjective S
    have hT : star (u : H →L[ℂ] H) * ψ.1 T * u = ψ.1 T := congrFun (congrArg Subtype.val h) T
    calc ψ.1 T * u = (u : H →L[ℂ] H) * star (u : H →L[ℂ] H) * ψ.1 T * u := by
          rw [h₁, one_mul]
      _ = u * (star (u : H →L[ℂ] H) * ψ.1 T * u) := by simp only [mul_assoc]
      _ = u * ψ.1 T := by rw [hT]
  · rintro ⟨z, hz⟩
    refine Subtype.ext (funext fun T => ?_)
    have hc : ψ.1 T * (u : H →L[ℂ] H) = u * ψ.1 T := by
      rw [hz, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    change star (u : H →L[ℂ] H) * ψ.1 T * u = ψ.1 T
    rw [mul_assoc, hc, ← mul_assoc, h₂, one_mul]

/-- The identity frame takes every operator to itself. -/
theorem one_apply (T : H →L[ℂ] H) : (one : Frame H).1 T = T :=
  rfl

/-- The value at `T` of the frame `ψ` moved by `u` is `u⁻¹ ψ(T) u`. -/
theorem act_apply (ψ : Frame H) (u : unitary (H →L[ℂ] H)) (T : H →L[ℂ] H) :
    (ψ.act u).1 T = star (u : H →L[ℂ] H) * ψ.1 T * u :=
  rfl

/-- The value at `T` of the frame `ψ` composed with the conjugation by `v` is `ψ (v⁻¹ T v)`. -/
theorem conj_apply (ψ : Frame H) (v : unitary (H →L[ℂ] H)) (T : H →L[ℂ] H) :
    (ψ.conj v).1 T = ψ.1 (star (v : H →L[ℂ] H) * T * v) :=
  rfl

/-- On the identity frame the two actions of a unitary operator agree. -/
theorem one_conj (v : unitary (H →L[ℂ] H)) : (one : Frame H).conj v = one.act v :=
  rfl

/-- A frame preserves the norm of operators. -/
theorem norm_apply (ψ : Frame H) (T : H →L[ℂ] H) : ‖ψ.1 T‖ = ‖T‖ := by
  obtain ⟨w, hw⟩ := ψ.2
  rw [hw, CStarRing.norm_mul_coe_unitary, ← Unitary.coe_star, CStarRing.norm_coe_unitary_mul]

/-- A frame preserves differences of operators. -/
theorem map_sub (ψ : Frame H) (T T' : H →L[ℂ] H) : ψ.1 (T - T') = ψ.1 T - ψ.1 T' := by
  obtain ⟨w, hw⟩ := ψ.2
  rw [hw, hw, hw, mul_sub, sub_mul]

/-- A frame preserves products of operators. -/
theorem map_mul (ψ : Frame H) (T T' : H →L[ℂ] H) : ψ.1 (T * T') = ψ.1 T * ψ.1 T' := by
  obtain ⟨w, hw⟩ := ψ.2
  have h : (w : H →L[ℂ] H) * star (w : H →L[ℂ] H) = 1 := Unitary.mul_star_self_of_mem w.2
  rw [hw, hw, hw]
  calc star (w : H →L[ℂ] H) * (T * T') * w
      = star (w : H →L[ℂ] H) * T * 1 * T' * w := by simp only [mul_one, mul_assoc]
    _ = star (w : H →L[ℂ] H) * T * w * (star (w : H →L[ℂ] H) * T' * w) := by
        rw [← h]
        simp only [mul_assoc]

/-- A frame takes compact operators to compact operators. -/
theorem isCompactOperator (ψ : Frame H) {T : H →L[ℂ] H} (hT : IsCompactOperator T) :
    IsCompactOperator (ψ.1 T) := by
  obtain ⟨w, hw⟩ := ψ.2
  rw [hw]
  exact (hT.clm_comp (star (w : H →L[ℂ] H))).comp_clm (w : H →L[ℂ] H)

/-- The value of the frames at a compact operator is continuous. -/
theorem continuous_apply {K : H →L[ℂ] H} (hK : IsCompactOperator K) :
    Continuous fun ψ : Frame H => ψ.1 K := by
  have h : Continuous fun (ψ : Frame H)
      (K : {K : H →L[ℂ] H // IsCompactOperator K}) => ψ.1 K.1 := continuous_induced_dom
  exact (_root_.continuous_apply (⟨K, hK⟩ : {K : H →L[ℂ] H // IsCompactOperator K})).comp h

/-- A map into the frames is continuous when its values at each compact operator are. -/
theorem continuous_iff_apply {Y : Type*} [TopologicalSpace Y] {φ : Y → Frame H} :
    Continuous φ ↔ ∀ K : H →L[ℂ] H, IsCompactOperator K → Continuous fun y => (φ y).1 K :=
  ⟨fun h _ hK => (continuous_apply hK).comp h,
    fun h => continuous_induced_rng.2 (continuous_pi fun K => h K.1 K.2)⟩

/-- The action of each unitary operator on the frames is continuous. -/
theorem continuous_act (u : unitary (H →L[ℂ] H)) : Continuous fun ψ : Frame H => ψ.act u :=
  continuous_iff_apply.2 fun _ hK =>
    (continuous_const.mul (continuous_apply hK)).mul continuous_const

/-- Composition with the conjugation by a unitary operator is continuous on the frames. -/
theorem continuous_conj (v : unitary (H →L[ℂ] H)) : Continuous fun ψ : Frame H => ψ.conj v :=
  continuous_iff_apply.2 fun _ hK =>
    continuous_apply ((hK.clm_comp (star (v : H →L[ℂ] H))).comp_clm (v : H →L[ℂ] H))

/-- The unitary operators, with the norm topology, act jointly continuously on the frames. -/
theorem continuous_act₂ : Continuous fun q : Frame H × unitary (H →L[ℂ] H) => q.1.act q.2 :=
  continuous_iff_apply.2 fun _ hK =>
    (((continuous_subtype_val.comp continuous_snd).star).mul
      ((continuous_apply hK).comp continuous_fst)).mul (continuous_subtype_val.comp continuous_snd)

/-- The value of a frame at a compact operator depends continuously on both. -/
theorem continuous_apply_comp {Y : Type*} [TopologicalSpace Y] {φ : Y → Frame H}
    {f : Y → H →L[ℂ] H} (hφ : Continuous φ) (hf : Continuous f)
    (hc : ∀ y, IsCompactOperator (f y)) :
    Continuous fun y => (φ y).1 (f y) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  have hb : Continuous fun y' => ‖f y' - f y‖ + ‖(φ y').1 (f y) - (φ y).1 (f y)‖ :=
    ((hf.sub continuous_const).norm).add
      ((((continuous_apply (hc y)).comp hφ).sub continuous_const).norm)
  have h0 := hb.tendsto y
  simp only [sub_self, norm_zero, add_zero] at h0
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun y' => ?_)
    h0)
  calc ‖(φ y').1 (f y') - (φ y).1 (f y)‖
      = ‖((φ y').1 (f y') - (φ y').1 (f y)) + ((φ y').1 (f y) - (φ y).1 (f y))‖ := by
        rw [sub_add_sub_cancel]
    _ ≤ ‖(φ y').1 (f y') - (φ y').1 (f y)‖ + ‖(φ y').1 (f y) - (φ y).1 (f y)‖ := norm_add_le _ _
    _ = ‖f y' - f y‖ + ‖(φ y').1 (f y) - (φ y).1 (f y)‖ := by
        rw [← map_sub, norm_apply]

/-- A frame takes the identity operator to itself. -/
theorem map_one (ψ : Frame H) : ψ.1 1 = 1 := by
  obtain ⟨w, hw⟩ := ψ.2
  rw [hw, mul_one, Unitary.star_mul_self_of_mem w.2]

/-- A frame composed with the conjugation by `v` is the frame moved by a conjugate of `v`. -/
theorem exists_conj_eq_act (ψ : Frame H) :
    ∃ w : unitary (H →L[ℂ] H), ∀ v : unitary (H →L[ℂ] H), ψ.conj v = ψ.act (star w * v * w) := by
  obtain ⟨w, hw⟩ := ψ.2
  refine ⟨w, fun v => Subtype.ext (funext fun T => ?_)⟩
  have h : (w : H →L[ℂ] H) * star (w : H →L[ℂ] H) = 1 := Unitary.mul_star_self_of_mem w.2
  change ψ.1 (star (v : H →L[ℂ] H) * T * v) =
    star ((star w * v * w : unitary (H →L[ℂ] H)) : H →L[ℂ] H) * ψ.1 T *
      ((star w * v * w : unitary (H →L[ℂ] H)) : H →L[ℂ] H)
  rw [hw, hw]
  simp only [Submonoid.coe_mul, Unitary.coe_star, star_mul, star_star]
  calc star (w : H →L[ℂ] H) * (star (v : H →L[ℂ] H) * T * v) * w
      = star (w : H →L[ℂ] H) * star (v : H →L[ℂ] H) * 1 * T * 1 * v * w := by
        simp only [mul_one, mul_assoc]
    _ = _ := by
        rw [← h]
        simp only [mul_assoc]

end Frame

/-- The projective unitary representations of a group `G` on a Hilbert space `H`: the families
`s` of unitary operators with `s 1` a scalar and `s (g h) = z (s g) (s h)` for a scalar `z` of
absolute value one. -/
def ProjectiveRep (G H : Type*) [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Type _ :=
  {s : G → unitary (H →L[ℂ] H) // (∃ z : ℂ, (s 1 : H →L[ℂ] H) = z • (1 : H →L[ℂ] H)) ∧
    ∀ g h, ∃ z : ℂ, ‖z‖ = 1 ∧ (s (g * h) : H →L[ℂ] H) = z • ((s g : H →L[ℂ] H) * s h)}

namespace ProjectiveRep

/-- The frames of the trivial bundle over `X` with fibre the compact operators of `H`, on which
`G` acts through the projective representation `s`. -/
def Frames (_ : ProjectiveRep G H) (X : Type*) : Type _ :=
  X × Frame H

variable (s : ProjectiveRep G H)

instance [TopologicalSpace X] : TopologicalSpace (s.Frames X) :=
  instTopologicalSpaceProd

/-- Composition with the conjugation by the operator `s 1` of a projective representation does not
change a frame. -/
theorem conj_one (ψ : Frame H) : ψ.conj (s.1 1) = ψ := by
  obtain ⟨z, hz⟩ := s.2.1
  have h₂ : star (s.1 1 : H →L[ℂ] H) * (s.1 1 : H →L[ℂ] H) = 1 :=
    Unitary.star_mul_self_of_mem (s.1 1).2
  refine Subtype.ext (funext fun T => ?_)
  have hc : T * (s.1 1 : H →L[ℂ] H) = (s.1 1 : H →L[ℂ] H) * T := by
    rw [hz, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  change ψ.1 (star (s.1 1 : H →L[ℂ] H) * T * (s.1 1 : H →L[ℂ] H)) = ψ.1 T
  rw [mul_assoc, hc, ← mul_assoc, h₂, one_mul]

/-- Composition with the conjugation by `s (g h)` is composition with the conjugation by `s h` and
then by `s g`. -/
theorem conj_mul (ψ : Frame H) (g h : G) :
    ψ.conj (s.1 (g * h)) = (ψ.conj (s.1 h)).conj (s.1 g) := by
  obtain ⟨z, hz, hgh⟩ := s.2.2 g h
  refine Subtype.ext (funext fun T => ?_)
  have hzz : (starRingEnd ℂ) z * z = 1 := by
    rw [Complex.conj_mul', hz]
    norm_num
  change ψ.1 (star (s.1 (g * h) : H →L[ℂ] H) * T * (s.1 (g * h) : H →L[ℂ] H)) =
    ψ.1 (star (s.1 h : H →L[ℂ] H) * (star (s.1 g : H →L[ℂ] H) * T * (s.1 g : H →L[ℂ] H)) *
      (s.1 h : H →L[ℂ] H))
  rw [hgh, star_smul, star_mul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]
  simp only [RCLike.star_def, hzz, one_smul, mul_assoc]

instance [MulAction G X] : MulAction G (s.Frames X) where
  smul g p := (g • p.1, p.2.conj (s.1 g))
  one_smul p := Prod.ext (one_smul G p.1) (conj_one s p.2)
  mul_smul g h p := Prod.ext (mul_smul g h p.1) (conj_mul s p.2 g h)

/-- An element `g` of the group moves the point of the space by `g` and composes the frame with the
conjugation by `s g`. -/
theorem smul_def [MulAction G X] (g : G) (p : s.Frames X) :
    g • p = (g • p.1, p.2.conj (s.1 g)) :=
  rfl

variable [TopologicalSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- For a discrete group the action on the frames is continuous. -/
theorem continuous_conj_of_discreteTopology [DiscreteTopology G] :
    Continuous fun q : G × Frame H => q.2.conj (s.1 q.1) :=
  continuous_prod_of_discrete_left.2 fun g => Frame.continuous_conj (s.1 g)

end ProjectiveRep

/-- The trivial projective representation, by the identity operator. -/
def trivialProjectiveRep (G H : Type*) [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : ProjectiveRep G H :=
  ⟨fun _ => 1, ⟨1, by simp only [OneMemClass.coe_one, one_smul]⟩, fun _ _ => ⟨1, norm_one, by
    simp only [OneMemClass.coe_one, one_smul, mul_one]⟩⟩

end KTheory

end
