import Canon.Gauge.HolonomyRepresentation
import Canon.Lemmas.Gauge.WilsonLoop
import Canon.Published2.PathTransport.LinkVariables
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Geometry.Manifold.GroupLieAlgebra

/-!
# Values of link variables

The link variable of a link is the end of any solution of the equation of parallel transport along
the link.  For a connection on the trivial bundle of a group of matrices it is the holonomy
`Gauge.Connection.HasHolonomyAlong`.

## Main statements

* `Published2.PathTransport.linkVariables_eq_of_isHolonomy`
* `Published2.PathTransport.linkVariables_eq_of_hasDerivWithinAt`
* `Published2.PathTransport.linkVariables_eq_of_hasHolonomyAlong`
* `Published2.PathTransport.mul_eq_one_of_hasHolonomyAlong`: the holonomy along a path run
  backwards is inverse to the one along the path.
* `Published2.PathTransport.exists_hasMFDerivAt_of_one`: the derivative of a representation of a
  Lie group.
-/

open Gauge Manifold MulOpposite Set
open scoped ContDiff Manifold Matrix.Norms.L2Operator

namespace Published2.PathTransport

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A solution of `k' = k * c` with invertible values is the only one with its initial value. -/
theorem eqOn_of_hasDerivWithinAt_mul_right {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] {c k l : ℝ → 𝔸} (hu : ∀ t ∈ Icc (0 : ℝ) 1, IsUnit (k t))
    (hk : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt k (k t * c t) (Icc 0 1) t)
    (hl : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt l (l t * c t) (Icc 0 1) t) (h0 : l 0 = k 0) :
    EqOn l k (Icc 0 1) := by
  have hd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => l s * Ring.inverse (k s)) 0 (Icc 0 1) t := fun t ht => by
    obtain ⟨u, hu⟩ := hu t ht
    have hi := hasFDerivAt_ringInverse (𝕜 := ℝ) u
    rw [hu] at hi
    refine ((hl t ht).mul (hi.comp_hasDerivWithinAt t (hk t ht))).congr_deriv ?_
    simp [← hu, mul_assoc]
  intro t ht
  have h1 := constant_of_derivWithin_zero (fun s hs => (hd s hs).differentiableWithinAt)
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).derivWithin
      (uniqueDiffOn_Icc zero_lt_one s (Ico_subset_Icc_self hs))) t ht
  rw [h0, Ring.mul_inverse_cancel _ (hu 0 (left_mem_Icc.2 zero_le_one))] at h1
  calc l t = l t * Ring.inverse (k t) * k t := by
        rw [mul_assoc, Ring.inverse_mul_cancel _ (hu t ht), mul_one]
    _ = k t := by rw [h1, one_mul]

section LinkVariables

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A : (x : M) → TangentSpace I x →ₗ[ℝ] 𝔤} {ρ : 𝔤 →ₗ⁅ℝ⁆ Matrix ι ι ℂ} {L : Type*}
  {arc : L → ℝ → M} {i : L}

/-- The link variable is the end of the holonomy of `A_ρ` along the link. -/
theorem linkVariables_eq_of_isHolonomy {k : ℝ → (Matrix ι ι ℂ)ᵐᵒᵖ}
    (h : IsHolonomy I (representationForm I ρ A) 0 1 (arc i) k) :
    linkVariables I A ρ arc i = (k 1).unop := by
  have h' : ∃ k, IsHolonomy I (representationForm I ρ A) 0 1 (arc i) k := ⟨k, h⟩
  rw [linkVariables, dif_pos h']
  exact congrArg unop (h.2.2.2.2 _ h'.choose_spec.2.2.1 h'.choose_spec.2.2.2.1
    (right_mem_Icc.2 zero_le_one))

/-- Along a smooth link the link variable is the value at `1` of any solution of
`k' = k * ρ (A v)`, for the velocity `v`, with `k 0 = 1` and invertible values. -/
theorem linkVariables_eq_of_hasDerivWithinAt (hs : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (arc i) (Icc 0 1))
    {k : ℝ → Matrix ι ι ℂ} (k0 : k 0 = 1) (hu : ∀ t ∈ Icc (0 : ℝ) 1, IsUnit (k t))
    (hk : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt k
      (k t * ρ (A (arc i t) (mfderivWithin 𝓘(ℝ, ℝ) I (arc i) (Icc 0 1) t (1 : ℝ)))) (Icc 0 1) t) :
    linkVariables I A ρ arc i = k 1 :=
  linkVariables_eq_of_isHolonomy (k := fun t => op (k t)) <|
    isHolonomy_op_iff.2 ⟨one_pos, hs, k0, hk, fun _ g0 hg =>
      eqOn_of_hasDerivWithinAt_mul_right hu hk hg (g0.trans k0.symm)⟩

/-- For a connection on the trivial bundle of a group of matrices the link variable is the holonomy
`P exp ∫ A` along the link. -/
theorem linkVariables_eq_of_hasHolonomyAlong {G : Submonoid (Matrix ι ι ℂ)} {A : Connection I M G}
    {g : Matrix ι ι ℂ} (h : A.HasHolonomyAlong (arc i) g) :
    linkVariables I (linearOfOneForm A.toFun) (LieHom.id : Matrix ι ι ℂ →ₗ⁅ℝ⁆ Matrix ι ι ℂ) arc i =
      g := by
  obtain ⟨hs, k, k0, hk, hu, rfl⟩ := h
  have hcoef : ∀ t, unop (representationForm I (LieHom.id : Matrix ι ι ℂ →ₗ⁅ℝ⁆ Matrix ι ι ℂ)
      (linearOfOneForm A.toFun) (arc i t)
      (mfderivWithin 𝓘(ℝ, ℝ) I (arc i) (Icc 0 1) t (1 : ℝ))) =
      A (arc i t) ![mfderivWithin 𝓘(ℝ, ℝ) I (arc i) (Icc 0 1) t (1 : ℝ)] :=
    fun t => linearOfOneForm_apply A.toFun _ _
  refine linkVariables_eq_of_isHolonomy (k := fun t => op (k t)) <|
    isHolonomy_op_iff.2 ⟨one_pos, hs, k0, fun t ht => ?_, fun g g0 hg => hu g g0 fun t ht => ?_⟩
  · rw [hcoef t]
    exact hk t ht
  · rw [← hcoef t]
    exact hg t ht

end LinkVariables

section Reverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- The holonomy along a path run backwards is a left inverse of the one along the path. -/
theorem mul_eq_one_of_hasHolonomyAlong {A : Connection I M G} {Γ : ℝ → M} {g h : 𝔸}
    (hg : A.HasHolonomyAlong Γ g) (hh : A.HasHolonomyAlong (fun t => Γ (1 - t)) h) :
    h * g = 1 := by
  obtain ⟨hΓ, k, k0, hk, hu, rfl⟩ := hg
  obtain ⟨-, l, l0, hl, -, rfl⟩ := hh
  have hm : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht =>
    ⟨sub_nonneg.2 ht.2, sub_le_self 1 ht.1⟩
  have hφ : ∀ t : ℝ, HasDerivAt (fun s : ℝ => 1 - s) (-1) t := fun t => by
    simpa using (hasDerivAt_id t).const_sub 1
  have hv : ∀ t ∈ Icc (0 : ℝ) 1,
      (mfderivWithin 𝓘(ℝ, ℝ) I (fun s => Γ (1 - s)) (Icc 0 1) t (1 : ℝ) : E) =
        -(mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc 0 1) (1 - t) (1 : ℝ) : E) := fun t ht => by
    have h1 := ((hΓ _ (hm ht)).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt.comp t
      (hasMFDerivWithinAt_iff_hasFDerivWithinAt.2 (hφ t).hasFDerivAt.hasFDerivWithinAt) hm
    have h2 := h1.mfderivWithin (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt
    refine (congrArg (fun T : ℝ →L[ℝ] E => T 1) h2).trans ?_
    exact (congrArg (mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc 0 1) (1 - t)) (one_smul ℝ (-1 : ℝ))).trans
      (map_neg (mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc 0 1) (1 - t)) (1 : ℝ))
  have hA : ∀ (x y : M) (v w : E), x = y → v = -w → A x ![v] = -A y ![w] := by
    rintro x _ _ w rfl rfl
    exact ((linearOfOneForm_apply A.toFun x (-w)).symm.trans
      (map_neg (linearOfOneForm A.toFun x) w)).trans
      (congrArg Neg.neg (linearOfOneForm_apply A.toFun x w))
  have hl' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => l (1 - s))
      (l (1 - t) * A (Γ t) ![mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc 0 1) t (1 : ℝ)]) (Icc 0 1) t :=
    fun t ht => by
    refine ((hl (1 - t) (hm ht)).scomp t (hφ t).hasDerivWithinAt hm).congr_deriv ?_
    refine (congrArg (fun B => (-1 : ℝ) • (l (1 - t) * B)) (hA _ (Γ t) _
      (mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc 0 1) t (1 : ℝ)) (congrArg Γ (sub_sub_cancel 1 t))
      (by rw [hv _ (hm ht), sub_sub_cancel]; rfl))).trans ?_
    simp
  have h1 : k 1 + (l (1 - 1) - l 1 * k 1) = k 1 :=
    hu (fun t => k t + (l (1 - t) - l 1 * k t)) (by simp [k0]) (fun t ht => by
      refine ((hk t ht).add ((hl' t ht).sub ((hk t ht).const_mul (l 1)))).congr_deriv ?_
      noncomm_ring) (right_mem_Icc.2 zero_le_one)
  rw [add_eq_left, sub_self, l0, sub_eq_zero] at h1
  exact h1.symm

end Reverse

/-- A representation `φ` of a Lie group with the derivative `T` at `1` has at every `a` a
derivative that takes the left translate of `X` to `φ a * T X`. -/
theorem exists_hasMFDerivAt_of_one {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G]
    [Group G] [LieGroup I (minSmoothness ℝ 3) G] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    {φ : G →* 𝔸} {T : GroupLieAlgebra I G →L[ℝ] 𝔸} (hφ : HasMFDerivAt I 𝓘(ℝ, 𝔸) φ 1 T) (a : G) :
    ∃ D : TangentSpace I a →L[ℝ] 𝔸, HasMFDerivAt I 𝓘(ℝ, 𝔸) φ a D ∧
      ∀ X : GroupLieAlgebra I G, D (mfderiv I I (a * ·) 1 X) = φ a * T X := by
  have hm : ∀ b c : G, HasMFDerivAt I I (b * ·) c (mfderiv I I (b * ·) c) := fun b c =>
    ((contMDiff_mul_left (I := I) (n := minSmoothness ℝ 3) (a := b)).mdifferentiable (by simp)
      c).hasMFDerivAt
  have hl : ∀ B, HasMFDerivAt 𝓘(ℝ, 𝔸) 𝓘(ℝ, 𝔸) (φ a * ·) B (ContinuousLinearMap.mul ℝ 𝔸 (φ a)) :=
    fun B => hasMFDerivAt_iff_hasFDerivAt.2 (ContinuousLinearMap.mul ℝ 𝔸 (φ a)).hasFDerivAt
  have h1 : ∀ b : G, b = 1 → HasMFDerivAt I 𝓘(ℝ, 𝔸) φ b T := by
    rintro _ rfl
    exact hφ
  obtain ⟨D, hD⟩ : ∃ D : TangentSpace I a →L[ℝ] 𝔸, HasMFDerivAt I 𝓘(ℝ, 𝔸) φ a D :=
    ⟨_, ((hl _).comp a ((h1 _ (inv_mul_cancel a)).comp a (hm a⁻¹ a))).congr_of_eventuallyEq
      (.of_forall fun x => by simp [← map_mul])⟩
  have h2 : ∀ b : G, b = a → HasMFDerivAt I 𝓘(ℝ, 𝔸) φ b D := by
    rintro _ rfl
    exact hD
  have h3 := hasMFDerivAt_unique ((h2 _ (mul_one a)).comp 1 (hm a 1))
    (((hl _).comp 1 hφ).congr_of_eventuallyEq (.of_forall fun x => map_mul φ a x))
  exact ⟨D, hD, fun X => congrArg (fun S : E →L[ℝ] 𝔸 => S X) h3⟩

end Published2.PathTransport
