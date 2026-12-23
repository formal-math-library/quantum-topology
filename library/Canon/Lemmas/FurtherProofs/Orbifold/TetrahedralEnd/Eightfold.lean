/-
Bundles over quotients of simply connected manifolds by three signs.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.ParallelSections
import Canon.Lemmas.FurtherProofs.Orbifold.TetrahedralEnd.Slice

/-!
# Bundles over quotients by three signs

Let three signs act on a simply connected manifold and, by the conjugations with `i` and `j`, on the
quaternions.  Then there is a bundle of quaternion algebras over the quotient.  The bundle over the
link of a tetrahedral point is of this kind.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.IsEightfold F m t v w`: bundles over such quotients.

## Main result

* `FurtherProofs.Orbifold.TetrahedralEnd.exists_isEightfold`: the link of a tetrahedral point.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold
open StatementNotions.Berger (S3)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- Quaternions which the conjugations by `i` and `j` keep are real. -/
theorem eq_coe_re_of_signTurn {q : ℍ[ℝ]} (hq : ∀ a b, signTurn a b q = q) : q = q.re := by
  have h1 := congrArg QuaternionAlgebra.imI (hq 1 (-1))
  have h2 := congrArg QuaternionAlgebra.imJ (hq (-1) 1)
  have h3 := congrArg QuaternionAlgebra.imK (hq 1 (-1))
  simp only [signTurn_apply, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h1 h2 h3
  ext
  exacts [rfl, by simp; linarith, by simp; linarith, by simp; linarith]

/-- The orbifold is the quotient of a simply connected manifold by three signs, which act by the
moves `m`.  In terms of the frame `t` the bundle is the product of the manifold with the quaternions
and the signs act on these by conjugations.  Four elements keep the point `v`, and one of the others
keeps the point `w`. -/
structure QuaternionBundle.IsEightfold {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}
    (F : QuaternionBundle T) (m : ℤˣ × ℤˣ × ℤˣ → Move I X) (t : Cover I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (v w : Cover I X) : Prop where
  simplyConnectedSpace : SimplyConnectedSpace (Cover I X)
  subset_source (g : ℤˣ × ℤˣ × ℤˣ) : univ ⊆ (move (m g)).source
  exists_move {y z : Cover I X} : proj y = proj z → ∃ g, move (m g) y = z
  move_mul (g k : ℤˣ × ℤˣ × ℤˣ) (y : Cover I X) : move (m (g * k)) y = move (m g) (move (m k) y)
  map_mul (y : Cover I X) (p q : ℍ[ℝ]) : t y (p * q) = t y p * t y q
  continuousAt {σ : Cover I X → ℍ[ℝ]} {y : Cover I X} : F.cover.IsSmoothAt σ y →
    ContinuousAt (fun z => t z (σ z)) y
  isParallelAt (q : ℍ[ℝ]) (y : Cover I X) : F.cover.IsParallelAt (fun z => (t z).symm q) y
  turn_move {y : Cover I X} (g : ℤˣ × ℤˣ × ℤˣ) (q : ℍ[ℝ]) : y ∈ regular →
    t (move (m g) y) q = signTurn g.2.1 g.2.2 (t y q)
  move_left (a b : ℤˣ) : move (m (1, a, b)) v = v
  move_right : move (m (-1, -1, 1)) w = w

namespace QuaternionBundle.IsEightfold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {F : QuaternionBundle T}
  {m : ℤˣ × ℤˣ × ℤˣ → Move I X} {t : Cover I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {v w : Cover I X}
  (h : F.IsEightfold m t v w)
include h

theorem continuous {σ : Cover I X → ℍ[ℝ]} (hσ : F.cover.IsSmooth σ) :
    Continuous fun y => t y (σ y) :=
  continuous_iff_continuousAt.2 fun y => h.continuousAt (hσ.isSmoothAt y)

theorem continuous_move (g : ℤˣ × ℤˣ × ℤˣ) : Continuous (move (m g)) :=
  continuousOn_univ.1 ((move (m g)).continuousOn.mono (h.subset_source g))

theorem map_one (y : Cover I X) : t y 1 = 1 :=
  (mul_eq_left₀ (show t y 1 ≠ 0 by simp)).1 (by rw [← h.map_mul, mul_one])

theorem symm_mul (y : Cover I X) (p q : ℍ[ℝ]) : (t y).symm (p * q) = (t y).symm p * (t y).symm q :=
  (t y).injective (by simp [h.map_mul])

end QuaternionBundle.IsEightfold

namespace TetrahedralEnd

open IsFiniteQuotient

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one action

variable {X : Type} [TopologicalSpace X] {p : S3 → X}
  (h : IsFiniteQuotient (𝓡 3) (ℤˣ × ℤˣ × ℤˣ) p) [MeasurableSpace S3] [BorelSpace S3]

omit [MeasurableSpace S3] [BorelSpace S3] in
private theorem norm_eq_one {q : ℍ[ℝ]} (hq : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1) :
    ‖q‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq, ← Quaternion.normSq_eq_norm_mul_self,
    Quaternion.normSq_def', hq, one_pow]

/-- The quaternion `j` as a point of the three-sphere. -/
private def pointJ : S3 :=
  ⟨⟨0, 0, 1, 0⟩, mem_sphere_zero_iff_norm.2 (norm_eq_one (by norm_num))⟩

private theorem isParallelAt (q : ℍ[ℝ]) (y : S3) : letI := h.orbifoldSpace
    (bundle h).cover.IsParallelAt
      (fun z => (signTurn (h.base z).2.1 (h.base z).2.2).symm q) y := by
  let _ := h.orbifoldSpace
  let σ (z : S3) : ℍ[ℝ] := (signTurn (h.base z).2.1 (h.base z).2.2).symm q
  have h2 : (fun z => signTurn (h.base z).2.1 (h.base z).2.2 (σ z)) = fun _ => q :=
    funext fun z => LinearIsometryEquiv.apply_symm_apply _ q
  have h3 := (IsAction.isSmoothAt_coverBundle (hU := isAction_signTurn h) (φ := σ) (y := y)).2 (by
    rw [h2]
    exact InstantonKnot.MetricBundle.isSmoothAt_trivial.2 contMDiffAt_const)
  refine ⟨h3, PiLp.ext fun i => (signTurn (h.base y).2.1 (h.base y).2.2).injective ?_⟩
  refine (IsAction.deriv_coverBundle (hU := isAction_signTurn h) h3.isDiffAt i).trans ?_
  rw [h2]
  refine (Finset.sum_eq_zero fun j _ => ?_).trans (map_zero _).symm
  have h4 : (InstantonKnot.MetricBundle.trivial roundFrame ℍ[ℝ]).deriv j (fun _ => q) y = 0 :=
    (InstantonKnot.MetricBundle.deriv_trivial j _ y).trans (frameDeriv_fun_const _ j q y)
  exact (congrArg (_ • ·) h4).trans (smul_zero _)

omit [MeasurableSpace S3] [BorelSpace S3] in
private theorem turn_smul {y : S3} (g : ℤˣ × ℤˣ × ℤˣ) (q : ℍ[ℝ])
    (hy : ∀ g : ℤˣ × ℤˣ × ℤˣ, g • y = y → g = 1) :
    signTurn (h.base (g • y)).2.1 (h.base (g • y)).2.2 q =
      signTurn g.2.1 g.2.2 (signTurn (h.base y).2.1 (h.base y).2.2 q) := by
  rw [h.base_smul (.inl hy), signTurn_signTurn]
  rfl

omit [MeasurableSpace S3] [BorelSpace S3] in
private theorem smul_eq_one (a b : ℤˣ) : ((1, a, b) : ℤˣ × ℤˣ × ℤˣ) • (1 : S3) = 1 := by
  have h1 : signTurn a b 1 = 1 := by ext <;> simp [signTurn_apply]
  refine Subtype.ext ((signs_apply _ _).trans ?_)
  simpa using h1

omit [MeasurableSpace S3] [BorelSpace S3] in
private theorem smul_pointJ : ((-1, -1, 1) : ℤˣ × ℤˣ × ℤˣ) • pointJ = pointJ := by
  have h1 {q : ℍ[ℝ]} (h1 : q.re = 0) (h2 : q.imI = 0) (h3 : q.imK = 0) :
      signTurn (-1) 1 q = -q := by ext <;> simp [signTurn_apply, h1, h2, h3]
  refine Subtype.ext ((signs_apply _ _).trans ?_)
  simp [h1 (q := pointJ) rfl rfl rfl]

/-- **The bundle over the link** of a tetrahedral point. -/
theorem exists_isEightfold : letI := h.orbifoldSpace
    ∃ m t v w, (bundle h).IsEightfold m t v w := by
  let _ := h.orbifoldSpace
  exact ⟨fun g => g, fun y => signTurn (h.base y).2.1 (h.base y).2.2, (1 : S3), pointJ, {
    simplyConnectedSpace := Quaternion.simplyConnectedSpace_sphere
    subset_source := fun g => subset_rfl
    exists_move := fun hy => h.eq_iff.1 hy
    move_mul := fun g k (y : S3) => mul_smul g k y
    map_mul := fun y => signTurn_map_mul _ _
    continuousAt := fun hσ => (InstantonKnot.MetricBundle.isSmoothAt_trivial.1
      ((IsAction.isSmoothAt_coverBundle (hU := isAction_signTurn h)).1 hσ)).continuousAt
    isParallelAt := isParallelAt h
    turn_move := fun g q hy => turn_smul h g q hy
    move_left := smul_eq_one
    move_right := smul_pointJ }⟩

end TetrahedralEnd

end FurtherProofs.Orbifold
