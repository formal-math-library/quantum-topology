/-
An involution of the bundle over quotients by three signs.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Parallel
import Canon.Lemmas.FurtherProofs.Orbifold.TetrahedralEnd.FlatClasses

/-!
# An involution of the bundle over quotients by three signs

On the manifold over the quotient by three signs the quaternion `i` is a parallel section, which the
signs keep up to its sign.  So the conjugation with it is an automorphism of the bundle over the
quotient.  It keeps the reference connection.  If it keeps another flat connection pointwise, then
this one is gauge equivalent to the reference connection.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsEightfold.curvature_zero`: the reference connection
  is flat.
* `FurtherProofs.Orbifold.QuaternionBundle.IsEightfold.exists_involution`: the automorphism.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {F : QuaternionBundle T}
  {A B C : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {hA : F.IsConnection A} {hB : F.IsConnection B}
  {hC : F.IsConnection C} {σ τ : Cover I X → ℍ[ℝ]} {y : Cover I X}

omit [I.Boundaryless] in
theorem isParallelAt_between_iff : (F.between hA hB).cover.IsParallelAt σ y ↔
    F.onCover.IsSmoothAt σ y ∧ F.onCover.defect (A ∘ proj) (B ∘ proj) σ y = 0 :=
  and_congr_right fun _ => by
    have h1 : (F.between hA hB).cover.gradient σ = F.onCover.defect (A ∘ proj) (B ∘ proj) σ :=
      InstantonKnot.QuaternionBundle.gradient_between (isConnection_comp_proj_iff.2 hA)
        (isConnection_comp_proj_iff.2 hB) σ
    rw [h1]

omit [I.Boundaryless] in
/-- **Products** of parallel sections. -/
theorem isParallelAt_mul (hσ : (F.between hA hB).cover.IsParallelAt σ y)
    (hτ : (F.between hB hC).cover.IsParallelAt τ y) :
    (F.between hA hC).cover.IsParallelAt (fun z => σ z * τ z) y := by
  rw [isParallelAt_between_iff] at hσ hτ ⊢
  refine ⟨InstantonKnot.QuaternionBundle.isSmoothAt_mul hσ.1 hτ.1, PiLp.ext fun i => ?_⟩
  rw [InstantonKnot.QuaternionBundle.defect_mul_apply (B := B ∘ proj) hσ.1.isDiffAt hτ.1.isDiffAt,
    hσ.2, hτ.2]
  simp

namespace IsEightfold

variable {m : ℤˣ × ℤˣ × ℤˣ → Move I X} {t : Cover I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {v w : Cover I X}
  (h : F.IsEightfold m t v w)
include h

omit [I.Boundaryless] in
/-- The constants are parallel. -/
private theorem isParallelAt_symm (q : ℍ[ℝ]) (y : Cover I X) :
    (F.between isConnection_zero isConnection_zero).cover.IsParallelAt
      (fun z => (t z).symm q) y := by
  obtain ⟨h1, h2⟩ := h.isParallelAt q y
  refine isParallelAt_between_iff.2 ⟨h1, PiLp.ext fun i => ?_⟩
  have h3 : F.onCover.deriv i (fun z => (t z).symm q) y = 0 :=
    congrArg (fun a : PiLp 2 fun _ : Fin n => ℍ[ℝ] => a i) h2
  rw [InstantonKnot.QuaternionBundle.defect_apply, h3]
  simp

/-- **The reference connection is flat.** -/
theorem curvature_zero (i j : Fin n) (x : X) : F.curvature 0 i j x = 0 := by
  refine InstantonKnot.QuaternionBundle.eq_zero_of_forall_lie
    (re_curvature (fun _ _ => rfl) (isConnection_zero.1.isDiffAt x) i j) fun q => ?_
  have h1 := InstantonKnot.MetricBundle.curvatureMap_eq_zero_of_isParallelAt
    (F := (F.between isConnection_zero isConnection_zero).cover) (x := lift x)
      (P := fun z => (t z).symm) (fun q => .of_forall fun y => h.isParallelAt_symm q y) i j
  have h2 := curvatureMap_between (F := F) isConnection_zero isConnection_zero i j x q
  rw [Ring.lie_def, ← h2]
  exact congrArg (fun L : ℍ[ℝ] →L[ℝ] ℍ[ℝ] => L q) h1

omit [I.Boundaryless] h in
/-- The quaternion `i`. -/
private theorem exists_unit : ∃ i : ℍ[ℝ], (∀ q, -(i * q * i) = signTurn (-1) 1 q) ∧
    ∀ a b, signTurn a b i = i ∨ signTurn a b i = -i := by
  obtain ⟨i, i0, i1, i2, i3⟩ : ∃ i : ℍ[ℝ], i.re = 0 ∧ i.imI = 1 ∧ i.imJ = 0 ∧ i.imK = 0 :=
    ⟨⟨0, 1, 0, 0⟩, rfl, rfl, rfl, rfl⟩
  refine ⟨i, fun q => by ext <;> simp [i0, i1, i2, i3, signTurn_apply], fun a b => ?_⟩
  exact (Int.units_eq_one_or b).imp
    (fun hb => by ext <;> simp [i0, i1, i2, i3, signTurn_apply, hb])
    fun hb => by ext <;> simp [i0, i1, i2, i3, signTurn_apply, hb]

variable {i : ℍ[ℝ]} (hi : ∀ q, -(i * q * i) = signTurn (-1) 1 q)
include hi

/-- A flat connection for which the quaternion `i` is parallel is equivalent to the reference
connection. -/
private theorem isGaugeEquivalent_of_parallel (hB : F.IsConnection B)
    (hB0 : ∀ i j x, F.curvature B i j x = 0)
    (hτ : ∀ y, (F.between hB hB).cover.IsParallelAt (fun z => (t z).symm i) y) :
    F.IsGaugeEquivalent 0 B := by
  have := h.simplyConnectedSpace
  obtain ⟨σ, hσv, hσ1, ε, hε, hσ⟩ := h.exists_parallel (K := F.between isConnection_zero hB)
    (fun _ h => h) (fun i j x => ContinuousLinearMap.ext fun p => by
      simp [curvatureMap_between, h.curvature_zero, hB0])
  have h1 (y : Cover I X) : (F.between isConnection_zero hB).cover.IsParallelAt
      (fun z => (-1 : ℝ) • ((t z).symm i * σ.1 z * (t z).symm i)) y :=
    (isParallelAt_mul (isParallelAt_mul (h.isParallelAt_symm i y) (σ.2 y)) (hτ y)).const_smul _
  have h2 (y : Cover I X) : t y ((-1 : ℝ) • ((t y).symm i * σ.1 y * (t y).symm i)) =
      signTurn (-1) 1 (t y (σ.1 y)) := by
    rw [← hi, map_smul, h.map_mul, h.map_mul, LinearIsometryEquiv.apply_symm_apply, neg_one_smul]
  have h3 (y : Cover I X) : t y (σ.1 y) = signTurn (-1) 1 (t y (σ.1 y)) := by
    rw [← h2]
    refine congrArg (t y) (InstantonKnot.MetricBundle.eqOn_of_isParallelAt isOpen_univ
      isPreconnected_univ (fun z _ => σ.2 z) (fun z _ => h1 z) (mem_univ v) ((t v).injective ?_)
        (mem_univ y))
    rw [h2, hσv]
    ext <;> simp [signTurn_apply]
  obtain rfl | rfl := hε
  · exact h.isGaugeEquivalent isConnection_zero hB hσ1 fun g y => by simpa using hσ g y
  · have : IsAddTorsionFree ℍ[ℝ] := .of_isTorsionFree ℝ ℍ[ℝ]
    have h4 := hσ (-1, -1, 1) w
    rw [h.move_right, if_neg (by decide), ← h3, neg_one_smul, self_eq_neg] at h4
    have h5 := hσ1 w
    rw [(t w).map_eq_zero_iff.1 h4, norm_zero] at h5
    exact absurd h5 zero_ne_one

omit hi in
/-- **There is an involution** of the bundle which keeps the reference connection but no other class
of flat connections pointwise. -/
theorem exists_involution [CompactSpace X] [T2Space X] : ∃ U b, ∃ hU : F.IsTurn F U b,
    Function.Involutive hU.carry ∧ hU.carry 0 = 0 ∧ ∀ B, F.IsConnection B →
      (∀ i j x, F.curvature B i j x = 0) → hU.carry B = B → F.IsGaugeEquivalent 0 B := by
  obtain ⟨i, hi, his⟩ := exists_unit
  let τ (z : Cover I X) : ℍ[ℝ] := (t z).symm i
  have hτ (z : Cover I X) : τ z * τ z = -1 := by
    have h1 := hi 1
    rw [mul_one, show signTurn (-1) 1 1 = 1 by ext <;> simp [signTurn_apply]] at h1
    rw [← h.symm_mul, ← neg_neg (i * i), h1, map_neg, (t z).symm_apply_eq.2 (h.map_one z).symm]
  have h1 (z : Cover I X) : ‖τ z‖ = 1 := by
    have h1 := congrArg norm (hτ z)
    rw [norm_mul, norm_neg, norm_one] at h1
    exact (mul_self_eq_one_iff.1 h1).resolve_right (by linarith [norm_nonneg (τ z)])
  obtain ⟨U, hU, hUτ⟩ := exists_mem_automorphisms_of_cover (F := F) h1
    (InstantonKnot.MetricBundle.isSmooth_iff.2 fun y => (h.isParallelAt i y).1) fun y hy => by
      obtain ⟨g, hg⟩ := h.exists_move (y := y) (z := lift (proj y)) (proj_lift _).symm
      have h2 := h.turn_move g (τ y) hy
      rw [hg, LinearIsometryEquiv.apply_symm_apply] at h2
      refine (his g.2.1 g.2.2).imp (fun h3 => ?_) fun h3 => ?_
      · rw [h3] at h2
        exact (t _).symm_apply_eq.2 h2.symm
      · rw [h3] at h2
        exact (t _).symm_apply_eq.2 (by rw [map_neg, h2, neg_neg])
  obtain ⟨b, hb⟩ := exists_isTurn hU
  have h2 : hb.carry 0 = 0 :=
    hb.carry_eq_of_isParallelAt h1 (h.isParallelAt_symm i) fun y hy => hUτ y (.inr hy)
  have hb0 : b = 0 := funext fun x => by
    have h3 := congrFun h2 x
    rw [hb.carry_apply, Pi.zero_apply, map_zero, zero_add] at h3
    exact h3
  have hbA (A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (x : X) (i : Fin n) :
      hb.carry A x i = (U x).symm (A x i) := by
    rw [hb.carry_apply, PiLp.add_apply, InstantonKnot.formMap_one_apply, hb0]
    exact add_zero _
  refine ⟨U, b, hb, fun A => funext fun x => PiLp.ext fun i => ?_, h2, fun B hB hB0 hUB =>
    h.isGaugeEquivalent_of_parallel hi hB hB0 fun y => ?_⟩
  · have h3 (q : ℍ[ℝ]) := hUτ (lift x) (.inl (by rw [proj_lift])) q
    rw [proj_lift] at h3
    rw [hbA, hbA, LinearIsometryEquiv.symm_apply_eq, LinearIsometryEquiv.symm_apply_eq, h3, h3,
      ← mul_assoc, ← mul_assoc, hτ, mul_assoc, ← mul_inv_rev, hτ]
    simp
  · have h3 : F.onCover.defect (B ∘ proj) (B ∘ proj) τ = 0 := by
      have h4 : (F.between hB hB).cover.gradient τ = F.onCover.defect (B ∘ proj) (B ∘ proj) τ :=
        InstantonKnot.QuaternionBundle.gradient_between (isConnection_comp_proj_iff.2 hB)
          (isConnection_comp_proj_iff.2 hB) τ
      rw [← h4]
      refine InstantonKnot.MetricBundle.IsSmooth.eq_of_dense
        (InstantonKnot.MetricBundle.isSmooth_gradient
          (InstantonKnot.MetricBundle.isSmooth_iff.2 fun y => (h.isParallelAt i y).1))
          InstantonKnot.MetricBundle.isSmooth_zero dense_regular fun y hy => ?_
      rw [h4]
      refine PiLp.ext fun j => ?_
      have h5 : F.onCover.deriv j τ y = 0 :=
        congrArg (fun a : PiLp 2 fun _ : Fin n => ℍ[ℝ] => a j) (h.isParallelAt i y).2
      have h6 : (U (proj y)).symm (B (proj y) j) = B (proj y) j := by rw [← hbA, hUB]
      have h7 := hUτ y (.inr hy) (B (proj y) j)
      rw [← h6, LinearIsometryEquiv.apply_symm_apply, h6] at h7
      have h8 : τ y ≠ 0 := norm_ne_zero_iff.1 (by simp [h1])
      rw [InstantonKnot.QuaternionBundle.defect_apply, h5, zero_add]
      exact sub_eq_zero.2 ((congrArg (· * τ y) h7).trans (inv_mul_cancel_right₀ h8 _))
    exact isParallelAt_between_iff.2 ⟨(h.isParallelAt i y).1, congrFun h3 y⟩

end IsEightfold

end FurtherProofs.Orbifold.QuaternionBundle
