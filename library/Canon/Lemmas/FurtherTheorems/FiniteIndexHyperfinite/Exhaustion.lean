/-
Factors that have matrix units approximating them under every projection are hyperfinite.
-/
import Canon.Lemmas.Subfactor.Transport.Normality
import Canon.Lemmas.VonNeumann.HyperfiniteUnique.Unique
import Canon.Lemmas.VonNeumann.TracialGNS
import Canon.Lemmas.VonNeumann.UnitBall
import Mathlib.Analysis.CStarAlgebra.Projection

/-!
# Local matrix units and hyperfinite factors

A factor of type II₁ is hyperfinite if under each of its non-zero projections `p` there are matrix
units with a sum `s ≠ 0` whose span approximates `p x s`, for finitely many given `x`, up to a small
multiple of the trace norm of `s` (Popa).  Pieces of this kind are collected until their sums are
close to the identity: the errors of different pieces are orthogonal for the trace.

## Main definitions

* `FurtherTheorems.FiniteIndex.IsCornerAlgebra`: a finite-dimensional algebra with a unit of its own.

## Main results

* `FurtherTheorems.FiniteIndex.exists_starSubalgebra_near`: finitely many elements are close to a
  finite-dimensional `*`-subalgebra.
* `FurtherTheorems.FiniteIndex.isHyperfiniteB_of_forall_local`: the factor is hyperfinite.
-/

open VonNeumannAlgebra

universe u

namespace FurtherTheorems.FiniteIndex

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H} {Ξ : lp (fun _ : ℕ => H) 2}

/-- `V` is a finite-dimensional self-adjoint algebra of elements of `M` with unit `q`. -/
structure IsCornerAlgebra (M : VonNeumannAlgebra H) (V : Submodule ℂ (H →L[ℂ] H))
    (q : H →L[ℂ] H) : Prop where
  /-- The algebra is finite-dimensional. -/
  finiteDimensional : FiniteDimensional ℂ V
  /-- It consists of elements of `M`. -/
  le : ∀ v ∈ V, v ∈ M
  /-- It contains the products of its elements. -/
  mul_mem : ∀ v ∈ V, ∀ w ∈ V, v * w ∈ V
  /-- It contains the adjoints of its elements. -/
  star_mem : ∀ v ∈ V, star v ∈ V
  /-- It contains its unit. -/
  unit_mem : q ∈ V
  /-- The unit. -/
  unit_mul : ∀ v ∈ V, q * v = v

namespace IsCornerAlgebra

variable {V W : Submodule ℂ (H →L[ℂ] H)} {q s : H →L[ℂ] H}

/-- The unit is a projection. -/
theorem isStarProjection (h : IsCornerAlgebra M V q) : IsStarProjection q := by
  have h1 : q * star q = star q := h.unit_mul _ (h.star_mem _ h.unit_mem)
  have h2 := congrArg star h1
  rw [star_mul, star_star, h1] at h2
  exact ⟨h.unit_mul _ h.unit_mem, h2⟩

/-- The unit acts on the right. -/
theorem mul_unit (h : IsCornerAlgebra M V q) {v : H →L[ℂ] H} (hv : v ∈ V) : v * q = v := by
  have h1 := congrArg star (h.unit_mul _ (h.star_mem _ hv))
  rwa [star_mul, star_star, h.isStarProjection.isSelfAdjoint.star_eq] at h1

/-- The algebra of dimension zero. -/
theorem bot : IsCornerAlgebra M ⊥ 0 where
  finiteDimensional := inferInstance
  le v hv := by rw [(Submodule.mem_bot ℂ).1 hv]; exact zero_mem M
  mul_mem v hv w _ := by rw [(Submodule.mem_bot ℂ).1 hv, zero_mul]; exact zero_mem _
  star_mem v hv := by rw [(Submodule.mem_bot ℂ).1 hv, star_zero]; exact zero_mem _
  unit_mem := zero_mem _
  unit_mul v hv := by rw [(Submodule.mem_bot ℂ).1 hv, zero_mul]

/-- The span of matrix units. -/
theorem of_units {n : ℕ} {e : Fin n → Fin n → H →L[ℂ] H} (he : IsMatrixUnitsOf e s)
    (hM : ∀ a b, e a b ∈ M) : IsCornerAlgebra M (unitsSpan e) s where
  finiteDimensional := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  le v hv := by
    induction hv using Submodule.span_induction with
    | mem v hv => obtain ⟨ij, rfl⟩ := hv; exact hM _ _
    | zero => exact zero_mem M
    | add v w _ _ hv hw => exact add_mem hv hw
    | smul c v _ hv => exact M.smul_mem c hv
  mul_mem v hv w hw := by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨ij, rfl⟩ := hv
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨kl, rfl⟩ := hw
        simp only [he.mul]
        split_ifs
        · exact Submodule.subset_span ⟨(ij.1, kl.2), rfl⟩
        · exact zero_mem _
      | zero => rw [mul_zero]; exact zero_mem _
      | add v w _ _ hv hw => rw [mul_add]; exact add_mem hv hw
      | smul c v _ hv => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hv
    | zero => rw [zero_mul]; exact zero_mem _
    | add v w _ _ hv hw => rw [add_mul]; exact add_mem hv hw
    | smul c v _ hv => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hv
  star_mem v hv := by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨ij, rfl⟩ := hv
      simp only [he.star_eq]
      exact Submodule.subset_span ⟨(ij.2, ij.1), rfl⟩
    | zero => rw [star_zero]; exact zero_mem _
    | add v w _ _ hv hw => rw [star_add]; exact add_mem hv hw
    | smul c v _ hv => rw [star_smul]; exact Submodule.smul_mem _ _ hv
  unit_mem := by
    rw [← he.sum_eq]
    exact sum_mem fun i _ => Submodule.subset_span ⟨(i, i), rfl⟩
  unit_mul v hv := by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨ij, rfl⟩ := hv
      rw [← he.sum_eq, Finset.sum_mul]
      simp [he.mul]
    | zero => rw [mul_zero]
    | add v w _ _ hv hw => rw [mul_add, hv, hw]
    | smul c v _ hv => rw [mul_smul_comm, hv]

/-- The sum of two algebras with orthogonal units. -/
theorem sup (hV : IsCornerAlgebra M V q) (hW : IsCornerAlgebra M W s) (h : q * s = 0) :
    IsCornerAlgebra M (V ⊔ W) (q + s) := by
  have h' : s * q = 0 := by
    have h1 := congrArg star h
    rwa [star_mul, star_zero, hV.isStarProjection.isSelfAdjoint.star_eq,
      hW.isStarProjection.isSelfAdjoint.star_eq] at h1
  have hVW : ∀ v ∈ V, ∀ w ∈ W, v * w = 0 := fun v hv w hw => by
    rw [← hV.mul_unit hv, ← hW.unit_mul w hw, mul_assoc, ← mul_assoc q, h, zero_mul, mul_zero]
  have hWV : ∀ w ∈ W, ∀ v ∈ V, w * v = 0 := fun w hw v hv => by
    rw [← hW.mul_unit hw, ← hV.unit_mul v hv, mul_assoc, ← mul_assoc s, h', zero_mul, mul_zero]
  refine ⟨?_, fun v hv => ?_, fun v hv w hw => ?_, fun v hv => ?_,
    Submodule.add_mem_sup hV.unit_mem hW.unit_mem, fun v hv => ?_⟩
  · have := hV.finiteDimensional
    have := hW.finiteDimensional
    infer_instance
  all_goals obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.1 hv
  · exact add_mem (hV.le _ hv₁) (hW.le _ hv₂)
  · obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Submodule.mem_sup.1 hw
    rw [add_mul, mul_add, mul_add, hVW _ hv₁ _ hw₂, hWV _ hv₂ _ hw₁, add_zero, zero_add]
    exact Submodule.add_mem_sup (hV.mul_mem _ hv₁ _ hw₁) (hW.mul_mem _ hv₂ _ hw₂)
  · rw [star_add]
    exact Submodule.add_mem_sup (hV.star_mem _ hv₁) (hW.star_mem _ hv₂)
  · rw [add_mul, mul_add, mul_add, hV.unit_mul _ hv₁, hW.unit_mul _ hv₂, hVW _ hV.unit_mem _ hv₂,
      hWV _ hW.unit_mem _ hv₁, add_zero, zero_add]

/-- The algebra lies in a finite-dimensional `*`-subalgebra of `M`. -/
theorem exists_starSubalgebra (h : IsCornerAlgebra M V q) :
    ∃ A : StarSubalgebra ℂ (H →L[ℂ] H), FiniteDimensional ℂ A ∧ (∀ a ∈ A, a ∈ M) ∧
      ∀ v ∈ V, v ∈ A := by
  have hq := h.isStarProjection
  have h0 : ∀ v ∈ V, v * (1 - q) = 0 := fun v hv => by
    rw [mul_sub, mul_one, h.mul_unit hv, sub_self]
  have h0' : ∀ v ∈ V, (1 - q) * v = 0 := fun v hv => by
    rw [sub_mul, one_mul, h.unit_mul v hv, sub_self]
  let A : StarSubalgebra ℂ (H →L[ℂ] H) :=
    { carrier := {a | ∃ v ∈ V, ∃ c : ℂ, v + c • (1 - q) = a}
      mul_mem' := by
        rintro _ _ ⟨v, hv, c, rfl⟩ ⟨w, hw, d, rfl⟩
        refine ⟨v * w, h.mul_mem v hv w hw, c * d, ?_⟩
        rw [add_mul, mul_add, mul_add, mul_smul_comm, h0 v hv, smul_mul_assoc, h0' w hw,
          smul_mul_assoc, mul_smul_comm, hq.one_sub.isIdempotentElem.eq, smul_zero, smul_zero,
          add_zero, zero_add, smul_smul]
      one_mem' := ⟨q, h.unit_mem, 1, by rw [one_smul, add_sub_cancel]⟩
      add_mem' := by
        rintro _ _ ⟨v, hv, c, rfl⟩ ⟨w, hw, d, rfl⟩
        exact ⟨v + w, add_mem hv hw, c + d, by rw [add_smul]; abel⟩
      zero_mem' := ⟨0, zero_mem V, 0, by rw [zero_smul, add_zero]⟩
      algebraMap_mem' := fun c => ⟨c • q, V.smul_mem c h.unit_mem, c, by
        rw [← smul_add, add_sub_cancel, Algebra.algebraMap_eq_smul_one]⟩
      star_mem' := by
        rintro _ ⟨v, hv, c, rfl⟩
        exact ⟨star v, h.star_mem v hv, star c, by
          rw [star_add, star_smul, hq.one_sub.isSelfAdjoint.star_eq]⟩ }
  refine ⟨A, ?_, ?_, fun v hv => ⟨v, hv, 0, by rw [zero_smul, add_zero]⟩⟩
  · have := h.finiteDimensional
    have hle : A.toSubalgebra.toSubmodule ≤ V ⊔ Submodule.span ℂ {1 - q} := by
      rintro _ ⟨v, hv, c, rfl⟩
      exact Submodule.add_mem_sup hv (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _))
    exact Submodule.finiteDimensional_of_le hle
  · rintro _ ⟨v, hv, c, rfl⟩
    exact add_mem (h.le v hv) (M.smul_mem c (sub_mem (one_mem M) (h.le q h.unit_mem)))

end IsCornerAlgebra

/-- **Pythagoras for corners.** An element of the corner at a self-adjoint `p` and an element whose
corner at `p` is zero are orthogonal for the trace. -/
theorem norm_sq_add (hΞ : M.IsTraceSeq Ξ) {p u r : H →L[ℂ] H} (hp : p ∈ M) (hps : star p = p)
    (hu : u ∈ M) (hr : r ∈ M) (hpu : p * u * p = 0) (hpr : p * r * p = r) :
    ‖ampApply Ξ (u + r)‖ ^ 2 = ‖ampApply Ξ u‖ ^ 2 + ‖ampApply Ξ r‖ ^ 2 := by
  have h1 : vecSum Ξ (star u * r) = 0 := by
    have h2 : p * (star u * p * r) = star (p * u * p) * r := by
      rw [star_mul, star_mul, hps]
      simp only [mul_assoc]
    rw [← hpr, ← mul_assoc, ← mul_assoc, hΞ.mul_comm _ (mul_mem (mul_mem (star_mem hu) hp) hr) _ hp,
      h2, hpu, star_zero, zero_mul]
    exact hΞ.isTrace.map_zero
  rw [ampApply_add, pow_two, pow_two, pow_two]
  exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (by rw [inner_ampApply, h1])

variable {m : ℕ} {x : Fin m → H →L[ℂ] H} {ε : ℝ}

/-- The operators `x i` are, off the corner at `1 - q`, close to an algebra with unit `q`. -/
def IsNear (M : VonNeumannAlgebra H) (Ξ : lp (fun _ : ℕ => H) 2) (x : Fin m → H →L[ℂ] H) (ε : ℝ)
    (q : H →L[ℂ] H) : Prop :=
  ∃ V, IsCornerAlgebra M V q ∧ ∀ i, ∃ a ∈ V,
    ‖ampApply Ξ (x i - (1 - q) * x i * (1 - q) - a)‖ ^ 2 ≤ ε ^ 2 * ‖ampApply Ξ q‖ ^ 2

/-- **One more piece.** -/
theorem IsNear.add (hΞ : M.IsTraceSeq Ξ) (hx : ∀ i, x i ∈ M) {q s : H →L[ℂ] H}
    (hq : IsNear M Ξ x ε q) {n : ℕ} {e : Fin n → Fin n → H →L[ℂ] H} (he : IsMatrixUnitsOf e s)
    (heM : ∀ a b, e a b ∈ M) (hqs : q * s = 0)
    (h : ∀ i, ∃ y ∈ unitsSpan e, ‖ampApply Ξ ((1 - q) * x i * s - y)‖ ≤ ε / 2 * ‖ampApply Ξ s‖)
    (h' : ∀ i, ∃ y ∈ unitsSpan e,
      ‖ampApply Ξ ((1 - q) * star (x i) * s - y)‖ ≤ ε / 2 * ‖ampApply Ξ s‖) :
    IsNear M Ξ x ε (q + s) := by
  obtain ⟨V, hV, hVx⟩ := hq
  have hW := IsCornerAlgebra.of_units he heM
  refine ⟨V ⊔ unitsSpan e, hV.sup hW hqs, fun i => ?_⟩
  obtain ⟨a, ha, hax⟩ := hVx i
  obtain ⟨y, hy, hyx⟩ := h i
  obtain ⟨z, hz, hzx⟩ := h' i
  refine ⟨a + y, Submodule.add_mem_sup ha hy, ?_⟩
  have hqM := hV.le q hV.unit_mem
  have hsM := hW.le s hW.unit_mem
  have hqp := hV.isStarProjection
  have hsp := hW.isStarProjection
  have hsq : s * q = 0 := by
    have h1 := congrArg star hqs
    rwa [star_mul, star_zero, hqp.isSelfAdjoint.star_eq, hsp.isSelfAdjoint.star_eq] at h1
  obtain ⟨p, hp⟩ : ∃ p, p = 1 - q := ⟨_, rfl⟩
  rw [← hp] at hax hyx hzx
  have hpp : IsStarProjection p := hp ▸ hqp.one_sub
  have hpM : p ∈ M := hp ▸ sub_mem (one_mem M) hqM
  have hps : p * s = s := by rw [hp, sub_mul, one_mul, hqs, sub_zero]
  have hsp' : s * p = s := by rw [hp, mul_sub, mul_one, hsq, sub_zero]
  have hp2 : p * p = p := hpp.isIdempotentElem.eq
  have hs2 : s * s = s := hsp.isIdempotentElem.eq
  have hpsp : IsStarProjection (p - s) := hsp.sub_of_mul_eq_left hpp hsp'
  have hpsM : p - s ∈ M := sub_mem hpM hsM
  -- the new error
  obtain ⟨r, hr⟩ : ∃ r, r = p * x i * p - (p - s) * x i * (p - s) - y := ⟨_, rfl⟩
  have hyM : y ∈ M := hW.le y hy
  have hrM : r ∈ M := hr ▸ sub_mem (sub_mem (mul_mem (mul_mem hpM (hx i)) hpM)
    (mul_mem (mul_mem hpsM (hx i)) hpsM)) hyM
  have hr1 : r = (p * x i * s - y) + s * x i * (p - s) := by
    rw [hr]
    noncomm_ring
  have hr2 : ‖ampApply Ξ (s * x i * (p - s))‖ ≤ ε / 2 * ‖ampApply Ξ s‖ := by
    have h1 : star (s * x i * (p - s)) = (p - s) * (p * star (x i) * s - z) := by
      have h2 : (p - s) * z = 0 := by
        rw [← hW.unit_mul z hz, ← mul_assoc, sub_mul, hps, hs2, sub_self, zero_mul]
      have h3 : (p - s) * (p * star (x i) * s) = (p - s) * star (x i) * s := by
        rw [← mul_assoc, ← mul_assoc, sub_mul p s p, hp2, hsp']
      rw [mul_sub (p - s), h2, sub_zero, h3, star_mul, star_mul, hpsp.isSelfAdjoint.star_eq,
        hsp.isSelfAdjoint.star_eq, mul_assoc]
    rw [← norm_ampApply_star hΞ.mul_comm (mul_mem (mul_mem hsM (hx i)) hpsM), h1]
    exact (norm_ampApply_mul_left_le Ξ _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hpsp.norm_le).trans hzx)
  have hr3 : ‖ampApply Ξ r‖ ^ 2 ≤ ε ^ 2 * ‖ampApply Ξ s‖ ^ 2 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [hr1, ampApply_add]
    exact (norm_add_le _ _).trans (by linarith)
  have hpu : p * (x i - p * x i * p - a) * p = 0 := by
    have h1 : a * p = 0 := by rw [hp, mul_sub, mul_one, hV.mul_unit ha, sub_self]
    have h2 : p * (p * x i * p) * p = p * x i * p := by
      rw [← mul_assoc, ← mul_assoc, hp2, mul_assoc, hp2]
    rw [mul_sub, mul_sub, sub_mul, sub_mul, h2, sub_self, mul_assoc, h1, mul_zero, sub_zero]
  have hpr : p * r * p = r := by
    have h1 : p * y * p = y := by
      rw [← hW.unit_mul y hy, ← mul_assoc, hps, mul_assoc, ← hW.mul_unit hy, mul_assoc y, hsp']
    have h2 : p * (p - s) = p - s := by rw [mul_sub, hp2, hps]
    have h3 : (p - s) * p = p - s := by rw [sub_mul, hp2, hsp']
    have h4 : p * ((p - s) * x i * (p - s)) * p = (p - s) * x i * (p - s) := by
      rw [← mul_assoc, ← mul_assoc, h2, mul_assoc, h3]
    have h5 : p * (p * x i * p) * p = p * x i * p := by
      rw [← mul_assoc, ← mul_assoc, hp2, mul_assoc, hp2]
    rw [hr, mul_sub, mul_sub, sub_mul, sub_mul, h1, h4, h5]
  have hsum : x i - (1 - (q + s)) * x i * (1 - (q + s)) - (a + y) =
      (x i - p * x i * p - a) + r := by
    rw [hr, show 1 - (q + s) = p - s by rw [hp]; abel]
    abel
  rw [hsum, norm_sq_add hΞ hpM hpp.isSelfAdjoint.star_eq (sub_mem (sub_mem (hx i)
    (mul_mem (mul_mem hpM (hx i)) hpM)) (hV.le a ha)) hrM hpu hpr,
    norm_sq_add hΞ hpM hpp.isSelfAdjoint.star_eq hqM hsM
      (by rw [hp, sub_mul, one_mul, hqp.isIdempotentElem.eq, sub_self, zero_mul])
      (by rw [hps, hsp'])]
  linarith

/-- **Exhaustion.** If there are approximating matrix units under every non-zero projection, then
finitely many operators are close to algebras with units close to the identity. -/
theorem exists_isNear (hΞ : M.IsTraceSeq Ξ)
    (hloc : ∀ p ∈ M, IsStarProjection p → p ≠ 0 → ∀ (m : ℕ) (x : Fin m → H →L[ℂ] H),
      (∀ i, x i ∈ M) → ∀ ε : ℝ, 0 < ε →
      ∃ (n : ℕ) (e : Fin n → Fin n → H →L[ℂ] H) (s : H →L[ℂ] H), IsMatrixUnitsOf e s ∧
        (∀ a b, e a b ∈ M) ∧ s ≠ 0 ∧ p * s = s ∧
        ∀ i, ∃ y ∈ unitsSpan e, ‖ampApply Ξ (p * x i * s - y)‖ ≤ ε * ‖ampApply Ξ s‖)
    (hx : ∀ i, x i ∈ M) (hε : 0 < ε) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q, ‖ampApply Ξ (1 - q)‖ < δ ∧ IsNear M Ξ x ε q := by
  obtain ⟨P, ⟨hPM, hP, hPn⟩, hmax⟩ := exists_maximal_isStarProjection (M := M)
    {q | q ∈ M ∧ IsStarProjection q ∧ ∀ η : ℝ, 0 < η →
      ∃ q₀, q * q₀ = q₀ ∧ ‖ampApply Ξ (q - q₀)‖ < η ∧ IsNear M Ξ x ε q₀}
    (fun q hq => ⟨hq.1, hq.2.1⟩)
    ⟨0, zero_mem M, .zero _, fun η hη => ⟨0, mul_zero _, by rwa [ampApply_sub, sub_self, norm_zero],
      ⊥, .bot, fun i => ⟨0, zero_mem _, by
        rw [sub_zero, sub_zero, one_mul, mul_one, ampApply_sub, sub_self, norm_zero,
          zero_pow two_ne_zero]
        positivity⟩⟩⟩
    fun c hcS hne hdir P hPM hP hlub => ⟨hPM, hP, fun η hη => by
      obtain ⟨q, hqc, hq⟩ : ∃ q ∈ c, ‖ampApply Ξ (P - q)‖ < η / 2 := by
        by_contra! hno
        have h1 := hΞ.isTrace.re_le_of_isLUB (fun q hq => (hcS hq).1)
          (fun q hq => (hcS hq).2.1.nonneg) hne hdir hlub
          (c := (vecSum Ξ P).re - (η / 2) ^ 2) fun q hq => by
            have h2 := ((hcS hq).2.1.le_iff_sub hP).1 (hlub.1 hq)
            have h3 := congrArg Complex.re (vecSum_eq_norm_sq_of_isStarProjection Ξ h2)
            rw [vecSum_sub, Complex.sub_re, Complex.ofReal_re] at h3
            have h4 := pow_le_pow_left₀ (half_pos hη).le (hno q hq) 2
            linarith
        have := pow_pos (half_pos hη) 2
        linarith
      obtain ⟨q₀, h1, h2, h3⟩ := (hcS hqc).2.2 (η / 2) (half_pos hη)
      refine ⟨q₀, ?_, ?_, h3⟩
      · rw [← h1, ← mul_assoc, ((hcS hqc).2.1.le_iff_mul_eq_right hP).1 (hlub.1 hqc)]
      · rw [show P - q₀ = (P - q) + (q - q₀) by abel, ampApply_add]
        exact (norm_add_le _ _).trans_lt (by linarith)⟩
  by_cases h1 : P = 1
  · obtain ⟨q, -, hq⟩ := hPn δ hδ
    exact ⟨q, h1 ▸ hq⟩
  exfalso
  obtain ⟨n, e, s, he, heM, hs0, hPs, hy⟩ := hloc (1 - P) (sub_mem (one_mem M) hPM) hP.one_sub
    (sub_ne_zero.2 (Ne.symm h1)) (m + m) (Fin.append x fun i => star (x i))
    (fun i => by
      induction i using Fin.addCases with
      | left i => rw [Fin.append_left]; exact hx i
      | right i => rw [Fin.append_right]; exact star_mem (hx i))
    (ε / 4) (by positivity)
  have hW := IsCornerAlgebra.of_units he heM
  have hsp := hW.isStarProjection
  have hsM := hW.le s hW.unit_mem
  have hPs0 : P * s = 0 := by
    rw [sub_mul, one_mul, sub_eq_self] at hPs
    exact hPs
  have hs : 0 < ‖ampApply Ξ s‖ := norm_pos_iff.2 fun h => hs0 (hΞ.faithful s hsM h)
  set C : ℝ := ∑ i, ‖x i‖ + 1 with hC
  have hC0 : 0 < C := by positivity
  have hxC : ∀ i, ‖x i‖ ≤ C := fun i => (Finset.single_le_sum (f := fun i => ‖x i‖)
    (fun i _ => norm_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_right zero_le_one)
  refine hs0 (add_eq_left.1 (hmax (P + s) ⟨add_mem hPM hsM, hP.add hsp hPs0, fun η hη => ?_⟩
    (le_add_of_nonneg_right hsp.nonneg)))
  obtain ⟨q, hPq, hqη, hq⟩ := hPn (min η (ε / 4 * ‖ampApply Ξ s‖ / C)) (by positivity)
  have hqp : IsStarProjection q := by
    obtain ⟨V, hV, -⟩ := hq
    exact hV.isStarProjection
  have hqM : q ∈ M := by
    obtain ⟨V, hV, -⟩ := hq
    exact hV.le q hV.unit_mem
  have hqP : q * P = q := by
    have h2 := congrArg star hPq
    rwa [star_mul, hP.isSelfAdjoint.star_eq, hqp.isSelfAdjoint.star_eq] at h2
  have hqs : q * s = 0 := by rw [← hqP, mul_assoc, hPs0, mul_zero]
  -- the matrix units also serve the smaller algebra
  have key : ∀ w ∈ M, ‖w‖ ≤ C → ∀ y, ‖ampApply Ξ ((1 - P) * w * s - y)‖ ≤ ε / 4 * ‖ampApply Ξ s‖ →
      ‖ampApply Ξ ((1 - q) * w * s - y)‖ ≤ ε / 2 * ‖ampApply Ξ s‖ := fun w hw hwC y hy => by
    have h2 : ‖ampApply Ξ ((P - q) * (w * s))‖ ≤ ε / 4 * ‖ampApply Ξ s‖ := by
      refine (norm_ampApply_mul_le hΞ.mul_comm (sub_mem hPM hqM) (mul_mem hw hsM)).trans ?_
      have h3 : ‖w * s‖ ≤ C := (norm_mul_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hsp.norm_le).trans hwC)
      calc ‖w * s‖ * ‖ampApply Ξ (P - q)‖ ≤ C * (ε / 4 * ‖ampApply Ξ s‖ / C) :=
            mul_le_mul h3 (hqη.le.trans (min_le_right _ _)) (norm_nonneg _) hC0.le
        _ = _ := mul_div_cancel₀ _ hC0.ne'
    rw [show (1 - q) * w * s - y = ((1 - P) * w * s - y) + (P - q) * (w * s) by noncomm_ring,
      ampApply_add]
    exact (norm_add_le _ _).trans (by linarith)
  refine ⟨q + s, ?_, ?_, hq.add hΞ hx he heM hqs (fun i => ?_) fun i => ?_⟩
  · rw [add_mul, mul_add, mul_add, hPq, hPs0, add_zero, hsp.isIdempotentElem.eq]
    have h2 := congrArg star hqs
    rw [star_mul, star_zero, hsp.isSelfAdjoint.star_eq, hqp.isSelfAdjoint.star_eq] at h2
    rw [h2, zero_add]
  · rw [add_sub_add_right_eq_sub]
    exact hqη.trans_le (min_le_left _ _)
  · obtain ⟨y, hy, hyx⟩ := hy (Fin.castAdd m i)
    rw [Fin.append_left] at hyx
    exact ⟨y, hy, key _ (hx i) (hxC i) y hyx⟩
  · obtain ⟨y, hy, hyx⟩ := hy (Fin.natAdd m i)
    rw [Fin.append_right] at hyx
    exact ⟨y, hy, key _ (star_mem (hx i)) (by rw [norm_star]; exact hxC i) y hyx⟩

/-- **Approximation by finite-dimensional algebras.** If there are approximating matrix units under
every non-zero projection, then finitely many operators are close to a finite-dimensional
`*`-subalgebra. -/
theorem exists_starSubalgebra_near (hΞ : M.IsTraceSeq Ξ)
    (hloc : ∀ p ∈ M, IsStarProjection p → p ≠ 0 → ∀ (m : ℕ) (x : Fin m → H →L[ℂ] H),
      (∀ i, x i ∈ M) → ∀ ε : ℝ, 0 < ε →
      ∃ (n : ℕ) (e : Fin n → Fin n → H →L[ℂ] H) (s : H →L[ℂ] H), IsMatrixUnitsOf e s ∧
        (∀ a b, e a b ∈ M) ∧ s ≠ 0 ∧ p * s = s ∧
        ∀ i, ∃ y ∈ unitsSpan e, ‖ampApply Ξ (p * x i * s - y)‖ ≤ ε * ‖ampApply Ξ s‖)
    (hx : ∀ i, x i ∈ M) (hε : 0 < ε) :
    ∃ A : StarSubalgebra ℂ (H →L[ℂ] H), FiniteDimensional ℂ A ∧ (∀ a ∈ A, a ∈ M) ∧
      ∀ i, ∃ a ∈ A, ‖ampApply Ξ (x i - a)‖ < ε := by
  set C : ℝ := ∑ i, ‖x i‖ + 1 with hC
  have hC0 : 0 < C := by positivity
  obtain ⟨q, hq, V, hV, hVx⟩ := exists_isNear hΞ hloc hx (half_pos hε)
    (δ := ε / 2 / C) (by positivity)
  obtain ⟨A, hA, hAM, hVA⟩ := hV.exists_starSubalgebra
  refine ⟨A, hA, hAM, fun i => ?_⟩
  obtain ⟨a, ha, hax⟩ := hVx i
  refine ⟨a, hVA a ha, ?_⟩
  have hqp := hV.isStarProjection
  have h1 : ‖ampApply Ξ q‖ ≤ 1 := (norm_ampApply_le Ξ q).trans (by
    rw [hΞ.norm_eq, mul_one]
    exact hqp.norm_le)
  have h2 : ‖ampApply Ξ (x i - (1 - q) * x i * (1 - q) - a)‖ ≤ ε / 2 := by
    rw [← mul_pow] at hax
    exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hax).trans
      (mul_le_of_le_one_right (half_pos hε).le h1)
  have h3 : ‖ampApply Ξ ((1 - q) * x i * (1 - q))‖ < ε / 2 := by
    have h4 : ‖(1 - q) * x i‖ ≤ C := ((norm_mul_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hqp.one_sub.norm_le)).trans
      ((Finset.single_le_sum (f := fun i => ‖x i‖) (fun i _ => norm_nonneg _)
        (Finset.mem_univ i)).trans (le_add_of_nonneg_right zero_le_one))
    calc ‖ampApply Ξ ((1 - q) * x i * (1 - q))‖ ≤ ‖(1 - q) * x i‖ * ‖ampApply Ξ (1 - q)‖ :=
          norm_ampApply_mul_left_le Ξ _ _
      _ ≤ C * ‖ampApply Ξ (1 - q)‖ := mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
      _ < C * (ε / 2 / C) := mul_lt_mul_of_pos_left hq hC0
      _ = ε / 2 := mul_div_cancel₀ _ hC0.ne'
  rw [show x i - a = (x i - (1 - q) * x i * (1 - q) - a) + (1 - q) * x i * (1 - q) by abel,
    ampApply_add]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- A von Neumann algebra with a trace that is the closure in trace norm of an increasing sequence
of finite-dimensional `*`-subalgebras is hyperfinite. -/
theorem isHyperfiniteB_of_dense (hΞ : M.IsTraceSeq Ξ) {S : ℕ → StarSubalgebra ℂ (H →L[ℂ] H)}
    (hS : Monotone S) (hfin : ∀ n, FiniteDimensional ℂ (S n)) (hSM : ∀ n, ∀ a ∈ S n, a ∈ M)
    (hd : ∀ x ∈ M, ∀ ε : ℝ, 0 < ε → ∃ n, ∃ a ∈ S n, ‖ampApply Ξ (x - a)‖ < ε) :
    M.IsHyperfiniteB := by
  refine ⟨S, hS, hfin, ?_⟩
  rw [WeakClosure.closure_image_iUnion S hS]
  set D := bicommutant (WeakClosure.chainUnion S hS) with hD
  have hDM : D ≤ M := bicommutant_le fun a ha => by
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 ha
    exact hSM n a hn
  -- an operator of norm at most one is the trace-norm limit of its expectations
  have hball : ∀ x ∈ M, ‖x‖ ≤ 1 → x ∈ D := fun x hx hx1 => by
    have hmem : ampApply Ξ x ∈ ampApply Ξ '' {h : H →L[ℂ] H | h ∈ D ∧ ‖h‖ ≤ 1} := by
      rw [← (isClosed_image_ampApply_ball D Ξ fun a ha => hΞ.faithful a (hDM ha)).closure_eq,
        Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨n, a, ha, h⟩ := hd x hx ε hε
      have := hfin n
      obtain ⟨y, hy, hyx, -, hbest⟩ := hΞ.exists_expectation (S n) (hSM n) hx
      refine ⟨_, ⟨y, ⟨mem_bicommutant_of_mem (Set.mem_iUnion.2 ⟨n, hy⟩), hyx.trans hx1⟩, rfl⟩, ?_⟩
      rw [dist_eq_norm, ← ampApply_sub]
      exact (hbest a ha).trans_lt h
    obtain ⟨y, ⟨hy, -⟩, hyx⟩ := hmem
    rwa [sub_eq_zero.1 (hΞ.faithful (x - y) (sub_mem hx (hDM hy)) (by
      rw [ampApply_sub, hyx, sub_self]))]
  refine congrArg _ (Set.Subset.antisymm (fun x hx => ?_) ((Set.centralizer_subset
    (Set.centralizer_subset (Set.iUnion_subset fun n a ha => hSM n a ha))).trans
      M.centralizer_centralizer.le))
  have hc : ((‖x‖ + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  refine mem_centralizer_centralizer_of_mem_bicommutant (A := WeakClosure.chainUnion S hS) ?_
  rw [← smul_inv_smul₀ hc x]
  refine D.smul_mem _ (hball _ (M.smul_mem _ hx) ?_)
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    inv_mul_le_one₀ (by positivity)]
  exact (lt_add_one _).le

/-- **Local matrix units imply hyperfiniteness.** A factor of type II₁ that is the closure in trace
norm of the span of a sequence is hyperfinite if there are approximating matrix units under every
non-zero projection. -/
theorem isHyperfiniteB_of_forall_local (hM : M.IsIIOneFactor) (hΞ : M.IsTraceSeq Ξ)
    (d : ℕ → H →L[ℂ] H) (hd : ∀ i, d i ∈ M)
    (hdense : ∀ x ∈ M, ∀ ε : ℝ, 0 < ε →
      ∃ a ∈ Submodule.span ℂ (Set.range d), ‖ampApply Ξ (x - a)‖ < ε)
    (hloc : ∀ p ∈ M, IsStarProjection p → p ≠ 0 → ∀ (m : ℕ) (x : Fin m → H →L[ℂ] H),
      (∀ i, x i ∈ M) → ∀ ε : ℝ, 0 < ε →
      ∃ (n : ℕ) (e : Fin n → Fin n → H →L[ℂ] H) (s : H →L[ℂ] H), IsMatrixUnitsOf e s ∧
        (∀ a b, e a b ∈ M) ∧ s ≠ 0 ∧ p * s = s ∧
        ∀ i, ∃ y ∈ unitsSpan e, ‖ampApply Ξ (p * x i * s - y)‖ ≤ ε * ‖ampApply Ξ s‖) :
    M.IsHyperfiniteB := by
  have hunits : ∀ (m : ℕ) (x : Fin m → H →L[ℂ] H), (∀ i, x i ∈ M) → ∀ (k₀ : ℕ) (ε : ℝ), 0 < ε →
      ∃ (k : ℕ) (e : (Fin k → Bool) → (Fin k → Bool) → H →L[ℂ] H), k₀ ≤ k ∧
        IsMatrixUnitsOf e 1 ∧ (∀ a b, e a b ∈ M) ∧
        ∀ i, ∃ y ∈ unitsSpan e, ‖ampApply Ξ (x i - y)‖ < ε := fun m x hx k₀ ε hε => by
    obtain ⟨A, hA, hAM, hAx⟩ := exists_starSubalgebra_near hΞ hloc hx (half_pos hε)
    choose a ha hax using hAx
    set C : ℝ := ∑ i, ‖a i‖ + 1 with hC
    have hC0 : 0 < C := by positivity
    obtain ⟨k, e, R, hk, he, heM, hRM, hR, hRε, hRA⟩ := hM.exists_dyadic_units_of_finiteDimensional
      hΞ A hAM k₀ (ε := (ε / 2 / C) ^ 2) (by positivity)
    refine ⟨k, e, hk, he, heM, fun i => ⟨(1 - R) * a i, (hRA _ (ha i)).2, ?_⟩⟩
    have h1 : ‖ampApply Ξ R‖ < ε / 2 / C :=
      norm_ampApply_lt_of_isStarProjection Ξ hR (by positivity) hRε
    have h2 : ‖ampApply Ξ (a i * R)‖ < ε / 2 :=
      calc ‖ampApply Ξ (a i * R)‖ ≤ ‖a i‖ * ‖ampApply Ξ R‖ := norm_ampApply_mul_left_le Ξ _ _
        _ ≤ C * ‖ampApply Ξ R‖ := mul_le_mul_of_nonneg_right
            ((Finset.single_le_sum (f := fun i => ‖a i‖) (fun i _ => norm_nonneg _)
              (Finset.mem_univ i)).trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _)
        _ < C * (ε / 2 / C) := mul_lt_mul_of_pos_left h1 hC0
        _ = ε / 2 := mul_div_cancel₀ _ hC0.ne'
    rw [show x i - (1 - R) * a i = (x i - a i) + a i * R by
      rw [← (hRA _ (ha i)).1, sub_mul, one_mul]; abel, ampApply_add]
    exact (norm_add_le _ _).trans_lt (by linarith [hax i])
  obtain ⟨E, hE, hEd⟩ := exists_isDyadicTower_of_refinement hM.2.1 hΞ
    (fun _ _ he hemem _ x hx _ hε => hΞ.exists_refinement_near_of hunits
      (fun _ _ he hemem _ hp hpp _ hj hpj _ hy =>
        hΞ.exists_isStarProjection_near he hemem hp hpp hj hpj hy)
      (fun _ hp _ hf hpp hff htr => hΞ.exists_partialIsometry_near hM.1 hp hf hpp hff htr)
      he hemem x hx hε) d hd
  refine isHyperfiniteB_of_dense hΞ (S := fun n => (hE.units n).starSubalgebra)
    (fun m n hmn a ha => (hE.units n).mem_starSubalgebra.2
      (hE.monotone_unitsSpan hmn ((hE.units m).mem_starSubalgebra.1 ha)))
    (fun n => inferInstance)
    (fun n a ha => mem_of_mem_unitsSpan (hE.mem n) ((hE.units n).mem_starSubalgebra.1 ha))
    fun x hx ε hε => ?_
  obtain ⟨a, ha, hxa⟩ := hdense x hx (ε / 2) (half_pos hε)
  obtain ⟨n, y, hy, hay⟩ := hE.exists_near_of_mem_span (s := Set.range d)
    (by rintro _ ⟨i, rfl⟩; exact hEd i) ha (ε / 2) (half_pos hε)
  refine ⟨n, y, (hE.units n).mem_starSubalgebra.2 hy, ?_⟩
  rw [show x - y = (x - a) + (a - y) by abel, ampApply_add]
  exact (norm_add_le _ _).trans_lt (by linarith)

end FurtherTheorems.FiniteIndex
