/-
The turn of a homotopy of vectors, a function that sees how spinors are carried along.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.SpinorLift

/-!
# The turn of a homotopy

A family of homotopies of vectors of `ℝ × ℂ` without zeros carries the spinors of its first vectors
to spinors of its last ones, linearly and, over a compact set, continuously.  The trace of this map,
put after the projection to the spinors of the first vector, is the turn of the homotopy.  It is one
where the homotopy stands still, and zero only where the last vector is opposite to the first one.

## Main results

* `FurtherNotions.SuturedTransfer.IsTurn`, `FurtherNotions.SuturedTransfer.exists_isTurn`: the turn.
* `FurtherNotions.SuturedTransfer.IsTurn.ne_zero`: its zeros.
* `FurtherNotions.SuturedTransfer.IsTurn.exists_mul_snd`,
  `FurtherNotions.SuturedTransfer.IsTurn.exists_mul_conj_snd`: the turn near its zeros.

-/

open Set Metric Function PoleDegree EulerVect ComplexConjugate FloerAnalysis.SpinClass
open scoped Real

noncomputable section

namespace FurtherNotions.SuturedTransfer

/-- The projection to the spinors of a vector is linear. -/
def snapMap (v : ℝ × ℂ) : (ℂ × ℂ) →L[ℂ] ℂ × ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := snap v
      map_add' := fun s t => by
        ext <;> simp only [snap, project, Prod.fst_add, Prod.snd_add] <;> ring
      map_smul' := fun c s => by
        ext <;> simp only [snap, project, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          RingHom.id_apply] <;> ring }

theorem snapMap_apply (v : ℝ × ℂ) (s : ℂ × ℂ) : snapMap v s = snap v s := rfl

/-- The projection to the line of a spinor. -/
theorem snap_eq_of_isSpinor {v : ℝ × ℂ} (hv : v ≠ 0) {s : ℂ × ℂ} (h : IsSpinor v s) (hs : s ≠ 0)
    (t : ℂ × ℂ) : snap v t = ((conj s.1 * t.1 + conj s.2 * t.2) /
      (s.1 * conj s.1 + s.2 * conj s.2)) • s := by
  have hl : ((2 * len v : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (mul_ne_zero two_ne_zero (len_pos hv).ne')
  have h1 := eq_spinorFactor hv h hs (isSpinor_snap v t)
  have h2 : spinorFactor s (snap v t) = (conj s.1 * t.1 + conj s.2 * t.2) /
      (s.1 * conj s.1 + s.2 * conj s.2) := by
    rw [spinorFactor]
    congr 1
    have e1 := congrArg conj h.1
    have e2 := congrArg conj h.2
    simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal] at e1 e2
    simp only [snap, project]
    field_simp
    push_cast at e1 e2 ⊢
    linear_combination t.1 * e1 + t.2 * e2
  rw [h2] at h1
  exact h1

/-- The projections to the spinors of a continuous family vary continuously. -/
theorem continuousOn_snapMap {X : Type*} [TopologicalSpace X] {K : Set X} {g : X → ℝ × ℂ}
    (hg : ContinuousOn g K) (h0 : ∀ x ∈ K, g x ≠ 0) : ContinuousOn (fun x => snapMap (g x)) K :=
  continuousOn_clm_apply.2 fun _ => continuousOn_snap hg continuousOn_const h0

/-- The function `τ` is a turn of the homotopies `f` over `K`. -/
structure IsTurn {X : Type*} [TopologicalSpace X] (K : Set X) (f : ℝ × X → ℝ × ℂ) (τ : X → ℂ) :
    Prop where
  /-- The turn is continuous. -/
  continuousOn : ContinuousOn τ K
  /-- The turn is one where the homotopy stands still. -/
  eq_one : ∀ x ∈ K, (∀ t ∈ Icc (0 : ℝ) 1, f (t, x) = f (0, x)) → τ x = 1
  /-- The turn is the product of the spinors of the first and of the last vectors, up to a factor
  without zeros. -/
  exists_factor : ∀ (A : Set X) (s s' : X → ℂ × ℂ), A ⊆ K → ContinuousOn s A → ContinuousOn s' A →
    (∀ x ∈ A, IsSpinor (f (0, x)) (s x) ∧ s x ≠ 0) →
    (∀ x ∈ A, IsSpinor (f (1, x)) (s' x) ∧ s' x ≠ 0) →
    ∃ μ : X → ℂ, ContinuousOn μ A ∧ (∀ x ∈ A, μ x ≠ 0) ∧
      ∀ x ∈ A, τ x = μ x * (conj (s x).1 * (s' x).1 + conj (s x).2 * (s' x).2)

/-- **The turn of a homotopy** exists over a compact set. -/
theorem exists_isTurn {X : Type*} [PseudoMetricSpace X] {K : Set X} (hK : IsCompact K)
    {f : ℝ × X → ℝ × ℂ} (hf : ContinuousOn f (Icc 0 1 ×ˢ K))
    (h0 : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ K, f p ≠ 0) : ∃ τ, IsTurn K f τ := by
  have hu : ContinuousOn (fun p => unit (f p)) (Icc (0 : ℝ) 1 ×ˢ K) :=
    ((continuous_len.comp_continuousOn hf).inv₀ fun p hp => (len_pos (h0 p hp)).ne').smul hf
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc.prod hK).uniformContinuousOn_of_continuous hu) (1 / 2) one_half_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hmem : ∀ k ≤ N, (k : ℝ) / N ∈ Icc (0 : ℝ) 1 := fun k hk =>
    ⟨by positivity, by rw [div_le_one hNpos]; exact_mod_cast hk⟩
  have hat : ∀ k ≤ N, ContinuousOn (fun x => f (k / N, x)) K := fun k hk =>
    hf.comp (by fun_prop) fun x hx => ⟨hmem k hk, hx⟩
  have h00 : ∀ x ∈ K, f (0, x) ≠ 0 := fun x hx => h0 _ ⟨left_mem_Icc.2 zero_le_one, hx⟩
  -- the spinors are carried in small steps
  have key : ∀ k ≤ N, ∃ B : X → (ℂ × ℂ) →L[ℂ] ℂ × ℂ, ContinuousOn B K ∧
      (∀ x ∈ K, ∀ s, IsSpinor (f (0, x)) s → s ≠ 0 →
        IsSpinor (f (k / N, x)) (B x s) ∧ B x s ≠ 0) ∧
      (∀ x ∈ K, ∀ s, B x s = B x (snap (f (0, x)) s)) ∧
      ∀ x ∈ K, (∀ t ∈ Icc (0 : ℝ) 1, f (t, x) = f (0, x)) → B x = snapMap (f (0, x)) := by
    intro k
    induction k with
    | zero =>
      refine fun _ => ⟨fun x => snapMap (f (0, x)), ?_, fun x hx s hs hs0 => ?_, fun x hx s => ?_,
        fun _ _ _ => rfl⟩
      · simpa using continuousOn_snapMap (hat 0 (Nat.zero_le _)) fun x hx => by simpa using h00 x hx
      · rw [snapMap_apply, snap_eq_self (h00 x hx) hs]
        simpa using ⟨hs, hs0⟩
      · rw [snapMap_apply, snapMap_apply, snap_eq_self (h00 x hx) (isSpinor_snap _ _)]
    | succ k ih =>
      intro hk
      have hk' : k ≤ N := Nat.le_of_succ_le hk
      obtain ⟨B, hB, hBs, hBp, hBc⟩ := ih hk'
      refine ⟨fun x => (snapMap (f ((k + 1 : ℕ) / N, x))).comp (B x),
        (continuousOn_snapMap (hat _ hk) fun x hx => h0 _ ⟨hmem _ hk, hx⟩).clm_comp hB,
        fun x hx s hs hs0 => ?_, fun x hx s => ?_, fun x hx hst => ?_⟩
      · obtain ⟨h1, h2⟩ := hBs x hx s hs hs0
        refine ⟨isSpinor_snap _ _, snap_ne_zero (h0 _ ⟨hmem k hk', hx⟩) (h0 _ ⟨hmem _ hk, hx⟩)
          h1 h2 (hunif _ ⟨hmem k hk', hx⟩ _ ⟨hmem _ hk, hx⟩ ?_)⟩
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
        have e : (k : ℝ) / N - ((k + 1 : ℕ) : ℝ) / N = -(1 / N) := by
          push_cast; ring
        rw [e, abs_neg, abs_of_pos (by positivity), div_lt_iff₀ hNpos]
        rw [div_lt_iff₀ hδ] at hN
        linarith
      · simp only [ContinuousLinearMap.comp_apply]
        rw [hBp x hx s]
      · refine ContinuousLinearMap.ext fun s => ?_
        simp only [ContinuousLinearMap.comp_apply, hBc x hx hst, hst _ (hmem _ hk), snapMap_apply]
        exact snap_eq_self (h00 x hx) (isSpinor_snap _ _)
  obtain ⟨B, hB, hBs, hBp, hBc⟩ := key N le_rfl
  rw [div_self hNpos.ne'] at hBs
  refine ⟨fun x => (B x (1, 0)).1 + (B x (0, 1)).2,
    (hB.clm_apply continuousOn_const).fst.add (hB.clm_apply continuousOn_const).snd,
    fun x hx hst => ?_, fun A s s' hAK hs hs' hsx hsx' => ?_⟩
  · have hl : ((2 * len (f (0, x)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (mul_ne_zero two_ne_zero (len_pos (h00 x hx)).ne')
    simp only [hBc x hx hst, snapMap_apply, snap, project]
    field_simp
    push_cast
    ring
  · have hBsc : ContinuousOn (fun x => B x (s x)) A := (hB.mono hAK).clm_apply hs
    have hn : ∀ x ∈ A, (s x).1 * conj (s x).1 + (s x).2 * conj (s x).2 ≠ 0 := fun x hx =>
      sum_conj_ne_zero (hsx x hx).2
    refine ⟨fun x => spinorFactor (s' x) (B x (s x)) /
        ((s x).1 * conj (s x).1 + (s x).2 * conj (s x).2),
      (continuousOn_spinorFactor hs' hBsc fun x hx => (hsx' x hx).2).div
        ((hs.fst.mul (Complex.continuous_conj.comp_continuousOn hs.fst)).add
          (hs.snd.mul (Complex.continuous_conj.comp_continuousOn hs.snd))) hn,
      fun x hx => div_ne_zero (fun e => ?_) (hn x hx), fun x hx => ?_⟩
    · obtain ⟨h1, h2⟩ := hBs x (hAK hx) _ (hsx x hx).1 (hsx x hx).2
      have := eq_spinorFactor (h0 _ ⟨right_mem_Icc.2 zero_le_one, hAK hx⟩) (hsx' x hx).1
        (hsx' x hx).2 h1
      rw [e, zero_mul, zero_mul] at this
      exact h2 this
    · obtain ⟨h1, h2⟩ := hBs x (hAK hx) _ (hsx x hx).1 (hsx x hx).2
      have e := eq_spinorFactor (h0 _ ⟨right_mem_Icc.2 zero_le_one, hAK hx⟩) (hsx' x hx).1
        (hsx' x hx).2 h1
      have hcol : ∀ t, B x t = ((conj (s x).1 * t.1 + conj (s x).2 * t.2) /
          ((s x).1 * conj (s x).1 + (s x).2 * conj (s x).2)) • B x (s x) := fun t => by
        rw [hBp x (hAK hx) t, snap_eq_of_isSpinor (h00 x (hAK hx)) (hsx x hx).1 (hsx x hx).2,
          map_smul]
      beta_reduce
      generalize spinorFactor (s' x) (B x (s x)) = μ at e ⊢
      rw [hcol (1, 0), hcol (0, 1), e]
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      field_simp
      ring

/-- Orthogonal spinors belong to opposite vectors. -/
theorem eq_neg_smul_of_orthogonal {v v' : ℝ × ℂ} {s s' : ℂ × ℂ} (hv : v ≠ 0) (h : IsSpinor v s)
    (hs : s ≠ 0) (h' : IsSpinor v' s') (hs' : s' ≠ 0)
    (ho : conj s.1 * s'.1 + conj s.2 * s'.2 = 0) : v' = -((len v' / len v) • v) := by
  have hl : (len v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (len_pos hv).ne'
  have hn := mul_ne_zero (sum_conj_ne_zero hs) (sum_conj_ne_zero hs')
  have ho' := congrArg conj ho
  simp only [map_add, map_mul, Complex.conj_conj, map_zero] at ho'
  obtain ⟨e1, e2⟩ := h.eq
  obtain ⟨e1', e2'⟩ := h'.eq
  have k1 : (v'.1 : ℂ) * len v = -(len v' * v.1) := mul_right_cancel₀ hn (by
    linear_combination (s.1 * conj s.1 + s.2 * conj s.2) * (len v : ℂ) * e1' +
      (s'.1 * conj s'.1 + s'.2 * conj s'.2) * (len v' : ℂ) * e1 +
      2 * (len v : ℂ) * len v' * (s.1 * conj s'.1 * ho - conj s.2 * s'.2 * ho'))
  have k2 : v'.2 * len v = -(len v' * v.2) := mul_right_cancel₀ hn (by
    linear_combination (s.1 * conj s.1 + s.2 * conj s.2) * (len v : ℂ) * e2' +
      (s'.1 * conj s'.1 + s'.2 * conj s'.2) * (len v' : ℂ) * e2 +
      2 * (len v : ℂ) * len v' * (conj s'.1 * s.2 * ho + conj s.1 * s'.2 * ho'))
  refine Prod.ext (Complex.ofReal_injective ?_) ?_
  · simp only [Prod.fst_neg, Prod.smul_fst, smul_eq_mul]
    push_cast
    field_simp
    linear_combination k1
  · simp only [Prod.snd_neg, Prod.smul_snd, Complex.real_smul]
    push_cast
    field_simp
    linear_combination k2

/-- A vector which is not zero has a spinor. -/
theorem exists_isSpinor {v : ℝ × ℂ} (hv : v ≠ 0) : ∃ s, IsSpinor v s ∧ s ≠ 0 := by
  obtain ⟨s, -, hs⟩ := exists_hasPoleDegree_lift (f := fun _ => v) continuousOn_const fun _ _ => hv
  exact ⟨s 0, hs 0 (by simp)⟩

/-- A vector that is no multiple of the pole has the spinor `(c̄, |v| - a)`. -/
theorem isSpinor_conj {v : ℝ × ℂ} : IsSpinor v (conj v.2, ((len v - v.1 : ℝ) : ℂ)) :=
  ⟨by ring, by rw [mul_conj_snd]⟩

/-- The pole and its positive multiples have the spinor `(1, 0)`. -/
theorem isSpinor_one {v : ℝ × ℂ} (h1 : 0 ≤ v.1) (h2 : v.2 = 0) : IsSpinor v (1, 0) := by
  have : len v = v.1 := by rw [len, h2, norm_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq h1]
  exact ⟨by simp [this], by simp [h2]⟩

variable {X : Type*} [TopologicalSpace X] {K : Set X} {f : ℝ × X → ℝ × ℂ} {τ : X → ℂ}

/-- The turn is zero only where the last vector is opposite to the first one. -/
theorem IsTurn.ne_zero (h : IsTurn K f τ) {x : X} (hx : x ∈ K) (h0 : f (0, x) ≠ 0)
    (h1 : f (1, x) ≠ 0) (hopp : ∀ r : ℝ, 0 < r → f (1, x) ≠ -(r • f (0, x))) : τ x ≠ 0 := by
  obtain ⟨s, hs, hs0⟩ := exists_isSpinor h0
  obtain ⟨s', hs', hs0'⟩ := exists_isSpinor h1
  obtain ⟨μ, -, hμ, e⟩ := h.exists_factor {x} (fun _ => s) (fun _ => s') (singleton_subset_iff.2 hx)
    continuousOn_const continuousOn_const (by rintro _ rfl; exact ⟨hs, hs0⟩)
    (by rintro _ rfl; exact ⟨hs', hs0'⟩)
  rw [e x rfl]
  exact mul_ne_zero (hμ x rfl) fun ho => hopp _ (div_pos (len_pos h1) (len_pos h0))
    (eq_neg_smul_of_orthogonal h0 hs hs0 hs' hs0' ho)

/-- Where the last vector is the pole and the first one is not, the turn is the second coordinate of
the first vector, up to a factor without zeros. -/
theorem IsTurn.exists_mul_snd (h : IsTurn K f τ) {A : Set X} (hA : A ⊆ K)
    (hf : ContinuousOn (fun x => f (0, x)) A) (h0 : ∀ x ∈ A, (f (0, x)).1 < len (f (0, x)))
    (h1 : ∀ x ∈ A, 0 ≤ (f (1, x)).1 ∧ (f (1, x)).2 = 0) :
    ∃ μ : X → ℂ, ContinuousOn μ A ∧ (∀ x ∈ A, μ x ≠ 0) ∧
      ∀ x ∈ A, τ x = μ x * (f (0, x)).2 := by
  obtain ⟨μ, hμ, hμ0, e⟩ := h.exists_factor A
    (fun x => (conj (f (0, x)).2, ((len (f (0, x)) - (f (0, x)).1 : ℝ) : ℂ))) (fun _ => (1, 0)) hA
    ((Complex.continuous_conj.comp_continuousOn hf.snd).prodMk
      (Complex.continuous_ofReal.comp_continuousOn
        ((continuous_len.comp_continuousOn hf).sub hf.fst))) continuousOn_const
    (fun x hx => ⟨isSpinor_conj, fun e => (sub_pos.2 (h0 x hx)).ne'
      (Complex.ofReal_eq_zero.1 (congrArg Prod.snd e))⟩)
    (fun x hx => ⟨isSpinor_one (h1 x hx).1 (h1 x hx).2, by simp⟩)
  exact ⟨μ, hμ, hμ0, fun x hx => by simp [e x hx]⟩

/-- Where the first vector is the pole and the last one is not, the turn is the conjugate of the
second coordinate of the last vector, up to a factor without zeros. -/
theorem IsTurn.exists_mul_conj_snd (h : IsTurn K f τ) {A : Set X} (hA : A ⊆ K)
    (hf : ContinuousOn (fun x => f (1, x)) A) (h1 : ∀ x ∈ A, (f (1, x)).1 < len (f (1, x)))
    (h0 : ∀ x ∈ A, 0 ≤ (f (0, x)).1 ∧ (f (0, x)).2 = 0) :
    ∃ μ : X → ℂ, ContinuousOn μ A ∧ (∀ x ∈ A, μ x ≠ 0) ∧
      ∀ x ∈ A, τ x = μ x * conj (f (1, x)).2 := by
  obtain ⟨μ, hμ, hμ0, e⟩ := h.exists_factor A (fun _ => (1, 0))
    (fun x => (conj (f (1, x)).2, ((len (f (1, x)) - (f (1, x)).1 : ℝ) : ℂ))) hA continuousOn_const
    ((Complex.continuous_conj.comp_continuousOn hf.snd).prodMk
      (Complex.continuous_ofReal.comp_continuousOn
        ((continuous_len.comp_continuousOn hf).sub hf.fst)))
    (fun x hx => ⟨isSpinor_one (h0 x hx).1 (h0 x hx).2, by simp⟩)
    (fun x hx => ⟨isSpinor_conj, fun e => (sub_pos.2 (h1 x hx)).ne'
      (Complex.ofReal_eq_zero.1 (congrArg Prod.snd e))⟩)
  exact ⟨μ, hμ, hμ0, fun x hx => by simp [e x hx]⟩

end FurtherNotions.SuturedTransfer

end
