import Canon.Lemmas.Anyon.ProtocolProbability
import Mathlib.LinearAlgebra.Center

/-!
# Protocols that carry one isometry to another

An adaptive protocol that turns every unit state `E ψ` into `F ψ`, up to a phase that depends only
on the record, after a bounded expected number of measurements, carries the isometry `E` to the
isometry `F` in the sense of `TensorCat.Measurement.Carries`: the operator of each halted history
sends `E` to a multiple of `F`. This is the converse of `Anyon.exists_phase_of_carries_total`.

## Main results

* `Published.Links.ProtocolCarries.exists_eq_smul_of_forall_state`: a morphism that sends each
  state to a multiple of its image under an isometry is a multiple of the isometry.
* `Published.Links.ProtocolCarries.carries_of_forall_state`: the converse.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory Anyon Anyon.AdaptiveProtocol

namespace Published.Links.ProtocolCarries

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] {X Y : C}

/-- Morphisms that agree on the states of all total charges are equal. -/
theorem hom_ext_applyTotal {f g : X ⟶ Y} (h : ∀ ψ : TotalState X, applyTotal f ψ = applyTotal g ψ) :
    f = g := by
  classical
  obtain ⟨d⟩ := nonempty_isometricDecomposition X
  refine d.hom_ext fun a => ?_
  have := congrFun (h (Function.update 0 (d.cls a) (d.v a))) (d.cls a)
  simpa [applyTotal] using this

/-- A morphism that sends every state to a multiple of its image under an isometry `F` is a
multiple of `F`. -/
theorem exists_eq_smul_of_forall_state {A F : X ⟶ Y} (hF : F ≫ dagger F = 𝟙 X)
    (h : ∀ ψ : TotalState X, ∃ r : ℂ, applyTotal A ψ = r • applyTotal F ψ) :
    ∃ c : ℂ, A = c • F := by
  let T : TotalState X →ₗ[ℂ] TotalState X :=
    { toFun := applyTotal (A ≫ dagger F)
      map_add' := fun φ ψ => funext fun c => Preadditive.add_comp _ _ _ _ _ _
      map_smul' := fun r ψ => funext fun c => Linear.smul_comp _ _ _ _ _ _ }
  have key : ∀ (ψ : TotalState X) (r : ℂ), applyTotal A ψ = r • applyTotal F ψ → T ψ = r • ψ := by
    intro ψ r hr
    funext c
    have := congrFun hr c
    simp only [applyTotal, Pi.smul_apply] at this
    show ψ c ≫ A ≫ dagger F = r • ψ c
    rw [← Category.assoc, this, Linear.smul_comp, Category.assoc, hF, Category.comp_id]
  have hT : ∀ ψ, ¬LinearIndependent ℂ ![ψ, T ψ] := fun ψ hli => by
    obtain ⟨r, hr⟩ := h ψ
    have := (LinearIndependent.pair_iff.1 hli) r (-1) (by rw [key ψ r hr]; simp)
    exact one_ne_zero (neg_eq_zero.1 this.2)
  obtain ⟨c, hc⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent hT
  refine ⟨c, hom_ext_applyTotal fun ψ => ?_⟩
  obtain ⟨r, hr⟩ := h ψ
  have h1 : r • ψ = c • ψ := by rw [← key ψ r hr, hc]; rfl
  funext d
  have h2 := congrFun h1 d
  have h3 := congrFun hr d
  simp only [applyTotal, Pi.smul_apply] at h2 h3 ⊢
  rw [h3, ← Linear.smul_comp, h2, Linear.smul_comp, Linear.comp_smul]

/-- A protocol has stopped at the end of a halted history. -/
theorem next_eq_none_of_halted {Γ Z : Type*} : ∀ (h : List Z) (next : List Z → Option Γ),
    TensorCat.Measurement.Halted next h → next h = none
  | [], _, hh => hh
  | z :: h, next, hh => next_eq_none_of_halted h (TensorCat.Measurement.after next z) hh.2

/-- The squared norm of a state of all total charges is nonnegative. -/
theorem totalNormSq_nonneg (ψ : TotalState X) : 0 ≤ totalNormSq ψ := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  let _ := Fintype.ofFinite (SimpleClass C)
  rw [totalNormSq_eq_sum]
  exact Finset.sum_nonneg fun c _ => stateNormSq_nonneg _

/-- Only the zero state has norm zero. -/
theorem totalNormSq_eq_zero_iff (ψ : TotalState X) : totalNormSq ψ = 0 ↔ ψ = 0 := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  let _ := Fintype.ofFinite (SimpleClass C)
  rw [totalNormSq_eq_sum, Finset.sum_eq_zero_iff_of_nonneg fun c _ => stateNormSq_nonneg _]
  simp [stateNormSq_eq_zero_iff, funext_iff]

/-- The squared norm scales as the square of the absolute value. -/
theorem totalNormSq_smul (z : ℂ) (ψ : TotalState X) :
    totalNormSq (z • ψ) = ‖z‖ ^ 2 * totalNormSq ψ := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  let _ := Fintype.ofFinite (SimpleClass C)
  simp only [totalNormSq_eq_sum, Pi.smul_apply, stateNormSq_smul, Finset.mul_sum]

/-- An isometry keeps the squared norm. -/
theorem totalNormSq_applyTotal {E : X ⟶ Y} (hE : E ≫ dagger E = 𝟙 X) (ψ : TotalState X) :
    totalNormSq (applyTotal E ψ) = totalNormSq ψ := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  let _ := Fintype.ofFinite (SimpleClass C)
  rw [totalNormSq_eq_sum, totalNormSq_eq_sum]
  exact Finset.sum_congr rfl fun c _ => stateNormSq_comp_isometry _ hE

/-- Every state is a multiple of a unit state. -/
theorem exists_unit_smul (ψ : TotalState X) (hψ : ψ ≠ 0) :
    ∃ (φ : TotalState X) (s : ℂ), totalNormSq φ = 1 ∧ ψ = s • φ := by
  have h0 : 0 < totalNormSq ψ :=
    (totalNormSq_nonneg ψ).lt_of_ne fun h => hψ ((totalNormSq_eq_zero_iff ψ).1 h.symm)
  have hs : (Real.sqrt (totalNormSq ψ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 h0).ne'
  refine ⟨(Real.sqrt (totalNormSq ψ) : ℂ)⁻¹ • ψ, Real.sqrt (totalNormSq ψ), ?_, ?_⟩
  · rw [totalNormSq_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs,
      Real.sq_sqrt h0.le, inv_mul_cancel₀ h0.ne']
  · rw [smul_smul, mul_inv_cancel₀ hs, one_smul]

variable {M O : Type*} [Fintype O] {meas : M → O → (Y ⟶ Y)} {p : AdaptiveProtocol M O}
  {E F : X ⟶ Y}

/-- If a protocol compresses along the isometry `E` to the scalar `a`, this scalar is the
probability that it has not halted, in each unit state `E ψ`. -/
theorem notHaltedProbability_eq_of_alive (hm : TensorCat.Measurement.IsMeasurement meas)
    (hE : E ≫ dagger E = 𝟙 X) {k : ℕ} {a : ℝ}
    (hal : E ≫ TensorCat.Measurement.alive meas p.next k ≫ dagger E = (a : ℂ) • 𝟙 X)
    {ψ : TotalState X} (hψ : totalNormSq ψ = 1) :
    p.notHaltedProbability totalInner (fun m o w => applyTotal (meas m o) w) k
      (applyTotal E ψ) = a ∧ 0 ≤ a := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  let _ := Fintype.ofFinite (SimpleClass C)
  have hact : ∀ (m : M) (o : O) (z : ℂ) (w : TotalState Y),
      applyTotal (meas m o) (z • w) = z • applyTotal (meas m o) w :=
    fun m o z w => funext fun c => Linear.smul_comp _ _ _ _ _ _
  have hweight := notHaltedProbability_eq totalNormSq_nonneg totalNormSq_eq_zero_iff
    totalNormSq_smul hact (fun m o w => re_totalInner_applyTotal w
      ⟨hm.dagger_eq m o, hm.comp_self m o⟩) p k ((totalNormSq_applyTotal hE ψ).trans hψ)
  have h1 : notHaltedWeight totalNormSq (fun m o w => applyTotal (meas m o) w) p k
      (applyTotal E ψ) = a := by
    calc _ = ∑ c, notHaltedWeight stateNormSq (fun m o w => w ≫ meas m o) p k (ψ c ≫ E) := by
          rw [notHaltedWeight]
          simp only [notHaltedWeight, applyHistory_applyTotal, totalNormSq_eq_sum,
            applyHistory_comp, applyTotal]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun f _ => by split_ifs <;> simp
      _ = a := by
          rw [totalNormSq_eq_sum] at hψ
          rw [Finset.sum_congr rfl fun c _ => notHaltedWeight_comp hal (ψ c), ← Finset.mul_sum,
            hψ, mul_one]
  refine ⟨hweight.trans h1, ?_⟩
  rw [← h1, notHaltedWeight]
  exact Finset.sum_nonneg fun f _ => by split_ifs <;> simp [totalNormSq_nonneg]

/-- **Carrying isometries.** If, over the unit states `ψ`, the expected number of measurements of a
protocol started in `E ψ` is bounded, and if on halting it always leaves `F ψ` up to a phase that
depends only on the record, then the protocol carries the isometry `E` to the isometry `F`. -/
theorem carries_of_forall_state (hm : TensorCat.Measurement.IsMeasurement meas)
    (hE : E ≫ dagger E = 𝟙 X) (hF : F ≫ dagger F = 𝟙 X) {θ : List O → ℝ}
    (hB : (⨆ ψ : {ψ : TotalState X // totalNormSq ψ = 1},
      p.expectedSteps totalInner (fun m o w => applyTotal (meas m o) w) (applyTotal E ψ.1)) < ⊤)
    (h : ∀ ψ : TotalState X, totalNormSq ψ = 1 → ∀ r,
      p.HaltsWith totalInner (fun m o w => applyTotal (meas m o) w) r (applyTotal E ψ) →
        p.finalState totalInner (fun m o w => applyTotal (meas m o) w) r (applyTotal E ψ) =
          Complex.exp ((θ r : ℂ) * Complex.I) • applyTotal F ψ) :
    TensorCat.Measurement.Carries meas p.next E F := by
  have hact : ∀ (m : M) (o : O) (z : ℂ) (w : TotalState Y),
      applyTotal (meas m o) (z • w) = z • applyTotal (meas m o) w :=
    fun m o z w => funext fun c => Linear.smul_comp _ _ _ _ _ _
  have hproj : ∀ (m : M) (o : O) (w : TotalState Y), (totalInner w (applyTotal (meas m o) w)).re =
      totalNormSq (applyTotal (meas m o) w) := fun m o w =>
    re_totalInner_applyTotal w ⟨hm.dagger_eq m o, hm.comp_self m o⟩
  -- The operator of a halted history sends `E` to a multiple of `F`.
  have hhist : ∀ r, TensorCat.Measurement.Halted p.next r →
      ∃ c : ℂ, E ≫ TensorCat.Measurement.history meas p.next r = c • F := by
    intro r hr
    refine exists_eq_smul_of_forall_state hF fun ψ => ?_
    by_cases hψ : ψ = 0
    · subst hψ
      exact ⟨0, funext fun c => by simp [applyTotal]⟩
    obtain ⟨φ, s, hφ, rfl⟩ := exists_unit_smul ψ hψ
    have hunit := (totalNormSq_applyTotal hE φ).trans hφ
    have heq : applyHistory (fun m o w => applyTotal (meas m o) w) p r (applyTotal E φ) =
        applyTotal (E ≫ TensorCat.Measurement.history meas p.next r) φ := by
      rw [applyHistory_applyTotal]
      exact funext fun c => Category.assoc _ _ _
    suffices hc : ∃ c : ℂ, applyTotal (E ≫ TensorCat.Measurement.history meas p.next r) φ =
        c • applyTotal F φ by
      obtain ⟨c, hc⟩ := hc
      refine ⟨c, funext fun d => ?_⟩
      have := congrFun hc d
      simp only [applyTotal, Pi.smul_apply, Linear.smul_comp] at this ⊢
      rw [this, smul_comm]
    by_cases h0 : applyTotal (E ≫ TensorCat.Measurement.history meas p.next r) φ = 0
    · exact ⟨0, by rw [h0, zero_smul]⟩
    have hpos : 0 < totalNormSq
        (applyHistory (fun m o w => applyTotal (meas m o) w) p r (applyTotal E φ)) := by
      rw [heq]
      exact (totalNormSq_nonneg _).lt_of_ne fun h => h0 ((totalNormSq_eq_zero_iff _).1 h.symm)
    have hfin := h φ hφ r ⟨next_eq_none_of_halted r _ hr, by
      rwa [probability_eq totalNormSq_nonneg totalNormSq_eq_zero_iff totalNormSq_smul hact hproj
        r p _ hunit]⟩
    rw [finalState_eq totalNormSq_nonneg totalNormSq_eq_zero_iff totalNormSq_smul hact hproj
      r p _ hunit hpos, heq] at hfin
    rw [heq] at hpos
    refine ⟨Real.sqrt (totalNormSq (applyTotal
      (E ≫ TensorCat.Measurement.history meas p.next r) φ)) *
        Complex.exp ((θ r : ℂ) * Complex.I), ?_⟩
    rw [mul_smul, ← hfin, smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (Real.sqrt_pos.2 hpos).ne', Complex.ofReal_one, one_smul]
  refine ⟨hhist, ?_⟩
  -- The operators of not having halted compress to scalars.
  choose r hr0 hr using fun j => TensorCat.Measurement.exists_finish_eq meas j p.next E hhist
  have hal : ∀ k, E ≫ TensorCat.Measurement.alive meas p.next k ≫ dagger E =
      ((1 - ∑ j ∈ Finset.range (k + 1), r j : ℝ) : ℂ) • 𝟙 X := by
    intro k
    have hsum := congrArg (fun m => E ≫ m ≫ dagger E)
      (TensorCat.Measurement.sum_finish_add_alive hm k p.next)
    simp only [Preadditive.comp_add, Preadditive.add_comp, Preadditive.sum_comp,
      Preadditive.comp_sum, hr, Category.id_comp, hF, hE, ← Finset.sum_smul] at hsum
    rw [← eq_sub_iff_add_eq'] at hsum
    rw [hsum, Complex.ofReal_sub, sub_smul]
    simp
  by_cases hX : ∃ ψ : TotalState X, totalNormSq ψ = 1
  · obtain ⟨ψ, hψ⟩ := hX
    have hprob := fun k => notHaltedProbability_eq_of_alive hm hE (hal k) hψ
    refine ⟨_, (⨆ ψ : {ψ : TotalState X // totalNormSq ψ = 1}, p.expectedSteps totalInner
      (fun m o w => applyTotal (meas m o) w) (applyTotal E ψ.1)).toReal, fun k => (hprob k).2,
      fun N => ?_, hal⟩
    rw [← ENNReal.ofReal_le_iff_le_toReal hB.ne,
      ENNReal.ofReal_sum_of_nonneg fun k _ => (hprob k).2]
    refine le_trans ?_ (le_iSup (fun ψ : {ψ : TotalState X // totalNormSq ψ = 1} =>
      p.expectedSteps totalInner (fun m o w => applyTotal (meas m o) w) (applyTotal E ψ.1)) ⟨ψ, hψ⟩)
    rw [expectedSteps_eq_tsum]
    simp only [(hprob _).1]
    exact ENNReal.sum_le_tsum _
  · have h0 : 𝟙 X = 0 := hom_ext_applyTotal fun ψ => by
      have : ψ = 0 := by
        by_contra hne
        obtain ⟨φ, -, hφ, -⟩ := exists_unit_smul ψ hne
        exact hX ⟨φ, hφ⟩
      subst this
      exact funext fun c => by simp [applyTotal]
    refine ⟨fun _ => 0, 0, fun _ => le_rfl, by simp, fun k => ?_⟩
    rw [hal, h0, smul_zero, smul_zero]

end Published.Links.ProtocolCarries
