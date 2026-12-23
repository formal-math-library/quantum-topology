/-
Scalar one-forms on Teichmüller space as Hitchin connections for the group SU(1).
-/
import Canon.Lemmas.FurtherNotions.HexagonFamily.Family
import Canon.Lemmas.QuantumRep.SUnRankOne

/-!
# A one-form on Teichmüller space that is not closed

On Teichmüller space in genus two the squared traces `f` and `g` of two elements of the surface
group vary independently, so the one-form `f dg` is not closed.  For `n = 1`, where the moduli
space is a point, its multiples of the identity are operators of the connection of the projectivised
Verlinde bundle, but no family of sections that are not zero has it as its logarithmic derivative.

## Main definitions and results

* `FurtherNotions.HexagonFamily.traceForm`: the one-form `f dg`.
* `FurtherNotions.HexagonFamily.isProjectiveHitchinConnection_formOperator`
* `FurtherNotions.HexagonFamily.not_hasDerivAt_formOperator`: the bundle itself has no covariantly
  constant section.
-/

open FlatConnection QuantumRep.SUn
open scoped ContDiff Manifold MatrixGroups

noncomputable section

namespace FurtherNotions.HexagonFamily

/-- The squared traces at two markings of one point of Teichmüller space agree. -/
theorem trace_sq_eq {g : ℕ} {h h' : SurfaceGroupExtension g →* SL(2, ℝ)}
    (e : SameMarkedStructure h h') (x : SurfaceGroupExtension g) :
    (h' x).1.trace ^ 2 = (h x).1.trace ^ 2 := by
  obtain ⟨-, -, b, hb⟩ := e
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective _ b
  have hx : QuotientGroup.mk' (Subgroup.center SL(2, ℝ)) (a * h x * a⁻¹) =
      QuotientGroup.mk' _ (h' x) := by
    rw [map_mul, map_mul, map_inv]
    exact (hb x).symm
  obtain ⟨c, hc, hac⟩ := (QuotientGroup.mk'_eq_mk' _).1 hx
  obtain ⟨r, hr, hrc⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hc
  have h1 : (a * h x * a⁻¹).1.trace = (h x).1.trace := by
    rw [mul_assoc, Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
      ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_right]
  have h2 : (h' x).1.trace = r * (h x).1.trace := by
    rw [← hac, Matrix.SpecialLinearGroup.coe_mul, ← hrc, Matrix.scalar_apply,
      ← Matrix.smul_one_eq_diagonal, mul_smul_comm, mul_one, Matrix.trace_smul, h1, smul_eq_mul]
  rw [h2, mul_pow, show r ^ 2 = 1 from hr, one_mul]

/-- The one-form `f dg` for the squared traces `f` of `b₂b₁a₁` and `g` of `b₂`. -/
def traceForm (h : SurfaceGroupExtension 2 →* SL(2, ℝ))
    (v : Fin 2 × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (markedGenerator h (1, 1) * markedGenerator h (0, 1) * markedGenerator h (0, 0)).1.trace ^ 2 *
    (2 * (markedGenerator h (1, 1)).1.trace * (v (1, 1)).trace)

/-- On a velocity the second factor is the derivative of the squared trace. -/
theorem hasDerivAt_trace_sq {c : ℝ → SurfaceGroupExtension 2 →* SL(2, ℝ)}
    (hc : IsSmoothMarkingCurve c) (t : ℝ) :
    HasDerivAt (fun τ => (markedGenerator (c τ) (1, 1)).1.trace ^ 2)
      (2 * (markedGenerator (c t) (1, 1)).1.trace * (markingVelocity c t (1, 1)).trace) t := by
  have h : ∀ i j, HasDerivAt (fun τ => (markedGenerator (c τ) (1, 1)).1 i j)
      (markingVelocity c t (1, 1) i j) t := fun i j =>
    ((hc.2 (1, 1) i j).differentiable (by simp)).differentiableAt.hasDerivAt
  have h2 := ((h 0 0).add (h 1 1)).pow 2
  simp only [Matrix.trace_fin_two]
  refine h2.congr_deriv ?_
  simp

/-- The one-form is the same on two curves of markings that give one path in Teichmüller space. -/
theorem traceForm_congr {c c' : ℝ → SurfaceGroupExtension 2 →* SL(2, ℝ)}
    (hc : IsSmoothMarkingCurve c) (hc' : IsSmoothMarkingCurve c')
    (e : ∀ t, SameMarkedStructure (c t) (c' t)) (t : ℝ) :
    traceForm (c' t) (markingVelocity c' t) = traceForm (c t) (markingVelocity c t) := by
  have h1 := hasDerivAt_trace_sq hc t
  have h2 := hasDerivAt_trace_sq hc' t
  rw [show (fun τ => (markedGenerator (c' τ) (1, 1)).1.trace ^ 2) =
    fun τ => (markedGenerator (c τ) (1, 1)).1.trace ^ 2 from
      funext fun τ => trace_sq_eq (e τ) (PresentedGroup.of (some (1, 1)))] at h2
  have h3 := trace_sq_eq (e t) (PresentedGroup.of (some (1, 1)) * PresentedGroup.of (some (0, 1)) *
    PresentedGroup.of (some (0, 0)))
  simp only [map_mul] at h3
  rw [traceForm, traceForm, h2.unique h1]
  exact congrArg (· * _) h3

/-- The one-form varies smoothly with a velocity. -/
theorem contDiff_traceForm {Γ : ℝ → ℝ → SurfaceGroupExtension 2 →* SL(2, ℝ)}
    (hΓ : ∀ (x : Fin 2 × Fin 2) (i j : Fin 2),
      ContDiff ℝ ∞ fun z : ℝ × ℝ => (markedGenerator (Γ z.1 z.2) x).1 i j) :
    ContDiff ℝ ∞ fun τ => traceForm (Γ τ 0) (markingVelocity (Γ τ) 0) := by
  have h0 : ∀ x i j, ContDiff ℝ ∞ fun τ => (markedGenerator (Γ τ 0) x).1 i j := fun x i j =>
    (hΓ x i j).comp (contDiff_id.prodMk contDiff_const)
  have h1 : ∀ i j, ContDiff ℝ ∞ fun τ => markingVelocity (Γ τ) 0 (1, 1) i j := fun i j => by
    have h := (ContDiff.fderiv (f := fun τ t => (markedGenerator (Γ τ t) (1, 1)).1 i j)
      (hΓ (1, 1) i j) (contDiff_const (c := (0 : ℝ))) (n := ∞) le_rfl).clm_apply
        (contDiff_const (c := (1 : ℝ)))
    simp only [fderiv_apply_one_eq_deriv] at h
    exact h
  simp only [traceForm, Matrix.trace_fin_two, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
    Fin.sum_univ_two]
  fun_prop

variable {d : ZMod 1} (Q : QuantumModuli 2 1 d)

/-- The multiples of the identity by the one-form. -/
def formOperator : (SurfaceGroupExtension 2 →* SL(2, ℝ)) →
    (Fin 2 × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      ({p : Q.Total // Q.proj p ∈ irreducibleModuli 2 1 d} → ℂ) →ₗ[ℂ]
        ({p : Q.Total // Q.proj p ∈ irreducibleModuli 2 1 d} → ℂ) :=
  fun h v => (traceForm h v : ℂ) • LinearMap.id

/-- They preserve the sections that are parallel at a point. -/
theorem cov_formOperator {k : ℕ+} {s : {p : Q.Total // Q.proj p ∈ irreducibleModuli 2 1 d} → ℂ}
    (hs : s ∈ Q.smoothSections k) {p : {p : Q.Total // Q.proj p ∈ irreducibleModuli 2 1 d}}
    (h : ∀ w, Q.cov k s p w = 0) {τ : SurfaceGroupExtension 2 →* SL(2, ℝ)}
    {v : Fin 2 × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ}
    (w : EuclideanSpace ℝ (Fin (moduliDim 2 1 + 1))) :
    Q.cov k (formOperator Q τ v s) p w = 0 :=
  (Q.cov_smul k hs.1 _ p w).trans (by rw [h, mul_zero])

/-- They are operators of Hitchin's connection of the projectivised bundle. -/
theorem isProjectiveHitchinConnection_formOperator (k : ℕ+) :
    Q.IsProjectiveHitchinConnection k (formOperator Q) where
  mem_smoothSections _ _ _ _ hs := Submodule.smul_mem _ _ hs
  congr_marking c c' hc hc' e t s _ := by
    simp only [formOperator, traceForm_congr hc hc' e]
  linear_velocity c c₁ c₂ _ _ _ t e₁ e₂ a b hv s _ p := by
    simp only [formOperator, traceForm, e₁, e₂, hv, Pi.add_apply, Pi.smul_apply, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul, LinearMap.smul_apply, LinearMap.id_apply]
    push_cast
    ring
  smooth_velocity Γ _ hΓ s _ hs := contDiff_mul.contMDiff.comp
    ((Complex.ofRealCLM.contMDiff.comp ((contDiff_traceForm hΓ).contMDiff.comp
      contMDiff_fst)).prodMk_space hs)
  order_le_two _ _ _ _ _ _ _ _ _ _ _ _ h _ _ := by simp [formOperator, h]
  dbar_eq c hc t s hs p w w' w'' _ _ := by
    have h0 := RankOne.cov_eq_zero Q (hs.2.1 p)
    rw [h0, cov_formOperator Q hs.1 h0, cov_formOperator Q hs.1 h0]
    ring
  continuous_extension c _ t s hs := by
    obtain ⟨F, hF, h⟩ := hs.2.2
    exact ⟨fun x => (traceForm (c t) (markingVelocity c t) : ℂ) * F x, continuous_const.mul hF,
      fun p => by simp [formOperator, h]⟩
  covDeriv_eq h := (RankOne.not_hasSmoothModuli 2 d h).elim
  formula h := (RankOne.not_hasSmoothModuli 2 d h).elim
  solvesLocally _ c hc t s hs U _ hhol p hp w w' w'' _ _ := by
    have h0 := RankOne.cov_eq_zero Q (hhol p hp)
    rw [h0, cov_formOperator Q hs h0, cov_formOperator Q hs h0]
    ring
  hasSymbol h c hc t := by
    refine ⟨fun s _ a b e _ _ _ p ha _ _ => by simp [formOperator, ha],
      fun s hs f hf p X h0 hX => ?_⟩
    refine Eq.trans ?_ (((RankOne.isProjectiveHitchinConnection_zero Q k).hasSymbol h c hc t).2 s
      hs f hf p X h0 hX)
    simp [formOperator, RankOne.zeroOperator, h0]
  isTwistInvariant _ _ _ _ _ _ _ _ := rfl

/-- No function on the markings that does not vanish on Teichmüller space has the one-form as its
logarithmic derivative. -/
theorem not_hasDerivAt_traceForm {S : (SurfaceGroupExtension 2 →* SL(2, ℝ)) → ℂ}
    (hS : ∀ h, IsTeichmullerPoint h → S h ≠ 0) :
    ¬ ∀ c, IsSmoothMarkingCurve c → ∀ t : ℝ, HasDerivAt (fun τ => S (c τ))
      (traceForm (c t) (markingVelocity c t) * S (c t)) t := by
  intro H
  have hcurve : ∀ a b : ℝ × ℝ, IsSmoothMarkingCurve fun τ : ℝ => family (a + τ • b) := fun a b =>
    ⟨fun τ => isTeichmullerPoint_family _, fun x i j => (contDiff_family x i j).comp
      (contDiff_const.add (contDiff_id.smul contDiff_const))⟩
  have hS' : ∀ (a b : ℝ × ℝ) (t : ℝ), HasDerivAt (fun τ : ℝ => S (family (a + τ • b)))
      ((4 * (25 / 9 + (a.1 + t * b.1) ^ 2) * (8 * (a.2 + t * b.2) * b.2) : ℝ) *
        S (family (a + t • b))) t := by
    intro a b t
    have h1 := hasDerivAt_trace_sq (hcurve a b) t
    simp only [(trace_family _).1] at h1
    have h2 : HasDerivAt (fun τ : ℝ => 4 * (25 / 9 + (a + τ • b).2 ^ 2))
        (8 * (a.2 + t * b.2) * b.2) t := by
      refine ((((((hasDerivAt_id t).mul_const b.2).const_add a.2).pow 2).const_add
        (25 / 9)).const_mul 4).congr_deriv ?_
      rw [id, one_mul, Nat.cast_ofNat, pow_one]
      ring
    have h3 := H _ (hcurve a b) t
    rw [traceForm, h1.unique h2, (trace_family _).2] at h3
    exact h3
  have hconst : ∀ t : ℝ, S (family (1, t)) = S (family (0, t)) := fun t => by
    have h := is_const_of_deriv_eq_zero (f := fun τ : ℝ => S (family ((0, t) + τ • (1, 0))))
      (fun τ => (hS' (0, t) (1, 0) τ).differentiableAt)
      (fun τ => (hS' (0, t) (1, 0) τ).deriv.trans (by simp)) 1 0
    simpa using h
  have h0 := hS' (0, 0) (0, 1) 1
  have h1 := hS' (1, 0) (0, 1) 1
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, mul_one, zero_add, add_zero,
    hconst] at h0 h1
  have h2 := h0.unique h1
  have h3 : S (family (0, 1)) ≠ 0 := hS _ (isTeichmullerPoint_family _)
  have h4 := Complex.ofReal_injective (mul_right_cancel₀ h3 h2)
  norm_num at h4

/-- So with these operators the Verlinde bundle itself has no covariantly constant section, only its
projectivisation has. -/
theorem not_hasDerivAt_formOperator {k : ℕ+} {S : (SurfaceGroupExtension 2 →* SL(2, ℝ)) →
      {p : Q.Total // Q.proj p ∈ irreducibleModuli 2 1 d} → ℂ}
    (hS : ∀ h hh, S h ∈ Q.verlindeFibre k h hh ∧ S h ≠ 0) :
    ¬ ∀ c, IsSmoothMarkingCurve c → ∀ (t : ℝ) r, HasDerivAt (fun τ => S (c τ) r)
      (formOperator Q (c t) (markingVelocity c t) (S (c t)) r) t := by
  intro H
  have h₀ := hS _ (isTeichmullerPoint_family 0)
  obtain ⟨r, hr⟩ := Function.ne_iff.1 h₀.2
  refine not_hasDerivAt_traceForm (S := fun h => S h r) (fun h hh e => ?_) fun c hc t => H c hc t r
  obtain ⟨a, ha, e'⟩ := RankOne.exists_eq_smul Q h₀.1.1 (hS h hh).1.1 h₀.2 (hS h hh).2
  exact mul_ne_zero ha hr ((congrFun e' r).symm.trans e)

end FurtherNotions.HexagonFamily

end
