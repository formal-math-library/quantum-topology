/-
A smooth logarithm of a closed group in a finite-dimensional normed algebra, and of SU(n).
-/
import Canon.Lemmas.Gauge.SpecialUnitary
import Canon.Lemmas.JonesRep.SuProduct
import Canon.Lemmas.Lie.MatrixGroup.ExpChart

/-!
# The logarithm of `SU(n)`

Near the identity a closed group in a finite-dimensional real normed algebra has a smooth
logarithm with values in its Lie algebra.  For `SU(n)` the Lie algebra is the space of
skew-Hermitian matrices of trace zero.

## Main results

* `FurtherTheory.Faithful.exists_smooth_log`: the logarithm of a closed group.
* `FurtherTheory.Faithful.suAlgebra`: the Lie algebra of `SU(n)`.
* `FurtherTheory.Faithful.exists_suLog`: the logarithm of `SU(n)`.
-/

open Filter Topology NormedSpace Matrix
open scoped ContDiff Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

/-- **A smooth logarithm of a closed group**, with values in the Lie algebra. -/
theorem exists_smooth_log {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    {G : Submonoid 𝔸} (hcl : IsClosed (G : Set 𝔸)) (hinv : ∀ g ∈ G, ∃ h ∈ G, g * h = 1)
    (𝔤 : Submodule ℝ 𝔸) (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra G) :
    ∃ log : 𝔸 → 𝔤, log 1 = 0 ∧ (∀ᶠ X : 𝔤 in 𝓝 0, log (exp (X : 𝔸)) = X) ∧
      (∀ᶠ a in 𝓝 (1 : 𝔸), a ∈ G → exp (log a : 𝔸) = a) ∧
      ∀ᶠ a in 𝓝 (1 : 𝔸), ContDiffAt ℝ ∞ log a := by
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  obtain ⟨W, hWc⟩ := 𝔤.exists_isCompl
  set P : 𝔸 →L[ℝ] 𝔤 := LinearMap.toContinuousLinearMap (𝔤.projectionOnto W hWc) with hP
  have hPid : ∀ a : 𝔤, P a = a := fun a => Submodule.projectionOnto_apply_left hWc a
  have hPW : ∀ a, P a = 0 → a ∈ W := fun a ha =>
    (Submodule.projectionOnto_apply_eq_zero_iff hWc).1 ha
  set Φ : 𝔸 → 𝔸 := fun a => exp (P a : 𝔸) * exp (a - P a) with hΦ
  have hsub : ContDiff ℝ ∞ fun a => (P a : 𝔸) := (𝔤.subtypeL ∘L P).contDiff
  have hexp : ∀ x : 𝔸, ContDiffAt ℝ ∞ (exp : 𝔸 → 𝔸) x := fun x =>
    (exp_analytic (𝕂 := ℝ) x).contDiffAt
  have hΦc : ∀ x, ContDiffAt ℝ ∞ Φ x := fun x =>
    ((hexp _).comp x hsub.contDiffAt).mul ((hexp _).comp x (contDiffAt_id.sub hsub.contDiffAt))
  have hΦd : HasFDerivAt Φ ((ContinuousLinearEquiv.refl ℝ 𝔸 : 𝔸 ≃L[ℝ] 𝔸) : 𝔸 →L[ℝ] 𝔸) 0 := by
    have he : HasFDerivAt (exp : 𝔸 → 𝔸) (1 : 𝔸 →L[ℝ] 𝔸) (0 : 𝔸) :=
      (hasStrictFDerivAt_exp_zero (𝕂 := ℝ)).hasFDerivAt
    have h1 : HasFDerivAt (fun a => exp (P a : 𝔸)) (𝔤.subtypeL ∘L P) 0 := by
      have h := (show HasFDerivAt (exp : 𝔸 → 𝔸) (1 : 𝔸 →L[ℝ] 𝔸) ((𝔤.subtypeL ∘L P) 0) by
        rwa [map_zero]).comp (0 : 𝔸) (𝔤.subtypeL ∘L P).hasFDerivAt
      exact h.congr_fderiv (one_mul (𝔤.subtypeL ∘L P))
    have h2 : HasFDerivAt (fun a => exp (a - P a)) (1 - 𝔤.subtypeL ∘L P) 0 := by
      have h := (show HasFDerivAt (exp : 𝔸 → 𝔸) (1 : 𝔸 →L[ℝ] 𝔸)
        ((0 : 𝔸) - (𝔤.subtypeL ∘L P) 0) by rwa [map_zero, sub_zero]).comp (0 : 𝔸)
          ((hasFDerivAt_id (0 : 𝔸)).sub (𝔤.subtypeL ∘L P).hasFDerivAt)
      exact h.congr_fderiv (one_mul _)
    refine (h1.mul' h2).congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
    simp [map_zero]
  set e := (hΦc 0).toOpenPartialHomeomorph Φ hΦd (by simp) with he
  have h1 : Φ 0 = 1 := by simp [hΦ]
  have hsrc : (0 : 𝔸) ∈ e.source := (hΦc 0).mem_toOpenPartialHomeomorph_source hΦd (by simp)
  have htgt : (1 : 𝔸) ∈ e.target :=
    h1 ▸ (hΦc 0).image_mem_toOpenPartialHomeomorph_target hΦd (by simp)
  have hsymm1 : e.symm 1 = 0 := by
    have h := e.left_inv hsrc
    rwa [show e 0 = Φ 0 from rfl, h1] at h
  have hsymmc : Tendsto e.symm (𝓝 1) (𝓝 0) := by
    have h := e.continuousAt_symm htgt
    rwa [ContinuousAt, hsymm1] at h
  refine ⟨fun a => P (e.symm a), by simp [hsymm1], ?_, ?_, ?_⟩
  · filter_upwards [(continuous_subtype_val.tendsto' (0 : 𝔤) (0 : 𝔸) rfl).eventually
      (e.open_source.mem_nhds hsrc)] with X hX
    have h := e.left_inv hX
    have h' : e (X : 𝔸) = exp (X : 𝔸) := by
      show Φ X = exp (X : 𝔸)
      simp [hΦ, hPid X]
    rw [h'] at h
    rw [h, hPid X]
  · have hW : ∀ X ∈ W, X ∈ Gauge.lieAlgebra G → X = 0 := fun X hX hXg =>
      (Submodule.disjoint_def.1 hWc.disjoint) X ((h𝔤 X).2 hXg) hX
    have hu : Tendsto (fun a => e.symm a - P (e.symm a)) (𝓝 1) (𝓝 0) := by
      simpa using hsymmc.sub ((hsub.continuous.tendsto 0).comp hsymmc)
    filter_upwards [e.open_target.mem_nhds htgt,
      hu.eventually (Gauge.eventually_eq_zero_of_exp_mem hcl hinv W hW)] with g hg h0 hgG
    set a := e.symm g with ha
    have hga : exp (P a : 𝔸) * exp (a - P a) = g := e.right_inv hg
    have hmem : a - P a ∈ W := hPW _ (by rw [map_sub, hPid, sub_self])
    have hexpG : exp (a - P a) ∈ G := by
      have hh := mul_mem (JonesRep.exp_mem_of_mem_lieSet
        (JonesRep.lieSet_neg_mem ((h𝔤 _).1 (P a).2) (H := (G : Set 𝔸)))) hgG
      rwa [← hga, ← mul_assoc, exp_neg_mul_exp, one_mul] at hh
    simpa [h0 hmem hexpG] using hga
  · have hc : ContDiffAt ℝ ∞ Φ (e.symm 1) := by rw [hsymm1]; exact hΦc 0
    have hinvd : ∀ᶠ a in 𝓝 (0 : 𝔸), fderiv ℝ Φ a ∈
        Set.range ((↑) : (𝔸 ≃L[ℝ] 𝔸) → 𝔸 →L[ℝ] 𝔸) :=
      ((hΦc 0).fderiv_right (m := ∞) le_rfl).continuousAt.preimage_mem_nhds
        (ContinuousLinearEquiv.isOpen.mem_nhds ⟨_, hΦd.fderiv.symm⟩)
    filter_upwards [e.open_target.mem_nhds htgt, hsymmc.eventually hinvd] with a ha ⟨l, hl⟩
    exact P.contDiff.contDiffAt.comp a (e.contDiffAt_symm ha
      (hl ▸ ((hΦc _).differentiableAt (by simp)).hasFDerivAt) (hΦc _))

/-- The Lie algebra of `SU(n)`: the skew-Hermitian matrices of trace zero. -/
def suAlgebra (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {X | star X = -X ∧ X.trace = 0}
  add_mem' ha hb := ⟨by rw [star_add, ha.1, hb.1, neg_add],
    by rw [Matrix.trace_add, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨by simp only [star_zero, neg_zero], Matrix.trace_zero _ _⟩
  smul_mem' c _ ha := ⟨by rw [star_smul, star_trivial, ha.1, smul_neg], by
    rw [Matrix.trace_smul, ha.2, smul_zero]⟩

variable {n : ℕ}

/-- Membership in the Lie algebra of `SU(n)`. -/
theorem mem_suAlgebra {X : Matrix (Fin n) (Fin n) ℂ} :
    X ∈ suAlgebra n ↔ star X = -X ∧ X.trace = 0 := Iff.rfl

/-- The dimension of `SU(n)`. -/
theorem finrank_suAlgebra (n : ℕ) : Module.finrank ℝ (suAlgebra n) = n ^ 2 - 1 := by
  rw [JonesRep.finrank_of_forall_mem_iff fun Z => mem_suAlgebra, Fintype.card_fin]

/-- The exponential of an element of the Lie algebra, in `SU(n)`. -/
def suExp (X : suAlgebra n) : specialUnitaryGroup (Fin n) ℂ :=
  ⟨exp (X : Matrix (Fin n) (Fin n) ℂ), by
    simpa using (Gauge.mem_lieAlgebra_specialUnitaryGroup_iff _).2 X.2 1⟩

/-- The exponential as a matrix. -/
theorem coe_suExp (X : suAlgebra n) : (suExp X).1 = exp (X : Matrix (Fin n) (Fin n) ℂ) := rfl

/-- The exponential of zero. -/
@[simp] theorem suExp_zero : suExp (0 : suAlgebra n) = 1 := Subtype.ext (by simp [coe_suExp])

/-- The exponential is smooth. -/
theorem contDiff_suExp : ContDiff ℝ ∞ fun X : suAlgebra n => (suExp X).1 := by
  refine contDiff_iff_contDiffAt.2 fun X => ?_
  exact (exp_analytic (𝕂 := ℝ) (X : Matrix (Fin n) (Fin n) ℂ)).contDiffAt.comp X
    (suAlgebra n).subtypeL.contDiff.contDiffAt

/-- The derivative of the exponential at zero is the inclusion. -/
theorem hasFDerivAt_suExp :
    HasFDerivAt (fun X : suAlgebra n => (suExp X).1) (suAlgebra n).subtypeL 0 := by
  have h := (show HasFDerivAt (exp : Matrix (Fin n) (Fin n) ℂ → _) (1 : _ →L[ℝ] _)
    ((suAlgebra n).subtypeL 0) by
      rw [map_zero]
      exact (hasStrictFDerivAt_exp_zero (𝕂 := ℝ)).hasFDerivAt).comp (0 : suAlgebra n)
    (suAlgebra n).subtypeL.hasFDerivAt
  exact h.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)

/-- **The logarithm of `SU(n)`.** -/
theorem exists_suLog (n : ℕ) : ∃ log : Matrix (Fin n) (Fin n) ℂ → suAlgebra n, log 1 = 0 ∧
    (∀ᶠ X : suAlgebra n in 𝓝 0, log (suExp X).1 = X) ∧
    (∀ᶠ A in 𝓝 (1 : specialUnitaryGroup (Fin n) ℂ), suExp (log A.1) = A) ∧
    ∀ᶠ A in 𝓝 (1 : Matrix (Fin n) (Fin n) ℂ), ContDiffAt ℝ ∞ log A := by
  have hcl : IsClosed (specialUnitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) := by
    have h : (specialUnitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) =
        {A | A * star A = 1} ∩ {A | A.det = 1} := by
      ext A
      simp [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
    rw [h]
    exact (isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (Continuous.matrix_det continuous_id) continuous_const)
  obtain ⟨log, h1, h2, h3, h4⟩ := exists_smooth_log hcl
    (fun A hA => ⟨((⟨A, hA⟩ : specialUnitaryGroup (Fin n) ℂ)⁻¹).1, Subtype.property _,
      congrArg Subtype.val (mul_inv_cancel (⟨A, hA⟩ : specialUnitaryGroup (Fin n) ℂ))⟩)
    (suAlgebra n) fun X => (Gauge.mem_lieAlgebra_specialUnitaryGroup_iff X).symm
  refine ⟨log, h1, h2, ?_, h4⟩
  filter_upwards [(continuous_subtype_val.tendsto' (1 : specialUnitaryGroup (Fin n) ℂ) 1
    rfl).eventually h3] with A hA
  exact Subtype.ext (hA A.2)

end FurtherTheory.Faithful
