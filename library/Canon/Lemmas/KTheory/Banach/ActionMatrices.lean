/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.Equivariant.Idempotent
import Canon.Lemmas.KTheory.Banach.FiniteVectors
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Actions of a compact group on the image of an idempotent matrix

Let a compact group `G` act continuously on a complex Banach algebra `R` with unit by the algebra
maps `α_g`, and let `e` be an idempotent matrix over `R`. An action of `G` on the image of `e` that
is compatible with that on `R` is given by matrices `u(g)`: it takes a column `v` to `u(g) α_g(v)`.
Finite vectors near the columns of `e` generate the image, and the average of a section over the
group is equivariant. So the image is isomorphic to that of an idempotent matrix fixed by `G`, which
acts through a representation on `ℂ^k`.

## Main result

* `KTheory.exists_equivariantIdempotent_matrix`.
-/

open MeasureTheory Matrix

noncomputable section

namespace KTheory

/-- The invertible matrices over a complete normed ring form an open set. -/
theorem isOpen_isUnit_matrix {n R : Type*} [Fintype n] [DecidableEq n] [NormedRing R]
    [CompleteSpace R] : IsOpen {M : Matrix n n R | IsUnit M} := by
  let _ : NormedRing (Matrix n n R) := Matrix.linftyOpNormedRing
  have : @CompleteSpace (Matrix n n R) PseudoMetricSpace.toUniformSpace :=
    inferInstanceAs (CompleteSpace (n → n → R))
  exact Units.isOpen

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R] {α : G →* (R →ₐ[ℂ] R)}
  (hα : Continuous fun q : G × R => α q.1 q.2) {n : ℕ} {e : Matrix (Fin n) (Fin n) R}
  {u : G → Matrix (Fin n) (Fin n) R} (hu : Continuous u) (h1 : u 1 = e)
  (hmul : ∀ g h, u (g * h) = u g * (u h).map (α g))

include hα hu h1 hmul

omit [IsTopologicalGroup G] [CompactSpace G] [CompleteSpace R] in
/-- The operators `v ↦ u(g) α_g(v)` on the image of the idempotent. -/
theorem exists_operators : ∃ T : G → (Fin n → R) →L[ℂ] (Fin n → R),
    (∀ g v, T g v = u g *ᵥ fun j => α g (v j)) ∧ (∀ v, T 1 v = e *ᵥ v) ∧
      (∀ g h v, T g (T h v) = T (g * h) v) ∧ ∀ v, Continuous fun g => T g v := by
  have hc : Continuous fun q : G × (Fin n → R) => u q.1 *ᵥ fun j => α q.1 (q.2 j) :=
    Continuous.matrix_mulVec (hu.comp continuous_fst) (continuous_pi fun j =>
      hα.comp (continuous_fst.prodMk ((continuous_apply j).comp continuous_snd)))
  refine ⟨fun g => ⟨⟨⟨fun v => u g *ᵥ fun j => α g (v j), fun v w => ?_⟩, fun c v => ?_⟩,
    hc.comp (continuous_const.prodMk continuous_id)⟩, fun g v => rfl, fun v => ?_, fun g h v => ?_,
      fun v => hc.comp (continuous_id.prodMk continuous_const)⟩
  · simp only [Pi.add_apply, map_add]
    exact mulVec_add _ _ _
  · simp only [Pi.smul_apply, map_smul]
    exact mulVec_smul (u g) c fun j => α g (v j)
  · change u 1 *ᵥ (fun j => α 1 (v j)) = _
    simp [h1]
  · change u g *ᵥ (fun j => α g ((u h *ᵥ fun j => α h (v j)) j)) =
      u (g * h) *ᵥ fun j => α (g * h) (v j)
    rw [hmul, ← mulVec_mulVec]
    refine congrArg _ (funext fun i => ?_)
    simp [mulVec, dotProduct, map_mul]

/-- Finitely many elements of the image that generate it and span an invariant space over `ℂ`. -/
theorem exists_generators : ∃ (k : ℕ) (ρ : G →* Matrix (Fin k) (Fin k) ℂ)
    (B : Matrix (Fin n) (Fin k) R) (x : Matrix (Fin k) (Fin n) R), Continuous ρ ∧ e * B = B ∧
      (∀ g, u g * B.map (α g) = B * (ρ g).map (algebraMap ℂ R)) ∧ B * x = e := by
  obtain ⟨T, hT, hT1, hTT, hTc⟩ := exists_operators hα hu h1 hmul
  have he : e * e = e := by
    have h := hmul 1 1
    rw [mul_one, h1, map_one] at h
    exact h.symm
  -- the image of the idempotent
  obtain ⟨V, hVc, hV⟩ : ∃ V : Submodule ℂ (Fin n → R), CompleteSpace V ∧
      ∀ v, v ∈ V ↔ e *ᵥ v = v :=
    ⟨(T 1 - ContinuousLinearMap.id ℂ (Fin n → R)).ker, inferInstance, fun v => by
      rw [← hT1, ← sub_eq_zero]
      rfl⟩
  have hVT : ∀ g v, T g v ∈ V := fun g v => by rw [hV, ← hT1, hTT, one_mul]
  let τ : G →* (V →L[ℂ] V) :=
    { toFun := fun g => ((T g).comp V.subtypeL).codRestrict V fun v => hVT g v
      map_one' := ContinuousLinearMap.ext fun v => Subtype.ext ((hT1 _).trans ((hV _).1 v.2))
      map_mul' := fun g h => ContinuousLinearMap.ext fun v => Subtype.ext (hTT g h v).symm }
  have hτ : ∀ v, Continuous fun g => τ g v := fun v => (hTc v).subtype_mk _
  -- finite vectors near the columns of the idempotent
  let c : Fin n → V := fun j =>
    ⟨fun i => e i j, (hV _).2 (funext fun i => congrFun (congrFun he i) j)⟩
  let F : (Fin n → V) → Matrix (Fin n) (Fin n) R := fun w => of fun i j => (w j).1 i
  have hF : Continuous F := continuous_matrix fun i j =>
    (continuous_apply i).comp (continuous_subtype_val.comp (continuous_apply j))
  obtain ⟨δ, hδ, hδ'⟩ := Metric.isOpen_iff.1 ((isOpen_isUnit_matrix (n := Fin n) (R := R)).preimage
    (show Continuous fun w => 1 + (F w - e) * e by fun_prop)) c (by
      have : F c = e := rfl
      simp [this])
  obtain ⟨k, ρ, b, a, hρ, hb, ha⟩ := exists_matrixRepresentation_norm_sub_lt hτ c hδ
  let w : Fin n → V := fun j => ∑ l, a l j • b l
  have hunit : IsUnit (1 + (F w - e) * e) := hδ' ((dist_pi_lt_iff hδ).2 fun j => by
    rw [dist_eq_norm]
    exact ha j)
  let B : Matrix (Fin n) (Fin k) R := of fun i l => (b l).1 i
  have hB : ∀ (m : Fin k → ℂ) (x : V), x = ∑ l, m l • b l → ∀ i,
      x.1 i = ∑ l, B i l * algebraMap ℂ R (m l) := fun m x hx i => by
    have h := congrArg (fun y : V => y.1 i) hx
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply] at h
    refine h.trans (Finset.sum_congr rfl fun l _ => ?_)
    rw [Algebra.smul_def, Algebra.commutes]
    rfl
  have hBa : B * a.map (algebraMap ℂ R) = F w :=
    Matrix.ext fun i j => (hB (fun l => a l j) (w j) rfl i).symm
  have heF : e * F w = F w := Matrix.ext fun i j => congrFun ((hV _).1 (w j).2) i
  refine ⟨k, ρ, B, a.map (algebraMap ℂ R) * (e * (↑hunit.unit⁻¹ : Matrix (Fin n) (Fin n) R)), hρ,
    Matrix.ext fun i l => congrFun ((hV _).1 (b l).2) i, fun g => Matrix.ext fun i l => ?_, ?_⟩
  · exact (congrFun (hT g (b l).1) i).symm.trans (hB (fun m => ρ g m l) (τ g (b l)) (hb g l) i)
  · have h : F w * e = e * (1 + (F w - e) * e) := by
      rw [mul_add, mul_one, sub_mul, he, mul_sub, he, ← mul_assoc, heF, add_sub_cancel]
    rw [← Matrix.mul_assoc, hBa, ← Matrix.mul_assoc, h, Matrix.mul_assoc, IsUnit.mul_val_inv,
      Matrix.mul_one]

/-- An action on the image of an idempotent is that on the image of an equivariant idempotent. -/
theorem exists_equivariantIdempotent_matrix : ∃ (P : EquivariantIdempotent α)
    (x : Matrix (Fin P.rank) (Fin n) R) (y : Matrix (Fin n) (Fin P.rank) R),
      y * x = e ∧ x * y = P.matrix ∧
        ∀ g, (P.rep g).map (algebraMap ℂ R) * x.map (α g) = x * u g := by
  obtain ⟨k, ρ, B, x₀, hρ, heB, hB, hBx⟩ := exists_generators hα hu h1 hmul
  -- the transforms of a section
  let A : G → Matrix (Fin k) (Fin n) R := fun g =>
    (ρ g).map (algebraMap ℂ R) * x₀.map (α g) * (u g⁻¹).map (α g)
  have hA : Continuous A := by
    refine (Continuous.matrix_mul ?_ ?_).matrix_mul ?_
    · exact hρ.matrix_map (algebraMapCLM ℂ R).continuous
    · exact continuous_matrix fun i j => hα.comp (continuous_id.prodMk continuous_const)
    · exact continuous_matrix fun i j => hα.comp
        (continuous_id.prodMk ((hu.comp continuous_inv).matrix_elem i j))
  have hmap : ∀ {p q r : ℕ} (g : G) (M : Matrix (Fin p) (Fin q) R) (N : Matrix (Fin q) (Fin r) R),
      (M * N).map (α g) = M.map (α g) * N.map (α g) := fun g M N => Matrix.map_mul
  have hBA : ∀ g, B * A g = e := fun g => by
    have h := hmul g 1
    rw [mul_one, h1] at h
    calc B * A g = u g * (B * x₀).map (α g) * (u g⁻¹).map (α g) := by
          rw [hmap, ← Matrix.mul_assoc (u g), hB]
          simp only [A, Matrix.mul_assoc]
      _ = e := by rw [hBx, ← h, ← hmul, mul_inv_cancel, h1]
  have hαα : ∀ {p q : ℕ} (g h : G) (M : Matrix (Fin p) (Fin q) R),
      (M.map (α g)).map (α h) = M.map (α (h * g)) := fun g h M => Matrix.ext fun i j => by
    simp [map_mul]
  have hAu : ∀ h g, (ρ h).map (algebraMap ℂ R) * (A g).map (α h) = A (h * g) * u h := fun h g => by
    have hc : ((ρ g).map (algebraMap ℂ R)).map (α h) = (ρ g).map (algebraMap ℂ R) :=
      Matrix.ext fun i j => by simp
    have hρρ : (ρ (h * g)).map (algebraMap ℂ R) =
        (ρ h).map (algebraMap ℂ R) * (ρ g).map (algebraMap ℂ R) := by
      rw [map_mul, Matrix.map_mul]
    have hlast : (u (h * g)⁻¹).map (α (h * g)) * u h = (u g⁻¹).map (α (h * g)) := by
      have h' : u h = ((u h).map (α (h * g)⁻¹)).map (α (h * g)) := by
        rw [hαα, mul_inv_cancel, map_one]
        rfl
      rw [h', ← hmap, ← hmul, _root_.mul_inv_rev, inv_mul_cancel_right]
    simp only [A]
    rw [hmap, hmap, hc, hαα, hαα, Matrix.mul_assoc _ _ (u h), hlast, hρρ]
    simp only [Matrix.mul_assoc]
  -- the average
  borelize G
  let μ : Measure G := Measure.haarMeasure ⊤
  have hprob : IsProbabilityMeasure μ :=
    ⟨by simpa [μ] using Measure.haarMeasure_self (G := G) (K₀ := ⊤)⟩
  have hint : ∀ i j, Integrable (fun g => A g i j) μ := fun i j =>
    (hA.matrix_elem i j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let x : Matrix (Fin k) (Fin n) R := of fun i j => ∫ g, A g i j ∂μ
  have hBx' : B * x = e := Matrix.ext fun i j => by
    rw [Matrix.mul_apply]
    simp only [x, of_apply]
    rw [Finset.sum_congr rfl fun l _ => (integral_const_mul_of_integrable (hint l j)).symm,
      ← integral_finsetSum _ fun l _ => (hint l j).const_mul _]
    refine (integral_congr_ae (ae_of_all _ fun g => ?_)).trans
      ((integral_const (μ := μ) (e i j)).trans (by simp))
    exact congrFun (congrFun (hBA g) i) j
  have hxu : ∀ h, (ρ h).map (algebraMap ℂ R) * x.map (α h) = x * u h := fun h =>
    Matrix.ext fun i j => by
    let L : R →L[ℂ] R := ⟨(α h).toLinearMap, hα.comp (continuous_const.prodMk continuous_id)⟩
    have hL : ∀ l, Integrable (fun g => α h (A g l j)) μ := fun l => L.integrable_comp (hint l j)
    have hLx : ∀ l, α h (∫ g, A g l j ∂μ) = ∫ g, α h (A g l j) ∂μ := fun l =>
      (L.integral_comp_comm (hint l j)).symm
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [x, of_apply, Matrix.map_apply, hLx]
    rw [Finset.sum_congr rfl fun l _ => (integral_const_mul_of_integrable (hL l)).symm,
      ← integral_finsetSum _ fun l _ => (hL l).const_mul _,
      Finset.sum_congr rfl fun l _ => (integral_mul_const_of_integrable (hint i l)).symm,
      ← integral_finsetSum _ fun l _ => (hint i l).mul_const _,
      ← integral_mul_left_eq_self (fun g => ∑ l, A g i l * u h l j) h]
    exact integral_congr_ae (ae_of_all _ fun g => congrFun (congrFun (hAu h g) i) j)
  refine ⟨⟨k, ρ, hρ, x * B, ?_, fun g => ?_⟩, x, B, hBx', rfl, hxu⟩
  · rw [IsIdempotentElem, Matrix.mul_assoc, ← Matrix.mul_assoc B, hBx', heB]
  · rw [hmap, ← Matrix.mul_assoc, hxu, Matrix.mul_assoc, hB, Matrix.mul_assoc]

end KTheory
