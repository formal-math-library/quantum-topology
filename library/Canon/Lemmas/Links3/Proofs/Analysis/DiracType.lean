import Canon.Lemmas.Analysis.DiracUniqueContinuation.Symbol
import Canon.Published3.Analysis.DiracType
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# The two versions of operators of Dirac type

The proof of unique continuation has its own version of operators of Dirac type, for endomorphisms
of a finite-dimensional space. On `ℝⁿ` it is the official one. The metric on covectors is there
computed at one unit vector, which makes no difference for operators of Dirac type, and the official
splitting along the level sets of a function is the one constructed there, and no other.

* `Published3.Links.DiracType.symbol_eq`: the principal symbols are the same.
* `Published3.Links.DiracType.isDiracType_iff`: so are the operators of Dirac type.
* `Published3.Links.DiracType.gram_eq`, `Published3.Links.DiracType.covNormSq_eq`: the metrics on
  covectors agree for operators of Dirac type.
* `Published3.Links.DiracType.isLevelSplitting_iff`: the splittings agree.
-/

open Module
open scoped RealInnerProductSpace

namespace Published3.Links.DiracType

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {γ : Fin n → EuclideanSpace ℝ (Fin n) → V →L[ℝ] V} {U : Set (EuclideanSpace ℝ (Fin n))}

/-- The two principal symbols are the same. -/
theorem symbol_eq (γ : Fin n → EuclideanSpace ℝ (Fin n) → V →L[ℝ] V) (ξ : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    DiracUniqueContinuation.symbol γ ξ x = DiracType.principalSymbol γ x ξ :=
  rfl

variable [FiniteDimensional ℝ V]

/-- On a finite-dimensional space the two notions of an operator of Dirac type are the same. -/
theorem isDiracType_iff :
    DiracUniqueContinuation.IsDiracType γ U ↔ DiracType.IsDiracType γ U := by
  refine ⟨fun h => ⟨h.contDiffOn, fun x hx ξ hξ => ?_⟩, fun h => ⟨h.1, fun x hx ξ hξ => ?_⟩⟩
  · obtain ⟨c, hc, hσ⟩ := h.conformal x hx ξ hξ
    let f : V →ₗᵢ[ℝ] V := ⟨c⁻¹ • (DiracType.principalSymbol γ x ξ : V →ₗ[ℝ] V), fun v => by
      rw [LinearMap.smul_apply, norm_smul, norm_inv, Real.norm_of_nonneg hc.le]
      exact (congrArg (c⁻¹ * ·) (hσ v)).trans (inv_mul_cancel_left₀ hc.ne' _)⟩
    exact ⟨c, hc, f.toLinearIsometryEquiv rfl, fun v => (smul_inv_smul₀ hc.ne' _).symm⟩
  · obtain ⟨c, hc, e, he⟩ := h.2 x hx ξ hξ
    exact ⟨c, hc, fun v => by
      rw [symbol_eq, he, norm_smul, e.norm_map, Real.norm_of_nonneg hc.le]⟩

/-- The metrics on covectors agree for an operator of Dirac type, whatever the unit vector is. -/
theorem gram_eq (h : DiracUniqueContinuation.IsDiracType γ U) {v₀ : V} (hv₀ : ‖v₀‖ = 1)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (i j : Fin n) :
    DiracUniqueContinuation.gram γ v₀ i j x = DiracType.covectorMetric γ x i j := by
  have : Nontrivial V := ⟨v₀, 0, by rintro rfl; simp at hv₀⟩
  have hd : (finrank ℝ V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  let b := stdOrthonormalBasis ℝ V
  have hb : ∀ k, ⟪b k, (LinearMap.adjoint (γ i x : V →ₗ[ℝ] V) ∘ₗ (γ j x : V →ₗ[ℝ] V)) (b k)⟫ =
      DiracUniqueContinuation.gram γ v₀ i j x := fun k => by
    have h1 := h.inner_add_inner hv₀ hx i j (b k) (b k)
    rw [real_inner_comm (γ i x (b k)) (γ j x (b k)), real_inner_self_eq_norm_sq,
      b.norm_eq_one] at h1
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
    exact (by linarith : ⟪γ i x (b k), γ j x (b k)⟫ = _)
  rw [DiracType.covectorMetric, Matrix.of_apply, LinearMap.trace_eq_sum_inner _ b,
    Finset.sum_congr rfl fun k _ => hb k, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, inv_mul_cancel_left₀ hd]

/-- The lengths of covectors agree for an operator of Dirac type, whatever the unit vector is. -/
theorem covNormSq_eq (h : DiracUniqueContinuation.IsDiracType γ U) {v₀ : V} (hv₀ : ‖v₀‖ = 1)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (ξ : Fin n → ℝ) :
    DiracUniqueContinuation.covNormSq γ v₀ ξ x = DiracType.covectorNormSq γ x ξ := by
  rw [DiracUniqueContinuation.covNormSq_eq, DiracType.covectorNormSq]
  simp only [gram_eq h hv₀ hx]

/-- The splitting constructed in the proof is the official splitting along the level sets of `t`,
and it is the only one. -/
theorem isLevelSplitting_iff (h : DiracUniqueContinuation.IsDiracType γ U) {v₀ : V}
    (hv₀ : ‖v₀‖ = 1) (hU : IsOpen U) {t : EuclideanSpace ℝ (Fin n) → ℝ} (ht : ContDiffOn ℝ 2 t U)
    (hdt : ∀ x ∈ U, DiracUniqueContinuation.differential
      (fun i => EuclideanSpace.single i (1 : ℝ)) t x ≠ 0)
    (N : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) (S : Fin n → EuclideanSpace ℝ (Fin n) → V →L[ℝ] V) :
    DiracType.IsLevelSplitting γ t U N S ↔ ∀ x ∈ U, ∀ i,
      N x i = (h.splitting hv₀ hU ht hdt).X i x ∧ S i x = (h.splitting hv₀ hU ht hdt).S i x := by
  let P := h.splitting hv₀ hU ht hdt
  let σ := fun x => DiracType.principalSymbol γ x (DiracType.differential t x)
  let ν := DiracUniqueContinuation.normalizer γ v₀ (fun i => EuclideanSpace.single i (1 : ℝ)) t
  have hν : ∀ x ∈ U, ∀ v, ν x (σ x v) = v := fun x hx => h.normalizer_symbol hv₀ hx (hdt x hx)
  have hσ : ∀ x ∈ U, ∀ v, σ x (ν x v) = v := fun x hx v => by
    obtain ⟨w, rfl⟩ := (LinearMap.injective_iff_surjective (f := (σ x : V →ₗ[ℝ] V))).1
      (Function.LeftInverse.injective (hν x hx)) v
    exact congrArg (σ x) (hν x hx w)
  have hP : ∀ i x v, P.X i x • v + P.S i x v = ν x (γ i x v) := fun i x v =>
    add_sub_cancel (P.X i x • v) (ν x (γ i x v))
  constructor
  · intro H x hx i
    have h1 : ∀ v, N x i • v + S i x v = P.X i x • v + P.S i x v := fun v => by
      rw [hP, H.split x hx i v]
      exact (hν x hx _).symm
    have h2 : N x i = P.X i x := by
      have h3 := congrArg (⟪·, v₀⟫) (h1 v₀)
      have h4 := H.skew x hx i v₀ v₀
      have h5 := P.skew i x hx v₀ v₀
      simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv₀] at h3
      rw [real_inner_comm (S i x v₀) v₀] at h4
      rw [real_inner_comm (P.S i x v₀) v₀] at h5
      linarith
    exact ⟨h2, ContinuousLinearMap.ext fun v => by simpa [h2] using h1 v⟩
  · intro H
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx i v w => ?_, fun x hx i v => ?_⟩
    · rw [← P.X_t x hx]
      exact Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (H x hx i).1
    · rw [← P.S_t x hx]
      exact Finset.sum_congr rfl fun i _ => congrArg (_ • ·) (H x hx i).2
    · rw [(H x hx i).2]
      exact P.skew i x hx v w
    · rw [(H x hx i).1, (H x hx i).2]
      exact ((congrArg (σ x) (hP i x v)).trans (hσ x hx _)).symm

end Published3.Links.DiracType
