/-
The planes of a Stein fillable contact structure as complex lines.
-/
import Canon.Lemmas.ContactOpenBook.Existence
import Canon.Lemmas.GaugeAnalysis.ContactExistence.Perturbation
import Canon.Lemmas.Manifold3.ReebVector
import Canon.Manifold3.SteinFillable

/-!
# The planes of a Stein fillable contact structure

The planes of the contact structure on the boundary of a Stein domain are complex lines.  The
orientation that the exterior derivative of the contact form gives them is the complex one.

## Main result

* `FurtherProofs.ContactClass.Stein.exists_smul_eq_of_extDeriv_pos`
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Module Manifold3 GaugeAnalysis.ContactExistence ContactOpenBook

noncomputable section

namespace FurtherProofs.ContactClass.Stein

/-- A frame of a vector, its multiple by `i` and two vectors of a complex line is positive only if
these two are. -/
theorem im_pos_of_isPositiveFrame {r u : ℂ × ℂ} {μ : ℂ}
    (h : IsSteinFillable.IsPositiveFrame ![-(Complex.I • r), r, u, μ • u]) : 0 < μ.im := by
  have h1 : (Matrix.of fun i => ![(![-(Complex.I • r), r, u, μ • u] i).1.re,
      (![-(Complex.I • r), r, u, μ • u] i).1.im, (![-(Complex.I • r), r, u, μ • u] i).2.re,
      (![-(Complex.I • r), r, u, μ • u] i).2.im]).det =
        μ.im * Complex.normSq (r.1 * u.2 - r.2 * u.1) := by
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Complex.normSq_apply, Fin.succAbove]
    ring
  rw [IsSteinFillable.IsPositiveFrame, h1] at h
  by_contra! h2
  exact (mul_nonpos_of_nonpos_of_nonneg h2 (Complex.normSq_nonneg _)).not_gt h

/-- A real linear map that keeps the orientation of a pair `u`, `i u` keeps that of all pairs in the
complex line. -/
theorem im_conj_mul_pos {D : ℂ × ℂ →L[ℝ] ℂ} {u v : ℂ × ℂ} {μ : ℂ} (hμ : 0 < μ.im) (hv : μ • u = v)
    (h : 0 < (conj (D u) * D (Complex.I • u)).im) : 0 < (conj (D u) * D v).im := by
  have h1 : v = μ.re • u + μ.im • (Complex.I • u) := by
    rw [← hv]
    conv_lhs => rw [← Complex.re_add_im μ, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  have h2 : (conj (D u) * D v).im = μ.im * (conj (D u) * D (Complex.I • u)).im := by
    rw [h1, map_add, map_smul, map_smul]
    simp [Complex.mul_im]
    ring
  rw [h2]
  exact mul_pos hμ h

/-- Two vectors in the complex kernel of a real functional are proportional. -/
theorem exists_smul_eq {φ : ℂ × ℂ →L[ℝ] ℝ} {r u v : ℂ × ℂ} (hr : φ (Complex.I • r) ≠ 0)
    (hu0 : u ≠ 0) (hu : φ u = 0) (hu' : φ (Complex.I • u) = 0) (hv : φ v = 0)
    (hv' : φ (Complex.I • v) = 0) : ∃ μ : ℂ, μ • u = v := by
  set L : ℂ × ℂ →L[ℂ] ℂ := StrongDual.extendRCLike (𝕜 := ℂ) φ with hL
  have hLa : ∀ w, L w = φ w - Complex.I * φ (Complex.I • w) := fun w =>
    StrongDual.extendRCLike_apply φ w
  have hLr : L r ≠ 0 := fun h => hr (by
    have := congrArg Complex.im h
    simpa [hLa] using this)
  have hLu : L u = 0 := by simp [hLa, hu, hu']
  have hLv : L v = 0 := by simp [hLa, hv, hv']
  have hd : r.1 * u.2 - r.2 * u.1 ≠ 0 := fun hd => by
    have h1 : L (u.1 • r) = L (r.1 • u) := congrArg L (Prod.ext (by simp [mul_comm])
      (by simp only [Prod.smul_snd, smul_eq_mul]; linear_combination -hd))
    have h2 : L (u.2 • r) = L (r.2 • u) := congrArg L (Prod.ext
      (by simp only [Prod.smul_fst, smul_eq_mul]; linear_combination hd) (by simp [mul_comm]))
    rw [map_smul, map_smul, hLu, smul_zero, smul_eq_zero_iff_left hLr] at h1 h2
    exact hu0 (Prod.ext h1 h2)
  have h1 : (r.1 * u.2 - r.2 * u.1) • v =
      (v.1 * u.2 - v.2 * u.1) • r + (r.1 * v.2 - r.2 * v.1) • u := by
    refine Prod.ext ?_ ?_ <;> simp <;> ring
  have h2 := congrArg L h1
  rw [map_add, map_smul, map_smul, map_smul, hLu, hLv, smul_zero, smul_zero, add_zero, eq_comm,
    smul_eq_zero_iff_left hLr] at h2
  rw [h2, zero_smul, zero_add] at h1
  exact ⟨(r.1 * u.2 - r.2 * u.1)⁻¹ * (r.1 * v.2 - r.2 * v.1), by
    rw [mul_smul, ← h1, inv_smul_smul₀ hd]⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- A triple of tangent vectors on which the volume of a contact form is positive is a positive
frame. -/
theorem exists_basis_of_volume_pos (hα : IsContactForm o α) {x : M}
    {e : Fin 3 → TangentSpace (𝓡 3) x}
    (h : 0 < Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α
      (Manifold.extDeriv (𝓡 3) α) x e) :
    ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) x),
      b.orientation = o.toFun x ∧ frame b = e := by
  have hli : LinearIndependent ℝ e := by
    by_contra hli
    exact h.ne' ((Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α
      (Manifold.extDeriv (𝓡 3) α) x).toAlternatingMap.map_linearDependent e hli)
  have hcard : Fintype.card (Fin 3) = finrank ℝ (TangentSpace (𝓡 3) x) := by
    rw [Fintype.card_fin]
    exact (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm
  let b₁ := basisOfLinearIndependentOfCardEqFinrank hli hcard
  let b := b₁.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)
  have hb : frame b = e := by
    funext i
    simp [frame, b, b₁]
  obtain ⟨b₀, hb₀⟩ := exists_positive_basis o x
  have h1 := hα.2 x b₀ hb₀
  have h2 := apply_frame_eq (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α
      (Manifold.extDeriv (𝓡 3) α)) b b₀
  rw [hb] at h2
  rw [h2] at h
  refine ⟨b, ?_, hb⟩
  rw [← hb₀]
  exact ((Basis.orientation_eq_iff_det_pos b₀ b).2 ((mul_pos_iff_of_pos_right h1).1 h)).symm

/-- The planes of the contact structure are the complex lines tangent to the boundary. -/
theorem apply_smul_eq_zero {x : M} {φ : ℂ × ℂ →L[ℝ] ℝ} {Λ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℂ}
    (hc : ∀ v : TangentSpace (𝓡 3) x, 0 < α x ![v] ↔ φ (Complex.I • Λ v) < 0)
    {u : TangentSpace (𝓡 3) x} (hu : α x ![u] = 0) : φ (Complex.I • Λ u) = 0 := by
  obtain ⟨A, -, hA, -, -⟩ := exists_linear_bilinear (α x) (Manifold.extDeriv (𝓡 3) α x)
  have h1 : α x ![-u] = 0 := by rw [hA, map_neg, ← hA, hu, neg_zero]
  have h2 := mt (hc u).2 hu.not_gt
  have h3 : ¬φ (Complex.I • -Λ u) < 0 := fun h => ((hc (-u)).2 (lt_of_eq_of_lt
    (congrArg (fun w => φ (Complex.I • w)) (map_neg Λ u)) h)).ne' h1
  rw [smul_neg, map_neg] at h3
  linarith

/-- **The planes of a filled contact structure have their complex orientation.** -/
theorem exists_smul_eq_of_extDeriv_pos (hα : IsContactForm o α) {x : M} {φ : ℂ × ℂ →L[ℝ] ℝ}
    {Λ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℂ} (hΛ : Function.Injective Λ)
    (hφ : ∀ v, φ (Λ v) = 0)
    (hframe : ∀ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) x),
      b.orientation = o.toFun x → IsSteinFillable.IsBoundaryFrame φ fun j =>
        Λ (b (finCongr finrank_euclideanSpace_fin.symm j)))
    (hc : ∀ v : TangentSpace (𝓡 3) x, 0 < α x ![v] ↔ φ (Complex.I • Λ v) < 0)
    {u v : TangentSpace (𝓡 3) x} (hu : α x ![u] = 0) (hv : α x ![v] = 0)
    (huv : 0 < Manifold.extDeriv (𝓡 3) α x ![u, v]) :
    Λ u ≠ 0 ∧ ∃ μ : ℂ, 0 < μ.im ∧ μ • Λ u = Λ v := by
  obtain ⟨r, hr⟩ : ∃ r : TangentSpace (𝓡 3) x, α x ![r] = 1 := by
    obtain ⟨r, ⟨hr, -⟩, -⟩ := Reeb.existsUnique_isReebVector hα x
    exact ⟨r, by rw [← hr]; congr 1; funext i; fin_cases i; rfl⟩
  have h1 : φ (Complex.I • Λ r) < 0 := (hc r).1 (by rw [hr]; exact one_pos)
  have hu0 : Λ u ≠ 0 := fun h => by
    obtain ⟨A, B, -, hB, -⟩ := exists_linear_bilinear (α x) (Manifold.extDeriv (𝓡 3) α x)
    have h2 : u = 0 := hΛ (by rw [h]; exact (map_zero Λ).symm)
    rw [h2, hB, map_zero, LinearMap.zero_apply] at huv
    exact lt_irrefl _ huv
  obtain ⟨μ, hμ⟩ := exists_smul_eq h1.ne hu0 (hφ u) (apply_smul_eq_zero hc hu) (hφ v)
    (apply_smul_eq_zero hc hv)
  refine ⟨hu0, μ, ?_, hμ⟩
  obtain ⟨b, hb, hbe⟩ := exists_basis_of_volume_pos hα (x := x) (e := ![r, u, v]) (by
    rw [Manifold.wedgeOne_apply_two]
    simpa [hu, hv, hr] using huv)
  have h2 := hframe b hb (-(Complex.I • Λ r)) (by rw [map_neg]; exact neg_pos.2 h1)
  refine im_pos_of_isPositiveFrame (r := Λ r) (u := Λ u) ?_
  rw [hμ]
  convert h2 using 1
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  rw [Fin.cons_succ, ← show frame b j = b (finCongr finrank_euclideanSpace_fin.symm j) from rfl,
    hbe]
  fin_cases j <;> rfl

end FurtherProofs.ContactClass.Stein
