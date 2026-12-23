/-
The configuration density in coordinates in which the differences factor.
-/
import Canon.Lemmas.Jacobi.Convergence.Integrable

/-!
# The density in factored coordinates

If in some coordinates the difference of the two ends of every edge is a positive function times
another one, the density times the Jacobian of the coordinates is the product of the direction
forms on the second functions and their derivatives.  An alternating form on vectors moved along a
fixed one is bounded by its values with at most one vector moved.

## Main results

* `Jacobi.ThinRing.det_mul_density`
* `Jacobi.ThinRing.abs_apply_add_smul_le`
-/

open Manifold
open scoped ContDiff

noncomputable section

namespace Jacobi.ThinRing

open Convergence

/-- An alternating form on `u + l • e` differs from that on `u` by at most the values with one
vector replaced by `e`. -/
theorem abs_apply_add_smul_le {H : Type*} [Fintype H] [DecidableEq H] {M : Type*} [AddCommGroup M]
    [Module ℝ M] (f : M [⋀^H]→ₗ[ℝ] ℝ) (u : H → M) (l : H → ℝ) (e : M) :
    |f (fun a => u a + l a • e)| ≤ |f u| + ∑ a, |l a| * |f (Function.update u a e)| := by
  classical
  -- moving a further vector does not matter once one of them is `e`
  have hkey : ∀ (K : Finset H) (a : H), a ∉ K →
      f (Function.update (fun b => if b ∈ K then u b + l b • e else u b) a e) =
        f (Function.update u a e) := by
    intro K
    induction K using Finset.induction with
    | empty => simp
    | @insert b K hb ih =>
      intro a ha
      obtain ⟨hab, haK⟩ := not_or.1 (Finset.mem_insert.not.1 ha)
      set w := Function.update (fun c => if c ∈ K then u c + l c • e else u c) a e with hw
      have h1 : Function.update (fun c => if c ∈ insert b K then u c + l c • e else u c) a e =
          Function.update w b (u b + l b • e) := by
        funext c
        rcases eq_or_ne c a with rfl | hca
        · simp [hw, hab]
        rcases eq_or_ne c b with rfl | hcb
        · simp [hw, hca]
        · simp [hw, hca, hcb]
      have h2 : Function.update w b (u b) = w := by
        refine Function.update_eq_self_iff.2 ?_
        simp [hw, Ne.symm hab, hb]
      have h3 : f (Function.update w b e) = 0 :=
        f.map_eq_zero_of_eq _ (i := a) (j := b) (by simp [hw, hab]) hab
      rw [h1, f.map_update_add, f.map_update_smul, h2, h3, smul_zero, add_zero, hw, ih a haK]
  have hall : ∀ K : Finset H, f (fun b => if b ∈ K then u b + l b • e else u b) =
      f u + ∑ a ∈ K, l a * f (Function.update u a e) := by
    intro K
    induction K using Finset.induction with
    | empty => simp
    | @insert b K hb ih =>
      have h1 : (fun c => if c ∈ insert b K then u c + l c • e else u c) =
          Function.update (fun c => if c ∈ K then u c + l c • e else u c) b
            (u b + l b • e) := by
        funext c
        rcases eq_or_ne c b with rfl | hcb <;> simp [*]
      rw [h1, f.map_update_add, f.map_update_smul, hkey K b hb, Function.update_eq_self_iff.2
        (by simp [hb]), ih, Finset.sum_insert hb, smul_eq_mul]
      ring
  have h := hall Finset.univ
  simp only [Finset.mem_univ, if_true] at h
  rw [h]
  exact (abs_add_le _ _).trans (add_le_add le_rfl
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => (abs_mul _ _).le)))

variable {t s : ℕ} {γ : ℝ → Space}

/-- **The density in factored coordinates.** -/
theorem det_mul_density (hγ : ContDiff ℝ ∞ γ) (D : Diagram (Fin t) (Fin s))
    {T : Finset (HalfEdge (Fin t) (Fin s))} (hT : D.IsEdgeDirection T)
    {Φ : Config t s → Config t s} {Φ' : Config t s →L[ℝ] Config t s} {p : Config t s}
    (hΦ : HasFDerivAt Φ Φ' p) {σ : HalfEdge (Fin t) (Fin s) → Config t s → ℝ}
    (hσ : ∀ h, DifferentiableAt ℝ (σ h) p) (hσ0 : ∀ h, 0 < σ h p)
    {G : HalfEdge (Fin t) (Fin s) → Config t s → Space}
    {G' : HalfEdge (Fin t) (Fin s) → Config t s →L[ℝ] Space}
    (hG : ∀ h, HasFDerivAt (G h) (G' h) p)
    (hval : ∀ h, (fun q => Diagram.knotPosition γ (Φ q) (Diagram.vertexOf (D.pair h)) -
      Diagram.knotPosition γ (Φ q) (Diagram.vertexOf h)) =ᶠ[nhds p] fun q => σ h q • G h q) :
    Φ'.det * D.knotConfigurationDensity T γ (Φ p) = ((2 : ℝ) ^ T.card)⁻¹ *
      pairForm (pair_involutive D) (mem_iff_pair_notMem hT) (fun h => G h p)
        (fun h => (G' h : Config t s →ₗ[ℝ] Space)) configBasis := by
  rw [density_eq_pairForm D hT, mul_left_comm]
  change _ * (LinearMap.det (Φ' : Config t s →ₗ[ℝ] Config t s) * _) = _
  rw [← pairForm_comp]
  congr 1
  rw [pairForm_apply, pairForm_apply]
  refine Finset.sum_congr rfl fun π _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun h _ => ?_
  have hchain : HasFDerivAt (fun q => Diagram.knotPosition γ (Φ q) (Diagram.vertexOf (D.pair h)) -
        Diagram.knotPosition γ (Φ q) (Diagram.vertexOf h))
      ((velocity γ (Φ p) (Diagram.vertexOf (D.pair h)) -
        velocity γ (Φ p) (Diagram.vertexOf h)).comp Φ') p :=
    ((hasFDerivAt_knotPosition hγ _ _).sub (hasFDerivAt_knotPosition hγ _ _)).comp p hΦ
  have huniq := hchain.unique (((hσ h).hasFDerivAt.smul (hG h)).congr_of_eventuallyEq (hval h))
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  have happ : ∀ u, (velocity γ (Φ p) (Diagram.vertexOf (D.pair h)) -
      velocity γ (Φ p) (Diagram.vertexOf h)) (Φ' u) =
        σ h p • G' h u + fderiv ℝ (σ h) p u • G h p := fun u => by
    simpa using DFunLike.congr_fun huniq u
  rw [(hval h).eq_of_nhds, happ, happ]
  exact solidAngleForm_rescale (hσ0 h) _ _ _ _ _

end Jacobi.ThinRing

end
