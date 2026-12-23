/-
A regular compact level of a function on space as a closed oriented surface.
-/
import Canon.Bordism.Basic
import Canon.Lemmas.LinearAlgebra.Orientation.TopForm
import Canon.Lemmas.Manifold.Orientation.Transverse
import Canon.Lemmas.Manifold.RegularLevelSet
import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Regular levels in space as oriented surfaces

A compact level of a smooth function on three-space on which the derivative does not vanish is a
closed surface in space, oriented so that a positive basis of a tangent plane followed by the
gradient is positive in space.

## Main results

* `FusionFieldTheory.exists_levelSurface`: **the surface of a regular compact level.**
-/

open BordismB Module Set Function
open scoped Manifold ContDiff Gradient

noncomputable section

namespace FusionFieldTheory

/-- The determinant of a vector followed by two others in the standard basis of space is the
determinant of the two followed by the vector. -/
theorem det_cons_eq_det_snoc {n : ℕ} (hn : n = 2) (N : EuclideanSpace ℝ (Fin 3))
    (w : Fin n → EuclideanSpace ℝ (Fin 3)) :
    ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
        (finCongr (congrArg (· + 1) hn).symm)).det (Fin.cons N w) =
      (Matrix.of fun i j : Fin 3 => (![w (Fin.cast hn.symm 0), w (Fin.cast hn.symm 1), N] :
        Fin 3 → EuclideanSpace ℝ (Fin 3)) i j).det := by
  subst hn
  rw [show Fin.cons N w = ![N, w 0, w 1] by ext i; fin_cases i <;> rfl,
    Basis.det_reindex, Basis.det_apply, Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Basis.toMatrix_apply, comp_apply, finCongr_apply, Fin.cast_eq_self,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  simp
  ring

/-- **The surface of a regular compact level.** A compact level of a smooth function on space with
nonvanishing derivative on it is the image of a closed oriented surface under a smooth embedding
for which a positive basis, followed by the gradient, is positive. -/
theorem exists_levelSurface {T : EuclideanSpace ℝ (Fin 3) → ℝ} (hT : ContDiff ℝ ∞ T) {c : ℝ}
    (hc : IsCompact {q | T q = c}) (hreg : ∀ q, T q = c → fderiv ℝ T q ≠ 0) :
    ∃ (L : ClosedOrientedManifold 2) (Ψ : L.carrier → EuclideanSpace ℝ (Fin 3)),
      ContMDiff (𝓡 2) (𝓡 3) ∞ Ψ ∧ Injective Ψ ∧ (∀ x, Injective (mfderiv (𝓡 2) (𝓡 3) Ψ x)) ∧
      range Ψ = {q | T q = c} ∧
      ∀ x (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) x)),
        b.orientation = L.orientation.toFun x → 0 < (Matrix.of fun i j : Fin 3 => (![
          mfderiv (𝓡 2) (𝓡 3) Ψ x (b (Fin.cast finrank_euclideanSpace_fin.symm 0)),
          mfderiv (𝓡 2) (𝓡 3) Ψ x (b (Fin.cast finrank_euclideanSpace_fin.symm 1)),
          ∇ T (Ψ x)] : Fin 3 → EuclideanSpace ℝ (Fin 3)) i j).det := by
  have hd : ∀ q, fderiv ℝ (fun q => T q - c) q = fderiv ℝ T q := fun q => fderiv_sub_const c
  have h : Manifold.IsRegularLevelSet {q | T q = c} (fun q => T q - c) :=
    ⟨fun q => sub_eq_zero.symm, hT.sub contDiff_const, fun q hq => (hd q).trans_ne (hreg q hq)⟩
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1 := finrank_euclideanSpace_fin
  let _ := h.chartedSpace hE
  have := h.isManifold hE
  have : CompactSpace {q | T q = c} := isCompact_iff_compactSpace.1 hc
  have hι := h.contMDiff_val hE
  have hN : Continuous fun x : {q | T q = c} => ∇ T x.1 :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.continuous.comp
      (hT.continuous_fderiv (by simp))).comp continuous_subtype_val
  have hnot : ∀ x : {q | T q = c}, ∇ T x.1 ∉ range (mfderiv (𝓡 2) (𝓡 3) Subtype.val x) := by
    rintro x ⟨v, hv⟩
    have h1 := h.fderiv_mfderiv_val hE x v
    rw [hd, hv] at h1
    have h2 : inner ℝ (∇ T x.1) (∇ T x.1) = (0 : ℝ) := InnerProductSpace.toDual_symm_apply.trans h1
    refine hreg _ x.2 ((InnerProductSpace.toDual ℝ _).symm.injective ?_)
    exact (inner_self_eq_zero.1 h2).trans (map_zero _).symm
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  let b₃ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 1)) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex (finCongr (congrArg (· + 1) hn).symm)
  refine ⟨{
    carrier := {q | T q = c}
    orientation := Manifold.Orientation.ofTransverse b₃ (hι.of_le (by simp)) hN
      (h.injective_mfderiv_val hE) hnot },
    Subtype.val, hι, Subtype.val_injective, h.injective_mfderiv_val hE, Subtype.range_coe,
    fun x b hb => ?_⟩
  have h1 := (AlternatingMap.rayOfNeZero_eq_iff_mul_pos b _ _ _ _).1 hb
  rw [Basis.det_self, one_mul] at h1
  exact h1.trans_eq (det_cons_eq_det_snoc hn _ _)

end FusionFieldTheory
