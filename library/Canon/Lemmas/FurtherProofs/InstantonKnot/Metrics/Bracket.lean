/-
The structure functions of frames whose fields are multiplied by functions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LeviCivita
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Stretch

/-!
# The brackets of multiples of the fields

The fields of the orthonormal frame of a metric are multiplied by functions.  They are the frame of
another metric, whose structure functions are given by those of the first one and by the derivatives
of the functions.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.gauge_stretch`: the fields in a gauge.
* `FurtherProofs.InstantonKnot.MetricFrame.bracket_stretch`: the structure functions.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {G : T.Stretch} {k : T.Index} {x : M}

/-- The fields of the new frame in a gauge whose rotation commutes with the factors. -/
theorem gauge_stretch {f : Fin n → ℝ} (hG : G.toFun x = Matrix.diagonal f)
    (h : ∀ i j, T.turn k x i j * f j = f i * T.turn k x i j) (i : Fin n) :
    (T.stretch G).gauge k i x = f i • T.gauge k i x := by
  have h1 (j : Fin n) : (T.stretch G).frame j x = f j • T.frame j x := by
    simp [stretch, hG, Matrix.diagonal_apply, ite_smul]
  simp only [gauge, Finset.smul_sum, smul_smul, ← h]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_smul, h1]; rfl

variable {f : Fin n → M → ℝ}
  (hG : ∀ y ∈ T.source k, ∀ i, (T.stretch G).gauge k i y = f i y • T.gauge k i y)
  (hk : x ∈ T.source k) (h0 : ∀ i, f i x ≠ 0)
include hG hk h0

/-- The coefficients in a frame whose fields are multiplied by functions. -/
private theorem coeff_stretch (m : Fin n) (v : TangentSpace I x) :
    ((T.stretch G).isLocalFrameOn_gauge k).coeff m x v =
      (f m x)⁻¹ * (T.isLocalFrameOn_gauge k).coeff m x v := by
  refine LinearMap.congr_fun (g := (f m x)⁻¹ • (T.isLocalFrameOn_gauge k).coeff m x)
    (((T.isLocalFrameOn_gauge k).toBasisAt hk).ext fun j => ?_) v
  have h := ((T.stretch G).isLocalFrameOn_gauge k).coeff_self hk m j
  rw [hG x hk, map_smul, smul_eq_mul] at h
  rw [IsLocalFrameOn.toBasisAt_coe, LinearMap.smul_apply, smul_eq_mul,
    (T.isLocalFrameOn_gauge k).coeff_self hk]
  refine mul_left_cancel₀ (h0 j) (h.trans ?_)
  split_ifs with hjm
  · rw [hjm, mul_one, mul_inv_cancel₀ (h0 m)]
  · simp

/-- **The structure functions** of a frame whose fields are multiplied by functions. -/
theorem bracket_stretch [CompleteSpace E] (hf : ∀ i, MDifferentiableAt I 𝓘(ℝ) (f i) x)
    (i j m : Fin n) : (T.stretch G).bracket k i j m x =
      (f m x)⁻¹ * (f i x * f j x * T.bracket k i j m x +
        (if j = m then f i x * frameDeriv (T.gauge k) i (f j) x else 0) -
          if i = m then f j x * frameDeriv (T.gauge k) j (f i) x else 0) := by
  have h (i : Fin n) : (T.stretch G).gauge k i =ᶠ[𝓝 x] f i • T.gauge k i := by
    filter_upwards [(T.isOpen_source k).mem_nhds hk] with y hy using hG y hy i
  have hd (i : Fin n) : MDifferentiableAt I I.tangent
      (fun y => (⟨y, T.gauge k i y⟩ : TangentBundle I M)) x :=
    ((T.isLocalFrameOn_gauge k).contMDiffAt (T.isOpen_source k) hk i).mdifferentiableAt (by simp)
  refine (coeff_stretch hG hk h0 m _).trans ?_
  rw [(h i).mlieBracket_vectorField_eq (h j), VectorField.mlieBracket_smul_left (hf i) (hd i),
    VectorField.mlieBracket_smul_right (hf j) (hd j), smul_add, smul_smul, smul_smul, map_add,
    map_add, map_smul, map_smul, map_smul, (T.isLocalFrameOn_gauge k).coeff_self hk,
    (T.isLocalFrameOn_gauge k).coeff_self hk]
  have h1 : mvfderiv I (f i) x ((f j • T.gauge k j) x) =
      f j x * frameDeriv (T.gauge k) j (f i) x := map_smul (mvfderiv I (f i) x) _ _
  have h2 : mvfderiv I (f j) x (T.gauge k i x) = frameDeriv (T.gauge k) i (f j) x := rfl
  rw [h1, h2, bracket]
  split_ifs <;> simp only [smul_eq_mul] <;> ring

end FurtherProofs.InstantonKnot.MetricFrame
