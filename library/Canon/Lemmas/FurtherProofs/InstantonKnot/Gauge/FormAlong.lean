/-
The connection of a bundle along a map into the domain of a gauge.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Local
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Forms
import Canon.Lemmas.FurtherProofs.PropertyP.Parallel.Pullback

/-!
# Connections along maps

Along a map from a vector space into the domain of a gauge the connection of a bundle of quaternion
algebras is a one-form with values in the imaginary quaternions.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.along`: this form.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.fderiv_change_apply`: the derivative of a change of
  gauge along a map.
* `FurtherProofs.InstantonKnot.QuaternionBundle.along_apply`: the values of the form.
-/

open scoped ContDiff Quaternion
open Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {k l : T.Index}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {z v : P} {c : Fin n → ℝ}

/-- **The derivative of a change of gauge** along a map. -/
theorem MetricBundle.fderiv_change_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (F : MetricBundle T V) {q : P → M} (hq : MDifferentiableAt 𝓘(ℝ, P) I q z)
    (hk : q z ∈ T.source k) (hl : q z ∈ T.source l)
    (hc : mfderiv 𝓘(ℝ, P) I q z v = ∑ j, c j • T.frame j (q z)) (a : V) :
    fderiv ℝ (fun y => F.change k l (q y) a) z v = ∑ j, c j •
      (F.change k l (q z) (F.form l j (q z) a) - F.form k j (q z) (F.change k l (q z) a)) := by
  have h1 := mfderiv_comp z (((F.contMDiffOn_turn k l a).contMDiffAt
    (((T.isOpen_source k).inter (T.isOpen_source l)).mem_nhds ⟨hk, hl⟩)).mdifferentiableAt
      (by simp)) hq
  rw [mfderiv_eq_fderiv] at h1
  refine (DFunLike.congr_fun h1 v).trans ?_
  refine (congrArg (mfderiv I 𝓘(ℝ, V) (fun x => F.turn k x ((F.turn l x).symm a)) (q z))
    hc).trans ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => (map_smul _ _ _).trans (congrArg _ ?_)
  exact eq_sub_of_add_eq (F.turn_form k l j (q z) a hk hl).symm

variable [FiniteDimensional ℝ E]

namespace QuaternionBundle

variable (F : QuaternionBundle T) (p : P → T.piece k)

/-- The connection of the bundle along a map into the domain of a gauge. -/
def along : P → P →L[ℝ] ℍ[ℝ] := formPullback (T.isLocalFrameOn_gaugeFrame k) p (F.localForm k 0)

theorem re_along (z v : P) : (F.along p z v).re = 0 :=
  re_formPullback (fun i x => re_localForm (by simp) i x) v

variable {p}

/-- The connection is smooth where the map is. -/
theorem contDiffOn_along [BoundarylessManifold I M] {W : Set P} (hW : IsOpen W)
    (hp : ContMDiffOn 𝓘(ℝ, P) I ∞ p W) : ContDiffOn ℝ ∞ (F.along p) W :=
  contDiffOn_formPullback hW hp fun i =>
    contMDiff_localForm (by simpa using contMDiffOn_const)

/-- **The connection along a map**, on a vector with given coefficients in the frame. -/
theorem along_apply (hp : MDifferentiableAt 𝓘(ℝ, P) I p z)
    (hc : mfderiv 𝓘(ℝ, P) I (fun y => (p y : M)) z v = ∑ j, c j • T.frame j (p z)) :
    F.along p z v = ∑ j, c j • F.potential k j (p z) := by
  have h1 : (mfderiv 𝓘(ℝ, P) I p z v : E) = ∑ j, c j • T.frame j (p z) := by
    have h := mfderiv_comp z ((contMDiff_subtype_val (I := I) (n := 1)).mdifferentiableAt
      one_ne_zero) hp
    rw [mfderiv_opens_subtype_val] at h
    exact (DFunLike.congr_fun h v).symm.trans hc
  let Φ : E →ₗ[ℝ] ℍ[ℝ] := ofFrameMap (T.isLocalFrameOn_gaugeFrame k) (F.localForm k 0) (p z)
  have h2 (j : Fin n) : Φ (T.frame j (p z)) = F.potential k j (p z) := by
    have h3 (a : Fin n) : Φ (T.turn k (p z) a j • T.gauge k a (p z)) = T.turn k (p z) a j •
        ∑ b, T.turn k (p z) a b • F.potential k b (p z) := by
      refine (map_smul Φ _ _).trans (congrArg _ ?_)
      refine (ofFrame_apply_frame (T.isLocalFrameOn_gaugeFrame k) (F.localForm k 0) a
        (p z)).trans ?_
      simp [localForm]
    have h4 := sum_smul_sum_smul (T.turn k (p z)).transpose (T.turn k (p z))
      (fun b => F.potential k b (p z)) j
    rw [T.transpose_mul_turn] at h4
    refine (congrArg Φ (T.frame_eq_sum_gauge k j (p z))).trans ((map_sum Φ _ _).trans ?_)
    exact (Finset.sum_congr rfl fun a _ => h3 a).trans (h4.trans (by simp [Matrix.one_apply]))
  refine (congrArg Φ h1).trans ((map_sum Φ _ _).trans ?_)
  exact Finset.sum_congr rfl fun j _ => (map_smul Φ _ _).trans (congrArg _ (h2 j))

end QuaternionBundle

end FurtherProofs.InstantonKnot
