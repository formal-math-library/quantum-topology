/-
The height and the field at the edge of a tube.
-/
import Canon.Lemmas.Manifold.LevelBicollar.Fields
import Canon.Lemmas.FurtherProofs.ContactClass.Slit.Proofs.Relative

/-!
# The edge of a tube

A function with the regular value `0` on a closed three-manifold, moved down by `1`, is a height
along the edge of its side for the field that crosses the edge, multiplied by the function.

## Main results

* `FurtherProofs.ContactClass.exists_isEdgePair`: the field.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace FurtherProofs.ContactClass

open Canon.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {k : M → ℝ}

/-- A function `k ≤ 2` with the regular value `0`, moved down by `1`, is a height along the edge of
its side. -/
theorem exists_isEdgePair (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k)
    (hreg : ∀ x, k x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x)) (hk2 : ∀ x, k x ≤ 2) :
    ∃ X, IsEdgePair k X fun x => k x - 1 := by
  obtain ⟨δ, hδ, -, hδk⟩ := Manifold.exists_pos_forall_abs_sub_le_mfderiv_ne_zero hk (c := 0)
    one_pos (isClosed_Icc.preimage hk.continuous).isCompact fun x hx h0 => by
      obtain ⟨v, hv⟩ := hreg x hx (1 : ℝ)
      rw [h0] at hv
      exact zero_ne_one (α := ℝ) hv
  obtain ⟨Y, hY, hY1⟩ := Manifold.exists_field_mfderiv_eq_one hk (K := {x | |k x - 0| ≤ δ})
    (isClosed_le (hk.continuous.sub continuous_const).abs continuous_const) hδk
  let X : M → EuclideanSpace ℝ (Fin 3) := fun x => k x • (Y x : EuclideanSpace ℝ (Fin 3))
  have hX (x) (hx : k x = 0) : X x = 0 :=
    (congrArg (· • (Y x : EuclideanSpace ℝ (Fin 3))) hx).trans (zero_smul ℝ _)
  refine ⟨X, hk, hreg, hk.smul_section hY, hk.sub contMDiff_const, fun x hx => ?_, fun x hx => ?_,
    fun x hx => ?_, fun x hx h0 => (h0 (hX x hx)).elim, ?_⟩
  · exact abs_le.2 ⟨by linarith, by linarith [hk2 x]⟩
  · simp only [rateAlong, hX x hx]
    exact map_zero _
  · simp [hX x hx, hx]
  · filter_upwards [mem_nhdsSet_iff_exists.2 ⟨{x | |k x| < δ}, isOpen_lt hk.continuous.abs
      continuous_const, fun x hx => by simpa [show k x = 0 from hx] using hδ, subset_rfl⟩]
      with x hx h0
    have h1 := (((hk x).mdifferentiableAt (by simp)).hasMFDerivAt.sub
      (hasMFDerivAt_const (1 : ℝ) x)).mfderiv
    have h2 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x (k x • Y x) = k x * 1 :=
      ((mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x).map_smul (k x) (Y x)).trans
        (congrArg (k x • ·) (hY1 x (by simpa using hx.le)))
    exact h0.trans_eq (((DFunLike.congr_fun h1 _).trans ((sub_zero _).trans h2)).trans
      (mul_one (k x))).symm

end FurtherProofs.ContactClass

end
