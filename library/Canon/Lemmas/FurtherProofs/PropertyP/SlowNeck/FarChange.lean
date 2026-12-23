/-
Operators which are changed far out on the ends of a manifold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.AdjointPair
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Border
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Operators which are changed far out

Let an operator `T'` together with finitely many conditions `Λ` be invertible, and let `T` agree
with it on functions which are cut off far out.  If `T` and its formal adjoint are bounded below on
functions with support far out and the cut-off is slow, then `T` with the same conditions is
invertible, with a bound for the inverse which does not depend on the cut-off.

## Main results

* `FurtherProofs.PropertyP.exists_equiv_of_farOut`: the inverse.
-/

open scoped RealInnerProductSpace

noncomputable section

namespace FurtherProofs.PropertyP

variable {X Y F G U W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- The maps `m` and `n` cut functions off, and commute with `T` up to the symbol `σ` of the
differential of the cut-off. -/
structure IsCutOff (j : X →L[ℝ] F) (T : X →L[ℝ] G) (m : X →L[ℝ] X) (n : G →L[ℝ] G)
    (σ : F →L[ℝ] G) : Prop where
  inner_eq (g g' : G) : ⟪n g, g'⟫ = ⟪g, n g'⟫
  norm_le (g : G) : ‖n g‖ ≤ ‖g‖
  map_eq (u : X) : T (m u) = n (T u) + σ (j u)

variable {j : X →L[ℝ] F} {T T₀ : X →L[ℝ] G} {j' : Y →L[ℝ] G} {T' : Y →L[ℝ] F} {m : X →L[ℝ] X}
  {n : G →L[ℝ] G} {σ : F →L[ℝ] G} {Λ : X →L[ℝ] W} {c : U →L[ℝ] W}

/-- **An operator which is changed far out is invertible** if it is bounded below there. -/
theorem exists_equiv_of_farOut (hT : IsAdjointPair j T j' T') (hj : ∀ u, ‖j u‖ ≤ ‖u‖)
    (hm : IsCutOff j T m n σ) (hm₀ : IsCutOff j T₀ m n σ) (hTT : ∀ u, T₀ (m u) = T (m u))
    (hΛ : ∀ u, Λ (m u) = Λ u) {S₀ : (X × U) ≃L[ℝ] (G × W)}
    (hS₀ : S₀.toContinuousLinearMap = border T₀ Λ c) {C₀ C : ℝ} (hC₀ : 0 ≤ C₀) (hC : 0 ≤ C)
    (hinv : ∀ z, ‖S₀.symm z‖ ≤ C₀ * ‖z‖) (hfar : ∀ u, ‖u - m u‖ ≤ C * ‖T (u - m u)‖)
    (hfar' : ∀ g y, j' y = g - n g → ‖j' y‖ ≤ C * ‖T' y‖) (hσ : 2 * ((C₀ + C) * ‖σ‖) ≤ 1) :
    ∃ S : (X × U) ≃L[ℝ] (G × W), S.toContinuousLinearMap = border T Λ c ∧
      ∀ z, ‖S.symm z‖ ≤ 2 * (C₀ + 2 * C) * ‖z‖ := by
  have hS₀' : ∀ u x, S₀ (u, x) = (T₀ u, Λ u + c x) := fun u x =>
    congrArg (fun S : X × U →L[ℝ] G × W => S (u, x)) hS₀
  have hσj : ∀ u, ‖σ (j u)‖ ≤ ‖σ‖ * ‖u‖ := fun u =>
    (σ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hj u) (norm_nonneg σ))
  -- the lower bound
  have hlow : ∀ p : X × U, ‖p‖ ≤ 2 * (C₀ + 2 * C) * ‖border T Λ c p‖ := by
    rintro ⟨u, x⟩
    have hS : border T Λ c (u, x) = (T u, Λ u + c x) := rfl
    set S := border T Λ c (u, x)
    have h0 : ‖u‖ ≤ ‖(u, x)‖ := le_max_left _ _
    have h1 : ‖T u‖ ≤ ‖S‖ := hS ▸ le_max_left _ _
    have h2 : ‖Λ u + c x‖ ≤ ‖S‖ := hS ▸ le_max_right _ _
    have h3 : ‖u - m u‖ ≤ C * (2 * ‖S‖ + ‖σ‖ * ‖(u, x)‖) := by
      refine (hfar u).trans (mul_le_mul_of_nonneg_left ?_ hC)
      rw [map_sub, hm.map_eq, ← sub_sub]
      refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_)
        ((hσj u).trans (mul_le_mul_of_nonneg_left h0 (norm_nonneg σ))))
      linarith [hm.norm_le (T u)]
    have h4 : ‖(m u, x)‖ ≤ C₀ * (‖S‖ + ‖σ‖ * ‖(u, x)‖) := by
      have h5 := hinv (S₀ (m u, x))
      rw [S₀.symm_apply_apply, hS₀', hTT, hΛ] at h5
      refine h5.trans (mul_le_mul_of_nonneg_left (max_le ?_ ?_) hC₀)
      · rw [hm.map_eq]
        exact (norm_add_le _ _).trans (add_le_add ((hm.norm_le _).trans h1)
          ((hσj u).trans (mul_le_mul_of_nonneg_left h0 (norm_nonneg σ))))
      · exact h2.trans (le_add_of_nonneg_right (by positivity))
    have h5 : ‖(u, x)‖ ≤ ‖(m u, x)‖ + ‖u - m u‖ := by
      have h6 : (u, x) = (m u, x) + (u - m u, 0) := by simp
      calc ‖(u, x)‖ = ‖(m u, x) + (u - m u, (0 : U))‖ := congrArg _ h6
        _ ≤ _ := (norm_add_le _ _).trans (by simp [Prod.norm_def (u - m u, (0 : U))])
    nlinarith [norm_nonneg (u, x)]
  -- the range is dense
  set L := (WithLp.prodContinuousLinearEquiv 2 ℝ G W).symm
  set R : X × U →L[ℝ] WithLp 2 (G × W) := L.toContinuousLinearMap ∘L border T Λ c
  have hcl : IsClosed (Set.range R) := by
    have h1 : IsClosed (Set.range (border T Λ c)) :=
      ((border T Λ c).antilipschitz_of_bound (K := (2 * (C₀ + 2 * C)).toNNReal) fun p => by
        rw [Real.coe_toNNReal _ (by positivity)]
        exact hlow p).isClosed_range (border T Λ c).uniformContinuous
    have h2 : Set.range R = L '' Set.range (border T Λ c) := Set.range_comp L _
    rw [h2]
    exact L.toHomeomorph.isClosedMap _ h1
  have hbot : (R.range : Submodule ℝ _)ᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun z hz => ?_
    set w := z.fst
    set f := z.snd
    have horth : ∀ u x, ⟪w, T u⟫ + ⟪f, Λ u + c x⟫ = 0 := fun u x => by
      have h1 := (Submodule.mem_orthogonal' _ _).1 hz (R (u, x)) ⟨(u, x), rfl⟩
      rwa [WithLp.prod_inner_apply] at h1
    -- `w` is small where it is not cut off
    have h1 : ‖w - n w‖ ≤ C * (‖σ‖ * ‖w‖) := by
      obtain ⟨y, hy, hy'⟩ := hT.exists_eq (w - n w) (ContinuousLinearMap.adjoint σ w) fun u => by
        have h2 := horth (u - m u) 0
        rw [map_zero, add_zero, map_sub, map_sub, hΛ, sub_self, inner_zero_right, add_zero,
          hm.map_eq, inner_sub_right, inner_add_right] at h2
        rw [inner_sub_left, hm.inner_eq, ContinuousLinearMap.adjoint_inner_left]
        linarith
      have h2 := hfar' w y hy
      rw [hy, hy'] at h2
      refine h2.trans (mul_le_mul_of_nonneg_left ?_ hC)
      exact (ContinuousLinearMap.le_opNorm _ w).trans_eq (by rw [LinearIsometryEquiv.norm_map])
    -- the other part
    have h2 : ‖(n w, f)‖ ≤ ‖σ‖ * ‖w‖ * C₀ := by
      obtain ⟨⟨u, x⟩, hu⟩ := S₀.surjective (n w, f)
      have hux : ‖u‖ ≤ C₀ * ‖(n w, f)‖ := by
        rw [← hu]
        exact (le_max_left _ _).trans ((hinv (S₀ (u, x))).trans' (by rw [S₀.symm_apply_apply]; rfl))
      rw [hS₀'] at hu
      have h3 : ⟪n w, n w⟫ + ⟪f, f⟫ = -⟪w, σ (j u)⟫ := by
        have h4 := horth (m u) x
        have h5 : T₀ u = n w := congrArg Prod.fst hu
        have h6 : Λ u + c x = f := congrArg Prod.snd hu
        rw [hΛ, ← hTT, hm₀.map_eq, inner_add_right, ← hm.inner_eq, h5, h6] at h4
        linarith
      have h4 : ‖(n w, f)‖ * ‖(n w, f)‖ ≤ ⟪n w, n w⟫ + ⟪f, f⟫ := by
        rw [real_inner_self_eq_norm_mul_norm, real_inner_self_eq_norm_mul_norm]
        rcases le_total ‖n w‖ ‖f‖ with h | h
        · rw [Prod.norm_def, max_eq_right h]
          nlinarith [norm_nonneg (n w)]
        · rw [Prod.norm_def, max_eq_left h]
          nlinarith [norm_nonneg f]
      have h5 : -⟪w, σ (j u)⟫ ≤ ‖w‖ * (‖σ‖ * (C₀ * ‖(n w, f)‖)) := by
        rw [← inner_neg_right]
        refine (real_inner_le_norm _ _).trans ?_
        rw [norm_neg]
        exact mul_le_mul_of_nonneg_left ((hσj u).trans
          (mul_le_mul_of_nonneg_left hux (norm_nonneg σ))) (norm_nonneg w)
      rcases (norm_nonneg (n w, f)).eq_or_lt with h0 | h0
      · rw [← h0]
        positivity
      · exact le_of_mul_le_mul_right (by linarith) h0
    have h3 : ‖w‖ ≤ ‖n w‖ + ‖w - n w‖ := by
      simpa using norm_add_le (n w) (w - n w)
    have h4 : ‖n w‖ ≤ ‖(n w, f)‖ := le_max_left _ _
    have h5 : w = 0 := norm_le_zero_iff.1 (by nlinarith [norm_nonneg w])
    have h6 : f = 0 := by
      have h7 : ‖f‖ ≤ ‖(n w, f)‖ := le_max_right _ _
      rw [h5, norm_zero, mul_zero, zero_mul] at h2
      exact norm_le_zero_iff.1 (h7.trans (by simpa [h5] using h2))
    exact (WithLp.equiv 2 (G × W)).injective (Prod.ext h5 h6)
  have hsurj : Function.Surjective (border T Λ c) := by
    have h0 : IsClosed (R.range : Set (WithLp 2 (G × W))) := hcl
    have : CompleteSpace ↥(R.range : Submodule ℝ (WithLp 2 (G × W))) := h0.completeSpace_coe
    have h1 := Submodule.orthogonal_eq_bot_iff.1 hbot
    intro z
    obtain ⟨p, hp⟩ : L z ∈ R.range := h1 ▸ Submodule.mem_top
    exact ⟨p, L.injective hp⟩
  have hinj : Function.Injective (border T Λ c) := (injective_iff_map_eq_zero _).2 fun p hp =>
    norm_le_zero_iff.1 (by simpa [hp] using hlow p)
  refine ⟨ContinuousLinearEquiv.ofBijective (border T Λ c) (LinearMap.ker_eq_bot.2 hinj)
    (LinearMap.range_eq_top.2 hsurj), ContinuousLinearMap.ext fun _ => rfl, fun z => ?_⟩
  obtain ⟨p, rfl⟩ := hsurj z
  refine (hlow p).trans' (le_of_eq (congrArg norm ?_))
  exact (ContinuousLinearEquiv.ofBijective (border T Λ c) (LinearMap.ker_eq_bot.2 hinj)
    (LinearMap.range_eq_top.2 hsurj)).symm_apply_apply p

end FurtherProofs.PropertyP
