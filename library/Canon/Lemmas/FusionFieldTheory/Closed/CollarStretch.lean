/-
Equivalent bordisms with their outgoing collars matched up to the distance one.
-/
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.Bordism.CollarUnique

/-!
# Stretching the agreement of collars

An equivalence of bordisms respects the collars near the boundary only. Pushing a collar towards
its end, and pulling the other collar back by the same amount, gives a diffeomorphism which
respects the two collars up to the distance one.

## Main results

* `FusionFieldTheory.exists_diffeomorph_outCollar`: the diffeomorphism of an equivalence.
-/

open Set Function Manifold
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

/-- The half line has a diffeomorphism which shrinks the coordinates up to one by a factor below a
given distance and fixes the points from two on. -/
theorem exists_halfLine_squeeze {ε : ℝ} (hε : 0 < ε) :
    ∃ (a : ℝ) (S : EuclideanHalfSpace 1 ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ EuclideanHalfSpace 1), 0 < a ∧ a < ε ∧
      (∀ p, halfLineCoord p ≤ 1 → halfLineCoord (S p) = a * halfLineCoord p) ∧
        ∀ p, 2 ≤ halfLineCoord p → S p = p := by
  obtain ⟨a, ha, haε, ha1⟩ : ∃ a : ℝ, 0 < a ∧ a < ε ∧ a ≤ 1 :=
    ⟨min (ε / 2) 1, lt_min (by linarith) one_pos,
      (min_le_left _ _).trans_lt (by linarith), min_le_right _ _⟩
  obtain ⟨Φ, hmono, -, h0, h1, hs0, -⟩ := SmoothReparam.exists_diffeomorph_eq_affine
    (a := 1) (b := 2) (α₀ := a) (β₀ := 0) (α₁ := 1) (β₁ := 0) (by norm_num) ha one_pos
    (by linarith)
  have hΦ0 : Φ 0 = 0 := by rw [h0 0 zero_le_one]; ring
  have hΦs : Φ.symm 0 = 0 := by rw [hs0 0 (by linarith)]; ring
  have hpos : ∀ t, 0 ≤ t → 0 ≤ Φ t := fun t ht => hΦ0 ▸ hmono.monotone ht
  have hpos' : ∀ t, 0 ≤ t → 0 ≤ Φ.symm t := fun t ht => hmono.le_iff_le.1 (by
    rw [hΦ0, Φ.apply_symm_apply]
    exact ht)
  refine ⟨a,
          { toFun := halfLineMap Φ
            invFun := halfLineMap Φ.symm
            left_inv := fun p => ?_
            right_inv := fun p => ?_
            contMDiff_toFun := contMDiff_halfLineMap Φ.contMDiff.contDiff hpos
            contMDiff_invFun := contMDiff_halfLineMap Φ.symm.contMDiff.contDiff hpos' },
    ha, haε, fun p hp => ?_, fun p hp => ?_⟩
  · rw [halfLineMap_halfLineMap (hpos _ (halfLineCoord_nonneg p))]
    exact halfLineMap_eq_self (Φ.symm_apply_apply _)
  · rw [halfLineMap_halfLineMap (hpos' _ (halfLineCoord_nonneg p))]
    exact halfLineMap_eq_self (Φ.apply_symm_apply _)
  · change halfLineCoord (halfLineMap Φ p) = a * halfLineCoord p
    rw [halfLineCoord_map (hpos _ (halfLineCoord_nonneg p)), h0 _ hp]
    ring
  · refine halfLineMap_eq_self ?_
    rw [h1 _ hp]
    ring

variable {m : ℕ} {M N : BordismB.ClosedOrientedManifold m}

/-- **Equivalent bordisms are diffeomorphic respecting the outgoing collars up to one.** The
diffeomorphism preserves orientation. -/
theorem exists_diffeomorph_outCollar {W W' : BordismB M N} (h : W.Equiv W') :
    ∃ ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W'.carrier,
      W.orientation.Preserves W'.orientation ψ ∧
        ∀ p : EuclideanHalfSpace 1 × N.carrier, halfLineCoord p.1 ≤ 1 →
          ψ (W.outCollar p) = W'.outCollar p := by
  obtain ⟨ψ, hψ, -, ε, hε, hout⟩ := h
  obtain ⟨a, S, ha, haε, hS, hS2⟩ := exists_halfLine_squeeze hε
  let Γ : (EuclideanHalfSpace 1 × N.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 m), (𝓡∂ 1).prod (𝓡 m)⟯
      (EuclideanHalfSpace 1 × N.carrier) := S.prodCongr (Diffeomorph.refl (𝓡 m) N.carrier ∞)
  have hΓ : ∀ q : EuclideanHalfSpace 1 × N.carrier, 2 ≤ halfLineCoord q.1 → Γ q = q := fun q hq =>
    Prod.ext (hS2 _ hq) rfl
  let K : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W.carrier :=
    collarMapDiffeomorph W.isLocalDiffeomorph_outCollar W.injective_outCollar Γ hΓ
  let K' : W'.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W'.carrier :=
    collarMapDiffeomorph W'.isLocalDiffeomorph_outCollar W'.injective_outCollar Γ hΓ
  have hK : W.orientation.Preserves W.orientation K :=
    Orientation.preserves_collarMapDiffeomorph W.isLocalDiffeomorph_outCollar
      W.injective_outCollar (Orientation.neg_preserves_iff.2 W.reverses_outCollar) Γ hΓ
  have hK' : W'.orientation.Preserves W'.orientation K' :=
    Orientation.preserves_collarMapDiffeomorph W'.isLocalDiffeomorph_outCollar
      W'.injective_outCollar (Orientation.neg_preserves_iff.2 W'.reverses_outCollar) Γ hΓ
  refine ⟨K.trans (ψ.trans K'.symm),
    hK.diffeomorph_trans (hψ.diffeomorph_trans hK'.diffeomorph_symm), fun p hp => ?_⟩
  change K'.symm (ψ (K (W.outCollar p))) = _
  rw [show K (W.outCollar p) = W.outCollar (Γ p) from
    collarMap_apply W.injective_outCollar _ p,
    hout (Γ p) ((hS _ hp).trans_lt ((mul_le_of_le_one_right ha.le hp).trans_lt haε))]
  exact K'.toEquiv.symm_apply_eq.2 (collarMap_apply W'.injective_outCollar Γ p).symm

end FusionFieldTheory
