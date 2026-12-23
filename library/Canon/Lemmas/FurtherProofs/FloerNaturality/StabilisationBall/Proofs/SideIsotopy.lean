/-
Surfaces of the three-sphere whose sides correspond to those of a symmetric one are isotopic.
-/
import Canon.Bridge.Proofs.Heegaard.Waldhausen.PairIsotopy
import Canon.Lemmas.FurtherTheory.FloerNaturality.LocalIsotopy

/-!
# Isotopies between surfaces with corresponding sides

Let a surface of the three-sphere be invariant under a reflection and miss the pole.  Then any two
surfaces whose sides correspond to its sides under homeomorphisms are isotopic.

## Main results

* `FurtherProofs.StabilisationBall.exists_isotopy_of_homeomorph`
-/

noncomputable section

open Set Metric Function Topology FurtherTheory.FloerNaturality
open Canon.Chartwise (IsCompactSide)
open scoped Manifold ContDiff

namespace FurtherProofs.StabilisationBall

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- Two surfaces whose sides correspond under homeomorphisms to those of a surface which a
reflection keeps and which misses the pole are isotopic. -/
theorem exists_isotopy_of_homeomorph {h k r : S3 → ℝ} (hh : IsCompactSide h) (hk : IsCompactSide k)
    (hr : IsCompactSide r) (hrefl : ∀ y, r (Braid.reflectDiffeomorph y) = r y)
    (hpole : ∀ y : S3, y.1 3 = 1 → r y ≠ 0)
    (hF : ∃ F : S3 ≃ₜ S3, (∀ x, 0 < h x ↔ 0 < r (F x)) ∧ ∀ x, h x = 0 ↔ r (F x) = 0)
    (hF' : ∃ F : S3 ≃ₜ S3, (∀ x, 0 < k x ↔ 0 < r (F x)) ∧ ∀ x, k x = 0 ↔ r (F x) = 0) :
    ∃ Ψ : ℝ → S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3, IsIsotopyOn univ ∅ Ψ ∧
      ∀ x, SignType.sign (k (Ψ 1 x)) = SignType.sign (h x) := by
  have step : ∀ f : S3 → ℝ, IsCompactSide f →
      (∃ F : S3 ≃ₜ S3, (∀ x, 0 < f x ↔ 0 < r (F x)) ∧ ∀ x, f x = 0 ↔ r (F x) = 0) →
      ∃ T : Canon.LinkMotion (𝓡 3) S3, ∀ x,
        SignType.sign (r (T.toFun 1 x)) = SignType.sign (f x) := fun f hf ⟨F, hFp, hFz⟩ => by
    obtain ⟨T, h1, h2, -⟩ := Manifold3.exists_motion_of_homeomorph_sides hf.contMDiff hf.regular
      hr.contMDiff hr.regular hrefl hpole F hFp hFz
    have hinj : Injective (T.toFun 1) := LeftInverse.injective (T.left_inv 1)
    have key : ∀ {P Q : Set S3}, T.toFun 1 '' P = Q → ∀ x, T.toFun 1 x ∈ Q ↔ x ∈ P := fun h x => by
      rw [← h, hinj.mem_set_image]
    refine ⟨T, fun x => ?_⟩
    have h3 : 0 ≤ r (T.toFun 1 x) ↔ 0 ≤ f x := key h1 x
    have h4 : r (T.toFun 1 x) ≤ 0 ↔ f x ≤ 0 := key h2 x
    rcases lt_trichotomy (f x) 0 with h | h | h
    · rw [sign_neg h, sign_neg (not_le.1 fun h' => h.not_ge (h3.1 h'))]
    · rw [h, le_antisymm (h4.2 h.le) (h3.2 h.ge)]
    · rw [sign_pos h, sign_pos (not_le.1 fun h' => h.not_ge (h4.1 h'))]
  obtain ⟨A, hA⟩ := step h hh hF
  obtain ⟨B, hB⟩ := step k hk hF'
  let T := A.trans B.symm
  refine ⟨fun t => ⟨⟨T.toFun t, T.invFun t, T.left_inv t, T.right_inv t⟩,
    T.contMDiff_toFun_apply t, T.contMDiff_invFun.comp (contMDiff_const.prodMk contMDiff_id)⟩,
    ⟨T.contMDiff_toFun, T.zero, fun _ x hx => (hx (mem_univ x)).elim, fun _ _ hx => hx.elim⟩,
    fun x => ?_⟩
  show SignType.sign (k (B.invFun 1 (A.toFun 1 x))) = _
  rw [← hB, B.right_inv, hA]

end FurtherProofs.StabilisationBall

end
