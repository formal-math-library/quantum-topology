/-
A family of diffeomorphisms of the boundary of a bordism run through in its collar.
-/
import Canon.Bordism.Category
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.Manifold.SupportedExtension

/-!
# Moves in a collar

## Main statements

* `FurtherTheorems.GraphLikeBasis.exists_collarMove`: a family of diffeomorphisms of the outgoing
  surface gives a diffeomorphism of the bordism with support in the collar.
-/

open scoped Manifold ContDiff
open BordismB Function Manifold Set

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-- **A family of diffeomorphisms of the outgoing surface**, run through in the collar, is a
diffeomorphism of the bordism. -/
theorem exists_collarMove {m : ℕ} {M N : ClosedOrientedManifold m} (W : BordismB M N)
    {D : ℝ → N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier}
    (hD : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡 m) ∞ fun q : ℝ × N.carrier => D q.1 q.2)
    (hD0 : ∀ x, D 0 x = x) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {ε : ℝ} (hθε : ∀ r, ε ≤ r → θ r = 0) :
    ∃ Φ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W.carrier,
      W.orientation.Preserves W.orientation Φ ∧
      (∀ q, Φ (W.outCollar q) = W.outCollar (q.1, D (θ (halfLineCoord q.1)) q.2)) ∧
      ∀ w, w ∉ W.outCollar '' {q | halfLineCoord q.1 < ε} → Φ w = w := by
  rcases isEmpty_or_nonempty N.carrier with hN | hN
  · exact ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.Preserves.id _, fun q => isEmptyElim q.2,
      fun _ _ => rfl⟩
  let g : ℝ → EuclideanHalfSpace 1 × N.carrier → EuclideanHalfSpace 1 × N.carrier :=
    fun s q => (q.1, D (s * θ (halfLineCoord q.1)) q.2)
  have hg : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 1).prod (𝓡 m))) ((𝓡∂ 1).prod (𝓡 m)) ∞
      fun q : ℝ × (EuclideanHalfSpace 1 × N.carrier) => g q.1 q.2 := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 1).prod (𝓡 m))) 𝓘(ℝ, ℝ) ∞
        fun q : ℝ × (EuclideanHalfSpace 1 × N.carrier) => q.1 * θ (halfLineCoord q.2.1) :=
      contMDiff_fst.smul (hθ.contMDiff.comp (contMDiff_halfLineCoord.comp
        (contMDiff_fst.comp contMDiff_snd)))
    exact (contMDiff_fst.comp contMDiff_snd).prodMk
      (hD.comp (h1.prodMk (contMDiff_snd.comp contMDiff_snd)))
  have hg' : ∀ s, ContMDiff ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m)) ∞ (g s) := fun s =>
    hg.comp (contMDiff_const.prodMk contMDiff_id)
  have hout := W.isLocalDiffeomorph_outCollar
  obtain ⟨Φ, hΦ, hΦo, hΦ0, hΦC⟩ := exists_diffeomorph_family_extend
    (.of_continuous_injective_isOpenMap hout.contMDiff.continuous W.injective_outCollar
      hout.isOpenMap) hout.contMDiff
    (fun q => ((hout q).mfderivToContinuousLinearEquiv (by simp)).bijective) hg
    (fun s => bijective_iff_has_inverse.2
      ⟨fun q => (q.1, (D (s * θ (halfLineCoord q.1))).symm q.2),
        fun q => Prod.ext rfl ((D _).symm_apply_apply q.2),
        fun q => Prod.ext rfl ((D _).apply_symm_apply q.2)⟩)
    (fun s q => bijective_mfderiv_of_injective ((injective_mfderiv_iff_of_fst_eq
      ((hg' s).mdifferentiable (by simp) q) fun _ => rfl).2
        ((D (s * θ (halfLineCoord q.1))).mfderivToContinuousLinearEquiv (by simp) q.2).injective))
    (C := (halfLineMk '' Icc 0 ε) ×ˢ univ)
    ((isCompact_Icc.image continuous_halfLineMk).prod isCompact_univ)
    (fun s q hq => by
      have h1 : ε ≤ halfLineCoord q.1 := by
        by_contra! h
        exact hq ⟨⟨_, ⟨halfLineCoord_nonneg _, h.le⟩, halfLineMk_coord _⟩, trivial⟩
      show (q.1, D (s * θ (halfLineCoord q.1)) q.2) = q
      rw [hθε _ h1, mul_zero, hD0])
  refine ⟨Φ 1, W.orientation.preserves_of_diffeomorph_family Φ hΦ
    (Diffeomorph.ext (hΦ0 0 (funext fun q => ?_))) 1, fun q => (hΦo 1 q).trans ?_, fun w hw => ?_⟩
  · show (q.1, D (0 * θ (halfLineCoord q.1)) q.2) = q
    rw [zero_mul, hD0]
  · show W.outCollar (q.1, D (1 * θ (halfLineCoord q.1)) q.2) = _
    rw [one_mul]
  by_cases h : w ∈ range W.outCollar
  · obtain ⟨q, rfl⟩ := h
    have h1 : ε ≤ halfLineCoord q.1 := not_lt.1 fun h => hw ⟨q, h, rfl⟩
    rw [hΦo]
    show W.outCollar (q.1, D (1 * θ (halfLineCoord q.1)) q.2) = _
    rw [hθε _ h1, mul_zero, hD0]
  · exact hΦC 1 w fun h' => h (image_subset_range _ _ h')

end FurtherTheorems.GraphLikeBasis
