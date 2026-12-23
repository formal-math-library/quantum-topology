import Canon.Lemmas.Bordism.GluingMaps
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.StableInvariance.Domain

/-!
# The pieces of a gluing are domains

The bicollar of a gluing preserves the product orientation along the seam, since it does so on
the side of the second piece, and so each of the two pieces is a closed domain of the gluing.

## Main results

* `FurtherProofs.DInvariant.BordismB.IsGluing.preservesAt_bicollar`: the orientation along the
  seam.
* `FurtherProofs.DInvariant.BordismB.IsGluing.isDomain_left`,
  `FurtherProofs.DInvariant.BordismB.IsGluing.isDomain_right`: the pieces as domains. -/

open Set Function Filter Manifold FurtherProofs.DInvariant.Manifold

open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.DInvariant.BordismB.IsGluing

open _root_.BordismB _root_.BordismB.IsGluing

open FurtherProofs.DInvariant

variable {m : ℕ} {M N P : ClosedOrientedManifold m} {W₁ : BordismB M N} {W₂ : BordismB N P}
  {X : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}

variable (h : IsGluing W₁ W₂ X j₁ j₂)

include h

/-- **The bicollar preserves orientation at the seam.** -/
theorem preservesAt_bicollar (y : N.carrier) :
    (lineOrientation.prod N.orientation).PreservesAt X.orientation (bicollar W₁ W₂ j₁ j₂)
      ((0 : ℝ), y) := by
  have hβ := h.isLocalDiffeomorphAt_bicollar y
  rcases Orientation.preservesAt_or_neg (lineOrientation.prod N.orientation) X.orientation
    (hβ.mfderivToContinuousLinearEquiv (by simp)).bijective with hp | hp
  · exact hp
  -- otherwise it reverses just inside the second piece, where the inclusion preserves
  exfalso
  have hline : ContinuousAt (fun s : ℝ => (s, y)) 0 :=
    (continuous_id.prodMk continuous_const).continuousAt
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    (hline.eventually (hp.eventually (hβ.contMDiffAt.of_le (by simp))))
  have ht : (0 : ℝ) < ε / 2 := half_pos hε
  have hmem := hball (show dist (ε / 2) 0 < ε by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht]
    exact half_lt_self hε)
  have hcoord : halfLineCoord (halfLineMk (ε / 2)) = ε / 2 := halfLineCoord_mk_of_nonneg ht.le
  have h1 := Orientation.PreservesAt.halfCollar (oL := N.orientation) (o := -X.orientation)
    (β := bicollar W₁ W₂ j₁ j₂) (p := (halfLineMk (ε / 2), y))
    (by rw [hcoord]; exact hmem) (h.contMDiff_bicollar.mdifferentiableAt (by simp))
  have heq : (fun q : EuclideanHalfSpace 1 × N.carrier =>
      bicollar W₁ W₂ j₁ j₂ (q.1.1 0, q.2)) = j₂ ∘ W₂.inCollar := h.comp_inCollar_eq.symm
  rw [heq] at h1
  have hoff : W₂.inCollar (halfLineMk (ε / 2), y) ∉ W₂.inCollar '' {p | p.1.1 0 = 0} := by
    rintro ⟨p, hp0, hpe⟩
    have h2 : halfLineCoord p.1 = ε / 2 := by rw [W₂.injective_inCollar hpe, hcoord]
    exact ht.ne' (h2.symm.trans hp0)
  exact h1.not_neg <| by
    rw [Orientation.neg_neg]
    exact (h.preservesAt_right _ hoff).comp (Orientation.preserves_iff_forall_preservesAt.1
      W₂.preserves_inCollar _) ((h.isLocalDiffeomorphAt_right _ hoff).mdifferentiableAt (by simp))
      ((W₂.isLocalDiffeomorph_inCollar _).mdifferentiableAt (by simp))

/-- **The first piece is a domain of the gluing.** -/
theorem isDomain_left : BordismB.IsDomain X.orientation W₁ j₁ := by
  have hσ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞
      (Prod.map Neg.neg id : ℝ × N.carrier → ℝ × N.carrier) :=
    ((Diffeomorph.mk (Equiv.neg ℝ) contDiff_neg.contMDiff contDiff_neg.contMDiff).prodCongr
      (Diffeomorph.refl (𝓡 m) N.carrier ∞)).isLocalDiffeomorph
  refine isDomain_of_collar h.injective_left h.contMDiff_left W₁.isLocalDiffeomorph_outCollar
    W₁.preserves_outCollar_neg (β := bicollar W₁ W₂ j₁ j₂ ∘ Prod.map Neg.neg id) (fun y => ?_)
    (fun y => ?_) ⟨1, one_pos, fun p _ => congrFun comp_outCollar_eq p⟩
    fun w hw => ⟨h.isLocalDiffeomorphAt_left w hw, h.preservesAt_left w hw⟩
  · refine IsLocalDiffeomorphAt.comp _ _ (hσ (0, y)) ?_
    rw [show Prod.map Neg.neg id ((0 : ℝ), y) = (0, y) from Prod.ext neg_zero rfl]
    exact h.isLocalDiffeomorphAt_bicollar y
  · have h1 := Orientation.PreservesAt.halfCollar_neg (p := (halfLineMk 0, y))
      (oL := N.orientation) (o := X.orientation) (β := bicollar W₁ W₂ j₁ j₂)
      (by rw [halfLineCoord_mk_of_nonneg le_rfl, neg_zero]; exact h.preservesAt_bicollar y)
      (h.contMDiff_bicollar.mdifferentiableAt (by simp))
    rw [Orientation.prod_neg]
    have h2 := Orientation.preservesAt_neg_neg_iff.2 h1
    rwa [Orientation.neg_neg] at h2

/-- **The second piece is a domain of the gluing.** -/
theorem isDomain_right : BordismB.IsDomain X.orientation W₂ j₂ := by
  refine isDomain_of_collar h.injective_right h.contMDiff_right W₂.isLocalDiffeomorph_inCollar
    W₂.preserves_inCollar (β := bicollar W₁ W₂ j₁ j₂) h.isLocalDiffeomorphAt_bicollar (fun y => ?_)
    ⟨1, one_pos, fun p _ => congrFun h.comp_inCollar_eq p⟩
    fun w hw => ⟨h.isLocalDiffeomorphAt_right w hw, h.preservesAt_right w hw⟩
  exact Orientation.PreservesAt.halfCollar (p := (halfLineMk 0, y))
    (by rw [halfLineCoord_mk_of_nonneg le_rfl]; exact h.preservesAt_bicollar y)
    (h.contMDiff_bicollar.mdifferentiableAt (by simp))

end FurtherProofs.DInvariant.BordismB.IsGluing

end
