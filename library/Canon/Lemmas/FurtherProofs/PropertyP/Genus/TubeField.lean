/-
Complex structures in tubes around tori.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.ChangeField
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.TorusPart
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.TorusTube

/-!
# Complex structures in tubes

A tube around an odd torus in a twisted space is the product of the torus and the plane.  The plane
is contracted, so the complex structure of the space can be made constant along bounded discs.

## Main results

* `FurtherProofs.PropertyP.TwistedSpace.exists_isComplexField_tube`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- The complex structure of a twisted space may be changed so that in a bounded tube around an odd
torus it depends on the point of the torus only. -/
theorem TwistedSpace.exists_isComplexField_tube (X : TwistedSpace)
    {j : torusPiece 0 isLocalFrameOn_planeFrame → X.toPiece} (hj : Piece.IsPart j) (r : ℝ) :
    ∃ s, IsComplexField X.isLocalFrameOn (Fin 2 → ℤˣ) s ∧ ∀ z v, ‖z‖ ≤ r →
      s (j (torusPiece.mk 0 isLocalFrameOn_planeFrame (z, v))) =
        s (j (torusPiece.mk 0 isLocalFrameOn_planeFrame (0, v))) := by
  let mk := torusPiece.mk 0 isLocalFrameOn_planeFrame
  have hA : IsTorusAtlas fun (_ : Unit) (p : (Fin 2 → ℝ) × ℂ) => mk (p.2, WithLp.toLp 2 p.1) :=
    isTorusAtlas_torusCoordinates 0 isLocalFrameOn_planeFrame (φ := fun _ => id)
      (fun _ => (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph) (fun p => ⟨(), p, rfl⟩)
      fun _ _ _ _ h => ⟨rfl, h⟩
  have hmk : ContMDiff (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓡 4) ∞ mk :=
    (torusPiece.isLocalDiffeomorph_mk 0 isLocalFrameOn_planeFrame).contMDiff
  -- the plane is contracted
  obtain ⟨h, hh, h1, h2⟩ := hA.exists_eq_apply
    (F := fun _ p => X.complexField (j (mk ((1 - p.1 : ℝ) • p.2.2, WithLp.toLp 2 p.2.1))))
    (fun _ => by
      have h1 : ContMDiff 𝓘(ℝ, ℝ × (Fin 2 → ℝ) × ℂ) (𝓘(ℝ, ℂ).prod (𝓡 2)) ∞
          fun p : ℝ × (Fin 2 → ℝ) × ℂ => (((1 - p.1 : ℝ) • p.2.2, WithLp.toLp 2 p.2.1) :
            ℂ × EuclideanSpace ℝ (Fin 2)) :=
        (((contDiff_const.sub contDiff_fst).smul (contDiff_snd.comp contDiff_snd)).contMDiff).prodMk
          ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp
            (contDiff_fst.comp contDiff_snd)).contMDiff
      exact (X.isComplexField.contMDiff.comp (hj.contMDiff.comp (hmk.comp h1))).contDiff)
    fun _ t i p => by
      obtain ⟨g, hg⟩ := hA.exists_smul_eq () i (p.1, (1 - t : ℝ) • p.2)
      have h1 : mk ((1 - t : ℝ) • (p + (Pi.single i 1, 0)).2,
          WithLp.toLp 2 (p + (Pi.single i 1, 0)).1) =
            g • mk ((1 - t : ℝ) • p.2, WithLp.toLp 2 p.1) := by
        rw [hg]
        simp
      show X.complexField (j (mk _)) = _
      rw [h1, hj.map_smul]
      exact X.isComplexField.smul g _
  let χ (x : torusPiece 0 isLocalFrameOn_planeFrame) : ℝ :=
    Real.smoothTransition (r ^ 2 + 1 - ‖(torusBase 0 isLocalFrameOn_planeFrame x).1‖ ^ 2)
  have hb := torusPiece.base_mk 0 isLocalFrameOn_planeFrame
  have hχ : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ χ := Real.smoothTransition.contDiff.comp_contMDiff
    (contMDiff_const.sub ((contDiff_norm_sq ℝ).comp_contMDiff
      (contMDiff_fst.comp RootData.contMDiff_base)))
  have hr : ∀ x ∉ torusBase 0 isLocalFrameOn_planeFrame ⁻¹' (Metric.closedBall 0 (|r| + 1) ×ˢ univ),
      χ x = 0 := fun x hx => Real.smoothTransition.zero_of_nonpos (by
    have h3 : |r| + 1 < ‖(torusBase 0 isLocalFrameOn_planeFrame x).1‖ := by
      by_contra! h3
      exact hx ⟨mem_closedBall_zero_iff.2 h3, trivial⟩
    have h4 := pow_le_pow_left₀ (by positivity) h3.le 2
    nlinarith [sq_abs r, abs_nonneg r])
  have hx (x : torusPiece 0 isLocalFrameOn_planeFrame) : ∃ z v, mk (z, v) = x := by
    obtain ⟨p, hp⟩ := torusPiece.exists_mk_eq 0 isLocalFrameOn_planeFrame x
    exact ⟨p.1, p.2, hp⟩
  have h3 (t : ℝ) (z : ℂ) (v : EuclideanSpace ℝ (Fin 2)) :
      h (t, mk (z, v)) = X.complexField (j (mk ((1 - t) • z, v))) := h1 () t (v, z)
  obtain ⟨s, hs, hs1, -⟩ := exists_isComplexField_of_homotopy (X := X) hj hh (fun ⟨t, x⟩ => by
      obtain ⟨z, v, rfl⟩ := hx x
      rw [h3]
      exact X.isComplexField.mul_self _) h2 (fun x => by
      obtain ⟨z, v, rfl⟩ := hx x
      rw [h3, sub_zero, one_smul]) hχ (fun g x => congrArg (fun w : ℂ × FlatTorus 2 =>
        Real.smoothTransition (r ^ 2 + 1 - ‖w.1‖ ^ 2)) (RootData.base_smul g x))
    (RootData.isCompact_preimage_base ((isCompact_closedBall _ _).prod isCompact_univ)) hr
  refine ⟨s, hs, fun z v hz => ?_⟩
  have h4 (z : ℂ) (hz : ‖z‖ ≤ r) : χ (mk (z, v)) = 1 := by
    refine Real.smoothTransition.one_of_one_le ?_
    rw [hb]
    nlinarith [norm_nonneg z]
  have h5 := hs1 (mk (z, v))
  have h6 := hs1 (mk (0, v))
  rw [h4 z hz, h3, sub_self, zero_smul] at h5
  rw [h4 0 (by simpa using (norm_nonneg z).trans hz), h3, sub_self, zero_smul] at h6
  exact h5.trans h6.symm

end FurtherProofs.PropertyP
