/-
Cutting along an annulus: the construction of the proofs and the official relation.
-/
import Canon.Manifold3.CutAlong
import Canon.Manifold3.TorusDecomposition.Proofs.Annulus.Cut

/-!
# Cutting a 3-manifold along an annulus

The proofs cut a 3-manifold `X` along an annulus by choosing a band around it, an open product
neighbourhood `c : (S¹ × [0, 1]) × ℝ → X`, and taking the part `|s| < 1` away:
`NormalSurfaces.AnnulusCut.cut c`.  The official notion `Manifold3.IsCutAlong A Y` is the relation
that `Y` is what is left on removing some open product neighbourhood of the subset `A`.  For a
properly embedded annulus `A` the sets `Y` in this relation are exactly the sets `cut c`, for the
bands `c` with middle annulus `A`.

## Main results

* `Published2.Links.Manifold3.isCutAlong_cut`: a cut along a band is a cut along its middle annulus.
* `Published2.Links.Manifold3.isCutAlong_annulus_iff`: every cut along an annulus arises so.
-/

open Set Topology NormalSurfaces AnnulusCut
open scoped unitInterval

namespace Published2.Links.Manifold3

variable {X : Type} [TopologicalSpace X] [T2Space X]

/-- What the proofs leave of `X` on cutting along the band `c` is, in the official sense, `X` cut
along the middle annulus `c (·, 0)` of the band. -/
theorem isCutAlong_cut {c : (Circle × I) × ℝ → X} (hc : IsBand c) :
    _root_.Manifold3.IsCutAlong (side c 0) (cut c) := by
  have hc0 : IsEmbedding fun p : Circle × I => c (p, 0) :=
    hc.isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  let e : Circle × I ≃ₜ side c 0 := hc0.toHomeomorph
  let T : side c 0 × ℝ ≃ₜ (Circle × I) × ℝ := e.symm.prodCongr (Homeomorph.refl ℝ)
  have himage (s : Set ℝ) : (c ∘ T) '' {q | q.2 ∈ s} = c '' {q | q.2 ∈ s} := by
    rw [image_comp]
    refine congrArg _ (Set.ext fun q => ⟨?_, fun hq => ⟨T.symm q, hq, T.apply_symm_apply q⟩⟩)
    rintro ⟨q, hq, rfl⟩
    exact hq
  refine ⟨c ∘ T, hc.isOpenEmbedding.comp T.isOpenEmbedding,
    fun x => congrArg Subtype.val (e.apply_symm_apply x), ?_, ?_⟩
  · rw [himage]
    simpa only [mem_Icc, abs_le] using hc.isCompact_closedBand.isClosed
  · rw [himage]
    simp only [cut, mem_Ioo, abs_lt]

/-- **The two notions of cutting along an annulus agree**: for a properly embedded annulus `A`, one
that meets the boundary of the 3-manifold `X` exactly in its two rims, the subset `Y` is `X` cut
along `A` in the official sense exactly when it is left by a band with middle annulus `A`. -/
theorem isCutAlong_annulus_iff {A Y : Set X} (e : Circle × I ≃ₜ A)
    (he : ∀ p, (e p : X) ∈ Canon.manifoldBoundary 3 X ↔ p.2 = 0 ∨ p.2 = 1) :
    _root_.Manifold3.IsCutAlong A Y ↔ ∃ c, IsBand c ∧ side c 0 = A ∧ cut c = Y := by
  constructor
  · rintro ⟨k, hk, hk0, -, rfl⟩
    let T : (Circle × I) × ℝ ≃ₜ A × ℝ := e.prodCongr (Homeomorph.refl ℝ)
    have hT0 (p : Circle × I) : (k ∘ T) (p, 0) = e p := hk0 (e p)
    refine ⟨k ∘ T, .of_collar (hk.comp T.isOpenEmbedding) fun p => by rw [hT0, he], ?_, ?_⟩
    · ext x
      simp only [side, hT0, mem_range]
      exact ⟨fun ⟨p, hp⟩ => hp ▸ (e p).2, fun hx => ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
    · rw [cut, image_comp]
      refine congrArg (fun s => (k '' s)ᶜ) (Set.ext fun q => ⟨?_, fun hq =>
        ⟨T.symm q, abs_lt.2 hq, T.apply_symm_apply q⟩⟩)
      rintro ⟨q, hq, rfl⟩
      exact abs_lt.1 hq
  · rintro ⟨c, hc, rfl, rfl⟩
    exact isCutAlong_cut hc

end Published2.Links.Manifold3
