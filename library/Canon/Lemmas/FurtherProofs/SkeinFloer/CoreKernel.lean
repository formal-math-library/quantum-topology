/-
The kernel of the filling of a tube of a knot.
-/
import Canon.Lemmas.FurtherProofs.SkeinFloer.CoreCrossing.Filling
import Canon.Lemmas.FurtherProofs.SkeinFloer.CoreCrossing.KnotKernel
import Canon.Lemmas.FurtherProofs.SkeinFloer.SplitDifference

/-!
# The kernel of the filling of a tube

Let `c` be a knot in an oriented three-manifold `M`.  Two framed links of `M - c` which are isotopic
in `M` differ by core crossings, and the core crossings are relations of the filling of a tube of
`c`.

## Main results

* `FurtherProofs.SkeinFloer.coreCrossingSpan_knotTube_le`: the core crossings are relations of the
  filling.
* `FurtherProofs.SkeinFloer.ker_map_val_le_fillingRelations`: so the kernel of the filling is
  spanned by the relations of the filling.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SkeinFloer

open Skein

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {L : Knot.Link (𝓡 3) M 1} {N : Knot.Tube L}
  {oM : Manifold.Orientation (𝓡 3) M} {F : Type*} [Field F] {A : Fˣ}

/-- **Core crossings are relations of the filling**, over a field in which `A` is not a root of
unity. -/
theorem coreCrossingSpan_knotTube_le
    (hN : ∀ ℓ, (thickenedOrientation annulusOrientation).Preserves oM
      (tubeFill N (Real.exp (-ℓ)))) (hA : ∀ n > 0, A ^ n ≠ 1) :
    coreCrossingSpan oM L.complement F A (knotTube N) ≤ fillingRelations oM N F A := by
  have hnorm : ∀ (x y ρ : ℝ), 0 < ρ → (‖(⟨x, y⟩ : ℂ)‖ < ρ ↔ x ^ 2 + y ^ 2 < ρ ^ 2) :=
    fun x y ρ hρ => by
      rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_lt' hρ]
  refine coreCrossingSpan_le (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
    (isLatticeCover_knotTube N) (by rw [tubeCircle_knotTube]; rfl) hA
    fun ρ Φ K₁ K₂ hρ hΦ hid hd h => mk_sub_mk_mem_fillingRelations hN hρ hΦ
      (fun u _ x hx => hid u x fun hx' => hx ?_) (fun θ w hw => ?_) h F A
  · obtain ⟨p, hp, rfl⟩ := hx'
    exact ⟨(2 * Real.pi * p 0, ⟨p 1, p 2⟩),
      ⟨mem_univ _, mem_ball_zero_iff.2 ((hnorm _ _ _ hρ).2 hp)⟩, rfl⟩
  · have h1 := hd !₂[θ / (2 * Real.pi), w.re, w.im] (by
      have h2 := Complex.sq_norm w
      rw [hw, Complex.normSq_apply] at h2
      simp only
      simp
      linarith)
    have h2 : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := by field_simp
    have h3 : knotTube N !₂[θ / (2 * Real.pi), w.re, w.im] = N 0 (θ, w) := by
      simp [knotTube, h2]
    rwa [h3] at h1

/-- **The kernel of the filling.**  Over a field in which `A` is not a root of unity, the skeins of
the complement of a knot which vanish in the manifold are relations of the filling of a tube of the
knot. -/
theorem ker_map_val_le_fillingRelations [SigmaCompactSpace M]
    (hN : ∀ ℓ, (thickenedOrientation annulusOrientation).Preserves oM
      (tubeFill N (Real.exp (-ℓ)))) (hA : ∀ n > 0, A ^ n ≠ 1) :
    LinearMap.ker (SkeinModule.map (oM.restrictOpens L.complement) oM F A Subtype.val) ≤
      fillingRelations oM N F A :=
  (ker_map_val_le_coreCrossingSpan oM N F A).trans (coreCrossingSpan_knotTube_le hN hA)

end FurtherProofs.SkeinFloer
