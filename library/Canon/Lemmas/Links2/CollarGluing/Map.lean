/-
Maps between manifolds glued along collars are smooth.
-/
import Canon.Lemmas.Links2.CollarGluing.Inclusion
import Canon.Published2.CollarGluing.Map

/-!
# Smoothness of maps glued along collars

A map of manifolds glued along collars is determined by its restrictions to the two pieces, and it
is smooth when these are.  The inverses of diffeomorphisms that preserve the collars preserve the
collars.

## Main results

* `Published2.CollarGluing.map_bicollar`: the glued map along the two-sided collars.
* `Published2.CollarGluing.contMDiff_map`: the glued map is smooth.
* `Published2.CollarGluing.PreservesCollars.symm`: the inverse diffeomorphisms.
-/

open Set Function Filter Topology Manifold
open scoped ContDiff

noncomputable section

namespace Published2.CollarGluing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {X X' Y : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [TopologicalSpace X'] [ChartedSpace H X'] [IsManifold I ∞ X']
  [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J ∞ Y]
  {Z Z' W : Type*} [TopologicalSpace Z] [ChartedSpace H Z] [IsManifold I ∞ Z]
  [TopologicalSpace Z'] [ChartedSpace H Z'] [IsManifold I ∞ Z']
  [TopologicalSpace W] [ChartedSpace H' W] [IsManifold J ∞ W]
  {c : CollarGluing I J X X' Y} {d : CollarGluing I J Z Z' W}

section Maps

variable {f : X → Z} {f' : X' → Z'} {g : Y → W} (h : PreservesCollars c d f f' g)

/-- On the first piece the glued map is the first map. -/
@[simp]
theorem map_inl (x : X) : map h (c.inl x) = d.inl (f x) := rfl

/-- On the second piece the glued map is the second map. -/
@[simp]
theorem map_inr (x : X') : map h (c.inr x) = d.inr (f' x) := rfl

/-- Along the two-sided collars, close to the common piece, the glued map is
`(s, y) ↦ (s, g y)`. -/
theorem map_bicollar (y : Y) :
    ∀ᶠ p in 𝓝 ((0 : ℝ), y), map h (c.bicollar p) = d.bicollar (p.1, g p.2) := by
  have ht : ∀ φ : ℝ → ℝ, Continuous φ → φ 0 = 0 →
      Tendsto (fun p : ℝ × Y => (halfLineMk (φ p.1), p.2)) (𝓝 (0, y))
        (𝓝 ((0 : EuclideanHalfSpace 1), y)) := by
    intro φ hφ h0
    have hc : Continuous fun p : ℝ × Y => (halfLineMk (φ p.1), p.2) :=
      (continuous_halfLineMk.comp (hφ.comp continuous_fst)).prodMk continuous_snd
    simpa [h0, CollarPieces.halfLineMk_zero] using hc.tendsto (0, y)
  filter_upwards [(ht _ continuous_neg neg_zero).eventually (h.left y),
    (ht _ continuous_id rfl).eventually (h.right y)] with p hl hr
  rcases le_total p.1 0 with hp | hp
  · rw [c.bicollar_of_nonpos hp, d.bicollar_of_nonpos hp]
    exact congrArg d.inl hl
  · rw [c.bicollar_of_nonneg hp, d.bicollar_of_nonneg hp]
    exact congrArg d.inr hr

/-- The map glued from smooth maps is smooth. -/
theorem contMDiff_map (hf : ContMDiff I I ∞ f) (hf' : ContMDiff I I ∞ f')
    (hg : ContMDiff J J ∞ g) : ContMDiff I I ∞ (map h) := by
  refine c.contMDiff_iff.2 ⟨fun x _ => (d.contMDiff_inl.comp hf) x,
    fun x _ => (d.contMDiff_inr.comp hf') x, fun y => ?_⟩
  refine ContMDiffAt.congr_of_eventuallyEq ?_ (map_bicollar h y)
  exact (d.isLocalDiffeomorph_bicollar _).contMDiffAt.comp (0, y)
    ((contMDiff_fst.prodMk (hg.comp contMDiff_snd)) (0, y))

end Maps

/-- The inverses of diffeomorphisms that preserve the collars preserve the collars. -/
theorem PreservesCollars.symm {e : X ≃ₘ⟮I, I⟯ Z} {e' : X' ≃ₘ⟮I, I⟯ Z'} {g : Y ≃ₘ⟮J, J⟯ W}
    (h : PreservesCollars c d e e' g) : PreservesCollars d c e.symm e'.symm g.symm := by
  have ht (w : W) : Tendsto (fun q : EuclideanHalfSpace 1 × W => (q.1, g.symm q.2)) (𝓝 (0, w))
      (𝓝 ((0 : EuclideanHalfSpace 1), g.symm w)) :=
    (continuous_fst.prodMk (g.symm.continuous.comp continuous_snd)).tendsto (0, w)
  refine ⟨fun w => ?_, fun w => ?_⟩
  · filter_upwards [(ht w).eventually (h.left (g.symm w))] with q hq
    rw [g.apply_symm_apply] at hq
    rw [← hq, e.symm_apply_apply]
  · filter_upwards [(ht w).eventually (h.right (g.symm w))] with q hq
    rw [g.apply_symm_apply] at hq
    rw [← hq, e'.symm_apply_apply]

end Published2.CollarGluing
