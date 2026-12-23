/-
Maps between coverings by square roots.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Cover

/-!
# Maps of coverings

A map of manifolds lifts to the coverings by square roots as soon as the functions of its target,
taken along the map, are squares times the functions of its source.  The lift commutes with the
changes of the signs.

## Main definitions

* `FurtherProofs.PropertyP.RootData.coverMap`: the lift.

## Main results

* `FurtherProofs.PropertyP.RootData.contMDiff_coverMap`
* `FurtherProofs.PropertyP.RootData.mfderiv_coverMap_liftFrame`: the lift on lifted fields.
-/

open scoped Manifold ContDiff Topology
open Set Function Topology

noncomputable section

namespace FurtherProofs.PropertyP

namespace RootData

variable {ι W W' : Type*} [TopologicalSpace W] [TopologicalSpace W'] {a : RootData ι W}
  {b : RootData ι W'} {f : W → W'} {r : ι → W → ℂ}
  (h : ∀ i w, b.toFun i (f w) = r i w ^ 2 * a.toFun i w)

/-- The lift of the map `f` to the coverings, given square roots `r` of the ratios. -/
def coverMap (p : a.Cover) : b.Cover :=
  ⟨(f (a.proj p), fun i => r i (a.proj p) * a.root i p), fun i => by
    rw [mul_pow, root_sq]
    exact (h i _).symm⟩

@[simp]
theorem proj_coverMap (p : a.Cover) : b.proj (coverMap h p) = f (a.proj p) := rfl

@[simp]
theorem root_coverMap (i : ι) (p : a.Cover) :
    b.root i (coverMap h p) = r i (a.proj p) * a.root i p := rfl

theorem coverMap_smul (g : ι → ℤˣ) (p : a.Cover) : coverMap h (g • p) = g • coverMap h p :=
  Cover.ext rfl fun i => by
    simp only [root_coverMap, root_smul, proj_smul]
    ring

include h in
theorem ratio_ne_zero (i : ι) (w : W) : r i w ≠ 0 := fun h0 =>
  b.ne_zero i (f w) (by rw [h, h0, zero_pow two_ne_zero, zero_mul])

theorem injective_coverMap (hf : Injective f) : Injective (coverMap h) := fun p p' hp => by
  have h1 : a.proj p = a.proj p' := hf (congrArg b.proj hp)
  refine Cover.ext h1 fun i => ?_
  have h2 := congrArg (b.root i) hp
  rw [root_coverMap, root_coverMap, h1] at h2
  exact mul_left_cancel₀ (ratio_ne_zero h i _) h2

/-- The lift is onto the part of the covering over the image of the map. -/
theorem range_coverMap : range (coverMap h) = b.proj ⁻¹' range f := by
  ext p
  refine ⟨?_, ?_⟩
  · rintro ⟨p, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨w, hw⟩
    refine ⟨⟨(w, fun i => b.root i p / r i w), fun i => ?_⟩, Cover.ext hw fun i => ?_⟩
    · rw [div_pow, root_sq, ← hw, h, mul_div_cancel_left₀ _ (pow_ne_zero 2 (ratio_ne_zero h i w))]
    · exact mul_div_cancel₀ _ (ratio_ne_zero h i w)

theorem continuous_coverMap (hf : Continuous f) (hr : ∀ i, Continuous (r i)) :
    Continuous (coverMap h) :=
  isClosedEmbedding_val.isInducing.continuous_iff.2 ((hf.comp continuous_proj).prodMk
    (continuous_pi fun i => ((hr i).comp continuous_proj).mul (continuous_root i)))

variable [Finite ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H W] [IsManifold I ∞ W]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [ChartedSpace H' W'] [IsManifold I' ∞ W']

/-- **The lift is smooth.** -/
theorem contMDiff_coverMap (hf : ContMDiff I I' ∞ f) (hr : ∀ i, Continuous (r i)) :
    ContMDiff I I' ∞ (coverMap h) := fun p => by
  have hl := isLocalDiffeomorph_proj I' ∞ (coverMap h p)
  refine (ContMDiffAt.comp (g := hl.localInverse) (f := f ∘ a.proj) p hl.localInverse_contMDiffAt
    ((hf.comp contMDiff_proj) p)).congr_of_eventuallyEq ?_
  filter_upwards [(continuous_coverMap h hf.continuous hr).continuousAt.eventually
    hl.localInverse_eventuallyEq_left] with z hz
  exact hz.symm

theorem mfderiv_proj_mfderiv_coverMap (hf : ContMDiff I I' ∞ f) (hr : ∀ i, Continuous (r i))
    (p : a.Cover) (v : TangentSpace I p) :
    mfderiv I' I' b.proj (coverMap h p) (mfderiv I I' (coverMap h) p v) =
      mfderiv I I' f (a.proj p) (mfderiv I I a.proj p v) := by
  rw [← mfderiv_comp_apply p ((contMDiff_proj (n := ∞) _).mdifferentiableAt (by simp))
    ((contMDiff_coverMap h hf hr p).mdifferentiableAt (by simp)),
    ← mfderiv_comp_apply p ((hf _).mdifferentiableAt (by simp))
      ((contMDiff_proj (n := ∞) p).mdifferentiableAt (by simp))]
  rfl

variable {κ κ' : Type*} [Fintype κ']
  {e : κ → (w : W) → TangentSpace I w} {e' : κ' → (w : W') → TangentSpace I' w}

/-- **The lift on lifted fields**: the coefficients are those on the bases. -/
theorem mfderiv_coverMap_liftFrame (hf : ContMDiff I I' ∞ f) (hr : ∀ i, Continuous (r i))
    {c : κ → κ' → W → ℝ} (he : ∀ k w, mfderiv I I' f w (e k w) = ∑ l, c k l w • e' l (f w)) (k : κ)
    (p : a.Cover) : mfderiv I I' (coverMap h) p (a.liftFrame e k p) =
      ∑ l, c k l (a.proj p) • b.liftFrame e' l (coverMap h p) := by
  refine (isInvertible_mfderiv_proj (I := I') (coverMap h p)).injective ?_
  rw [mfderiv_proj_mfderiv_coverMap h hf hr, mfderiv_proj_liftFrame, he, map_sum]
  exact Finset.sum_congr rfl fun l _ => by
    rw [map_smul, mfderiv_proj_liftFrame]
    rfl

end RootData

end FurtherProofs.PropertyP
