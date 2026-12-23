/-
The squeeze of a band towards its core.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.Reading

/-!
# Squeezed bands

A band squeezed at the rate `κ s` over the point `s` of its core keeps its differential along the
core.

## Main definitions

* `FurtherTheory.ColouredRelUnique.squeezeMap`.

## Main results

* `FurtherTheory.ColouredRelUnique.mfderivWithin_comp_squeezeMap`,
  `FurtherTheory.ColouredRelUnique.mfderivWithin_eq_of_eqOn`.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace FurtherTheory.ColouredRelUnique

/-- The squeeze of the plane towards the first axis at the rate `κ`. -/
def squeezeMap (κ : ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ := (q.1, squeeze (κ q.1) q.2)

@[simp] theorem squeezeMap_zero_right (κ : ℝ → ℝ) (s : ℝ) : squeezeMap κ (s, 0) = (s, 0) := by
  simp [squeezeMap]

theorem squeezeMap_of_eq_zero {κ : ℝ → ℝ} {q : ℝ × ℝ} (h : κ q.1 = 0) : squeezeMap κ q = q := by
  simp [squeezeMap, h]

theorem squeezeMap_mem (κ : ℝ → ℝ) {J : Set ℝ} {q : ℝ × ℝ} (hq : q ∈ J ×ˢ Icc (-1 : ℝ) 1) :
    squeezeMap κ q ∈ J ×ˢ Icc (-1 : ℝ) 1 :=
  ⟨hq.1, squeeze_mem_Icc _ hq.2⟩

theorem contDiff_squeezeMap {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ) : ContDiff ℝ ∞ (squeezeMap κ) :=
  contDiff_fst.prodMk (contDiff_squeeze.comp ((hκ.comp contDiff_fst).prodMk contDiff_snd))

/-- Along the axis the squeeze has the differential of the identity. -/
theorem hasFDerivAt_squeezeMap {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ) (s : ℝ) :
    HasFDerivAt (squeezeMap κ) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (s, 0) := by
  have hd : HasFDerivAt (squeezeMap κ) (fderiv ℝ (squeezeMap κ) (s, 0)) (s, 0) :=
    ((contDiff_squeezeMap hκ).differentiable (by simp) _).hasFDerivAt
  have e1 : fderiv ℝ (squeezeMap κ) (s, 0) (1, 0) = (1, 0) := by
    refine (hd.comp_hasDerivAt (f := fun r : ℝ => (r, (0 : ℝ))) s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ)))).unique ?_
    simp only [Function.comp_def, squeezeMap_zero_right]
    exact (hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ))
  have e2 : fderiv ℝ (squeezeMap κ) (s, 0) (0, 1) = (0, 1) :=
    (hd.comp_hasDerivAt (f := fun r : ℝ => (s, r)) 0
      ((hasDerivAt_const (0 : ℝ) s).prodMk (hasDerivAt_id 0))).unique
      ((hasDerivAt_const (0 : ℝ) s).prodMk (hasDerivAt_squeeze (κ s)))
  convert hd using 1
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  rw [hv, map_add, map_add, map_smul, map_smul, map_smul, map_smul, e1, e2]
  simp

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- Two maps which agree on a set have the differential there of each, within larger sets. -/
theorem mfderivWithin_eq_of_eqOn {f g : ℝ × ℝ → F} {S A B : Set (ℝ × ℝ)} {x : ℝ × ℝ}
    (hA : S ⊆ A) (hB : S ⊆ B) (hx : x ∈ S) (hS : UniqueDiffWithinAt ℝ S x) (hfg : EqOn f g S)
    (hf : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f A x)
    (hg : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g B x) :
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f A x = mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g B x := by
  rw [← mfderivWithin_subset hA hS.uniqueMDiffWithinAt hf,
    ← mfderivWithin_subset hB hS.uniqueMDiffWithinAt hg]
  exact mfderivWithin_congr hfg (hfg hx)

/-- **A squeezed band has the same differential along its core.** -/
theorem mfderivWithin_comp_squeezeMap {f : ℝ × ℝ → F} {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ)
    {J : Set ℝ} {s : ℝ} (hJ : UniqueDiffWithinAt ℝ J s)
    (hf : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (J ×ˢ Icc (-1) 1) (s, 0)) :
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => f (squeezeMap κ q)) (J ×ˢ Icc (-1) 1) (s, 0) =
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (J ×ˢ Icc (-1) 1) (s, 0) := by
  have hu : UniqueDiffWithinAt ℝ (J ×ˢ Icc (-1 : ℝ) 1) ((s, 0) : ℝ × ℝ) :=
    hJ.prod (uniqueDiffOn_Icc (by norm_num) 0 ⟨by norm_num, by norm_num⟩)
  have hd := (hasFDerivAt_squeezeMap hκ s).hasFDerivWithinAt (s := J ×ˢ Icc (-1 : ℝ) 1)
  have hf' : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (J ×ˢ Icc (-1) 1) (squeezeMap κ (s, 0))
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (J ×ˢ Icc (-1) 1) (s, 0)) :=
    (squeezeMap_zero_right κ s).symm ▸ hf.hasMFDerivWithinAt
  have h := (hf'.comp (s, 0) hd.hasMFDerivWithinAt fun q hq => squeezeMap_mem κ hq).mfderivWithin
    hu.uniqueMDiffWithinAt
  exact h.trans (ContinuousLinearMap.comp_id _)

end FurtherTheory.ColouredRelUnique
