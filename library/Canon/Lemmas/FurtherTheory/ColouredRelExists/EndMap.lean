/-
The straight sub-rectangles of a strip at one of its ends.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelExists.Fields
import Canon.Lemmas.FurtherTheory.ColouredRelExists.Tips

/-!
# Straight bands at the end of a strip

The band of a strand at an end of a strip is an affine change of the parameters of the strip seen
from that end.  Along the centre line of the strand it is a field when its sign is that of the end.

## Main definitions and results

* `FurtherTheory.ColouredRelExists.endMap`: the straight band.
* `FurtherTheory.ColouredRelExists.isField_endMap`: it is a field along the centre line.
* `FurtherTheory.ColouredRelExists.injective_mfderivWithin_endMap`: what agrees with it near the
  end is immersed there.
-/

open scoped Manifold ContDiff Topology
open Set Filter Skein Skein.KRel

noncomputable section

namespace FurtherTheory.ColouredRelExists

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {nV nE : ℕ} (G : StripGraph F nV nE) {e : Fin nE} {b : Bool}
  {N : ℕ} {k : Fin N} {a₀ a₁ κ u v : ℝ}

/-- The straight band round the height `y₀` of the strip of `e` seen from its end `b`: the depth
is `a₀ + a₁ s` and the height `y₀ + κ t`. -/
def endMap (e : Fin nE) (b : Bool) (a₀ a₁ y₀ κ : ℝ) (q : ℝ × ℝ) : F :=
  endStrip G e b (a₀ + a₁ * q.1, y₀ + κ * q.2)

/-- The parameters of a straight band of a strand are parameters of the strip. -/
theorem endMap_mapsTo (hκ : |κ| ≤ 1 / (2 * N)) (hu : ∀ s ∈ Icc u v, a₀ + a₁ * s ∈ Icc (0 : ℝ) 1) :
    MapsTo (fun q : ℝ × ℝ => (a₀ + a₁ * q.1, cableCentre N k + κ * q.2))
      (Icc u v ×ˢ Icc (-1 : ℝ) 1) bandRect := fun q hq => by
  refine ⟨hu _ hq.1, Ioo_subset_Icc_self (centre_add_mem k ?_)⟩
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 hq.2)).trans hκ

omit [IsManifold (𝓡 2) ∞ F] in
/-- The straight band of a strand is smooth up to the end. -/
theorem contMDiffOn_endMap (hκ : |κ| ≤ 1 / (2 * N))
    (hu : ∀ s ∈ Icc u v, a₀ + a₁ * s ∈ Icc (0 : ℝ) 1) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (endMap G e b a₀ a₁ (cableCentre N k) κ)
      (Icc u v ×ˢ Icc (-1 : ℝ) 1) :=
  (contMDiffOn_endStrip G e b).comp
    (show ContDiff ℝ ∞ fun q : ℝ × ℝ => (a₀ + a₁ * q.1, cableCentre N k + κ * q.2) by
      fun_prop).contMDiff.contMDiffOn (endMap_mapsTo hκ hu)

/-- **The straight band is a field** along the centre line of its strand, when its determinant
has the sign of the end. -/
theorem isField_endMap (o : Manifold.Orientation (𝓡 2) F) {ε : ℝ}
    (hε : ∀ (a₀ a₁ b₀ b₁ : ℝ) (q : ℝ × ℝ),
      (a₀ + a₁ * q.1, b₀ + b₁ * q.2) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 → 0 < ε * (a₁ * b₁) →
        stdPlane.PreservesAt o (fun p => endStrip G e b (a₀ + a₁ * p.1, b₀ + b₁ * p.2)) q)
    (hsign : 0 < ε * (a₁ * κ)) {γ : ℝ → F}
    (hu : ∀ s ∈ Ioo u v, a₀ + a₁ * s ∈ Ioo (0 : ℝ) 1 ∧
      γ s = endStrip G e b (a₀ + a₁ * s, cableCentre N k)) :
    IsField o γ (endMap G e b a₀ a₁ (cableCentre N k) κ) (Ioo u v) := by
  have hmem : ∀ s ∈ Ioo u v, (a₀ + a₁ * s, cableCentre N k + κ * 0) ∈
      Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := fun s hs => by
    rw [mul_zero, add_zero]
    exact ⟨(hu s hs).1, cableCentre_mem_Ioo k⟩
  have hA : ContDiff ℝ ∞ fun q : ℝ × ℝ => (a₀ + a₁ * q.1, cableCentre N k + κ * q.2) := by
    fun_prop
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => hε _ _ _ _ _ (hmem s hs) hsign⟩
  · rw [(hu s hs).2, endMap, mul_zero, add_zero]
  · filter_upwards [(hA.continuous.continuousAt (x := ((s, 0) : ℝ × ℝ))).preimage_mem_nhds
      ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds (hmem s hs))] with q hq
    exact ((contMDiffOn_endStrip G e b).contMDiffAt (mem_of_superset
      ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hq)
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))).comp q (hA.contMDiff q)

omit [IsManifold (𝓡 2) ∞ F] in
/-- A rectangle which is a straight band near one of its ends is immersed there. -/
theorem injective_mfderivWithin_endMap {α : ℝ × ℝ → F}
    (hα : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ α bandRect) (huv : u < v) (h0 : 0 ≤ u) (h1 : v ≤ 1)
    (heq : ∀ q ∈ Icc u v ×ˢ Icc (-1 : ℝ) 1, α q = endMap G e b a₀ a₁ (cableCentre N k) κ q)
    (ha : a₁ ≠ 0) (hκ0 : κ ≠ 0) (hκ : |κ| ≤ 1 / (2 * N))
    (hu : ∀ s ∈ Icc u v, a₀ + a₁ * s ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ}
    (hq : q ∈ Icc u v ×ˢ Icc (-1 : ℝ) 1) :
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) α bandRect q) := by
  have hsub : Icc u v ×ˢ Icc (-1 : ℝ) 1 ⊆ bandRect := prod_mono (Icc_subset_Icc h0 h1) Subset.rfl
  have hU : UniqueDiffOn ℝ (Icc u v ×ˢ Icc (-1 : ℝ) 1) :=
    (uniqueDiffOn_Icc huv).prod (uniqueDiffOn_Icc (by norm_num))
  rw [← mfderivWithin_subset hsub (hU q hq).uniqueMDiffWithinAt
      ((hα q (hsub hq)).mdifferentiableWithinAt (by simp)),
    mfderivWithin_congr heq (heq q hq)]
  have hd := hasFDerivAt_affine a₀ a₁ (cableCentre N k) κ q
  refine injective_mfderivWithin_comp (contMDiffOn_endStrip G e b) hU (endMap_mapsTo hκ hu) hq
    hd.differentiableAt ?_ (injective_mfderivWithin_endStrip G e b (endMap_mapsTo hκ hu hq))
  rw [hd.fderiv]
  intro x y hxy
  have e1 := congrArg Prod.fst hxy
  have e2 := congrArg Prod.snd hxy
  simp [ha, hκ0] at e1 e2
  exact Prod.ext e1 e2

end FurtherTheory.ColouredRelExists
