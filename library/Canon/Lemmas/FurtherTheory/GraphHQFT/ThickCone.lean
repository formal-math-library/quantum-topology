/-
Diffeomorphisms between thickened strata close to the strata.
-/
import Canon.Lemmas.Calculus.ImageCone
import Canon.Lemmas.FurtherTheory.GraphHQFT.ImagePlace

/-!
# Diffeomorphisms close to strata

A thickened stratum of a ribbon graph is differentiable up to its boundary, with injective
derivative.  A diffeomorphism that carries the framing at a point of a stratum to the framing at a
point of another one therefore carries thin cones about the framing to thin cones about the framing.

## Main results

* `FurtherTheory.GraphHQFT.IsThick.exists_close`: thin cones go to thin cones.
* `FurtherTheory.GraphHQFT.sameRay_velocity_comp`: diffeomorphisms keep curves in the same direction
  in the same direction.
-/

open Set Filter Topology RibbonGraphB HQFT
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

/-- The points that are not beyond given levels form a convex set. -/
theorem convex_within (F : Set Bool) : Convex ℝ (within F) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h₁ := hp.1 h
    have h₂ := hq.1 h
    change 0 ≤ a * p.2.1 + b * q.2.1
    positivity
  · have h₁ := hp.2 h
    have h₂ := hq.2 h
    change a * p.2.1 + b * q.2.1 ≤ 1
    nlinarith

/-- The box is not beyond the levels. -/
theorem box_subset_within (F : Set Bool) : box ⊆ within F :=
  fun _ hp => ⟨fun _ => hp.2.1.1, fun _ => hp.2.1.2⟩

/-- Derivatives within the points that are not beyond given levels are unique. -/
theorem uniqueDiffOn_within (F : Set Bool) : UniqueDiffOn ℝ (within F) := by
  refine uniqueDiffOn_convex (convex_within F) ⟨(1 / 2, 1 / 2, 0), ?_⟩
  refine mem_interior_iff_mem_nhds.2 (mem_of_superset (prod_mem_nhds univ_mem
    (prod_mem_nhds (Icc_mem_nhds (a := (0 : ℝ)) (b := 1) (by norm_num) (by norm_num)) univ_mem)) ?_)
  exact fun p hp => ⟨fun _ => hp.2.1.1, fun _ => hp.2.1.2⟩

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {T : ℝ × ℝ × ℝ → W} {S : Set (ℝ × ℝ × ℝ)} {p : ℝ × ℝ × ℝ}

/-- A smooth map of a part of space is smooth in the chart at its value. -/
theorem contDiffWithinAt_extChartAt (h : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) J ∞ T S p) :
    ContDiffWithinAt ℝ ∞ (extChartAt J (T p) ∘ T) S p :=
  (contMDiffWithinAt_iff_target.1 h).2.contDiffWithinAt

/-- The derivative of a smooth map of a part of space is that in the chart at its value. -/
theorem fderivWithin_extChartAt (h : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) J ∞ T S p) :
    fderivWithin ℝ (extChartAt J (T p) ∘ T) S p = mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) J T S p := by
  rw [(h.mdifferentiableWithinAt (by simp)).mfderivWithin]
  simp only [mfld_simps]
  rfl

end Chart

variable {V W : HQFT.Cobordism.{0} 2}

/-- The velocity of the image of a curve. -/
theorem velocity_comp (f : V.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.W) {c : ℝ → V.W}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) c 0) :
    velocity (fun z => f (c z)) = mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) f (c 0) (velocity c) := by
  have h := (HasMFDerivAt.comp (0 : ℝ) (g := f) (f.mdifferentiable (by simp) _).hasMFDerivAt
    hc.hasMFDerivAt).mfderiv
  exact congrArg (fun D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => D 1) h

/-- A diffeomorphism keeps curves in motion. -/
theorem velocity_comp_ne_zero (f : V.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.W) {c : ℝ → V.W}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) c 0) (h : velocity c ≠ 0) :
    velocity (fun z => f (c z)) ≠ 0 := by
  rw [velocity_comp f hc]
  exact fun h₀ => h ((f.isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) _).injective
    (h₀.trans (map_zero _).symm))

/-- A diffeomorphism keeps curves in the same direction in the same direction. -/
theorem sameRay_velocity_comp (f : V.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.W) {c c' : ℝ → V.W}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) c 0)
    (hc' : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) c' 0) (h₀ : c 0 = c' 0)
    (h : SameRay ℝ (velocity c) (velocity c')) :
    SameRay ℝ (velocity fun z => f (c z)) (velocity fun z => f (c' z)) := by
  rw [velocity_comp f hc, velocity_comp f hc', ← h₀]
  let D : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) f (c 0)
  exact h.map D.toLinearMap

/-- The velocity of the line along the third coordinate. -/
theorem velocity_line {F : Set Bool} {T : ℝ × ℝ × ℝ → W.W} {a : ℝ × ℝ}
    (ha : (a.1, a.2, 0) ∈ within F)
    (h : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) T (within F) (a.1, a.2, 0)) :
    velocity (fun z => T (a.1, a.2, z)) =
      mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) T (within F) (a.1, a.2, 0) (0, 0, 1) := by
  have hl : HasFDerivAt (fun z : ℝ => (a.1, a.2, z))
      (ContinuousLinearMap.toSpanSingleton ℝ ((0, 0, 1) : ℝ × ℝ × ℝ)) 0 :=
    ((hasDerivAt_const (0 : ℝ) a.1).prodMk ((hasDerivAt_const (0 : ℝ) a.2).prodMk
      (hasDerivAt_id (0 : ℝ)))).hasFDerivAt
  have hs : univ ⊆ (fun z : ℝ => (a.1, a.2, z)) ⁻¹' within F := fun _ _ => ha
  have h := HasMFDerivWithinAt.comp (0 : ℝ) (g := T) h.hasMFDerivWithinAt
    hl.hasMFDerivAt.hasMFDerivWithinAt hs
  rw [hasMFDerivWithinAt_univ] at h
  exact (congrArg (fun D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => D 1) h.mfderiv).trans
    (congrArg (mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) T (within F) (a.1, a.2, 0) :
        ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)))
      (ContinuousLinearMap.toSpanSingleton_apply_one ℝ ((0, 0, 1) : ℝ × ℝ × ℝ)))

namespace IsThick

variable {F : Set Bool} {T : ℝ × ℝ × ℝ → W.W} (h : IsThick W F T)

include h

/-- A thickened stratum is smooth. -/
theorem contMDiffWithinAt {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ T (within F) p := by
  obtain ⟨U, hU, hbU, hs, -⟩ := h
  refine (hs p ⟨hbU hp, box_subset_within F hp⟩).mono_of_mem_nhdsWithin ?_
  rw [inter_comm]
  exact inter_mem_nhdsWithin _ (hU.mem_nhds (hbU hp))

/-- The derivative of a thickened stratum is injective. -/
theorem injective_mfderivWithin {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) T (within F) p) := by
  obtain ⟨U, hU, hbU, -, -, H⟩ := h
  exact (H p ⟨hbU hp, box_subset_within F hp⟩).1

variable {a : ℝ × ℝ} (ha : (a.1, a.2, 0) ∈ box)

include ha

/-- The line along the framing is differentiable. -/
theorem mdifferentiableAt_line :
    MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun z => T (a.1, a.2, z)) 0 := by
  have hw := box_subset_within F ha
  have hs : univ ⊆ (fun z : ℝ => (a.1, a.2, z)) ⁻¹' within F := fun _ _ => hw
  have hl : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun z : ℝ => (a.1, a.2, z)) 0 :=
    DifferentiableAt.mdifferentiableAt (by fun_prop)
  exact mdifferentiableWithinAt_univ.1 (MDifferentiableWithinAt.comp (0 : ℝ) (g := T)
    ((h.contMDiffWithinAt ha).mdifferentiableWithinAt (by simp)) hl.mdifferentiableWithinAt hs)

/-- The line along the framing is in motion. -/
theorem velocity_ne_zero : velocity (fun z => T (a.1, a.2, z)) ≠ 0 := by
  rw [velocity_line (box_subset_within F ha)
    ((h.contMDiffWithinAt ha).mdifferentiableWithinAt (by simp))]
  intro h₀
  have h₁ : ((0, 0, 1) : ℝ × ℝ × ℝ) = 0 :=
    h.injective_mfderivWithin ha (h₀.trans (map_zero _).symm)
  simp at h₁

omit h ha in
/-- **Images of cones.**  If a diffeomorphism carries the framing at a place of a thickened stratum
to that at a place of another one, then it carries thin cones about it to thin cones. -/
theorem exists_close {F' : Set Bool} {T : ℝ × ℝ × ℝ → V.W} {T' : ℝ × ℝ × ℝ → W.W}
    (hT : IsThick V F T) (hT' : IsThick W F' T') (f : V.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.W)
    {a b : ℝ × ℝ} (ha : (a.1, a.2, 0) ∈ box) (hb : (b.1, b.2, 0) ∈ box)
    (h : f (T (a.1, a.2, 0)) = T' (b.1, b.2, 0))
    (hr : SameRay ℝ (velocity fun z => f (T (a.1, a.2, z))) (velocity fun z => T' (b.1, b.2, z))) :
    ∃ c > 0, ∀ ε > 0, ∃ η > 0, ∀ p ∈ box ∩ Metric.ball (a.1, a.2, 0) η,
      ∀ p₀ ∈ box ∩ Metric.ball (a.1, a.2, 0) η, ∀ q ∈ box ∩ Metric.ball (b.1, b.2, 0) η,
      ∀ q₀ ∈ box ∩ Metric.ball (b.1, b.2, 0) η, f (T p) = T' q → f (T p₀) = T' q₀ → ∀ z ≥ (0 : ℝ),
        ‖p - p₀ - z • ((0, 0, 1) : ℝ × ℝ × ℝ)‖ ≤ η * z →
          ‖q - q₀ - z • ((0, 0, c) : ℝ × ℝ × ℝ)‖ ≤ ε * z := by
  have hfT : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (f ∘ T) (within F) (a.1, a.2, 0) :=
    (f.contMDiff _).comp_contMDiffWithinAt _ (hT.contMDiffWithinAt ha)
  have hfT' := hfT.mdifferentiableWithinAt (n := ∞) (by simp)
  have hT₁ := hT'.contMDiffWithinAt hb
  have hv := velocity_comp_ne_zero f (hT.mdifferentiableAt_line ha) (hT.velocity_ne_zero ha)
  obtain ⟨c, hc, hcv⟩ := hr.exists_pos_right hv (hT'.velocity_ne_zero hb)
  refine ⟨c, hc, fun ε hε => ?_⟩
  have h₁ := contDiffWithinAt_extChartAt hfT
  have h₂ := contDiffWithinAt_extChartAt hT₁
  have h₃ := fderivWithin_extChartAt hfT
  have h₄ := fderivWithin_extChartAt hT₁
  have he : fderivWithin ℝ (extChartAt (𝓡∂ (2 + 1)) ((f ∘ T) (a.1, a.2, 0)) ∘ (f ∘ T)) (within F)
      (a.1, a.2, 0) (0, 0, 1) = fderivWithin ℝ (extChartAt (𝓡∂ (2 + 1)) (T' (b.1, b.2, 0)) ∘ T')
        (within F') (b.1, b.2, 0) (0, 0, c) := by
    rw [h₃, h₄]
    have e₁ := velocity_line (box_subset_within F ha) hfT'
    have e₂ := velocity_line (box_subset_within F' hb) (hT₁.mdifferentiableWithinAt (by simp))
    have e₃ : ((0, 0, c) : ℝ × ℝ × ℝ) = c • (0, 0, 1) := by simp
    rw [e₃]
    refine e₁.symm.trans (hcv.trans ((congrArg (c • ·) e₂).trans ?_))
    exact (map_smul (mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) T' (within F') (b.1, b.2, 0))
      c _).symm
  obtain ⟨η, hη, H⟩ := (convex_within F).exists_cone (uniqueDiffOn_within F)
    (box_subset_within F ha) (h₁.of_le (by simp)) (convex_within F') (uniqueDiffOn_within F')
    (box_subset_within F' hb) (h₂.of_le (by simp))
    (by rw [h₄]; exact hT'.injective_mfderivWithin hb) he hε
  refine ⟨η, hη, fun p hp p₀ hp₀ q hq q₀ hq₀ hpq hpq₀ => ?_⟩
  refine H p ⟨box_subset_within F hp.1, hp.2⟩ p₀ ⟨box_subset_within F hp₀.1, hp₀.2⟩ q
    ⟨box_subset_within F' hq.1, hq.2⟩ q₀ ⟨box_subset_within F' hq₀.1, hq₀.2⟩ ?_ ?_
  · simp only [Function.comp_apply, h, hpq]
  · simp only [Function.comp_apply, h, hpq₀]

end IsThick

end FurtherTheory.GraphHQFT
