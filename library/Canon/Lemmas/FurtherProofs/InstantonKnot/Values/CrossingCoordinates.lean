/-
Crossings of curves with maps of surfaces from coordinates.
-/
import Canon.Lemmas.Manifold.InjectiveImage
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.FlatSphere
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Crossings from coordinates

An embedded closed curve in a three-manifold crosses a map of a surface at a point if an injective
map of a box takes the axis to the curve and the slice in the middle to the surface.

## Main results

* `FurtherProofs.InstantonKnot.crossesAt_of_injOn`
-/

open Set Filter Topology Metric Function GaugeAnalysis
open scoped Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M X : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace X] [ChartedSpace ℂ X]

/-- **Crossings from coordinates.** -/
theorem crossesAt_of_injOn {κ : C(Circle, M)} (hκ : Injective κ) {J : ℝ × ℂ → M} {ε : ℝ}
    (hε : 0 < ε) (hJ : ContinuousOn J (ball 0 ε)) (hi : InjOn J (ball 0 ε)) {b : ℝ}
    (he : ∀ᶠ s in 𝓝 0, κ (Circle.exp (2 * Real.pi * (s + b))) = J (s, 0)) {f : X → M} {q : X}
    (hf : ∀ᶠ v in 𝓝 0, J (0, v) = f ((chartAt ℂ q).symm (chartAt ℂ q q + v))) :
    CrossesAt (range κ) f q := by
  have hb (δ : ℝ) : modelBox δ = ball (0 : ℝ × ℂ) δ := by
    refine Eq.trans ?_ (ball_prod_same 0 0 δ)
    rw [modelBox, Real.ball_eq_Ioo, zero_sub, zero_add]
  rw [← hb] at hJ hi
  -- the part of the curve near the crossing
  let c (s : ℝ) : Circle := Circle.exp (2 * Real.pi * (s + b))
  have hc : IsOpenMap c := isLocalHomeomorph_circleExp.isOpenMap.comp
    ((Homeomorph.mulLeft₀ _ Real.two_pi_pos.ne').isOpenMap.comp (Homeomorph.addRight b).isOpenMap)
  obtain ⟨r, hr, hrJ⟩ := eventually_nhds_iff_ball.1 he
  have hK : IsClosed (κ '' (c '' ball 0 (min r ε))ᶜ) :=
    ((hc _ isOpen_ball).isClosed_compl.isCompact.image κ.continuous).isClosed
  have h1 : ∀ᶠ p in 𝓝 (0 : ℝ × ℂ), J p ∉ κ '' (c '' ball 0 (min r ε))ᶜ := by
    refine (hJ.continuousAt (hb ε ▸ ball_mem_nhds _ hε)).eventually (hK.isOpen_compl.mem_nhds ?_)
    rintro ⟨z, hz, h⟩
    exact hz ⟨0, mem_ball_self (lt_min hr hε), hκ ((hrJ 0 (mem_ball_self hr)).trans h.symm)⟩
  obtain ⟨δ₁, hδ₁, h1⟩ := eventually_nhds_iff_ball.1 h1
  obtain ⟨δ₂, hδ₂, h2⟩ := eventually_nhds_iff_ball.1 hf
  let δ := min (min r ε) (min δ₁ δ₂)
  have hδ : δ ≤ min r ε ∧ δ ≤ δ₁ ∧ δ ≤ δ₂ := ⟨min_le_left _ _, (min_le_right _ _).trans
    (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hsub : modelBox δ ⊆ modelBox ε := by
    rw [hb, hb]
    exact ball_subset_ball (hδ.1.trans (min_le_right _ _))
  -- the coordinates
  have hopen (U : Set (ℝ × ℂ)) (hU : IsOpen U) (hUδ : U ⊆ modelBox δ) : IsOpen (J '' U) :=
    (Manifold.isOpen_image_and_isInteriorPoint (I := 𝓘(ℝ, ℝ × ℂ)) (I' := 𝓡 3)
      (by simp [Module.finrank_prod, Complex.finrank_real_complex]) hU
      (fun _ _ => BoundarylessManifold.isInteriorPoint) (hJ.mono (hUδ.trans hsub))
      (hi.mono (hUδ.trans hsub))).1
  let Φ := OpenPartialHomeomorph.ofContinuousOpenRestrict ((hi.mono hsub).toPartialEquiv J _)
    (hJ.mono hsub) (fun U hU => by
      rw [show domRestrict _ _ = J ∘ Subtype.val from rfl, image_comp]
      exact hopen _ ((isOpen_modelBox δ).isOpenMap_subtype_val U hU)
        (image_subset_iff.2 fun p _ => p.2)) (isOpen_modelBox δ)
  refine ⟨Φ.symm, δ, lt_min (lt_min hr hε) (lt_min hδ₁ hδ₂), subset_rfl, fun p hp => ?_,
    fun v hv => h2 v (ball_subset_ball hδ.2.2 hv)⟩
  change J p ∈ range κ ↔ p.2 = 0
  constructor
  · rintro ⟨z, hz⟩
    have h3 : z ∈ c '' ball 0 (min r ε) := by
      by_contra h3
      exact h1 p (ball_subset_ball hδ.2.1 (hb δ ▸ hp)) ⟨z, h3, hz⟩
    obtain ⟨s, hs, rfl⟩ := h3
    have h4 : (s, (0 : ℂ)) ∈ modelBox ε := by
      rw [hb]
      exact (ball_prod_same (0 : ℝ) (0 : ℂ) ε).subset
        ⟨ball_subset_ball (min_le_right _ _) hs, mem_ball_self hε⟩
    rw [← hi h4 (hsub hp) ((hrJ s (ball_subset_ball (min_le_left _ _) hs)).symm.trans hz)]
  · intro h3
    rw [hb] at hp
    have hp := (ball_prod_same (0 : ℝ) (0 : ℂ) δ).superset hp
    exact ⟨c p.1, (hrJ p.1 (ball_subset_ball (hδ.1.trans (min_le_left _ _)) hp.1)).trans
      (congrArg J (Prod.ext rfl h3.symm))⟩

end FurtherProofs.InstantonKnot
