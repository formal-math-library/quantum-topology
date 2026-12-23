/-
Every surface between knots in a slab has a level.
-/
import Canon.Lemmas.LevineTristram.EndBettiLevel
import Canon.Lemmas.LevineTristram.LevelCollar
import Canon.Lemmas.LevineTristram.LevelPush
import Canon.Lemmas.LevineTristram.SlabLevelFunction
import Canon.Lemmas.LevineTristram.SlabSurface

/-!
# The levels of slab surfaces

The level of a slab surface is the set where the level function is negative real.  It is pushed
off itself along the co-orientations of the spanning surfaces at its ends, is oriented, and has
a connected collared end with the first Betti number bounded by the genera.

## Main results

* `Knot.nonempty_slabLevel_of_levelFunction`: the level of a level function.
* `Knot.SlabSurface.exists_slabLevel`: the level of a surface between two knots.
* `Knot.SlabSurface.exists_slabLevel_bottom_empty`: that of a surface bounded by one knot.
-/

open Set AlgebraicTopology
open scoped Manifold ContDiff Topology EuclideanSpace

noncomputable section

namespace Knot

/-- **The level of a level function.** -/
theorem nonempty_slabLevel_of_levelFunction {n₀ n₁ N : ℕ}
    {L₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₀}
    {L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁} {w : SpaceTime → ℂ}
    (hw : ContDiff ℝ ∞ w) (hlo : ∀ x t, t ≤ 0 → w (x, t) = w (x, 0))
    (hhi : ∀ x t, 1 ≤ t → w (x, t) = w (x, 1))
    (hfar : ∃ R : ℝ, ∀ x t, R ≤ ‖x‖ → w (x, t) = 1)
    (hsurj : ∀ p, w p = 0 → Function.Surjective (fderiv ℝ w p))
    (hreg : ∀ p, (w p).im = 0 → (w p).re ≤ 0 → fderiv ℝ (fun q => (w q).im) p ≠ 0)
    {F₀ F₁ : Set (EuclideanSpace ℝ (Fin 3))}
    (hF₀ : {x | (w (x, 0)).im = 0 ∧ (w (x, 0)).re ≤ 0} = F₀)
    (hF₁ : {x | (w (x, 1)).im = 0 ∧ (w (x, 1)).re ≤ 0} = F₁)
    (hL₀ : ∀ x, w (x, 0) = 0 ↔ x ∈ L₀.carrier) (hL₁ : ∀ x, w (x, 1) = 0 ↔ x ∈ L₁.carrier)
    {μ₀ μ₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hμ₀c : ContinuousOn μ₀ F₀) (hμ₁c : ContinuousOn μ₁ F₁)
    (hμ₀ : ∀ x ∈ F₀, 0 < fderiv ℝ (fun y => -(w (y, 0)).im) x (μ₀ x))
    (hμ₁ : ∀ x ∈ F₁, 0 < fderiv ℝ (fun y => -(w (y, 1)).im) x (μ₁ x))
    (hend : ∃ c₀ > 0, ∀ c : ℝ, 0 < c → c ≤ c₀ → PreconnectedSpace ↥(endLevel w c) ∧
      Module.finrank ℚ (singularCohomologyB ℚ ↥(endLevel w c) ℚ 1) ≤ N) :
    Nonempty (SlabLevel L₀ L₁ F₀ F₁ μ₀ μ₁ N) := by
  obtain ⟨push, hpush, hp₀, hp₁, hoff⟩ :=
    exists_levelPushField hw hlo hhi hfar hreg hF₀ hF₁ hμ₀c hμ₁c hμ₀ hμ₁
  obtain ⟨δ, hδ, hcollar⟩ := exists_endCollar hw hlo hhi hfar hsurj
  obtain ⟨η, hη, hsmall⟩ := exists_pos_surjective_small hw hfar hsurj
  obtain ⟨c₀, hc₀, hc₀'⟩ := hend
  obtain ⟨c, hc, hcc₀, hcη, hcδ⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ c₀ ∧ c ≤ η ∧ c < δ :=
    ⟨min c₀ (min η (δ / 2)), lt_min hc₀ (lt_min hη (half_pos hδ)), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _),
      ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ)⟩
  obtain ⟨hconn, hN⟩ := hc₀' c hc hcc₀
  obtain ⟨collar, hemb, hclosed, hcompact, hloops⟩ := hcollar c ⟨hc, hcδ⟩
  obtain ⟨O, hO⟩ := exists_isOrientation_endLevel hw hlo hhi hreg hc
    fun p hp h => hsmall p hp (h.trans hcη)
  obtain ⟨O', hO'⟩ := exists_isOrientation_level hw hreg
  have hcpt : CompactSpace ↥(endLevel w c) :=
    isCompact_iff_compactSpace.1 (isCompact_endLevel hw hlo hhi hfar hc)
  -- membership in the level at a height where it is a product
  have hmem : ∀ (a : ℝ) (C F : Set (EuclideanSpace ℝ (Fin 3))),
      {x | (w (x, a)).im = 0 ∧ (w (x, a)).re ≤ 0} = F → (∀ x, w (x, a) = 0 ↔ x ∈ C) →
      ∀ x, (w (x, a)).im = 0 ∧ (w (x, a)).re < 0 ↔ x ∈ F \ C := fun a C F hF hC x => by
    rw [Set.mem_sdiff, ← hC x, ← hF, mem_ofPred_eq]
    refine ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, h2.le⟩, fun h => by simp [h] at h2⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2.lt_of_ne fun h => h3 (Complex.ext h h1)⟩⟩
  have hm₀ : ∀ x t, t ≤ 0 → ((x, t) ∈ {p : SpaceTime | (w p).im = 0 ∧ (w p).re < 0} ↔
      x ∈ F₀ \ L₀.carrier) := fun x t ht => by
    rw [mem_ofPred_eq, hlo x t ht]
    exact hmem 0 _ _ hF₀ hL₀ x
  have hm₁ : ∀ x t, 1 ≤ t → ((x, t) ∈ {p : SpaceTime | (w p).im = 0 ∧ (w p).re < 0} ↔
      x ∈ F₁ \ L₁.carrier) := fun x t ht => by
    rw [mem_ofPred_eq, hhi x t ht]
    exact hmem 1 _ _ hF₁ hL₁ x
  exact ⟨
    { level := {p | (w p).im = 0 ∧ (w p).re < 0}
      mem_level_of_nonpos := hm₀
      mem_level_of_one_le := hm₁
      push := push
      continuousOn_push := hpush.continuousOn
      push_of_nonpos := fun x t ht h => hp₀ x t ht ((hm₀ x t ht).1 h).1
      push_of_one_le := fun x t ht h => hp₁ x t ht ((hm₁ x t ht).1 h).1
      eventually_push_notMem := hoff
      EndSpace := ↥(endLevel w c)
      endPreconnectedSpace := hconn
      endCompactSpace := hcpt
      collar := collar
      isOpenEmbedding_collar := hemb
      isClosed_collar := hclosed
      isCompact_compl_band := hcompact
      endOrientation := O
      isOrientation_endOrientation := hO
      orientation := O'
      isOrientation_orientation := hO'
      finrank_le := hN
      exists_homotopic := hloops }⟩

variable {g : ℕ}

/-- **The level of a surface between two knots.**  Its ends are Seifert surfaces of the knots,
each pushed along its normal or against it. -/
theorem SlabSurface.exists_slabLevel {K₀ K₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (T : SlabSurface K₀ K₁ g) :
    ∃ (F₀ F₁ : Set (EuclideanSpace ℝ (Fin 3)))
      (ν₀ ν₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (s₀ s₁ : ℝ) (g₀ g₁ N : ℕ),
      IsSeifertMatrix.IsOrientedSurface K₀ F₀ ν₀ ∧ IsSeifertMatrix.IsOrientedSurface K₁ F₁ ν₁ ∧
      Surface.IsOfType F₀ g₀ 1 0 ∧ Surface.IsOfType F₁ g₁ 1 0 ∧ (s₀ = 1 ∨ s₀ = -1) ∧
      (s₁ = 1 ∨ s₁ = -1) ∧ N ≤ 2 * g₀ + 2 * g₁ + 2 * g + 1 ∧
      Nonempty (SlabLevel K₀ K₁ F₀ F₁ (fun x => s₀ • ν₀ x) (fun x => s₁ • ν₁ x) N) := by
  obtain ⟨w, F₀, F₁, ν₀, ν₁, σ₀, σ₁, hw, hzero, hlo, hhi, hfar, hsurj, hreg, h₀, h₁, hF₀, hF₁,
    hσ₀, hσ₁, hν₀, hν₁⟩ := T.exists_levelFunction
  obtain ⟨⟨g₀, hg₀⟩, -, -, hν₀s, -, -⟩ := id h₀
  obtain ⟨⟨g₁, hg₁⟩, -, -, hν₁s, -, -⟩ := id h₁
  obtain ⟨c₀, hc₀, hend⟩ := T.exists_pos_endLevel_preconnected_finrank_le hw hzero hlo hhi hfar
    hsurj hF₀ hF₁ hg₀ hg₁
  refine ⟨F₀, F₁, ν₀, ν₁, σ₀, σ₁, g₀, g₁, _, h₀, h₁, hg₀, hg₁, hσ₀, hσ₁, le_rfl,
    nonempty_slabLevel_of_levelFunction hw hlo hhi hfar hsurj hreg hF₀ hF₁
      (fun x => (hzero _).trans (T.sect_zero_eq_zero_iff x))
      (fun x => (hzero _).trans (T.sect_one_eq_zero_iff x))
      (hν₀s.continuous.const_smul σ₀).continuousOn (hν₁s.continuous.const_smul σ₁).continuousOn
      (fun x hx => ?_) (fun x hx => ?_)
      ⟨c₀, hc₀, fun c hc hc' => ⟨(hend c hc hc').1, (hend c hc hc').2.2⟩⟩⟩
  · simpa only [map_smul, smul_eq_mul] using hν₀ x hx
  · simpa only [map_smul, smul_eq_mul] using hν₁ x hx

/-- **The level of a surface bounded by one knot.**  The bottom end is empty. -/
theorem SlabSurface.exists_slabLevel_bottom_empty
    {E₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0}
    {K₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (T : SlabSurface E₀ K₁ g) :
    ∃ (F₁ : Set (EuclideanSpace ℝ (Fin 3)))
      (ν₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (s₁ : ℝ) (g₁ N : ℕ),
      IsSeifertMatrix.IsOrientedSurface K₁ F₁ ν₁ ∧ Surface.IsOfType F₁ g₁ 1 0 ∧
      (s₁ = 1 ∨ s₁ = -1) ∧ N ≤ 2 * g₁ + 2 * g + 1 ∧
      Nonempty (SlabLevel E₀ K₁ ∅ F₁ 0 (fun x => s₁ • ν₁ x) N) := by
  obtain ⟨w, F₁, ν₁, σ₁, hw, hzero, hlo, hhi, hfar, hsurj, hreg, h₁, hno, hF₁, hσ₁, hν₁⟩ :=
    T.exists_levelFunction_bottom_empty
  obtain ⟨⟨g₁, hg₁⟩, -, -, hν₁s, -, -⟩ := id h₁
  obtain ⟨c₀, hc₀, hend⟩ := T.exists_pos_endLevel_preconnected_finrank_le_bottom_empty hw hzero
    hlo hhi hfar hsurj hno hF₁ hg₁
  refine ⟨F₁, ν₁, σ₁, g₁, _, h₁, hg₁, hσ₁, le_rfl,
    nonempty_slabLevel_of_levelFunction hw hlo hhi hfar hsurj hreg
      (Set.eq_empty_of_forall_notMem hno) hF₁
      (fun x => (hzero _).trans (T.sect_zero_eq_zero_iff x))
      (fun x => (hzero _).trans (T.sect_one_eq_zero_iff x))
      continuousOn_const (hν₁s.continuous.const_smul σ₁).continuousOn
      (fun x hx => hx.elim) (fun x hx => ?_)
      ⟨c₀, hc₀, fun c hc hc' => ⟨(hend c hc hc').1, ((hend c hc hc').2.2).trans (by omega)⟩⟩⟩
  simpa only [map_smul, smul_eq_mul] using hν₁ x hx

end Knot

end
