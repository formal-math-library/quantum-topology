/-
Short necks at a disc are short necks at the smaller discs with the same centre.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.ShrunkNecks

/-!
# Short necks at concentric discs

A short neck at a disc, for a path that is the complex structure on the tuples with a point in the
disc, is a short neck at every smaller disc with the same centre.

## Main results

* `FurtherProofs.FloerNaturality.IsShortNeck.of_shrunk`: short necks at smaller discs.
-/

open Set Metric Function FloerAnalysis FloerAnalysis.Stab HeegaardFloer
open SymmetricProductSpace FloerAnalysis.PairBlend FurtherTheory.FloerNaturality
open scoped Manifold ContDiff NNReal

namespace FurtherProofs.FloerNaturality

variable {D : PointedDiagram} {N N₁ : NeckPlace D} {r : ℝ}
  (hr : IsShrunkCoordinate N₁.coord N.coord r) {c : BoundaryCoordinates D.Surface 1} {l l₁ b : ℝ}
  {hc : IsShrunkCoordinate c N.coord l} {hc₁ : IsShrunkCoordinate c N₁.coord l₁}
  {A : AnalyticData D} {A' : AnalyticData (N.model hc)} {U : Set AngleTorus}
  {J : D.target.Path D.d} {K K₁ : ℝ≥0} {P : EndomorphismField 𝓘(ℝ, ℂ) AngleTorus}
  {X : MarkedSurface (ModelSurface c)} {Q : (markedDiagram (N.model hc) X).target.Path (D.d + 1)}

include hr in
/-- **Short necks at smaller discs.** -/
theorem IsShortNeck.of_shrunk (h : IsShortNeck N hc A J U K (r * b) P X A' Q) (hJ : A.IsPath J)
    (hI : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ N.discTuples, ∀ v : Fin D.d → ℂ, J s x v = Complex.I • v)
    (hA' : IsNeckData N₁ hc₁ A K₁ A') (hlb : l₁ ≤ b) (hb : 64 * b ≤ 1) :
    IsShortNeck N₁ hc₁ A J U K₁ b P X A' Q := by
  have hr0 := hr.pos
  have hr1 := hr.le_one
  have hl0 := hc₁.pos
  have hb0 : 0 < √b := Real.sqrt_pos.2 (hl0.trans_le hlb)
  have hbs := Real.sq_sqrt (hl0.trans_le hlb).le
  have hb8 : √b ≤ 1 / 8 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have hrs := Real.sq_sqrt hr0.le
  have hrs1 : √r ≤ 1 := Real.sqrt_le_one.2 hr1
  have hrr : r ≤ √r := by nlinarith [Real.sqrt_nonneg r]
  have hsq : √(r * b) = √r * √b := Real.sqrt_mul hr0.le b
  have hl := eq_of_isShrunkCoordinate hc (isShrunkCoordinate_trans hr hc₁)
  have hl4 : 4 * l₁ ≤ 2 * √b := by nlinarith
  refine ⟨h.toIsNeckMarking, hA', h.isPath, fun s hs y ⟨a, ha, hab⟩ => h.eq_I s hs y ⟨a, ha, ?_⟩,
    fun s hs ⟨x, e⟩ hp => ?_⟩
  · obtain ⟨_, ⟨x, ⟨hx, hxs, h1, h2⟩, rfl⟩, rfl⟩ := hab
    obtain ⟨h3, h4⟩ := norm_coord_of_shrunk hr hxs
    exact mem_image_of_mem _ ⟨x, ⟨hx, h3, by rw [h4]; exact mul_lt_mul_of_pos_left h1 hr0,
      by rw [h4]; nlinarith⟩, rfl⟩
  obtain ⟨hx, he⟩ := (mem_splitChart_source _ _ _).1 hp
  have hx' := fun a ha => (mem_neckOuter_source hc₁ hl4 (by linarith) _).1 (hx a ha)
  rw [splitDeriv_neckOuter X (by linarith)]
  by_cases hout : ∀ a ∈ points x, ¬ (a ∈ (N.coord.coord 0).source ∧
      ‖N.coord.coord 0 a‖ ≤ 2 * √(r * b))
  · exact h.exists_split (by rw [hl, hsq]; nlinarith) (by rw [hsq]; nlinarith) hs hout
      (image_mono (innerSide_subset_of_shrunk hr (by rw [hsq]; nlinarith)) he)
  push Not at hout
  obtain ⟨a, ha, has, han⟩ := hout
  rw [hsq] at han
  have hxD : x ∈ N.discTuples := ⟨a, ha, has, mem_ball_zero_iff.2 (by nlinarith)⟩
  have hra : r * b < ‖N.coord.coord 0 a‖ := by
    by_contra! hle
    have h1 := (hr.mem_source a).2 ⟨has, by nlinarith⟩
    rw [(norm_coord_of_shrunk hr h1).2] at hle
    exact hx' a ha ⟨h1, by nlinarith [le_of_mul_le_mul_left hle hr0]⟩
  refine ⟨J, hJ, fun _ => rfl, fun ξ τ => ?_⟩
  have hQ : ∀ v : Fin (D.d + 1) → ℂ, Q s (glueTuple X (x, e)) v = Complex.I • v := h.eq_I s hs _
    ⟨X.map (oldMap c a), by
      rw [points_glueTuple]
      exact Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem (X.map ∘ oldMap c) ha),
      mem_image_of_mem _ ⟨a, ⟨(hx a ha).1.1, has, hra, by nlinarith⟩, rfl⟩⟩
  rw [show J s (x, e).1 ξ = Complex.I • ξ from hI s hs x hxD ξ]
  exact (hQ _).trans (glueDeriv_smul_I (N := N₁) hc₁ h.toIsNeckMarking hl4 (by linarith)
    ⟨hx', image_mono (innerSide_mono (by linarith)) he⟩ ξ τ).symm

end FurtherProofs.FloerNaturality
