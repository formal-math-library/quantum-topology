/-
A piece between two products is the piece with changed heights.
-/
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Enlarged

/-!
# Pieces between two products

Put between two product foams, a realised piece has collars of fixed heights.  Its points are
those of the piece under a homeomorphism of space that changes heights alone.

## Main definitions

* `FurtherProofs.SplitProduct.sandwichHomeo`: the change of heights.

## Main results

* `FurtherProofs.SplitProduct.exists_support_sandwichTerm`: the points of the piece between
  products.
-/

noncomputable section

open GlFoam FoamCat Set
open FloerLinks
open FloerLinks.EventValues FloerLinks.TangleMaps FloerLinks.FlatMap

namespace FurtherProofs.SplitProduct

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {Γ Γ' : PlaneWeb} {U : Set (ℝ × ℝ)} {T : LocalTerm N} {W : FoamBetween Γ Γ'}

theorem sandwichLevel_surjective {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 8)) :
    Function.Surjective (sandwichLevel δ) := by
  intro y
  obtain ⟨hδ₀, hδ₁⟩ := hδ
  set c := δ / (1 / 4 + δ / 4) with hc
  have hc₀ : 0 < c := by rw [hc]; positivity
  set t₀ := 1 + (y - 1) / c with ht₀
  have e : 1 - c * (1 - t₀) = y := by rw [ht₀]; field_simp; ring
  set t₁ := max t₀ ((y + 2) / 4)
  have h₀ : sandwichLevel δ t₀ ≤ y := (min_le_right _ _).trans e.le
  have h₁ : y ≤ sandwichLevel δ t₁ :=
    le_min (le_max_of_le_right (by linarith [le_max_right t₀ ((y + 2) / 4)]))
      (e.symm.le.trans (by simp only [← hc]; nlinarith [le_max_left t₀ ((y + 2) / 4)]))
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (le_max_left t₀ ((y + 2) / 4))
    (continuous_sandwichLevel δ).continuousOn ⟨h₀, h₁⟩
  exact ⟨t, ht⟩

/-- The change of heights that takes up the two products. -/
def sandwichHomeo {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 8)) :
    (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ :=
  (Homeomorph.refl (ℝ × ℝ)).prodCongr
    ((strictMono_sandwichLevel hδ.1).orderIsoOfSurjective _
      (sandwichLevel_surjective hδ)).toHomeomorph

@[simp]
theorem sandwichHomeo_apply {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (1 / 8)) (x : (ℝ × ℝ) × ℝ) :
    sandwichHomeo hδ x = (x.1, sandwichLevel δ x.2) := rfl

/-- The points of a realised piece are the closure of those over the inside. -/
theorem support_eq_closure_of_isRealizedBy (hU : StrictConvex ℝ U) (hT : T.IsRealizedBy U W) :
    T.support = closure (foamSupport W ∩ interior U ×ˢ univ) := by
  refine subset_antisymm (fun x hx => ?_) (closure_minimal ?_
    (isClosed_support_of_isRealizedBy hT))
  · obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hx
    obtain ⟨t, r, ht, e, -⟩ := (Set.ext_iff.1 hT.1 p).1 hp
    have hhull : convexHull ℝ (range p.1) ⊆ convexHull ℝ (range (W.vertex t)) :=
      convexHull_mono (e ▸ range_subset_iff.2 fun i => ⟨i + r, rfl⟩)
    set c := centre (W.vertex t)
    have hc : c ∈ convexHull ℝ (range (W.vertex t)) :=
      Trace.inner_subset_hull t (centre_mem_inner W.vertex t)
    have hfst : x.1 ∈ U := convexHull_min (t := Prod.fst ⁻¹' U) (range_subset_iff.2 ht)
      (hU.convex.linear_preimage (LinearMap.fst ℝ (ℝ × ℝ) ℝ)) (hhull hxp)
    have hopen : openSegment ℝ x c ⊆ foamSupport W ∩ interior U ×ˢ univ := by
      rintro _ ⟨a, b, ha, hb, hab, rfl⟩
      exact ⟨mem_iUnion.2 ⟨t, (convex_convexHull ℝ _) (hhull hxp) hc ha.le hb.le hab⟩,
        hU.convex.combo_self_interior_mem_interior hfst (centre_mem_interior hU W ht).1 ha.le hb
          hab, trivial⟩
    exact closure_mono hopen (segment_subset_closure_openSegment (left_mem_segment ℝ x c))
  · rintro x ⟨hx, hxU, -⟩
    obtain ⟨t, ht⟩ := mem_iUnion.1 hx
    have hall : ∀ i, (W.vertex t i).1 ∈ U := by_contra fun h =>
      (hT.2.1 t (not_forall.1 h) ht).1.2 hxU
    refine mem_iUnion₂.2 ⟨(W.vertex t, W.thickness (W.toFoam.facet t)), ?_, ht⟩
    rw [hT.1]
    exact ⟨t, 0, hall, funext fun i => by rw [add_zero], rfl⟩

/-- **The piece between two products has the points of the piece with changed heights**, for all
small heights of the bands. -/
theorem exists_support_sandwichTerm (hU : StrictConvex ℝ U) (hc : IsClearOutside U Γ)
    (hc' : IsClearOutside U Γ') (hout : outerSegments U Γ = outerSegments U Γ')
    (hT : T.IsRealizedBy U W) :
    ∃ δ₀ ∈ Ioo (0 : ℝ) (1 / 8), ∀ δ (hδ : δ ∈ Ioo (0 : ℝ) (1 / 8)), δ ≤ δ₀ →
      (sandwichTerm U Γ Γ' (innerTerm U T)).support = sandwichHomeo hδ ⁻¹' T.support := by
  obtain ⟨δ₀, hδ₀, hband⟩ := exists_productBands W
  refine ⟨δ₀, hδ₀, fun δ hδ hle => ?_⟩
  have hS := isRealizedBy_sandwich hU.convex hc hc' hout (isRealizedBy_innerTerm hU hT)
    (hasInnerDots_innerTerm U T)
  rw [support_eq_closure_of_isRealizedBy hU hS, support_eq_closure_of_isRealizedBy hU hT,
    (sandwichHomeo hδ).preimage_closure]
  congr 1
  ext x
  simp only [mem_inter_iff, mem_preimage, sandwichHomeo_apply, mem_prod, mem_univ, and_true]
  refine and_congr_left fun _ => ?_
  by_cases hx : x.2 ∈ Icc (0 : ℝ) 1
  · exact mem_sandwichFoam_iff hδ (fun q t => ⟨fun ht => (hband q t).1 ⟨ht.1, ht.2.trans hle⟩,
      fun ht => (hband q t).2 ⟨by linarith [ht.1], ht.2⟩⟩) hx
  · refine iff_of_false (fun h => hx (snd_mem_of_mem _ h)) fun h => hx ?_
    obtain ⟨hl₀, hl₁⟩ := sandwichLevel_ends hδ
    obtain ⟨h₀, h₁⟩ : sandwichLevel δ x.2 ∈ Icc (0 : ℝ) 1 := snd_mem_of_mem _ h
    exact ⟨(strictMono_sandwichLevel hδ.1).le_iff_le.1 (hl₀.le.trans h₀),
      (strictMono_sandwichLevel hδ.1).le_iff_le.1 (h₁.trans hl₁.ge)⟩

end FurtherProofs.SplitProduct

end
