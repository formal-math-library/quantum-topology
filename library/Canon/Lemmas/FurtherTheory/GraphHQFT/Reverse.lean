/-
Ribbon graphs with reversed arcs.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Columns

/-!
# Ribbon graphs with reversed arcs

## Main definitions

* `FurtherTheory.GraphHQFT.RibbonGraph.reverse`: the graph with the same points, framing and coupons
  whose arcs run the other way.
-/

open Set RibbonGraphB
open scoped Manifold

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box portPlace)

variable {W : HQFT.Cobordism.{0} 2}

theorem mapsTo_flip : MapsTo (subBox 1 (-1) 1 (-1)) box box := by
  rintro p ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, h₅⟩ <;> simp only [subBox] <;> linarith

theorem level_not (e : Bool) : level (!e) = 1 - level e := by
  cases e <;> simp [level]

/-- A thick stratum turned by a half turn about its framing. -/
theorem IsThick.flip {F F' : Set Bool} {f : ℝ × ℝ × ℝ → W.W} (h : IsThick W F f)
    (hF : ∀ e, e ∈ F' ↔ (!e) ∈ F) : IsThick W F' (f ∘ subBox 1 (-1) 1 (-1)) := by
  refine h.comp_subBox (by norm_num) mapsTo_flip isOpen_univ (subset_univ _) fun p hp => ?_
  obtain ⟨-, h₀, h₁⟩ := hp
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun ⟨e, he, h⟩ => ⟨!e, (hF _).2 (by rwa [Bool.not_not]), ?_⟩,
    fun ⟨e, he, h⟩ => ⟨!e, (hF e).1 he, ?_⟩⟩
  · have := h₁ ((hF true).2 h)
    simp only [subBox]
    linarith
  · have := h₀ ((hF false).2 h)
    simp only [subBox]
    linarith
  · rw [level_not]
    linarith
  · rw [level_not]
    linarith

theorem joint_not (n i : ℕ) (e top : Bool) (s t z : ℝ) :
    joint n i e top (1 - s) (-t) z = joint n i (!e) top s t z := by
  cases e <;> cases top <;> simp [joint, sub_eq_add_neg]

/-- The graph whose arcs run the other way. -/
def RibbonGraph.reverse (Γ : RibbonGraph W) : RibbonGraph W where
  arcs := Γ.arcs
  coupons := Γ.coupons
  legs c top := (Γ.legs c top).map (Prod.map id not)
  arc r := Γ.arc r ∘ subBox 1 (-1) 1 (-1)
  coupon := Γ.coupon
  isThick_arc r := (Γ.isThick_arc r).flip fun e => by simp [Prod.map]
  isThick_coupon := Γ.isThick_coupon
  arc_eq_coupon c top i := by
    have hl : ((Γ.legs c top).map (Prod.map id not)).length = (Γ.legs c top).length :=
      List.length_map _
    have hi : ((Γ.legs c top).map (Prod.map id not)).get i =
        Prod.map id not ((Γ.legs c top).get (i.cast hl)) := by simp
    obtain ⟨δ, hδ, H⟩ := Γ.arc_eq_coupon c top (i.cast hl)
    refine ⟨δ, hδ, fun s hs z hz t ht => ?_⟩
    have h := H (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ z hz (-t) (by rwa [abs_neg])
    rw [joint_not] at h
    rw [hi]
    refine Eq.trans (congrArg (Γ.arc _) ?_) (h.trans (congrArg (Γ.coupon c) ?_))
    · simp only [subBox, Prod.map_snd, level_not]
      exact Prod.ext (by ring) (Prod.ext (by ring) rfl)
    · exact congrArg (joint · i (!((Γ.legs c top).get (i.cast hl)).2) top s t z) hl.symm
  coupon_disjoint := Γ.coupon_disjoint
  arc_disjoint r r' h := by
    rw [image_comp, image_comp]
    exact (Γ.arc_disjoint r r' h).mono (image_mono mapsTo_flip.image_subset)
      (image_mono mapsTo_flip.image_subset)
  arc_coupon r c p hp q hq h := by
    obtain ⟨e, top, he, h'⟩ := Γ.arc_coupon r c _ (mapsTo_flip hp) q hq h
    refine ⟨!e, top, List.mem_map.2 ⟨_, he, rfl⟩, ?_⟩
    rw [level_not, ← h']
    simp [subBox]
  end_notMem r e h := by
    have := Γ.end_notMem r (!e) fun c top hm => h c top (List.mem_map.2 ⟨_, hm, by simp⟩)
    rw [level_not] at this
    convert this using 2
    refine congrArg (Γ.arc r) ?_
    simp only [subBox]
    exact Prod.ext (by ring) (Prod.ext (by ring) rfl)

theorem RibbonGraph.support_reverse (Γ : RibbonGraph W) : Γ.reverse.support = Γ.support := by
  have h : subBox 1 (-1) 1 (-1) '' ({1 / 2} ×ˢ Icc 0 1 ×ˢ {0}) = {1 / 2} ×ˢ Icc 0 1 ×ˢ {0} := by
    ext ⟨s, t, z⟩
    simp only [mem_image, mem_prod, mem_singleton_iff, mem_Icc, Prod.exists, subBox, Prod.mk.injEq]
    constructor
    · rintro ⟨s, t, z, ⟨rfl, ht, rfl⟩, rfl, rfl, rfl⟩
      exact ⟨by ring, ⟨by linarith, by linarith⟩, rfl⟩
    · rintro ⟨rfl, ht, rfl⟩
      exact ⟨1 / 2, 1 - t, 0, ⟨rfl, ⟨by linarith, by linarith⟩, rfl⟩, by ring, by ring, rfl⟩
  refine congrArg₂ _ rfl (iUnion_congr fun r => ?_)
  exact (image_comp (Γ.arc r) (subBox 1 (-1) 1 (-1)) _).trans (congrArg _ h)

end FurtherTheory.GraphHQFT
