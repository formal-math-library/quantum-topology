/-
A cylinder whose top is glued to its bottom is a mapping torus.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Fold
import Canon.Lemmas.Topology.MappingTorus.Cylinder

/-!
# Cylinders glued to mapping tori

A cylinder whose top is glued to its bottom, and nothing else, is a mapping torus.

## Main results

* `InstantonKnot.IsFolding.exists_isPresentation`: the mapping torus.
* `InstantonKnot.IsFolding.exists_or`: the parts of a glued space next to the image of the top.
-/

open Set Topology Function
open MappingTorusB (IsPresentation)

namespace FurtherProofs.InstantonKnot

variable {S M : Type*} [TopologicalSpace S] [TopologicalSpace M]

omit [TopologicalSpace S] [TopologicalSpace M] in
/-- The image of a level of a cylinder. -/
theorem image_level (W : Icc (-1 : ℝ) 1 × S → M) (t : Icc (-1 : ℝ) 1) :
    W '' {x | (x.1 : ℝ) = t} = range fun p => W (t, p) := by
  ext y
  constructor
  · rintro ⟨⟨s, p⟩, hs, rfl⟩
    exact ⟨p, by rw [Subtype.ext (show (s : ℝ) = t from hs)]⟩
  · rintro ⟨p, rfl⟩
    exact ⟨(t, p), rfl, rfl⟩

/-- **A cylinder whose top is glued to its bottom is a mapping torus.** -/
theorem IsFolding.exists_isPresentation [CompactSpace S] [T2Space S] [T2Space M]
    {W : Icc (-1 : ℝ) 1 × S → M} (h : IsFolding (fun x => (x.1 : ℝ)) W)
    (hi : ∀ t, Injective fun p => W (t, p)) :
    ∃ (φ : S ≃ₜ S) (q : S × ℝ → M), IsPresentation φ q ∧
      ∀ p (t : Icc (-1 : ℝ) 1), q (p, (1 + t) / 2) = W (t, p) := by
  have he (t : Icc (-1 : ℝ) 1) : IsEmbedding fun p => W (t, p) :=
    (Continuous.isClosedEmbedding (h.continuous.comp (by fun_prop)) (hi t)).isEmbedding
  let top : Icc (-1 : ℝ) 1 := ⟨1, by norm_num⟩
  let bot : Icc (-1 : ℝ) 1 := ⟨-1, by norm_num⟩
  have hbt : range (fun p => W (bot, p)) = range fun p => W (top, p) :=
    (image_level W bot).symm.trans (h.top_eq_bottom.symm.trans (image_level W top))
  let φ : S ≃ₜ S := (he bot).toHomeomorph.trans
    ((Homeomorph.setCongr hbt).trans (he top).toHomeomorph.symm)
  have hφ (p) : W (top, φ p) = W (bot, p) := congrArg Subtype.val
    ((he top).toHomeomorph.apply_symm_apply (Homeomorph.setCongr hbt ((he bot).toHomeomorph p)))
  let c (t : unitInterval) : Icc (-1 : ℝ) 1 := ⟨2 * t - 1, by linarith [t.2.1], by linarith [t.2.2]⟩
  have hc1 {t : unitInterval} (ht : (t : ℝ) = 1) : c t = top := Subtype.ext (by
    simp only [c, top, ht]; norm_num)
  have hc0 {t : unitInterval} (ht : (t : ℝ) = 0) : c t = bot := Subtype.ext (by
    simp only [c, bot, ht]; norm_num)
  let G : C(S × unitInterval, M) := ⟨fun a => W (c a.2, a.1), h.continuous.comp (by fun_prop)⟩
  have hG (p) (t : Icc (-1 : ℝ) 1) (ht) : G (p, ⟨(1 + t) / 2, ht⟩) = W (t, p) :=
    congrArg (fun s => W (s, p)) (Subtype.ext (by simp only [c]; ring))
  obtain ⟨q, hq, hqG⟩ := MappingTorusB.exists_isPresentation_of_cylinder (φ := φ) G (fun y => by
    obtain ⟨⟨t, p⟩, rfl⟩ := h.surjective y
    exact ⟨_, hG p t ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩) fun ⟨x, t⟩ ⟨y, s⟩ => by
      rw [MappingTorusB.sameOrbit_iff_of_mem_Icc φ t.2 s.2]
      constructor
      · intro h1
        rcases h.height _ _ h1 with h2 | ⟨h2, h3⟩ | ⟨h2, h3⟩
        · obtain rfl : t = s := Subtype.ext (by simpa [c] using h2)
          exact .inl ⟨hi _ h1, rfl⟩
        · have h2 : (t : ℝ) = 1 := by simp only [c] at h2; linarith
          have h3 : (s : ℝ) = 0 := by simp only [c] at h3; linarith
          refine .inr (.inr ⟨h2, h3, hi top ?_⟩)
          simpa only [G, ContinuousMap.coe_mk, hc1 h2, hc0 h3, hφ] using h1
        · have h2 : (t : ℝ) = 0 := by simp only [c] at h2; linarith
          have h3 : (s : ℝ) = 1 := by simp only [c] at h3; linarith
          refine .inr (.inl ⟨h2, h3, hi top ?_⟩)
          simpa only [G, ContinuousMap.coe_mk, hc0 h2, hc1 h3, hφ] using h1.symm
      · rintro (⟨rfl, h1⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩)
        · rw [Subtype.ext h1]
        · simp only [G, ContinuousMap.coe_mk, hc0 h1, hc1 h2, hφ]
        · simp only [G, ContinuousMap.coe_mk, hc1 h1, hc0 h2, hφ]
  exact ⟨φ, q, hq, fun p t =>
    (hqG (p, ⟨(1 + t) / 2, by linarith [t.2.1], by linarith [t.2.2]⟩)).trans (hG p t _)⟩

/-- A collar of the image of the top reaches from below into the upper part or into the lower
part. -/
theorem IsFolding.exists_or {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space M]
    [Nonempty S] {e : X → ℝ} {q : X → M} (h : IsFolding e q) (he : Continuous e) {u : S × ℝ → M}
    (hu : Continuous u) (hu0 : range (fun p => u (p, 0)) = q '' {x | e x = 1}) :
    (∀ δ > 0, ∃ p, ∃ t ∈ Ioo (-δ) 0, ∃ x, q x = u (p, t) ∧ 0 < e x) ∨
      ∀ δ > 0, ∃ p, ∃ t ∈ Ioo (-δ) 0, ∃ x, q x = u (p, t) ∧ 0 < -e x := by
  by_contra! hcon
  obtain ⟨⟨δ, hδ, h1⟩, ε, hε, h2⟩ := hcon
  obtain ⟨p⟩ : Nonempty S := inferInstance
  have h3 : IsClosed (q '' {x | e x = 0}) :=
    ((isClosed_eq he continuous_const).isCompact.image h.continuous).isClosed
  have h4 : u (p, 0) ∈ q '' {x | e x = 0} := by
    refine h3.mem_of_tendsto (b := 𝓝[<] 0) (f := fun t => u (p, t))
      (((hu.comp (Continuous.prodMk_right p)).tendsto 0).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.2 hδ), Ioo_mem_nhdsLT (neg_lt_zero.2 hε)]
      with t ht ht'
    obtain ⟨x, hx⟩ := h.surjective (u (p, t))
    exact ⟨x, le_antisymm (h1 p t ht x hx) (by linarith [h2 p t ht' x hx]), hx⟩
  obtain ⟨x, hx, hxp⟩ := h4
  obtain ⟨x', hx', hxp'⟩ := hu0.subset (mem_range_self p)
  have hx : e x = 0 := hx
  have hx' : e x' = 1 := hx'
  rcases h.height _ _ (hxp.trans hxp'.symm) with h5 | h5 | h5 <;> norm_num [hx, hx'] at h5

end FurtherProofs.InstantonKnot
