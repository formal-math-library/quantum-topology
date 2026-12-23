/-
The balls that surgery along 2-spheres glues in, and the two ways to describe the surgery.
-/
import Canon.Lemmas.Links3.Manifold3.CircleSphereCut
import Canon.Lemmas.Links3.Topology.SphereSurgery
import Canon.Published3.Manifold3.SphereReduction

/-!
# Surgery maps and the balls that are glued in

## Main results

* `Published3.IsSphereSurgeryMap.exists_disjoint_ball`: the balls are disjoint, two for each sphere.
* `Published3.IsSphereSurgeryMap.isSphereSurgery`: the target of a surgery map is the result of
  surgery in the sense of `Published3.IsSphereSurgery`.
-/

open Metric Set Topology

namespace Published3

/-- Open embeddings with disjoint images, taken together. -/
theorem isOpenEmbedding_uncurry {ι X M : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
    [TopologicalSpace X] [TopologicalSpace M] {c : ι → X → M} (hc : ∀ i, IsOpenEmbedding (c i))
    (hd : ∀ i j x y, c i x = c j y → i = j) : IsOpenEmbedding fun p : ι × X => c p.1 p.2 := by
  refine .of_continuous_injective_isOpenMap
    (continuous_prod_of_discrete_left.2 fun i => (hc i).continuous) ?_ fun W hW => ?_
  · rintro ⟨i, x⟩ ⟨j, y⟩ h
    obtain rfl := hd i j x y h
    exact Prod.ext rfl ((hc i).injective h)
  · have h : (fun p : ι × X => c p.1 p.2) '' W = ⋃ i, c i '' (Prod.mk i ⁻¹' W) := by
      ext z
      simp
    rw [h]
    exact isOpen_iUnion fun i => (hc i).isOpenMap _ (hW.preimage (.prodMk_right i))

namespace IsSphereSurgeryMap

variable {ι M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {c : ι → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M} {f : M → N}

/-- Points of different collars are different. -/
theorem eq_of_apply_eq (h : IsSphereSurgeryMap c f) {i j : ι}
    {p q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ} (e : c i p = c j q) : i = j := by
  by_contra hij
  exact Set.disjoint_left.1 (h.disjoint_collar hij) ⟨p, rfl⟩ ⟨q, e.symm⟩

/-- The points of a collar off the height zero are not on the spheres. -/
theorem apply_notMem (h : IsSphereSurgeryMap c f) (i : ι)
    {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ} (hp : p.2 ≠ 0) : c i p ∈ (cutSpheres c)ᶜ := by
  intro hS
  obtain ⟨j, x, hx⟩ := mem_iUnion.1 hS
  obtain rfl := h.eq_of_apply_eq hx
  exact hp (congrArg Prod.snd ((h.isOpenEmbedding_collar j).injective hx)).symm

/-- The balls that are glued in are disjoint, two for each sphere. -/
theorem exists_disjoint_ball (h : IsSphereSurgeryMap c f) :
    ∃ b : ι × Bool → EuclideanSpace ℝ (Fin 3) → N, (∀ k, IsOpenEmbedding (b k)) ∧
      (∀ k l v w, b k v = b l w → k = l) ∧
      (∀ i (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (t : ℝ), 0 < t →
        b (i, true) (t • x) = f (c i (x, t)) ∧ b (i, false) (t • x) = f (c i (x, -t))) ∧
      (f '' (cutSpheres c)ᶜ)ᶜ = range fun k => b k 0 := by
  obtain ⟨b, hb, hbf, hr⟩ := h.exists_ball
  have hinj : InjOn f (cutSpheres c)ᶜ := injOn_iff_injective.2 h.isOpenEmbedding_compl.injective
  have hpolar : ∀ k (v : EuclideanSpace ℝ (Fin 3)), v ≠ 0 → ∃ x,
      b k v = f (c k.1 (x, cond k.2 ‖v‖ (-‖v‖))) := by
    rintro ⟨i, e⟩ v hv
    have h' := hbf i ⟨‖v‖⁻¹ • v, by simp [norm_smul, hv]⟩ ‖v‖ (norm_pos_iff.2 hv)
    rw [smul_inv_smul₀ (norm_ne_zero_iff.2 hv)] at h'
    cases e
    exacts [⟨_, h'.2⟩, ⟨_, h'.1⟩]
  have hmem : ∀ k (v : EuclideanSpace ℝ (Fin 3)), v ≠ 0 → b k v ∈ f '' (cutSpheres c)ᶜ := by
    intro k v hv
    obtain ⟨x, hx⟩ := hpolar k v hv
    exact ⟨_, h.apply_notMem _ (by cases k.2 <;> simp [hv]), hx.symm⟩
  have hzero : ∀ k, b k 0 ∉ f '' (cutSpheres c)ᶜ := fun k => hr.symm.subset ⟨k, rfl⟩
  have key : ∀ k l (v w : EuclideanSpace ℝ (Fin 3)), v ≠ 0 → w ≠ 0 → b k v = b l w → k = l := by
    intro k l v w hv hw e
    obtain ⟨x, hx⟩ := hpolar k v hv
    obtain ⟨y, hy⟩ := hpolar l w hw
    have e' := hinj (h.apply_notMem _ (by cases k.2 <;> simp [hv]))
      (h.apply_notMem _ (by cases l.2 <;> simp [hw])) (hx.symm.trans (e.trans hy))
    have hkl := h.eq_of_apply_eq e'
    rw [hkl] at e'
    have e'' : cond k.2 ‖v‖ (-‖v‖) = cond l.2 ‖w‖ (-‖w‖) :=
      congrArg Prod.snd ((h.isOpenEmbedding_collar l.1).injective e')
    refine Prod.ext hkl ?_
    have hv' := norm_pos_iff.2 hv
    have hw' := norm_pos_iff.2 hw
    cases hk : k.2 <;> cases hl : l.2 <;> simp only [hk, hl, cond_true, cond_false] at e'' ⊢ <;>
      linarith
  refine ⟨b, hb, fun k l v w e => ?_, hbf, hr⟩
  by_cases hv : v = 0 <;> by_cases hw : w = 0
  · obtain ⟨v', hv', ⟨w', e'⟩⟩ :=
      (dense_compl_singleton (0 : EuclideanSpace ℝ (Fin 3))).exists_mem_open
        ((hb l).isOpen_range.preimage (hb k).continuous) ⟨v, w, e.symm⟩
    refine key k l v' w' hv' (fun hw' => hzero l ?_) e'.symm
    rw [← hw', e']
    exact hmem k v' hv'
  · exact (hzero k (by rw [← hv, e]; exact hmem l w hw)).elim
  · exact (hzero l (by rw [← hw, ← e]; exact hmem k v hv)).elim
  · exact key k l v w hv hw e

/-- The target of a surgery map is the result of surgery along the spheres: the balls are closed
balls glued to the part of `M` outside the open slabs between the heights `-1` and `1`. -/
theorem isSphereSurgery [T2Space M] [T2Space N] (h : IsSphereSurgeryMap c f) :
    IsSphereSurgery (cutSpheres c) N := by
  obtain ⟨b, hb, hd, hbf, hr⟩ := h.exists_disjoint_ball
  have := h.finite
  let : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  have hC := (isOpenEmbedding_uncurry h.isOpenEmbedding_collar fun i j x y e =>
    h.eq_of_apply_eq e).comp (Homeomorph.prodAssoc ι _ ℝ).isOpenEmbedding
  have hinj : InjOn f (cutSpheres c)ᶜ := injOn_iff_injective.2 h.isOpenEmbedding_compl.injective
  have hS : ((fun p : ι × _ => c p.1 p.2) ∘ Homeomorph.prodAssoc ι _ ℝ) '' {p | p.2 = 0} =
      cutSpheres c := by
    ext y
    simp only [cutSpheres, mem_iUnion]
    exact ⟨fun ⟨⟨⟨i, x⟩, t⟩, ht, hy⟩ => ⟨i, x, by rw [← hy, show t = 0 from ht]; rfl⟩,
      fun ⟨i, x, hx⟩ => ⟨((i, x), 0), rfl, hx⟩⟩
  have hB : ((fun p : (ι × Bool) × _ => b p.1 p.2) '' {p | p.2 = 0})ᶜ = f '' (cutSpheres c)ᶜ := by
    rw [← compl_compl (f '' _), hr]
    congr 1
    ext y
    exact ⟨fun ⟨p, hp, hy⟩ => ⟨p.1, (congrArg (b p.1) (show p.2 = 0 from hp)).symm.trans hy⟩,
      fun ⟨k, hk⟩ => ⟨(k, 0), rfl, hk⟩⟩
  have hM : ∀ y : N, Nonempty M := fun y => by
    by_cases hy : y ∈ f '' (cutSpheres c)ᶜ
    · obtain ⟨x, -⟩ := hy
      exact ⟨x⟩
    · obtain ⟨k, -⟩ := hr.subset hy
      exact ⟨c k.1 (⟨EuclideanSpace.single 0 1, by simp⟩, 0)⟩
  let i : N → M := fun y => @Function.invFunOn _ _ (hM y) f (cutSpheres c)ᶜ y
  have hi : ∀ x ∈ (cutSpheres c)ᶜ, i (f x) = x := fun x hx => by
    have := hM (f x)
    exact hinj (Function.invFunOn_mem ⟨x, hx, rfl⟩) hx (Function.invFunOn_eq ⟨x, hx, rfl⟩)
  rw [← hS]
  refine isSphereSurgery_of_centres hC ?_ (i := i) (isOpenEmbedding_uncurry hb hd) ?_ ?_ ?_
  · have h01 : {p : (ι × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} =
        univ ×ˢ Icc (-1) 1 := by
      ext
      simp
    rw [h01]
    exact ((isCompact_univ.prod isCompact_Icc).image hC.continuous).isClosed
  · rw [hB]
    refine isOpenEmbedding_domRestrict_of_comp h.isOpenEmbedding_compl (range_domRestrict _ _) ?_
    have hcl : IsClosed (cutSpheres c) := isClosed_iUnion_of_finite fun j =>
      (isCompact_range ((h.isOpenEmbedding_collar j).continuous.comp (.prodMk_left 0))).isClosed
    rw [show i ∘ (cutSpheres c)ᶜ.domRestrict f = Subtype.val from funext fun x => hi x x.2]
    exact hcl.isOpen_compl.isOpenEmbedding_subtypeVal
  · rw [hB, hS, image_image, image_congr hi, image_id']
  · rintro k e u θ hθ
    cases e
    · exact (congrArg i (hbf k u θ hθ).2).trans (hi _ (h.apply_notMem k (neg_ne_zero.2 hθ.ne')))
    · exact (congrArg i (hbf k u θ hθ).1).trans (hi _ (h.apply_notMem k hθ.ne'))

end IsSphereSurgeryMap

end Published3
