/-
Cancelling pairs in relative 2-handlebodies given by their bands.
-/
import Canon.Lemmas.FurtherNotions.KirbyStack.Moves
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Carry
import Canon.Lemmas.Skein.OpensRestrict
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Deleting a cancelling pair

A framed link in a front boundary that does not meet the feet of a 1-handle `φ` is also a framed
link in the front boundary without the handle `φ`, and conversely.  So a 1-handle together with a
band that runs once through it may be deleted from a relative 2-handlebody.

## Main results

* `FurtherNotions.RelativeHandlebody.Region.exists_bands_trace_eq`: bands off the feet of the handle.
* `FurtherNotions.RelativeHandlebody.Handlebody.exists_isCancellingPair_left`: deleting a pair.
-/

open Set Function Metric Topology TopologicalSpace Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

namespace Region

variable {R R' : Region}

/-- The map induced by an embedding of front boundaries is a local diffeomorphism. -/
theorem IsEmbedding.isLocalDiffeomorph_map {g : Space → Space} (h : R.IsEmbedding R' g) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ h.map := fun x => by
  let A : Space →L[ℝ] Space := mfderiv (𝓡 3) (𝓡 3) h.map x
  have hA : Injective A.toLinearMap := h.injective_mfderiv_map x
  have hA' : Surjective A.toLinearMap := LinearMap.surjective_of_injective hA
  exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (Filter.Eventually.of_forall fun _ => h.contMDiff_map.contMDiffAt) ⟨hA, hA'⟩

/-- Bands that are drawn in the same way sweep out sets that are drawn in the same way. -/
theorem trace_bandSet_congr {n : ℕ} {b : Fin n → ℝ × ℝ → R.Front} {b' : Fin n → ℝ × ℝ → R'.Front}
    (h : ∀ i s t, |t| ≤ 1 → R'.trace {b' i (s, t)} = R.trace {b i (s, t)}) :
    R'.trace (bandSet b') = R.trace (bandSet b) := by
  ext p
  constructor
  · rintro ⟨hp, i, s, t, ht, e⟩
    obtain ⟨hp', e'⟩ := (h i s t ht).subset ⟨hp, e.symm⟩
    exact ⟨hp', i, s, t, ht, e'.symm⟩
  · rintro ⟨hp, i, s, t, ht, e⟩
    obtain ⟨hp', e'⟩ := (h i s t ht).superset ⟨hp, e.symm⟩
    exact ⟨hp', i, s, t, ht, e'.symm⟩

/-- Bands in the range of an embedding of front boundaries are the images of bands. -/
theorem IsEmbedding.exists_isBandFamily {g : Space → Space} (h : R.IsEmbedding R' g) {n : ℕ}
    {b : Fin n → ℝ × ℝ → R'.Front} (hb : IsBandFamily (𝓡 3) b)
    (hL : R'.trace (bandSet b) ⊆ g '' R.outside) :
    ∃ a : Fin n → ℝ × ℝ → R.Front, IsBandFamily (𝓡 3) a ∧
      ∀ i s t, |t| ≤ 1 → h.map (a i (s, t)) = b i (s, t) := by
  have hr : bandSet b ⊆ range h.map := by
    intro x hx
    obtain ⟨p, rfl⟩ := R'.surjective_toFront x
    obtain ⟨q, hq, hqp⟩ := hL (coe_mem_trace_iff.2 hx)
    exact ⟨R.toFront ⟨q, hq⟩, congrArg _ (Subtype.ext hqp)⟩
  have hf := h.isLocalDiffeomorph_map
  let U : Opens R'.Front := ⟨range h.map, hf.isOpen_range⟩
  obtain ⟨b₁, hb₁, e₁⟩ := hb.exists_opens (U := U) fun i s t ht => hr ⟨i, s, t, ht, rfl⟩
  have ho : IsOpenEmbedding h.map :=
    hf.isLocalHomeomorph.isOpenEmbedding_of_injective h.injective_map
  let k : U → R.Front := fun x => x.2.choose
  have hk : ∀ x : U, h.map (k x) = x := fun x => x.2.choose_spec
  have hk' : h.map ∘ k = Subtype.val := funext hk
  have hc : Continuous k := ho.isEmbedding.isInducing.continuous_iff.2 (by
    rw [hk']
    exact continuous_subtype_val)
  have hs : ContMDiff (𝓡 3) (𝓡 3) ∞ k := by
    refine (hf.contMDiff_comp_iff_left hc).1 ?_
    rw [hk']
    exact contMDiff_subtype_val
  have hki : Injective k := fun x y hxy => Subtype.ext (by rw [← hk, hxy, hk])
  have hd : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) k x) := fun x => by
    have e := mfderiv_comp x (hf.mdifferentiable (by simp) (k x)) (hs.mdifferentiable (by simp) x)
    rw [hk', Manifold.mfderiv_opens_subtype_val] at e
    exact Injective.of_comp (f := mfderiv (𝓡 3) (𝓡 3) h.map (k x)) fun v w hvw =>
      (DFunLike.congr_fun e v).trans (hvw.trans (DFunLike.congr_fun e w).symm)
  exact ⟨_, hb₁.comp_of_injOn hs hki.injOn (fun x _ => hd x) fun _ _ =>
    BoundarylessManifold.isInteriorPoint, fun i s t ht => (hk _).trans (e₁ i s t ht)⟩

/-- The region `R` without the closed set `B`. -/
def without (R : Region) {B : Set Space} (hB : IsClosed B) : Region :=
  ⟨R.carrier ⊓ ⟨Bᶜ, hB.isOpen_compl⟩, R.feet, R.isFeet⟩

/-- Off the feet of the handle `φ` the front boundary does not change when `φ` is attached. -/
theorem isEmbedding_without {φ : AttachingMap} (hφ : φ ∉ R.feet) (hF : IsFeet (insert φ R.feet))
    (hB : IsClosed (balls {φ})) (hc : R'.carrier = R.carrier) (hs : R.feet ⊆ R'.feet)
    (hs' : R'.feet ⊆ insert φ R.feet) : (R.without hB).IsEmbedding R' id where
  contDiff := contDiff_id
  injective_fderiv p _ := by
    rw [fderiv_id]
    exact injective_id
  mem_outside p hp := by
    refine ⟨hc ▸ hp.1.1, fun h => ?_⟩
    simp only [mem_iUnion] at h
    obtain ⟨ψ, hψ, b, v, hv, e⟩ := h
    obtain rfl | hψ := hs' hψ
    · exact hp.1.2 ⟨ψ, rfl, b, v, closedBall_subset_closedBall (by norm_num) hv, e⟩
    · exact hp.2 (mem_biUnion hψ (mem_iUnion.2 ⟨b, v, hv, e⟩))
  rel_iff p hp q _ := by
    refine or_congr_right ⟨?_, fun ⟨ψ, hψ, h⟩ => ⟨ψ, hs hψ, h⟩⟩
    rintro ⟨ψ, hψ, b, v, hv, e, e'⟩
    obtain rfl | hψ := hs' hψ
    · exact (hp.1.2 ⟨ψ, rfl, b, v, mem_closedBall_of_mem_shell hv, e.symm⟩).elim
    · exact ⟨ψ, hψ, b, v, hv, e, e'⟩
  exists_eq_of_rel p hp q hq h := by
    refine ⟨q, ⟨⟨hc ▸ hq.1, ?_⟩, fun h => hq.2 (biUnion_mono hs (fun _ _ => subset_rfl) h)⟩, rfl⟩
    rintro ⟨_, rfl, c, w, hw, e⟩
    obtain rfl | ⟨ψ, hψ, b, v, hv, e', rfl⟩ := h
    · exact hp.1.2 ⟨_, rfl, c, w, hw, e⟩
    · obtain rfl | hψ := hs' hψ
      · exact hp.1.2 ⟨ψ, rfl, b, v, mem_closedBall_of_mem_shell hv, e'.symm⟩
      · obtain ⟨rfl, -⟩ := hF.injective _ (mem_insert _ _) ψ (mem_insert_of_mem _ hψ) c (!b) w hw _
          (mem_closedBall_of_mem_shell (invert_mem_shell hv)) e
        exact hφ hψ

/-- Bands off the feet of the handle `φ` are also bands when the handle `φ` is attached or
removed. -/
theorem exists_bands_trace_eq {R₁ R₂ : Region} {φ : AttachingMap} (hφ : φ ∉ R.feet)
    (hF : IsFeet (insert φ R.feet)) (hc₁ : R₁.carrier = R.carrier) (hs₁ : R.feet ⊆ R₁.feet)
    (hs₁' : R₁.feet ⊆ insert φ R.feet) (hc₂ : R₂.carrier = R.carrier) (hs₂ : R.feet ⊆ R₂.feet)
    (hs₂' : R₂.feet ⊆ insert φ R.feet) {n : ℕ} {b : Fin n → ℝ × ℝ → R₁.Front}
    (hb : IsBandFamily (𝓡 3) b) (hd : Disjoint (R₁.trace (bandSet b)) (balls {φ})) :
    ∃ b' : Fin n → ℝ × ℝ → R₂.Front, IsBandFamily (𝓡 3) b' ∧
      ∀ i s t, |t| ≤ 1 → R₂.trace {b' i (s, t)} = R₁.trace {b i (s, t)} := by
  have hB : IsClosed (balls {φ}) := by
    have e : balls {φ} = ⋃ b, φ b '' closedBall 0 2 := by
      ext p
      simp [balls]
    rw [e]
    exact isClosed_iUnion_of_finite fun b => ((isCompact_closedBall 0 2).image
      (hF.contDiff φ (mem_insert _ _) b).continuous).isClosed
  have h₁ := isEmbedding_without hφ hF hB hc₁ hs₁ hs₁'
  have h₂ := isEmbedding_without hφ hF hB hc₂ hs₂ hs₂'
  obtain ⟨a, ha, hab⟩ := h₁.exists_isBandFamily hb fun p hp => ⟨p, ⟨⟨hc₁ ▸ hp.1.1, fun h =>
    disjoint_left.1 hd hp h⟩, fun h => hp.1.2 (biUnion_mono hs₁ (fun _ _ => subset_rfl) h)⟩, rfl⟩
  refine ⟨_, ha.comp_of_injOn h₂.contMDiff_map h₂.injective_map.injOn
    (fun x _ => h₂.injective_mfderiv_map x) fun _ _ => BoundarylessManifold.isInteriorPoint,
    fun i s t ht => ?_⟩
  show R₂.trace {h₂.map (a i (s, t))} = _
  rw [← hab i s t ht, ← image_singleton (f := h₁.map), ← image_singleton (f := h₂.map),
    h₁.trace_image, h₂.trace_image]

/-- A framed link off the feet of the handle `φ` is also a framed link when the handle `φ` is
attached or removed. -/
theorem exists_trace_eq {R₁ R₂ : Region} {φ : AttachingMap} (hφ : φ ∉ R.feet)
    (hF : IsFeet (insert φ R.feet)) (hc₁ : R₁.carrier = R.carrier) (hs₁ : R.feet ⊆ R₁.feet)
    (hs₁' : R₁.feet ⊆ insert φ R.feet) (hc₂ : R₂.carrier = R.carrier) (hs₂ : R.feet ⊆ R₂.feet)
    (hs₂' : R₂.feet ⊆ insert φ R.feet) (L : FramedLink (𝓡 3) R₁.Front)
    (hL : Disjoint (R₁.trace L) (balls {φ})) :
    ∃ L' : FramedLink (𝓡 3) R₂.Front, R₂.trace L' = R₁.trace L := by
  obtain ⟨n, b, hb, e⟩ := L.exists_bands
  have e : (L : Set R₁.Front) = bandSet b := e
  obtain ⟨b', hb', h⟩ := exists_bands_trace_eq hφ hF hc₁ hs₁ hs₁' hc₂ hs₂ hs₂' hb (e ▸ hL)
  refine ⟨⟨_, n, b', hb', rfl⟩, ?_⟩
  rw [e]
  exact trace_bandSet_congr h

end Region

namespace Handlebody

variable {s t : ℕ} {φ : AttachingMap}

/-- The handle `φ` of a handlebody with the handles of `V` and `φ`. -/
theorem notMem_feet {V V₁ : OneHandlebody s t} (hφ : φ ∉ V.handles) (hh : V₁.height = V.height)
    (hV : V₁.handles = insert φ V.handles) : φ ∉ V.region.feet ∧
      V₁.region.feet = insert φ V.region.feet := by
  have h0 : (0 : Space) ∈ closedBall (0 : Space) 2 := mem_closedBall_self zero_le_two
  have h1 := V₁.mem_slab φ (hV ▸ mem_insert _ _) false 0 h0
  refine ⟨?_, ?_⟩
  · rintro ((⟨i, -, rfl⟩ | h) | ⟨i, -, rfl⟩)
    · exact (standardFoot_zero_two i 0 false).not_gt h1.1
    · exact hφ h
    · exact ((standardFoot_zero_two i _ false).trans hh.symm).not_lt h1.2
  · show standardFeet s 0 ∪ V₁.handles ∪ standardFeet t V₁.height = _
    rw [hh, hV, union_insert, insert_union]
    rfl

/-- **Deleting a cancelling pair.**  A 1-handle that only one component of the framed link runs
through, and only once, forms a cancelling pair with it. -/
theorem exists_isCancellingPair_left (V : OneHandlebody s t) {W₁ : Handlebody s t}
    (hφ : φ ∉ V.handles) (hh : W₁.height = V.height) (hV : W₁.handles = insert φ V.handles)
    {C : FramedLink (𝓡 3) W₁.region.Front} (hC : Disjoint (W₁.region.trace C) (balls {φ}))
    {k : ℝ × ℝ → W₁.region.Front} (hk : IsBandFamily (𝓡 3) fun _ : Fin 1 => k)
    (hk₁ : RunsOnce W₁.region φ k)
    (hd : Disjoint (C : Set W₁.region.Front) (bandSet fun _ : Fin 1 => k))
    (hW : (W₁.link : Set W₁.region.Front) =
      (C : Set W₁.region.Front) ∪ bandSet fun _ : Fin 1 => k) :
    ∃ L : FramedLink (𝓡 3) V.region.Front, IsCancellingPair ⟨V, L⟩ W₁ := by
  obtain ⟨h1, h2⟩ := notMem_feet hφ hh hV
  obtain ⟨L, hL⟩ := Region.exists_trace_eq h1 (h2 ▸ W₁.isFeet) (congrArg slab hh)
    (h2 ▸ subset_insert _ _) h2.le (R₂ := V.region) rfl subset_rfl (subset_insert _ _) C hC
  have hL' : Handlebody.trace ⟨V, L⟩ = W₁.region.trace C := hL
  refine ⟨L, φ, hφ, hh, hV, hL' ▸ hC, k, hk, hk₁, ?_, ?_⟩
  · rw [hL']
    exact Region.disjoint_trace_iff.2 hd
  · rw [hL', ← Region.trace_union, ← hW]
    rfl

end Handlebody

end FurtherNotions.RelativeHandlebody

end
