/-
Isotopies of the front face as diffeomorphisms of front boundaries.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.Positions
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.TransportMoves

/-!
# Isotopies of the front face carry 2-deformations along

The last stage of an isotopy of the front face induces a diffeomorphism of the front boundaries of
`M_{s,t}`, drawn with different heights.  It carries 1-handles and framed links along.

## Main result

* `FurtherNotions.RelativeHandlebody.Handlebody.IsFaceIsotopy.exists_isTransport`
-/

open Set Function Metric Topology TopologicalSpace Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {s t : ℕ} {F : ℝ → Space → Space}

namespace Region

/-- Identified points lie on the same subsets of the front boundary with more 1-handles. -/
theorem mem_trace_of_rel_of_subset {R₀ R : Region} (hc : R.carrier = R₀.carrier)
    (hR : R₀.feet ⊆ R.feet) {A : Set R.Front} {p q : Space} (hp : p ∈ R.trace A)
    (hq : q ∈ R₀.outside) (h : R₀.Rel p q) : q ∈ R.trace A := by
  obtain rfl | ⟨φ, hφ, b, v, hv, rfl, rfl⟩ := h
  · exact hp
  · exact mem_trace_of_rel hp (apply_mem_outside (hR hφ) (invert_mem_shell hv) (hc ▸ hq.1))
      (Or.inr ⟨φ, hR hφ, b, v, hv, rfl, rfl⟩)

end Region

namespace OneHandlebody

variable {V V' V₁ V₂ : OneHandlebody s t}

/-- The handlebody `V` without the 1-handles in the set `K`. -/
def erase (V : OneHandlebody s t) (K : Set AttachingMap) : OneHandlebody s t where
  height := V.height
  one_le_height := V.one_le_height
  handles := V.handles \ K
  isFeet := V.isFeet.mono (union_subset_union_left _ (union_subset_union_right _ sdiff_subset))
  mem_slab ψ hψ := V.mem_slab ψ hψ.1

/-- The balls of a 1-handle of `V₁` lie outside the feet of a handlebody without this handle. -/
theorem apply_mem_outside_of_subset (hh : V₁.height = V.height) (hs : V.handles ⊆ V₁.handles)
    {φ : AttachingMap} (hφ : φ ∈ V₁.handles \ V.handles) (b : Bool) {v : Space}
    (hv : v ∈ closedBall (0 : Space) 2) : φ b v ∈ V.region.outside := by
  have h0 : (0 : Space) ∈ closedBall (0 : Space) 2 := mem_closedBall_self zero_le_two
  refine ⟨region_carrier_eq hh ▸ V₁.mem_slab φ hφ.1 b v hv, fun h => ?_⟩
  simp only [mem_iUnion] at h
  obtain ⟨ψ, hψ, c, w, hw, e⟩ := h
  obtain ⟨rfl, -⟩ := V₁.isFeet.injective ψ ((region_feet_eq hh hs).ge (Or.inl hψ)) φ
    (Or.inl (Or.inr hφ.1)) c b w (closedBall_subset_closedBall (by norm_num) hw) v hv e
  have h1 := V₁.mem_slab ψ hφ.1 false 0 h0
  obtain (⟨i, -, rfl⟩ | h) | ⟨i, -, rfl⟩ := hψ
  · exact (standardFoot_zero_two i 0 false).not_gt h1.1
  · exact hφ.2 h
  · exact ((standardFoot_zero_two i _ false).trans hh.symm).not_lt h1.2

end OneHandlebody

/-- **Isotopies of the front face** induce diffeomorphisms of the front boundaries of `M_{s,t}` that
carry 1-handles and framed links along. -/
theorem Handlebody.IsFaceIsotopy.exists_isTransport {V V' : OneHandlebody s t}
    (hF : IsFaceIsotopy s t V.height V'.height F) :
    ∃ g : (V.erase univ).region.Front ≃ₘ⟮𝓡 3, 𝓡 3⟯ (V'.erase univ).region.Front,
      (∀ V₁ V₂ : OneHandlebody s t, V₁.height = V.height → V₂.height = V'.height →
        V₁.IsCarriedTo V₂ (F 1) → OneHandlebody.IsTransport g V₁ V₂) ∧
      ∀ W₁ W₂ : Handlebody s t, OneHandlebody.IsTransport g W₁.toOneHandlebody W₂.toOneHandlebody →
        W₂.trace = F 1 '' W₁.trace → IsTransport g W₁ W₂ := by
  obtain ⟨G, hG, hl, hr⟩ := hF.exists_symm
  have he : ∀ {V V' : OneHandlebody s t} (f : Space → Space),
      (V.erase univ).IsCarriedTo (V'.erase univ) f := fun f =>
    ⟨fun φ hφ => (hφ.2 (mem_univ _)).elim, fun φ hφ => (hφ.2 (mem_univ _)).elim⟩
  have h := OneHandlebody.IsCarriedTo.isEmbedding (V := V.erase univ) (V' := V'.erase univ)
    (he (F 1)) hF
  have h' := OneHandlebody.IsCarriedTo.isEmbedding (V := V'.erase univ) (V' := V.erase univ)
    (he (G 1)) hG
  let g : (V.erase univ).region.Front ≃ₘ⟮𝓡 3, 𝓡 3⟯ (V'.erase univ).region.Front :=
    { toFun := h.map
      invFun := h'.map
      left_inv := fun x => by
        obtain ⟨p, rfl⟩ := Region.surjective_toFront _ x
        exact congrArg _ (Subtype.ext (hl p))
      right_inv := fun x => by
        obtain ⟨p, rfl⟩ := Region.surjective_toFront _ x
        exact congrArg _ (Subtype.ext (hr p))
      contMDiff_toFun := h.contMDiff_map
      contMDiff_invFun := h'.contMDiff_map }
  have hg : ∀ p ∈ (V.erase univ).region.outside, Region.Sends g p (F 1 p) := fun p hp =>
    ⟨hp, h.mem_outside p hp, rfl⟩
  have hsub : ∀ (V V₁ : OneHandlebody s t), (V.erase univ).handles ⊆ V₁.handles :=
    fun V V₁ φ hφ => (hφ.2 (mem_univ _)).elim
  refine ⟨g, fun V₁ V₂ h₁ h₂ hc => ?_, fun W₁ W₂ hW hT => ⟨hW, fun p q hpq => ?_⟩⟩
  · have key : ∀ φ ∈ V₁.handles, ∀ φ' ∈ V₂.handles,
        (∀ b, EqOn (φ' b) (F 1 ∘ φ b) (closedBall 0 2)) → Region.SendsFeet g φ φ' :=
      fun φ hφ φ' hφ' h => ⟨false, LinearIsometryEquiv.refl ℝ Space, fun b v hv => by
        have := hg (φ b v) (OneHandlebody.apply_mem_outside_of_subset (V := V.erase univ) h₁
          (hsub V V₁) ⟨hφ, fun h => h.2 (mem_univ _)⟩ b hv)
        rw [← comp_apply (f := F 1), ← h b hv] at this
        simpa using this⟩
    refine ⟨h₁, h₂, hsub V V₁, hsub V' V₂, fun φ hφ => ?_, fun φ' hφ' => ?_⟩
    · obtain ⟨φ', hφ', e⟩ := hc.1 φ hφ.1
      exact ⟨φ', ⟨hφ', fun h => h.2 (mem_univ _)⟩, key φ hφ.1 φ' hφ' e⟩
    · obtain ⟨φ, hφ, e⟩ := hc.2 φ' hφ'.1
      exact ⟨φ, ⟨hφ, fun h => h.2 (mem_univ _)⟩, key φ hφ φ' hφ'.1 e⟩
  · have hq := (hg p hpq.1)
    have hrel : (V'.erase univ).region.Rel q (F 1 p) := (hpq.rel_iff hq).1 (Or.inl rfl)
    have hrel' : (V'.erase univ).region.Rel (F 1 p) q := (hq.rel_iff hpq).1 (Or.inl rfl)
    have hc : W₂.region.carrier = (V'.erase univ).region.carrier :=
      OneHandlebody.region_carrier_eq hW.height_right
    have hf : (V'.erase univ).region.feet ⊆ W₂.region.feet :=
      (OneHandlebody.region_feet_eq hW.height_right hW.subset_right).ge.trans' subset_union_left
    have e : p ∈ W₁.trace ↔ F 1 p ∈ W₂.trace := by
      rw [hT, (hF.bijective 1).1.mem_set_image]
    rw [e]
    exact ⟨fun h => Region.mem_trace_of_rel_of_subset hc hf h hpq.2.1 hrel',
      fun h => Region.mem_trace_of_rel_of_subset hc hf h hq.2.1 hrel⟩

end FurtherNotions.RelativeHandlebody

end
