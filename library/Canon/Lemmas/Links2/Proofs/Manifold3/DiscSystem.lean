import Canon.Lemmas.Links2.DiscSystem.LevelDisc
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscPieces.DiscUnion
import Canon.Published2.DiscSystem

/-!
# Sets made of discs

In the proofs a set is made of discs with rims on `Γ` when each of its components is a disc that
meets `Γ` exactly in its rim.  There `Γ` is the boundary of a 3-manifold in a larger space, such as
a simplex in space, and the set lies in this manifold.  The official systems of disjoint, properly
embedded discs of the manifold are the sets of this kind whose discs have product neighbourhoods and
do not accumulate.

## Main results

* `Published2.Links.Manifold3.isDiscSystem_iff`: the official systems in terms of the proofs.
* `Published2.Links.Manifold3.areDiscs_rational`: discs that accumulate.
* `Published2.Links.Manifold3.areDiscs_punctured`: a disc without a product neighbourhood.
-/

open Metric Topology Set

namespace Published2.Links.Manifold3

/-- A set is made of discs in the sense of the proofs, with rims on the boundary of a space `M`,
exactly when its components are properly embedded discs of `M`.  It makes no difference whether the
set is seen in `M` or in a larger space. -/
theorem areDiscs_image_iff {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] {f : M → X}
    (hf : IsEmbedding f) {A : Set M} :
    Canon.Chartwise.AreDiscs (f '' TopManifold.boundary 3 M) (f '' A) ↔
      ∀ x ∈ A, Manifold3.IsProperDisc (connectedComponentIn A x) := by
  have hc {x : M} (hx : x ∈ A) := DiscSystem.image_connectedComponentIn hf hx
  constructor
  · intro h x hx
    obtain ⟨e, he⟩ := h (f x) (mem_image_of_mem f hx)
    let i : connectedComponentIn A x ≃ₜ connectedComponentIn (f '' A) (f x) :=
      (hf.comp IsEmbedding.subtypeVal).toHomeomorph.trans (.setCongr (by
        rw [range_comp, Subtype.range_coe, hc hx]))
    have hi (y) : (i y : X) = f y := rfl
    refine ⟨Subtype.val ∘ (e.trans i.symm), IsEmbedding.subtypeVal.comp (Homeomorph.isEmbedding _),
      ((e.trans i.symm).surjective.range_comp Subtype.val).trans Subtype.range_coe, ext fun z => ?_⟩
    refine .trans ?_ (he z)
    rw [← i.apply_symm_apply (e z), hi, hf.injective.mem_set_image]
    rfl
  · rintro h _ ⟨x, hx, rfl⟩
    obtain ⟨g, hg, hr, hb⟩ := h x hx
    exact ⟨(hf.comp hg).toHomeomorph.trans (.setCongr (by rw [range_comp, hr, hc hx])), fun z =>
      hf.injective.mem_set_image.trans (Set.ext_iff.1 hb z)⟩

/-- **The systems of discs compared.**  Let the 3-manifold `M` with boundary lie in a space `X`, by
the embedding `f`.  A subset `A` of `M` is an official system of discs exactly when in `X` it is
made of discs in the sense of the proofs, with rims on the boundary of `M`, these discs have product
neighbourhoods in `M`, and they form a locally finite family. -/
theorem isDiscSystem_iff {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] {f : M → X}
    (hf : IsEmbedding f) {A : Set M} :
    DiscSystem.IsDiscSystem A ↔
      Canon.Chartwise.AreDiscs (f '' TopManifold.boundary 3 M) (f '' A) ∧
        (∀ x ∈ A, ∃ h : connectedComponentIn A x × ℝ → M, IsOpenEmbedding h ∧ ∀ y, h (y, 0) = y) ∧
        LocallyFinite fun D : connectedComponentIn A '' A => (D : Set M) := by
  rw [areDiscs_image_iff hf]
  exact ⟨fun h => ⟨h.isProperDisc, h.exists_neighbourhood, h.locallyFinite⟩,
    fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

/-- **Discs that accumulate.**  The discs at all rational heights of the solid cylinder are made of
discs with rims on its side in the sense of the proofs, but they are no official system. -/
theorem areDiscs_rational :
    Canon.Chartwise.AreDiscs {p : closedBall (0 : ℂ) 1 × ℝ | ‖(p.1 : ℂ)‖ = 1}
        (Prod.snd ⁻¹' range ((↑) : ℚ → ℝ)) ∧
      ¬ DiscSystem.IsDiscSystem (Prod.snd ⁻¹' range ((↑) : ℚ → ℝ) :
        Set (closedBall (0 : ℂ) 1 × ℝ)) := by
  have hV : IsTotallyDisconnected (range ((↑) : ℚ → ℝ)) := (countable_range _).isTotallyDisconnected
  constructor
  · rw [← DiscSystem.boundary_cylinder, ← image_id (TopManifold.boundary 3 _),
      ← image_id (Prod.snd ⁻¹' _), areDiscs_image_iff .id]
    intro x hx
    rw [DiscSystem.connectedComponentIn_levels hV hx, ← DiscSystem.range_moveUp]
    exact DiscSystem.isProperDisc_range (DiscSystem.isOpenEmbedding_moveUp _)
  · intro h
    let o : closedBall (0 : ℂ) 1 := ⟨0, by simp⟩
    obtain ⟨U, hU, hfin⟩ := h.locallyFinite (o, 0)
    have hq : (fun q : ℚ => (o, (q : ℝ))) ⁻¹' U ∈ 𝓝 (0 : ℚ) :=
      ((Continuous.prodMk_right o).comp Rat.continuous_coe_real).continuousAt.preimage_mem_nhds
        (by simpa using hU)
    have hm (q : ℚ) : (o, (q : ℝ)) ∈ Prod.snd ⁻¹' range ((↑) : ℚ → ℝ) := ⟨q, rfl⟩
    refine hfin.not_infinite (infinite_of_injOn_mapsTo (f := fun q : ℚ => ⟨_, _, hm q, rfl⟩)
      (fun q _ r _ hqr => ?_) (fun q hq => ⟨_, mem_connectedComponentIn (hm q), hq⟩)
        (infinite_of_mem_nhds 0 hq))
    have h1 := (congrArg Subtype.val hqr).subset (mem_connectedComponentIn (hm q))
    exact Rat.cast_injective ((DiscSystem.connectedComponentIn_levels hV (hm r)).subset h1)

/-- **A disc without a product neighbourhood.**  The disc at the height `0` of a punctured solid
cylinder is made of discs with rims on the boundary in the sense of the proofs, but it is no
official system. -/
theorem areDiscs_punctured :
    Canon.Chartwise.AreDiscs (TopManifold.boundary 3 DiscSystem.punctured)
        {x : DiscSystem.punctured | x.1.2 = 0} ∧
      ¬ DiscSystem.IsDiscSystem {x : DiscSystem.punctured | x.1.2 = 0} := by
  have hc := DiscSystem.isPreconnected_punctured
  constructor
  · rw [← image_id (TopManifold.boundary 3 _), ← image_id {x : DiscSystem.punctured | x.1.2 = 0},
      areDiscs_image_iff .id]
    intro x hx
    rw [hc.connectedComponentIn hx]
    exact DiscSystem.isProperDisc_punctured
  · intro h
    have h := h.exists_neighbourhood DiscSystem.centre rfl
    rw [hc.connectedComponentIn
      (show DiscSystem.centre ∈ {x : DiscSystem.punctured | x.1.2 = 0} from rfl)] at h
    obtain ⟨h, hh, h0⟩ := h
    exact DiscSystem.not_isOpenEmbedding_punctured h h0 hh

end Published2.Links.Manifold3
