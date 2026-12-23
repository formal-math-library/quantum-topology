/-
Removing a neighbourhood of a surface from a 3-manifold.
-/
import Canon.Lemmas.FurtherTheory.CutAlongSurface.Unique
import Canon.Lemmas.TopManifold.BoundaryCollar

/-!
# Removing a neighbourhood of a surface

Pushing the two sides of a surface into the manifold that is cut along it gives a copy of the cut
manifold in the complement of the surface.  What it misses is an open neighbourhood of the surface,
which may be taken as small as one wishes.

## Main result

* `Manifold3.IsCutAlongSurface.exists_nonempty_homeomorph_compl`
-/

open Set Filter Topology TopManifold Manifold3

namespace Manifold3.IsCutAlongSurface

variable {M X : Type*} [TopologicalSpace M] [T2Space M] [TopologicalSpace X] {S : Set M} {π : X → M}

/-- **Removing a small open neighbourhood of the surface leaves the manifold that is cut along
it.** -/
theorem exists_nonempty_homeomorph_compl (h : IsCutAlongSurface S π) {W : Set M} (hW : IsOpen W)
    (hSW : S ⊆ W) : ∃ N, IsOpen N ∧ S ⊆ N ∧ N ⊆ W ∧ Nonempty (X ≃ₜ ↥Nᶜ) := by
  have hScl := h.isClosed
  obtain ⟨hK, hX, hc, hs, hinj, hb, -, -⟩ := h
  have := hX.t2Space
  obtain ⟨O, hO, hSO, hOW⟩ := normal_exists_closure_subset (hScl.preimage hc) (hW.preimage hc)
    (preimage_mono hSW)
  obtain ⟨φ, h0, h1, h01⟩ := exists_continuous_zero_one_of_isClosed hO.isClosed_compl
    (hScl.preimage hc) (disjoint_compl_left.mono_right hSO)
  obtain ⟨e, he, heF⟩ := exists_homeomorph_underGraph_fixing hX (f := fun x => -φ x)
    φ.continuous.neg (fun x => neg_nonpos.2 (h01 x).1) (hW.preimage hc).isClosed_compl
    fun y hy => by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds fun h => hy.1 (hOW h)] with z hz
      exact neg_eq_zero.2 (h0 fun h => hz (subset_closure h))
  let j : X → X := fun x => e ⟨(x, 0), Or.inl rfl⟩
  have hj : Continuous j := e.continuous.comp ((continuous_id.prodMk continuous_const).subtype_mk _)
  have hjinj : Function.Injective j := fun x y hxy =>
    congrArg (fun z => z.1.1) (e.injective hxy)
  have hjS : ∀ x, j x ∉ π ⁻¹' S := fun x hx => by
    have hz := he ⟨(j x, -φ (j x)), Or.inr ⟨hb hx, le_rfl, neg_nonpos.2 (h01 _).1⟩⟩ (hb hx) rfl
    have := congrArg (fun z => z.1.2) (e.injective hz)
    have h1' : φ (j x) = 1 := h1 hx
    simp [h1'] at this
  have hemb : IsClosedEmbedding (π ∘ j) := (hc.comp hj).isClosedEmbedding fun x y hxy =>
    hjinj (hinj (hjS x) (hjS y) hxy)
  refine ⟨(range (π ∘ j))ᶜ, hemb.isClosed_range.isOpen_compl, ?_, fun m hm => ?_,
    ⟨hemb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (compl_compl _).symm)⟩⟩
  · rintro _ hs ⟨x, rfl⟩
    exact hjS x hs
  · by_contra hmW
    obtain ⟨x, rfl⟩ := hs m
    exact hm ⟨x, congrArg π (heF x hmW)⟩

end Manifold3.IsCutAlongSurface
