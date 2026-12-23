/-
Isotopies of a Heegaard surface move the circles that bound discs.
-/
import Canon.Lemmas.Manifold3.HeegaardManifold
import Canon.Lemmas.TopManifold.ExtendBoundaryIsotopy
import Mathlib.Topology.Metrizable.CompletelyMetrizable

/-!
# Discs in a handlebody follow an isotopy of its boundary

The Heegaard surface is the boundary of the upper handlebody and has a collar there, so an isotopy
of the surface extends to the handlebody.  If a circle of the surface bounds a disc embedded in the
handlebody, so does the circle at the end of the isotopy.

## Main results

* `Manifold3.IsHeegaardSplitting.exists_homeomorph_snd_extending`: the extension.
* `Manifold3.IsHeegaardSplitting.exists_disc_of_isotopy`: the disc of the moved circle.
-/

open Set Topology unitInterval

namespace Manifold3.IsHeegaardSplitting

variable {M : Type*} [TopologicalSpace M] [T2Space M] {g : ℕ} {H₁ H₂ : Set M} {S : Type*}
  [TopologicalSpace S] {ι : S → M} {f : I → S ≃ₜ S}

/-- The end of an isotopy of the Heegaard surface extends to the upper handlebody. -/
theorem exists_homeomorph_snd_extending (h : IsHeegaardSplitting g H₁ H₂) (hι : IsEmbedding ι)
    (hr : range ι = H₁ ∩ H₂) (hf : Continuous fun p : I × S => f p.1 p.2) (hf0 : ∀ x, f 0 x = x) :
    ∃ F : H₂ ≃ₜ H₂, ∀ (x : S) (y : H₂), (y : M) = ι x → (F y : M) = ι (f 1 x) := by
  have := h.compactSpace
  have := h.secondCountableTopology
  have : CompactSpace H₂ := isCompact_iff_compactSpace.1 h.isClosed_snd.isCompact
  obtain ⟨e, -⟩ := h.exists_homeomorph_snd
  have hX : TopManifold.IsTopologicalManifold 3 H₂ :=
    TopManifold.isTopologicalManifold_of_forall_exists_chart
      (exists_halfSpaceChart_of_homeomorph_handlebody e)
  obtain ⟨k, hk, hk0, -, hop⟩ := TopManifold.exists_boundaryCollar hX
  have hmem : ∀ x, ι x ∈ H₁ ∩ H₂ := fun x => hr ▸ mem_range_self x
  -- the surface as the boundary of the handlebody
  let i : S → TopManifold.boundary 3 H₂ := fun x => ⟨⟨ι x, (hmem x).2⟩, by
    rw [h.boundary_snd]
    exact (hmem x).1⟩
  have hi : IsEmbedding i := by
    refine IsEmbedding.of_comp ?_ (continuous_subtype_val.comp continuous_subtype_val) hι
    exact (hι.continuous.subtype_mk _).subtype_mk _
  have hsurj : Function.Surjective i := fun y => by
    have hy : ((y : H₂) : M) ∈ H₁ := h.boundary_snd.subset y.2
    obtain ⟨x, hx⟩ : ((y : H₂) : M) ∈ range ι := hr ▸ ⟨hy, y.1.2⟩
    exact ⟨x, Subtype.ext (Subtype.ext hx)⟩
  let E : S ≃ₜ TopManifold.boundary 3 H₂ := hi.toHomeomorphOfSurjective hsurj
  have hE : ∀ x, ((E x : H₂) : M) = ι x := fun _ => rfl
  obtain ⟨F, -, -, hF, -⟩ := TopManifold.exists_isotopy_extending hk hk0 hop isClosed_empty
    (f := fun t => E.symm.trans ((f t).trans E))
    (E.continuous.comp (hf.comp (continuous_fst.prodMk (E.symm.continuous.comp continuous_snd))))
    (fun y => by simp [hf0]) fun _ _ hy => hy.elim
  refine ⟨F 1, fun x y hy => ?_⟩
  have hy' : y = (E x : H₂) := Subtype.ext hy
  rw [hy', hF]
  simp [hE]

/-- If a circle of the Heegaard surface bounds a disc embedded in the upper handlebody, then so does
the circle to which an isotopy of the surface moves it. -/
theorem exists_disc_of_isotopy (h : IsHeegaardSplitting g H₁ H₂) (hι : IsEmbedding ι)
    (hr : range ι = H₁ ∩ H₂) (hf : Continuous fun p : I × S => f p.1 p.2) (hf0 : ∀ x, f 0 x = x)
    {c : Circle → S} (hc : ∃ F : Metric.closedBall (0 : ℂ) 1 → M, IsEmbedding F ∧ range F ⊆ H₂ ∧
      (∀ z : Metric.closedBall (0 : ℂ) 1, F z ∈ H₁ ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : Metric.closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = ι (c u)) :
    ∃ F : Metric.closedBall (0 : ℂ) 1 → M, IsEmbedding F ∧ range F ⊆ H₂ ∧
      (∀ z : Metric.closedBall (0 : ℂ) 1, F z ∈ H₁ ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : Metric.closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = ι (f 1 (c u)) := by
  obtain ⟨G, hG⟩ := h.exists_homeomorph_snd_extending hι hr hf hf0
  obtain ⟨F, hF, hF2, hF1, hFc⟩ := hc
  have hbd : ∀ y : H₂, (G y : M) ∈ H₁ ↔ (y : M) ∈ H₁ := fun y => by
    have key : ∀ y : H₂, (y : M) ∈ H₁ ↔ y ∈ TopManifold.boundary 3 H₂ := fun y => by
      rw [h.boundary_snd]
      rfl
    rw [key, key, TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 3) G.isOpenEmbedding]
  refine ⟨fun z => G ⟨F z, hF2 (mem_range_self z)⟩, ?_, ?_, fun z => ?_, fun z u hz => ?_⟩
  · exact IsEmbedding.subtypeVal.comp (G.isEmbedding.comp (hF.codRestrict H₂ _))
  · rintro _ ⟨z, rfl⟩
    exact Subtype.coe_prop _
  · rw [hbd, hF1]
  · exact hG (c u) _ (hFc z u hz)

end Manifold3.IsHeegaardSplitting
