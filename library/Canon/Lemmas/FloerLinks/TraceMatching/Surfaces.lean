/-
The surfaces of coloured traces.
-/
import Canon.Lemmas.FloerLinks.TraceMatching.Colourings
import Canon.Lemmas.SingularHomology.EulerOpenUnion

/-!
# Surfaces of traces

The triangles of a coloured trace foam whose pigments have a property cover the trace of the
segments whose pigments have it.  So two traces of one coloured web have homeomorphic surfaces,
and these one Euler characteristic.

## Main results

* `FloerLinks.TraceMatching.biUnion_hull_eq`: the points of a surface.
* `FloerLinks.TraceMatching.eulerChar_surface_eq`: two traces have one Euler characteristic.
-/

open GlFoam GlFoam.Triangulation FloerLinks.Trace Set Filter Topology AlgebraicTopology

namespace FloerLinks.TraceMatching

variable {Γ Γ' Γ'' : PlaneWeb} {ψ ψ' : FoamCat.PlaneIsotopy} {W : FoamBetween Γ Γ'}
  {W' : FoamBetween Γ Γ''} {N : ℕ}

open Classical in
/-- **The points of a surface** are the trace of its segments. -/
theorem biUnion_hull_eq
    (hW : polyhedron W.vertex = tracePoint ψ '' (FoamCat.webSupport Γ ×ˢ Icc (0 : ℝ) 1))
    (y : Colouring N W.toFoam) (P : Finset (Fin N) → Prop) :
    (⋃ t ∈ Finset.univ.filter (fun t => P (y.pigments t)),
        convexHull ℝ (range (W.vertex t))) =
      tracePoint ψ '' ((⋃ e ∈ {e | P (W.bottomPigments y e)},
        segment ℝ (Γ.tail e) (Γ.head e)) ×ˢ Icc (0 : ℝ) 1) := by
  have hγ := W.isColouring_bottomPigments y
  refine subset_antisymm (fun x hx => ?_) ?_
  · obtain ⟨t, ht, hx⟩ := mem_iUnion₂.1 hx
    rw [Finset.mem_filter, pigments_eq hW y t] at ht
    obtain ⟨e, he, ⟨q, hq, rfl⟩⟩ := mem_iUnion₂.1 ((exists_colour hW hγ t).choose_spec hx)
    exact ⟨q, ⟨mem_iUnion₂.2 ⟨e, show P _ from (show _ = _ from he).symm ▸ ht.2, hq.1⟩, hq.2⟩,
      rfl⟩
  · rintro _ ⟨⟨p, z⟩, ⟨hp, hz⟩, rfl⟩
    obtain ⟨e, he, hpe⟩ := mem_iUnion₂.1 hp
    obtain ⟨t, ht, hcol⟩ := exists_triangle_of_leg hW hγ hpe hz
    refine mem_iUnion₂.2 ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ht⟩
    rw [pigments_eq hW y t, hcol]
    exact he

open Classical in
/-- **Two traces have one Euler characteristic** on the surfaces of one colouring. -/
theorem eulerChar_surface_eq
    (hW : polyhedron W.vertex = tracePoint ψ '' (FoamCat.webSupport Γ ×ˢ Icc (0 : ℝ) 1))
    (hW' : polyhedron W'.vertex = tracePoint ψ' '' (FoamCat.webSupport Γ ×ˢ Icc (0 : ℝ) 1))
    {y : Colouring N W.toFoam} {y' : Colouring N W'.toFoam}
    (hy : W'.bottomPigments y' = W.bottomPigments y) (P : Finset (Fin N) → Prop) :
    eulerChar W'.vertex (Finset.univ.filter fun t => P (y'.pigments t)) =
      eulerChar W.vertex (Finset.univ.filter fun t => P (y.pigments t)) := by
  obtain ⟨K, hK, hs, hc⟩ := exists_complex (.of_isEmbedded W.embedded)
    (Finset.univ.filter fun t => P (y.pigments t))
  obtain ⟨K', hK', hs', hc'⟩ := exists_complex (.of_isEmbedded W'.embedded)
    (Finset.univ.filter fun t => P (y'.pigments t))
  obtain ⟨-, -, e⟩ := K.exists_isHomologyFinite_and_eulerCharacteristic_space hK
  obtain ⟨-, -, e'⟩ := K'.exists_isHomologyFinite_and_eulerCharacteristic_space hK'
  rw [biUnion_hull_eq hW y P] at hs
  rw [biUnion_hull_eq hW' y' P, hy] at hs'
  set S := (⋃ e ∈ {e | P (W.bottomPigments y e)}, segment ℝ (Γ.tail e) (Γ.head e)) ×ˢ
    Icc (0 : ℝ) 1
  have hS : IsCompact S := by
    refine IsCompact.prod ((Set.toFinite _).isCompact_biUnion fun e _ => ?_) isCompact_Icc
    rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  have : CompactSpace ↥S := isCompact_iff_compactSpace.1 hS
  have homeo : ∀ φ : FoamCat.PlaneIsotopy, Nonempty (↥S ≃ₜ ↥(tracePoint φ '' S)) := fun φ =>
    ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.Set.image _ S (tracePoint_injective φ))
      (((continuous_tracePoint φ).comp continuous_subtype_val).subtype_mk _)⟩
  obtain ⟨h₁⟩ := homeo ψ
  obtain ⟨h₂⟩ := homeo ψ'
  rw [← hc, ← hc', ← e, ← e']
  exact eulerCharacteristic_eq_of_homeomorph
    (((Homeomorph.setCongr hs').trans h₂.symm).trans (h₁.trans (Homeomorph.setCongr hs.symm)))

end FloerLinks.TraceMatching
