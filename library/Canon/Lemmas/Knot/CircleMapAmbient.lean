/-
Isotopy and ambient isotopy of knots given as maps of the circle.
-/
import Canon.Lemmas.Knot.CircleMap
import Canon.Lemmas.Knot.SmoothIsotopyExtension

/-!
# Isotopy of maps of the circle is ambient isotopy

For knots in `ℝ³` given as maps of the circle, an isotopy through knots extends to an isotopy of
the ambient space: two such knots are isotopic exactly when a smooth family of diffeomorphisms of
`ℝ³`, starting at the identity, carries one to the other.

## Main statements

* `ParametrizedKnot.ambientIsotopic_iff_isotopic`: ambient isotopy is isotopy.
-/

open scoped Manifold ContDiff

namespace ParametrizedKnot

/-- A smooth family of diffeomorphisms of `ℝ³` starting at the identity carries a knot through
an isotopy of knots. -/
theorem AmbientIsotopic.isotopic {f g : ParametrizedKnot} (h : f.AmbientIsotopic g) :
    f.Isotopic g := by
  obtain ⟨ψ, ⟨hψ, h0⟩, h1⟩ := h
  have hJ : (Set.Icc (0 : ℝ) 1).OrdConnected := Set.ordConnected_Icc
  have key := Knot.Link.isotopic_of_contMDiffOn_family
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (F := fun u => f.toLink.mapDiffeo (ψ u)) hJ
    (fun i => by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      refine contMDiffOn_iff_contDiffOn.2 ?_
      have hin : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, f.toLink i p.2) :=
        contDiff_fst.prodMk ((f.toLink.contDiff i).comp contDiff_snd)
      exact hψ.comp hin.contDiffOn fun p hp => ⟨hp.1, Set.mem_univ _⟩)
    (a := 0) (b := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have e0 : f.toLink.mapDiffeo (ψ 0) = f.toLink :=
    Knot.Link.ext fun i t => by rw [Knot.Link.mapDiffeo_apply, h0, id]
  have e1 : f.toLink.mapDiffeo (ψ 1) = g.toLink :=
    Knot.Link.ext fun i t => by
      rw [Knot.Link.mapDiffeo_apply, toLink_apply, toLink_apply, h1]
  rw [e0, e1] at key
  exact toLink_isotopicB_iff.1 key

/-- **Isotopy extension.**  An isotopy between two knots in `ℝ³` is the trace of a smooth
family of diffeomorphisms of `ℝ³` that starts at the identity. -/
theorem Isotopic.ambientIsotopic {f g : ParametrizedKnot} (h : f.Isotopic g) :
    f.AmbientIsotopic g := by
  obtain ⟨G, hG, h0, h1⟩ := toLink_isotopicB_iff.2 h
  obtain ⟨ψ, hψ, hψ0, hψ1, -⟩ := Knot.exists_diffeomorph_family_of_curveFamily
    (F := fun u i t => G u i t) (fun i => Knot.Link.contMDiff_prod_iff_contDiff.1 (hG i))
    (fun u i => (G u).periodic i) (fun u i t => (G u).deriv_ne_zero i t)
    (fun u _ _ _ _ h => (G u).injective h) 0 1
  refine ⟨ψ, ⟨hψ.contDiffOn, by rw [hψ0]; rfl⟩, fun z => ?_⟩
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  have e := hψ1 0 t
  rw [h0, h1] at e
  exact e

/-- Two knots in `ℝ³`, given as maps of the circle, are ambient isotopic exactly when they are
isotopic. -/
theorem ambientIsotopic_iff_isotopic {f g : ParametrizedKnot} :
    f.AmbientIsotopic g ↔ f.Isotopic g :=
  ⟨AmbientIsotopic.isotopic, Isotopic.ambientIsotopic⟩

end ParametrizedKnot
