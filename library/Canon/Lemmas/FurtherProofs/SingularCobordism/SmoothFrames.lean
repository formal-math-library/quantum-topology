/-
Frames in which a model connection extends smoothly over the surface and the sheet.
-/
import Canon.Lemmas.InstantonFloer.SheetEquation
import Canon.Lemmas.FurtherProofs.SingularCobordism.CoverFrames
import Canon.Lemmas.FurtherProofs.SingularForms.SmoothChange

/-!
# Smooth frames over an orbifold

A model connection over `ℝ × S³` for a surface and a sheet is a connection on the manifold over the
orbifold of a metric with cone angle `π` along the surface, off a set of codimension two.  The
frames in which it extends smoothly over a point of this set are unique up to smooth functions.

## Main result

* `FurtherProofs.Orbifold.IsStructureOf.hasSmoothChange`: uniqueness.
-/

open scoped Quaternion Topology
open Set Manifold SingularInstanton
open Metric (sphere)
open FurtherProofs.InstantonKnot (HasSmoothChange IsSmoothFrame automorphisms)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace ConeManifold

attribute [local instance] fact_finrank_four

variable {S P : Set (ℝ × ℍ[ℝ])} {G : Gram4} {A : PairPath}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {r s : Cover 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) → automorphisms}
  {y : Cover 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D)}

/-- **Smooth frames are unique** up to smooth functions. -/
theorem IsStructureOf.hasSmoothChange (hD : IsStructureOf D S G) (hP : IsSheet S P)
    (hA : IsSingularModelAlong S P A)
    (hr : IsSmoothFrame (liftedForm D A) (coverComplement D S P) r y)
    (hs : IsSmoothFrame (liftedForm D A) (coverComplement D S P) s y) :
    HasSmoothChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (coverComplement D S P) r s y := by
  have hS := hD.isClosed_preimage
  have hd := hD.dense_coverComplement hP
  have ho := hD.isOpen_coverComplement hP
  have hp : Continuous (toManifold (D := D)) := contMDiff_toManifold.continuous
  have h1 {y} (hr : IsSmoothFrame (liftedForm D A) (coverComplement D S P) r y)
      (hs : IsSmoothFrame (liftedForm D A) (coverComplement D S P) s y)
      (hyS : cylinderPoint (toManifold y) ∉ S) :
      HasSmoothChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (coverComplement D S P) r s y := by
    by_cases hyP : cylinderPoint (toManifold y) ∈ P
    · obtain ⟨V, ζ, hV, hζ⟩ := hP.exists_isSurfaceFunctionOn ⟨hyP, hyS⟩
      obtain ⟨e, f, he, hes, he'⟩ := exists_isDiscChart_of_mem_sheet
        (I := 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))) hA hS hP hp hζ hV hyP hyS
          (isLocalDiffeomorphAt_toManifold (hD.mem_regular_iff.2 hyS))
            (hr.eventually.and hs.eventually)
      exact hr.hasSmoothChange_of_codimension_two hes.1 hes.2 he.mem_source ho hd
        (fun z hz hzD h => hzD ((he' z hz).1.1 h)) hs fun z hz h =>
          (he' z hz).2.1.hasSmoothChange ho (mt (he' z hz).1.2 h) (he' z hz).2.2
    · exact hr.hasSmoothChange ho (not_or_intro hyS hyP) hs
  by_cases hyS : cylinderPoint (toManifold y) ∈ S
  · obtain ⟨w, U, ζ, Q, hU, hζ, -, hw⟩ := hD.exists_isRootAt y
    obtain ⟨e, f, he, hes, he'⟩ := exists_isDiscChart_of_mem_surface hA hP hp (by simp) hζ hU hyS hw
      (hr.eventually.and hs.eventually)
    exact hr.hasSmoothChange_of_codimension_two hes.1 hes.2 he.mem_source ho hd
      (fun z hz hzD h => hzD (.inl ((he' z hz).1.1 h))) hs fun z hz h =>
        h1 (he' z hz).2.1 (he' z hz).2.2 (mt (he' z hz).1.2 h)
  · exact h1 hr hs hyS

end FurtherProofs.Orbifold
