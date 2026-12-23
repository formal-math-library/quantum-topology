/-
The reduced cohomology of a Khovanov spectrum is Khovanov homology, from the connecting
homomorphisms of the edges of the cube.
-/
import Canon.Lemmas.Burnside.RealizationCellular
import Canon.Lemmas.Burnside.RealizationEdgeConnecting
import Canon.Lemmas.Burnside.RealizationVanishing
import Canon.Lemmas.Khovanov.CubeCommutes
import Canon.Lemmas.Khovanov.SpectrumCohomology

/-!
# The reduced cohomology of a Khovanov spectrum, from the parts over the vertices

A Khovanov spectrum of an oriented diagram is a formal desuspension of the realisation of a
spatial refinement `R` of a Khovanov functor `F` on the cube of the crossings.  The realisation
is filtered by the number of coordinates `1` of the vertices, and the part over one vertex has
cohomology in one degree only.  So the cohomology of the realisation is the cohomology of the
cellular complex of the filtration, and this complex is the complex of the cochains of `F` as
soon as the cohomology of the parts over the vertices is identified with the functions on the
sets of `F` in such a way that the connecting homomorphisms of the edges become the signed
pull-backs along the correspondences of `F`.  The cochains of a Khovanov functor compute
Khovanov homology.

## Main results

* `KhovanovB.IsSpectrum.nonempty_reducedCohomology_linearEquiv_homology_of_vertexEquiv`: the
  reduced cohomology of a Khovanov spectrum is Khovanov homology, if the parts over the
  vertices of every spatial refinement on the cube of the diagram have such identifications.
* `KhovanovB.IsSpectrum.nonempty_reducedCohomology_linearEquiv_homology`: the reduced
  cohomology of a Khovanov spectrum is Khovanov homology.
-/

namespace KhovanovB

universe u

open CategoryTheory Burnside

/-- **The reduced cohomology of a Khovanov spectrum is Khovanov homology**, from the parts over
the vertices.  Let `X` be a Khovanov spectrum of the oriented diagram `(D, o)` in the quantum
grading `j`.  Suppose that every spatial refinement `R`, of a dimension `k`, of a diagram `F` in
the Burnside category on the cube of the crossings of `D` has signs `sg` of the edges of the
cube that square to one and anticommute around the faces, and isomorphisms `τ` from the
cohomology with coefficients in the commutative ring `S`, in the degree `k` plus the weight, of
the parts of the realisation over the vertices to the functions with values in `S` on the sets
of `F`, under which the connecting
homomorphism of every edge is the sign of the edge times the pull-back along its
correspondence.  Then the reduced cohomology of `X` with coefficients in `S` in every degree
`i` is isomorphic to the Khovanov homology of `(D, o)` over `S` in the bidegree `(i, j)`. -/
theorem IsSpectrum.nonempty_reducedCohomology_linearEquiv_homology_of_vertexEquiv
    (S : Type u) [CommRing S] {D : Diagram.PD} {o : D.Orientation} {j : ℤ}
    {X : Topology.FormalSuspension.{0}}
    (hX : IsSpectrum D o {j} X)
    (hedge : ∀ {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube D.numCrossings))
        FiniteSet.{0}} {k : ℕ} (R : SpatialRefinement F k),
      ∃ (sg : (Fin D.numCrossings → Bool) → Fin D.numCrossings → ℤ)
        (τ : ∀ (m : ℕ) (v : Cube D.numCrossings), v.weight = m →
          (CubePlus.restrictCohomology S S R.diagram {v} (Cube.isConvex_singleton v) (k + m)
            ≃ₗ[S] ((F.obj ⟨v⟩).carrier → S))),
        (∀ s c, sg s c * sg s c = 1) ∧
        (∀ s c c', c ≠ c' → s c = false → s c' = false →
          sg s c * sg (Function.update s c true) c' =
            -(sg s c' * sg (Function.update s c' true) c)) ∧
        ∀ (m : ℕ) (w : Cube D.numCrossings) (hw : w.weight = m + 1) (c : Fin D.numCrossings)
          (hc : w.vertex c = true)
          (z : CubePlus.restrictCohomology S S R.diagram
            {(⟨Function.update w.vertex c false⟩ : Cube D.numCrossings)}
            (Cube.isConvex_singleton _) (k + m)),
          τ (m + 1) w hw (CubePlus.vertexConnecting S S R.hasCofibreSequences_diagram
              ⟨Function.update w.vertex c false⟩ w (k + m) z) =
            sg (Function.update w.vertex c false) c •
              (F.map (CubeCochain.edge w c)).pullback S S
                (τ m ⟨Function.update w.vertex c false⟩
                  (CubeCochain.weight_update_false hw hc) z))
    (i : ℤ) : Nonempty (X.reducedCohomology S S i ≃ₗ[S] homology S D o i j) := by
  obtain ⟨F, hF, k, R, rfl⟩ := hX
  obtain ⟨sg, τ, h1, hanti, hτ⟩ := hedge R
  obtain ⟨hlow, hcoh⟩ := R.cohomology_realization_of_vertexEquiv S S sg τ hτ
    (R.subsingleton_restrictCohomology_singleton S S)
  exact nonempty_reducedCohomology_linearEquiv_homology_of_cochain S hF R sg h1 hanti hlow hcoh i

/-- **The reduced cohomology of a Khovanov spectrum is Khovanov homology.**  Let `X` be a
Khovanov spectrum of the oriented diagram `(D, o)` in the quantum grading `j`.  The reduced
cohomology of `X` with coefficients in a commutative ring `S` in every degree `i` is isomorphic
to the Khovanov homology of `(D, o)` over `S` in the bidegree `(i, j)`.  The identifications of the
cohomology of the parts over the vertices are those of
`Burnside.SpatialRefinement.exists_vertexEquiv`, for the signs of the edges of the cube of the
Khovanov complex. -/
theorem IsSpectrum.nonempty_reducedCohomology_linearEquiv_homology
    (S : Type u) [CommRing S] {D : Diagram.PD} {o : D.Orientation} {j : ℤ}
    {X : Topology.FormalSuspension.{0}}
    (hX : IsSpectrum D o {j} X) (i : ℤ) :
    Nonempty (X.reducedCohomology S S i ≃ₗ[S] homology S D o i j) := by
  have h1 : ∀ (s : Fin D.numCrossings → Bool) (c : Fin D.numCrossings),
      CubeCommutes.edgeSign s c * CubeCommutes.edgeSign s c = 1 := fun s c => by
    unfold CubeCommutes.edgeSign
    rw [← mul_pow]
    simp
  refine hX.nonempty_reducedCohomology_linearEquiv_homology_of_vertexEquiv S (fun R => ?_) i
  obtain ⟨τ, hτ⟩ := R.exists_vertexEquiv S S CubeCommutes.edgeSign h1
    fun s c c' hcc hc hc' => CubeCommutes.edgeSign_antisymm s hcc hc hc'
  exact ⟨_, τ, h1, fun s c c' hcc hc hc' => CubeCommutes.edgeSign_antisymm s hcc hc hc', hτ⟩

end KhovanovB
