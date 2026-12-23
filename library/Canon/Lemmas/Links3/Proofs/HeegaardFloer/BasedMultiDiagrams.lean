import Canon.Lemmas.FloerApplications.Based.Isotopy.HatGroups
import Canon.Lemmas.FloerApplications.Based.TRI.RestrictedPoints

/-!
# Based multi-diagrams and systems of orientations

Some proofs use multi-diagrams in which the number of circles of a family is not fixed by the genus
and the number of basepoints.  The official multi-diagrams are those in which it is, and on them
the generators, the multi-periodic domains, admissibility and the classes of triangles are the
official ones.  The systems of orientations of a based diagram are the official coherent systems
for the paths of nearly symmetric structures of its data.

## Main results

* `Published3.Links.BasedDiagrams.exists_toBased_eq_iff`: which based multi-diagrams are official.
* `Published3.Links.BasedDiagrams.isAdmissible_toBased_iff`,
  `Published3.Links.BasedDiagrams.generator_toBased`,
  `Published3.Links.BasedDiagrams.mem_multiPeriodicDomains_toBased`,
  `Published3.Links.BasedDiagrams.triClass_eq`: their notions agree.
* `Published3.Links.BasedDiagrams.systems_eq`: the systems of orientations.
-/

open Set HeegaardFloer FarFloer.Based

namespace Published3.Links.BasedDiagrams

variable {n : ℕ}

/-- An official multi-diagram as a based multi-diagram: the relation between the number of circles,
the genus and the number of basepoints is forgotten. -/
abbrev toBased (D : FloerAnalysis.MultiDiagram n) : FarFloer.Based.MultiDiagram n where
  two_le := D.two_le
  genus := D.genus
  k := D.k
  d := D.d
  d_pos := D.d_pos
  Surface := D.Surface
  isOfType := D.isOfType
  curve := D.curve
  w := D.w
  curve_isSmoothEmbedding := D.curve_isSmoothEmbedding
  curve_disjoint := D.curve_disjoint
  transverse := D.transverse
  no_triple_point := D.no_triple_point
  w_injective := D.w_injective
  w_notMem := D.w_notMem
  component := D.component

/-- The official multi-diagrams are the based ones in which the number of circles of a family is
the genus plus the number of basepoints less one. -/
theorem exists_toBased_eq_iff (E : FarFloer.Based.MultiDiagram n) :
    (∃ D, toBased D = E) ↔ E.d + 1 = E.genus + E.k := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨D, rfl⟩
    exact D.d_add_one
  · obtain ⟨two_le, genus, k, d, d_pos, S, isOfType, curve, w, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := E
    exact ⟨⟨two_le, genus, k, d, h, d_pos, S, isOfType, curve, w, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, rfl⟩

variable (D : FloerAnalysis.MultiDiagram n)

/-- An official multi-diagram is admissible as a based one exactly when it is admissible. -/
theorem isAdmissible_toBased_iff : (toBased D).IsAdmissible ↔ D.IsAdmissible :=
  Iff.rfl

/-- The generators of two families of an official multi-diagram are the official ones. -/
theorem generator_toBased (i j : Fin n) : (toBased D).Generator i j = D.Generator i j :=
  rfl

/-- The multi-periodic domains of an official multi-diagram are the official ones. -/
theorem mem_multiPeriodicDomains_toBased (φ : D.Surface → ℤ) :
    φ ∈ (toBased D).multiPeriodicDomains ↔ D.IsMultiPeriodicDomain φ :=
  Iff.rfl

/-- The classes of triangles between generators of a based multi-diagram are the official classes of
Whitney triangles for the tori of the three families. -/
theorem triClass_eq (E : FarFloer.Based.MultiDiagram n) {i j l : Fin n} (x : E.Generator i j)
    (y : E.Generator j l) (v : E.Generator i l) :
    E.TriClass x y v = FloerAnalysis.TriangleClass (torus (range ∘ E.curve i))
      (torus (range ∘ E.curve j)) (torus (range ∘ E.curve l)) x.1 y.1 v.1 :=
  rfl

/-- The systems of orientations of a based diagram are the official coherent systems for its two
tori and the paths of structures that are nearly symmetric for its data. -/
theorem systems_eq {D : BasedDiagram} (A : AnalyticData D) :
    Systems A = CoherentOrientation
      {J | IsNearlySymmetricPathFor SymmetricProductSpace.mk A.nearDiagonal A.metric J}
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) :=
  rfl

end Published3.Links.BasedDiagrams
