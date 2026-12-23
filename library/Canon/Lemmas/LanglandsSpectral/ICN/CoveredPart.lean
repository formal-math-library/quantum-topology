import Canon.Lemmas.LanglandsSpectral.ICN.CoveredLocus
import Canon.Lemmas.LanglandsSpectral.ICN.PartMaps

/-!
# The part of a prestack over the covered part of another

For a map `r : D ⟶ W` of prestacks and a family `u` of points of `W`, the points of `D` over the
part of `W` covered by `u` form a prestack, natural in maps over `W`, which is a derived stack when
`D` is one.

## Main definitions

* `LanglandsSpectral.coveredPart r u`: the part, with `coveredPartι`, `coveredPartLift` and
  `coveredPartMap`.
-/

universe u

open CategoryTheory Simplicial Opposite DerivedGeometry InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {D D' W : Prestack k} (r : D.obj ⟶ W.obj)
  {ι : Type (u + 1)} (u : ι → W.points _⦋0⦌)

/-- The points of `D` over the covered part of `W`. -/
def coveredPoints : Set (D.points _⦋0⦌) :=
  r.left.app _ ⁻¹' coveredLocus (animatedAlgebras.piZero k) W.proj u

/-- They contain the targets of edges out of them. -/
theorem coveredPoints_forward (x y : D.points _⦋0⦌) (e : SSet.Edge x y)
    (hx : x ∈ coveredPoints r u) : y ∈ coveredPoints r u :=
  coveredLocus_forward W.property (e.map r.left) hx

/-- **The part of `D` over the covered part of `W`.** -/
def coveredPart : Prestack k :=
  ⟨fullPart D.obj (coveredPoints r u), leftFibrations_fullPart D.property
    (coveredPoints_forward r u)⟩

/-- Its inclusion. -/
abbrev coveredPartι : (coveredPart r u).obj ⟶ D.obj :=
  fullPartι D.obj (coveredPoints r u)

instance : Mono (coveredPartι r u) :=
  (Over.forget _).mono_of_mono_map
    (inferInstanceAs (Mono (InfinityCat.fullSubcomplex D.points (coveredPoints r u)).ι))

/-- It is a derived stack with `D`. -/
theorem isDerivedStack_coveredPart (hD : IsDerivedStack D.obj) :
    IsDerivedStack (coveredPart r u).obj := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations W.property
  have h := (isCoverDetected_coveredLocus (π := animatedAlgebras.piZero k) (q := W.proj)
    (u := u)).preimage r.left
  rw [Over.w r] at h
  exact isDerivedStack_of_isCoverDetected hD (coveredPoints_forward r u) h

variable {r u}

/-- A map with values over the covered part factors through it. -/
abbrev coveredPartLift {T : Over (animatedAlgebras k : SSet.{u + 1})} (a : T ⟶ D.obj)
    (ha : ∀ t, a.left.app (op ⦋0⦌) t ∈ coveredPoints r u) : T ⟶ (coveredPart r u).obj :=
  fullPartLift a ha

/-- The factorisation is the map. -/
theorem coveredPartLift_ι {T : Over (animatedAlgebras k : SSet.{u + 1})} (a : T ⟶ D.obj)
    (ha : ∀ t, a.left.app (op ⦋0⦌) t ∈ coveredPoints r u) :
    coveredPartLift a ha ≫ coveredPartι r u = a :=
  fullPartLift_ι a ha

/-- A point is over the covered part when its image in `W` is covered. -/
theorem mem_coveredPoints_of_comp_eq {T : Over (animatedAlgebras k : SSet.{u + 1})}
    {a : T ⟶ D.obj} {b : T ⟶ W.obj} (h : a ≫ r = b) (t : T.left _⦋0⦌)
    (ht : b.left.app (op ⦋0⦌) t ∈ coveredLocus (animatedAlgebras.piZero k) W.proj u) :
    a.left.app (op ⦋0⦌) t ∈ coveredPoints r u := by
  subst h
  exact ht

variable {r' : D'.obj ⟶ W.obj}

/-- A map over `W` restricts to the parts over the covered part. -/
abbrev coveredPartMap (a : D.obj ⟶ D'.obj) (h : a ≫ r' = r) :
    (coveredPart r u).obj ⟶ (coveredPart r' u).obj :=
  fullPartMap a fun x hx => by
    subst h
    exact hx

/-- The restriction is the map. -/
theorem coveredPartMap_ι (a : D.obj ⟶ D'.obj) (h : a ≫ r' = r) :
    coveredPartMap (u := u) a h ≫ coveredPartι r' u = coveredPartι r u ≫ a :=
  fullPartMap_ι a _

end LanglandsSpectral

end
