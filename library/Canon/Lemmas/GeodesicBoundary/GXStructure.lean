/-
Hyperbolic structures with totally geodesic boundary as geometric structures.
-/
import Canon.Hyperbolic.GeodesicBoundary.Atlas
import Canon.Lemmas.GeodesicBoundary.Atlas

/-!
# Half-space charts and geometric structures

A hyperbolic structure with totally geodesic boundary is a `(G, X)`-structure, where `X` is
hyperbolic 3-space `H³` and `G` its isometry group, whose charts map onto relatively open subsets of
closed half-spaces.

* `ComparisonTheorems.GeodesicBoundary.Atlas.toGXStructure`,
  `ComparisonTheorems.GeodesicBoundary.Atlas.ofGXStructure`: the passage from one form to the other.
* `ComparisonTheorems.GeodesicBoundary.Atlas.isDevelopingMap_toGXStructure`,
  `ComparisonTheorems.GeodesicBoundary.Atlas.isDevelopment_ofGXStructure`: the developments agree.
-/

open Set Filter Topology Hyperbolic

namespace ComparisonTheorems.GeodesicBoundary.Atlas

variable {M E : Type*} [TopologicalSpace M] [TopologicalSpace E]

/-- A half-space chart as a homeomorphism between subsets. -/
def chart (S : Atlas M) {φ : PartialEquiv M H3} (hφ : φ ∈ S.atlas) : PartialHomeomorph M H3 :=
  ⟨φ, S.continuousOn φ hφ, S.continuousOn_symm φ hφ⟩

/-- The geometric structure given by half-space charts. -/
def toGXStructure (S : Atlas M) : GXStructure (H3 ≃ᵢ H3) H3 M where
  atlas := {φ | φ.toPartialEquiv ∈ S.atlas}
  isOpen_source φ := S.isOpen_source φ.toPartialEquiv
  target_subset_closure_interior φ hφ := by
    obtain ⟨_, ⟨g, rfl⟩, U, hU, h⟩ := S.exists_halfSpace _ hφ
    exact h ▸ inter_image_side_subset_closure_interior hU g
  exists_mem_source x :=
    let ⟨φ, hφ, hx⟩ := S.exists_mem_source x
    ⟨S.chart hφ, hφ, hx⟩
  transition φ hφ ψ := S.transition φ.toPartialEquiv hφ ψ.toPartialEquiv

/-- A geometric structure whose charts map onto relatively open subsets of closed half-spaces. -/
def ofGXStructure (A : GXStructure (H3 ≃ᵢ H3) H3 M) (h : ∀ φ ∈ A.atlas,
    ∃ P, IsClosedHalfSpace P ∧ ∃ U, IsOpen U ∧ φ.target = U ∩ P) : Atlas M where
  atlas := PartialHomeomorph.toPartialEquiv '' A.atlas
  isOpen_source := forall_mem_image.2 A.isOpen_source
  continuousOn := forall_mem_image.2 fun φ _ => φ.continuousOn
  continuousOn_symm := forall_mem_image.2 fun φ _ => φ.continuousOn_symm
  exists_halfSpace := forall_mem_image.2 h
  exists_mem_source x := exists_mem_image.2 (A.exists_mem_source x)
  transition := forall_mem_image.2 fun φ hφ => forall_mem_image.2 (A.transition φ hφ)

/-- The charts of the geometric structure are the half-space charts. -/
theorem forall_mem_toGXStructure {S : Atlas M} {P : PartialEquiv M H3 → Prop} :
    (∀ φ ∈ S.toGXStructure.atlas, P φ.toPartialEquiv) ↔ ∀ φ ∈ S.atlas, P φ :=
  ⟨fun h _ hφ => h (S.chart hφ) hφ, fun h φ => h φ.toPartialEquiv⟩

/-- The developments of the geometric structure are those of the half-space charts. -/
theorem isDevelopingMap_toGXStructure {S : Atlas M} {p : C(E, M)} {dev : E → H3} :
    S.toGXStructure.IsDevelopingMap p dev ↔ S.IsDevelopment p dev :=
  forall_congr' fun e => forall_mem_toGXStructure (P := fun φ => p e ∈ φ.source →
    ∃ g : H3 ≃ᵢ H3, ∀ᶠ e' in 𝓝 e, dev e' = g (φ (p e')))

/-- The developments of half-space charts are those of the geometric structure. -/
theorem isDevelopment_ofGXStructure {A : GXStructure (H3 ≃ᵢ H3) H3 M} {h} {p : C(E, M)}
    {dev : E → H3} : (ofGXStructure A h).IsDevelopment p dev ↔ A.IsDevelopingMap p dev :=
  forall_congr' fun _ => forall_mem_image

end ComparisonTheorems.GeodesicBoundary.Atlas
