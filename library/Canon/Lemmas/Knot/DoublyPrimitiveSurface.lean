/-
Doubly primitive knots are the knots on a genus two Heegaard surface that are primitive on both
sides.
-/
import Canon.Lemmas.Knot.DoublyPrimitiveMap
import Canon.Lemmas.Knot.SmoothIsotopyExtension

/-!
# Doubly primitive knots on a Heegaard surface

`Knot.IsDoublyPrimitive K` asks for a knot on a Heegaard surface of genus two which is isotopic to
`K`, up to reversal, and primitive in both handlebodies.  An isotopy of knots of the 3-sphere is
the restriction of an isotopy of the sphere, and the reversed curve is primitive with the curve.
So the surface may be moved in place of the knot: a doubly primitive knot itself lies on a
Heegaard surface of genus two and is primitive in both handlebodies.

## Main results

* `IsFreeGroup.IsPrimitiveElement.inv`: the inverse of a primitive element is primitive.
* `Manifold3.IsPrimitiveCurve.reverse`: the reverse of a primitive curve is a primitive curve.
* `Knot.isDoublyPrimitive_iff_exists_heegaardSplitting`: a knot is doubly primitive if and only if
  it is a primitive curve of both handlebodies of a Heegaard splitting of genus two.
-/

open Metric
open scoped Manifold ContDiff unitInterval

noncomputable section

universe u

namespace IsFreeGroup

/-- The inverse of a primitive element is primitive. -/
theorem IsPrimitiveElement.inv {G : Type u} [Group G] {g : G} (h : IsPrimitiveElement g) :
    IsPrimitiveElement g⁻¹ := by
  classical
  obtain ⟨ι, b, i, rfl⟩ := h
  let f : FreeGroup ι →* FreeGroup ι :=
    FreeGroup.lift fun j => if j = i then (FreeGroup.of j)⁻¹ else FreeGroup.of j
  have hf : f.comp f = MonoidHom.id _ := FreeGroup.ext_hom _ _ fun j => by
    by_cases hj : j = i <;> simp [f, hj]
  refine ⟨ι, (FreeGroupBasis.ofFreeGroup ι).map
    ((MonoidHom.toMulEquiv f f hf hf).trans b.repr.symm), i, ?_⟩
  change b.repr.symm (f (FreeGroup.of i)) = (b i)⁻¹
  rw [FreeGroup.lift_apply_of, if_pos rfl, map_inv]
  rfl

end IsFreeGroup

namespace Manifold3

/-- A loop that runs through a loop of primitive class backwards has primitive class. -/
theorem isPrimitiveElement_of_symm {X : Type u} [TopologicalSpace X] {x y : X} (e : x = y)
    {p : Path x x} {q : Path y y} (hpq : ∀ s, q s = p (unitInterval.symm s))
    (hp : IsFreeGroup.IsPrimitiveElement
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))) :
    IsFreeGroup.IsPrimitiveElement
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) := by
  subst e
  obtain rfl : q = p.symm := Path.ext (funext hpq)
  exact hp.inv

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The reverse of a primitive curve is a primitive curve. -/
theorem IsPrimitiveCurve.reverse {H : Set M} {k : Knot.Link (𝓡 3) M 1}
    (h : IsPrimitiveCurve H k) : IsPrimitiveCurve H k.reverse := by
  obtain ⟨hk, h⟩ := h
  refine ⟨fun t => by rw [Knot.Link.reverse_apply]; exact hk _,
    isPrimitiveElement_of_symm (Subtype.ext ?_) (fun s => Subtype.ext ?_) h⟩
  · simp
  · change k.reverse 0 (2 * Real.pi * s) = k 0 (2 * Real.pi * (1 - s))
    rw [Knot.Link.reverse_apply, ← k.periodic 0]
    ring_nf

end Manifold3

namespace Knot

/-- A knot of the 3-sphere is doubly primitive if and only if it lies on the surface of a Heegaard
splitting of genus two and is a primitive curve of both handlebodies. -/
theorem isDoublyPrimitive_iff_exists_heegaardSplitting
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    IsDoublyPrimitive K ↔ ∃ H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      Manifold3.IsSmoothHeegaardSplitting 2 H₁ H₂ ∧ Manifold3.IsPrimitiveCurve H₁ K ∧
        Manifold3.IsPrimitiveCurve H₂ K := by
  refine ⟨fun ⟨H₁, H₂, k, hH, hKk, h₁, h₂⟩ => ?_,
    fun ⟨H₁, H₂, hH, h₁, h₂⟩ => ⟨H₁, H₂, K, hH, .refl K, h₁, h₂⟩⟩
  have key : ∀ k' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      k'.IsotopicB K → Manifold3.IsPrimitiveCurve H₁ k' → Manifold3.IsPrimitiveCurve H₂ k' →
      ∃ H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        Manifold3.IsSmoothHeegaardSplitting 2 H₁ H₂ ∧ Manifold3.IsPrimitiveCurve H₁ K ∧
          Manifold3.IsPrimitiveCurve H₂ K := fun k' hk h₁ h₂ => by
    obtain ⟨Φ, rfl⟩ := hk.exists_mapDiffeo_sphere
    exact ⟨Φ '' H₁, Φ '' H₂, hH.image Φ, h₁.mapDiffeo Φ, h₂.mapDiffeo Φ⟩
  rcases Link.unorientedEquivalent_iff.1 hKk.symm with h | h
  · exact key k h h₁ h₂
  · exact key k.reverse h h₁.reverse h₂.reverse

end Knot

end
