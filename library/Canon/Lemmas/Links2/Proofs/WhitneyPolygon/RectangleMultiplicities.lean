/-
The functions of the multiplicities of a class of rectangles are its domains.
-/
import Canon.Lemmas.FloerAnalysis.HS.RectangleDifference
import Canon.Lemmas.Links2.Proofs.WhitneyPolygon.Index
import Canon.Lemmas.Links2.Proofs.WhitneyPolygon.RectangleWinding
import Canon.Published2.WhitneyPolygon.ClassDomain

/-!
# The multiplicities of a class of rectangles

The proofs give the multiplicities of a class of rectangles by a function on the surface whose value
at each point off the four families of curves is the winding of the class there.  As the winding is
the only official multiplicity at such a point, these functions are the official domains of the
class.

## Main results

* `Published2.Links.WhitneyPolygon.isPolygonMultiplicity_torusRectangleClassEquiv`: the class has
  the same multiplicities whether its tori are listed one by one or as a family.
* `Published2.Links.WhitneyPolygon.isRectangleMultiplicities_iff`: the two notions agree.
-/

open FloerAnalysis HeegaardFloer Set

namespace Published2.Links.WhitneyPolygon

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c e : Fin d → Circle → S} {x y z v : SymmetricProductSpace S d}

omit [RiemannSurface S] [Nonempty S] in
/-- The official multiplicities of a class of rectangles do not depend on whether its four tori are
listed one by one or given by the family of the four families of curves. -/
theorem isPolygonMultiplicity_torusRectangleClassEquiv {p : S} {n : ℤ}
    (R : RectangleClass (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) (torus fun k => range (e k)) x y z v) :
    IsPolygonMultiplicity p (torusRectangleClassEquiv a b c e x y z v R) n ↔
      IsPolygonMultiplicity p (rectangleClassEquiv _ _ _ _ x y z v R) n := by
  constructor
  · rintro ⟨u, h, hR, hu⟩
    obtain rfl := (torusRectangleClassEquiv a b c e x y z v).symm_apply_eq.2 hR
    exact ⟨u, (boundaryIn_rectangleBoundary_iff _ _ _ u).1 ((boundaryIn_torus_iff _ _ _ u).2 h),
      rfl, hu⟩
  · rintro ⟨u, h, hR, hu⟩
    obtain rfl := (rectangleClassEquiv _ _ _ _ x y z v).symm_apply_eq.2 hR
    exact ⟨u, (boundaryIn_torus_iff _ _ _ u).1 ((boundaryIn_rectangleBoundary_iff _ _ _ u).2 h),
      rfl, hu⟩

/-- **The multiplicities of a class of rectangles** of the proofs are the official domain of the
class as a class of Whitney polygons with four sides, for all families of closed curves, classes and
functions. -/
theorem isRectangleMultiplicities_iff
    {R : RectangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
      (torus (range ∘ e)) x y z v} {f : S → ℤ} :
    HS.IsRectangleMultiplicities a b c e R f ↔
      IsPolygonClassDomain (fun j k => range ((![a, b, c, e] : Fin 4 → Fin d → Circle → S) j k))
        (torusRectangleClassEquiv a b c e x y z v R) f := by
  have hoff : ∀ p, (p ∉ ⋃ j, ⋃ k, range ((![a, b, c, e] : Fin 4 → Fin d → Circle → S) j k)) ↔
      (∀ k, p ∉ range (a k)) ∧ (∀ k, p ∉ range (b k)) ∧ (∀ k, p ∉ range (c k)) ∧
        ∀ k, p ∉ range (e k) := fun p => by
    simp only [mem_iUnion, not_exists, Fin.forall_fin_succ]
    simp
  have hw : ∀ {p}, (∀ k, p ∉ range (a k)) → (∀ k, p ∉ range (b k)) → (∀ k, p ∉ range (c k)) →
      (∀ k, p ∉ range (e k)) → ∀ n, HasRectangleWinding p R n ↔
        IsPolygonMultiplicity p (torusRectangleClassEquiv a b c e x y z v R) n :=
    fun ha hb hc he n => (hasRectangleWinding_iff_isPolygonMultiplicity ha hb hc he R n).trans
      (isPolygonMultiplicity_torusRectangleClassEquiv R).symm
  constructor
  · intro h p hp n
    obtain ⟨ha, hb, hc, he⟩ := (hoff p).1 hp
    rw [← hw ha hb hc he]
    exact ⟨fun hn => (existsUnique_hasRectangleWinding ha hb hc he R).unique hn (h p ha hb hc he),
      fun hn => hn ▸ h p ha hb hc he⟩
  · exact fun h p ha hb hc he => (hw ha hb hc he _).2 ((h p ((hoff p).2 ⟨ha, hb, hc, he⟩) _).2 rfl)

end Published2.Links.WhitneyPolygon
