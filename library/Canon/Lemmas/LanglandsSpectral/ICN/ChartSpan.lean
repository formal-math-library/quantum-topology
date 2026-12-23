import Canon.Lemmas.LanglandsSpectral.ICN.PoleDiagram

/-!
# The diagram of a field on an affine chart

An affine chart with a field gives three classical points of the de Rham prestack, the chart twice
and its dual numbers under both by `a ↦ a` and `a ↦ a + D a ε`.  Maps out of this diagram are
bundles on the chart with a connection along the field; each chart of a diagram of connections
with poles carries one.

## Main definitions

* `LanglandsSpectral.IsSpanVertex`: the three vertices.
* `LanglandsSpectral.spanDiagram j D`: the diagram.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry TrivSqZeroExt

noncomputable section

namespace LanglandsSpectral

open PoleChart (chartPoint chartPointHom)

/-- The vertices of the diagram of a field: a chart, its copy and the dual numbers. -/
abbrev IsSpanVertex : ObjectProperty PoleVertex.{u} := fun v =>
  v = .chart₁ ∨ v = .chart₁' ∨ v = .dual₁

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {A : Type u} [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
  (j : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X) (D : Derivation k A A)

/-- The point at a vertex: the dual numbers at `dual₁`, the chart elsewhere. -/
def spanPoint : PoleVertex.{u} → ReductionPoint X
  | .dual₁ => chartPoint j (DualNumber A) (inlAlgHom k _ _)
  | _ => chartPoint j A (AlgHom.id k _)

/-- The map of points at an arrow between two of the three vertices. -/
def spanPointMap : ∀ {v w : PoleVertex.{u}}, IsSpanVertex v → IsSpanVertex w → (v ⟶ w) →
    (spanPoint j v ⟶ spanPoint j w)
  | _, _, _, _, .id_chart₁ => 𝟙 _
  | _, _, _, _, .id_chart₁' => 𝟙 _
  | _, _, _, _, .id_dual₁ => 𝟙 _
  | _, _, _, _, .chart₁_dual₁ => chartPointHom (inlAlgHom k _ _) (AlgHom.id k _) (fun _ => rfl)
      (by simp [algHomEquivSpec_id])
  | _, _, _, _, .chart₁'_dual₁ => chartPointHom (derivationHom D) (AlgHom.id k _)
      (mk_nilradical_derivationHom _) (by simp [algHomEquivSpec_id])
  | _, _, hv, _, .id_chart₀ | _, _, hv, _, .id_chart₀' | _, _, hv, _, .id_overlap
  | _, _, hv, _, .id_overlap' | _, _, hv, _, .id_dual₀ | _, _, hv, _, .id_dual
  | _, _, hv, _, .id_polar | _, _, hv, _, .chart₀_overlap | _, _, hv, _, .chart₀_dual₀
  | _, _, hv, _, .chart₀_dual | _, _, hv, _, .chart₀_polar | _, _, hv, _, .chart₀'_overlap'
  | _, _, hv, _, .chart₀'_dual₀ | _, _, hv, _, .chart₀'_dual | _, _, hv, _, .chart₀'_polar
  | _, _, hv, _, .overlap_dual | _, _, hv, _, .overlap'_dual | _, _, hv, _, .dual₀_dual
  | _, _, hv, _, .dual₀_polar => absurd hv (by simp [IsSpanVertex])
  | _, _, _, hw, .chart₁_overlap | _, _, _, hw, .chart₁_dual | _, _, _, hw, .chart₁'_overlap'
  | _, _, _, hw, .chart₁'_dual | _, _, _, hw, .dual₁_dual => absurd hw (by simp [IsSpanVertex])

/-- **The diagram of the field `D` on the chart `j`.** -/
def spanDiagram : IsSpanVertex.{u}.FullSubcategory ⥤ ReductionPoint X where
  obj v := spanPoint j v.obj
  map {v w} f := spanPointMap j D v.property w.property f.hom
  map_id := by
    rintro ⟨v, rfl | rfl | rfl⟩ <;> rfl
  map_comp {v w z} f g := by
    obtain ⟨v, hv⟩ := v
    obtain ⟨w, hw⟩ := w
    obtain ⟨z, hz⟩ := z
    obtain ⟨f⟩ := f
    obtain ⟨g⟩ := g
    change PoleArrow v w at f
    change PoleArrow w z at g
    rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
      rcases hz with rfl | rfl | rfl <;> cases f <;> cases g <;>
      exact (Category.id_comp _).symm

end LanglandsSpectral

end
