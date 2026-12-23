/-
The decomposed diagram as the surface with the region doubled.
-/
import Canon.Lemmas.FurtherNotions.SuturedFloer.DecomposedUnique
import Canon.Lemmas.FurtherNotions.SuturedFloer.DoubledDiagram
import Canon.Lemmas.FurtherNotions.SuturedFloer.QuasiPolygon
import Canon.Lemmas.Sutured.Decomposition.PicturePairs

/-!
# The decomposed diagram is the doubled surface

The region `P` of a surface diagram is a polygon with its vertices on the boundary of the surface.
The surface of the decomposed diagram is made from the outside of `P` and two copies of `P`: the
first is glued to the outside along the edges `A`, the second along the edges `B`.

## Main result

* `FurtherNotions.DecomposedDiagram.exists_iff_exists_homeomorph_decomposed`: a surface with a
  projection and curves is the decomposed diagram of `P` exactly if it is this surface, and the
  curves are lifted to the first and to the second copy.
-/

open scoped Manifold ContDiff
open Set Sutured

namespace FurtherNotions.DecomposedDiagram

variable {S S' : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] {ι ι' : Type*} {α β : ι → Set S}
  {α' β' : ι' → Set S'}

/-- **The decomposed diagram is the doubled surface.**  Let `P` be a region with edges `A` and `B`.
A surface with a map `q` to the surface of `P` and with curves is the decomposed diagram of `P`
exactly if two things hold.  The region is a closed subsurface, bounded by the edges, and a compact
polygon without its vertices; the lower curves miss `B` and the upper ones miss `A`.  And the
surface is glued from the outside of `P` and two copies of `P`, the first along `A` and the second
along `B`, its complex structure and `q` come from the projection, and the lower curves are lifted
to the first copy, the upper ones to the second. -/
theorem exists_iff_exists_homeomorph_decomposed (C : SurfaceCut S) {q : S' → S} :
    (∃ Q : DecomposedDiagram α β α' β', Q.region = C.region ∧ Q.edgeA = C.edgeA ∧
      Q.edgeB = C.edgeB ∧ Q.proj = q) ↔
    (IsSubsurface C.region ∧ frontier C.region = C.edgeA ∪ C.edgeB ∧
      IsOpenPolygon C.region C.edgeA C.edgeB ∧ (∀ i, Disjoint (α i) C.edgeB) ∧
      ∀ i, Disjoint (β i) C.edgeA) ∧
    IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω q ∧ ∃ e : S' ≃ₜ C.Decomposed, C.proj ∘ e = q ∧
      (range α' = range fun i => e ⁻¹' (C.liftA '' (Subtype.val ⁻¹' α i))) ∧
      range β' = range fun i => e ⁻¹' (C.liftB '' (Subtype.val ⁻¹' β i)) := by
  constructor
  · rintro ⟨Q, hP, hA, hB, rfl⟩
    have hα : ∀ i, Disjoint (α i) C.edgeB := hB ▸ Q.disjoint_lower
    have hβ : ∀ i, Disjoint (β i) C.edgeA := hA ▸ Q.disjoint_upper
    have hS := hP ▸ Q.isSubsurface
    have hf : frontier C.region = C.edgeA ∪ C.edgeB := hP ▸ hA ▸ hB ▸ Q.frontier_region
    have hc : HasCorners C.region C.edgeA C.edgeB := hP ▸ hA ▸ hB ▸ Q.hasCorners
    obtain ⟨e, he, hα', hβ'⟩ := (exists_iff_exists_diffeomorph (.ofCut C hS hf hc hα hβ
      (.refl C.Decomposed) C.isLocalDiffeomorph_proj rfl rfl)).1 ⟨Q, hP, hA, hB, rfl⟩
    have h (U : Set C.Decomposed) : e '' U = e.symm ⁻¹' U := e.toEquiv.image_eq_preimage_symm U
    refine ⟨⟨hS, hf, hc.isOpenPolygon hS hf, hα, hβ⟩, Q.isLocalDiffeomorph, e.symm.toHomeomorph,
      funext fun x => (congrFun he (e.symm x)).symm.trans
        (congrArg Q.proj (e.apply_symm_apply x)), ?_, ?_⟩
    · rw [hα', ← range_comp]
      exact congrArg range (funext fun i => h _)
    · rw [hβ', ← range_comp]
      exact congrArg range (funext fun i => h _)
  · rintro ⟨⟨hP, hf, hc, hα, hβ⟩, hq, e, rfl, hα', hβ'⟩
    exact ⟨.ofCut C hP hf (hc.hasCorners hP.1) hα hβ e hq hα' hβ', rfl, rfl, rfl, rfl⟩

end FurtherNotions.DecomposedDiagram
