/-
The class of a link drawn with collared ends is the class of its diagram.
-/
import Canon.Lemmas.FurtherTheorems.DiagramSkein.MiddleLevel
import Canon.Lemmas.FurtherTheorems.DiagramSkein.Proofs.PushedEnds

/-!
# Links drawn with collared ends

A linear map from the skein module of framed links of a marked surface to its module of link
diagrams which sends every link drawn by a multicurve to the class of the multicurve sends every
link whose level push is immersed in the surface, with collared rectangles, to the class of its
diagram.  All links with the same ends come from one relative skein module, which the flat framings
of multicurves span.

## Main results

* `MixedLemmas.Skein.map_mk_eq_of_isCollared`: the value of the map on a link with collared ends.
-/

open scoped Manifold ContDiff Topology
open Function Set _root_.Skein _root_.Skein.RelFibred FurtherTheory

noncomputable section

namespace MixedLemmas.Skein

universe u

variable {F : Type u} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {B : Set F} {r k n m : ℕ} {o : Manifold.Orientation (𝓡∂ 2) F}
  {κ : Fin r → OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {φ : ℝ → F → F} {η : F → ℝ}
  {ξ : Fin k → ℝ → F × ℝ} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}

/-- The level push of a relative link. -/
theorem IsForwardFlow.isRelLinkParam_levelPush {ζ : Fin k → ℝ → F × unitInterval}
    (hφ : IsForwardFlow o B φ) (hη : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ η)
    (hξ : IsFramedPoints ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ ξ)
    (hζ : IsFramedPoints ((𝓡∂ 2).prod (𝓡∂ 1)) univ ζ) (h : ∀ e t, (ζ e t).2 = unitInterval.half)
    (hξζ : ∀ e, ∀ t ∈ Icc (-1 : ℝ) 1, levelPush φ η (ξ e t) = ζ e t)
    (hp : IsRelLinkParam ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ ξ c a) :
    IsRelLinkParam ((𝓡∂ 2).prod (𝓡∂ 1)) univ ζ (fun i q => levelPush φ η (c i q))
      fun j q => levelPush φ η (a j q) := by
  obtain ⟨Ψ, ξ', -, -, -, hξ', rfl, hsq⟩ := hφ.exists_levelPush_eq hη hξ h hξζ
  rw [hsq]
  exact RelEmbedding.isRelLinkParam_comp contMDiff_squeeze
    (injective_id.prodMap unitInterval.sigmoid_injective) (preserves_squeeze o) (mapsTo_univ _ _) hζ
    (hp.image_diffeomorph Ψ hξ')

/-- **Links drawn with collared ends.**  Let `f` be a linear map from the skein module of framed
links of a marked surface to its module of link diagrams which sends the class of every link drawn
by a multicurve to the class of the multicurve.  Let the level push of a link `L` have collared
rectangles, be immersed in the surface, and have regular shadows with the diagram `D`.  Then `f`
sends the class of `L` to the class of `D`. -/
theorem map_mk_eq_of_isCollared {R : Type*} [CommRing R] {A : Rˣ}
    {f : MarkedSkeinModule o B R A →ₗ[R] DiagramSkeinModule R A B}
    (hf : ∀ (L : MarkedLink (𝓡∂ 2) B) (D : SurfaceDiagram B), D.IsMulticurve → IsDrawnBy o L D →
      f (MarkedSkeinModule.mk o R A L) = DiagramSkeinModule.mk R A D)
    (hκ : IsEndCharts o B κ) (hφ : IsForwardFlow o B φ) (hη : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ η)
    (hp : IsRelLinkParam ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ ξ c a) {L : MarkedLink (𝓡∂ 2) B}
    (hL : L.1 = bandSet c ∪ arcSet a) (hξ : IsFramedPoints ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) univ ξ)
    (hξκ : ∀ e, IsMarkedEnd B κ (ξ e)) (hξB : ∀ e, (ξ e 0).1 ∈ B)
    {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}
    (hχ : ∀ e, ∀ t ∈ Icc (-1 : ℝ) 1,
      levelPush φ η (ξ e t) = ((χ e).symm (halfPoint 0 t), unitInterval.half))
    (hst : IsStandardEnds (fun x : F => (x, unitInterval.half))
      (fun e t => ((χ e).symm (halfPoint 0 t), unitInterval.half)) χ)
    (hsrc : ∀ e, ∃ x₀, (χ e).source ⊆ (chartAt (EuclideanHalfSpace 2) x₀).source)
    (hor : ∀ e, ∀ x ∈ (χ e).source, o.PreservesAt (-HalfPlaneBand.halfPlaneOrientation) (χ e) x)
    {δ : ℝ} (hcol : IsCollared (fun x : F => (x, unitInterval.half)) χ δ
      fun j q => levelPush φ η (a j q))
    (him : ∀ x σ, window (relPer n m) x ∈ 𝓝 σ → Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2)
      (fun q => push φ (relGerm c a x q)) (σ, 0)))
    (hreg : IsRegularOverOn (o.prod (Manifold.Orientation.icc 0 1)) Prod.fst
      (fun x σ => levelPush φ η (relGerm c a x (σ, 0))) (relPer n m) univ) {D : SurfaceDiagram B}
    (hD : IsShadowDiagramOn (o.prod (Manifold.Orientation.icc 0 1)) Prod.fst
      (fun x σ => levelPush φ η (relGerm c a x (σ, 0))) (relPer n m) D) :
    f (MarkedSkeinModule.mk o R A L) = DiagramSkeinModule.mk R A D := by
  have hB : B ⊆ (𝓡∂ 2).boundary F := hκ.range_eq ▸ range_subset_iff.2 fun i =>
    hκ.isBoundaryPoint i 0
  have hps := (isIBundleWithZeroSection_fst (F := F)).isSectioned
  obtain ⟨j, hj, hj'⟩ := hφ.exists_linearMap_levelPush hη hκ hξ hξκ hξB (fun _ _ => rfl) hχ R A
  have hpush : relGerm (fun i q => levelPush φ η (c i q)) (fun j q => levelPush φ η (a j q)) =
      fun x q => levelPush φ η (relGerm c a x q) := funext₂ fun x q => by
    induction x using Fin.addCases <;> simp
  have key := map_mk_eq_of_isShadowDiagramOn hB hst hsrc hor (g := f ∘ₗ j)
    (fun n m b a D' hp hflat hcore hD' => by
      obtain ⟨L', hL', h⟩ := hj' n m b a D'.carrier hp hflat hcore
      rw [LinearMap.comp_apply, h]
      exact hf L' D' hD' (IsFlatlyDrawnBy.isDrawnBy hL'))
    (hφ.isRelLinkParam_levelPush hη hξ (isFramedPoints_of_isStandardEnds hps hst) (fun _ _ => rfl)
      hχ hp) hcol (D := D) (hpush ▸ him) (hpush ▸ hreg) (hpush ▸ hD)
  rw [bandSet_comp, arcSet_map, ← image_union, ← hL, LinearMap.comp_apply,
    hj L ⟨n, m, c, a, hp, hL⟩] at key
  exact key

end MixedLemmas.Skein
