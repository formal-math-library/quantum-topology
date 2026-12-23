/-
Tuples joined by a triangle through the top corners of a slide have one class.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.SlideTurns
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.TriangleGeneratorClass

/-!
# The class along the triangles of a slide

A slide model has the cores, the slid family and their top corners.  Let a third family cross both
off their common points and let a Whitney triangle join a tuple of the cores, the top corners and
a tuple of the slid family.  If the first tuple has a class of nowhere vanishing fields in the
manifold, then so has the second, the same one: the windings of the triangle jump across the three
families by its edges, and the turns of lifts pass from the cores to the slid family
(Ozsváth and Szabó, Holomorphic disks, §9.1).

## Main results

* `FloerAnalysis.HS.SlideBase.exists_isGeneratorSpinClass_of_triangle`
-/

open scoped Manifold ContDiff Topology
open Set Filter Function PoleDegree EulerVect FloerAnalysis.Isotopy FloerAnalysis.SpinClass
  HeegaardFloer HeegaardFloer.IsGeneratorSpinClass

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.HS.SlideBase

open _root_.FloerAnalysis _root_.FloerAnalysis.HS
open FurtherProofs.RationalSurgery

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M] {D : PointedDiagram} {K : Set D.Surface}
  (B : SlideBase D K) {ι : D.Surface → M} {a : Fin D.d → Circle → D.Surface} {z : D.Surface}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {H₁ H₂ : Set M}

/-- **The triangles of a slide keep the class.**  For a family crossing the cores and the slid
family off their common points, a tuple of the slid family joined to one of the cores by a triangle
through the top corners has its class. -/
theorem exists_isGeneratorSpinClass_of_triangle [PreconnectedSpace D.Surface]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hH : H₁ ∪ H₂ = univ)
    (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) (hemb : Topology.IsEmbedding ι)
    (hdι : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι x)) (hrange : range ι = H₁ ∩ H₂)
    (ha : CurveFamily.IsCurveFamily a) (hc : CurveFamily.IsCurveFamily B.coreCurve)
    (hs : CurveFamily.IsCurveFamily B.slidFamily) (hxc : CurveFamily.Crosses a B.coreCurve)
    (hxs : CurveFamily.Crosses a B.slidFamily)
    (hasm : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a i (Circle.exp θ))
    (hcs : CurveFamily.Crosses B.coreCurve B.slidFamily)
    (hno : ∀ i j k, range (a i) ∩ range (B.coreCurve j) ∩ range (B.slidFamily k) = ∅)
    (hzK : z ∈ K) (hza : ∀ i, z ∉ range (a i)) {top : Fin D.d → D.Surface}
    (htop : B.IsTopCorners top) {x y : SymmetricProductSpace D.Surface D.d}
    (hT : Nonempty (TriangleClass (torus (range ∘ a)) (torus (range ∘ B.coreCurve))
      (torus (range ∘ B.slidFamily)) x (SymmetricProductSpace.mk top) y))
    (hw' : ∃ w, IsCompatibleField H₁ H₂ (fun i => ι ∘ a i) (fun j => ι ∘ B.slidFamily j) w)
    {p : Fin D.d → D.Surface} (hp : SymmetricProductSpace.mk p = x)
    {s : Manifold.VectorFieldClass (𝓡 3) M}
    (hx : IsGeneratorSpinClass H₁ H₂ (fun i => ι ∘ a i) (fun j => ι ∘ B.coreCurve j) (ι z)
      (ι ∘ p) s) :
    ∃ q, SymmetricProductSpace.mk q = y ∧
      IsGeneratorSpinClass H₁ H₂ (fun i => ι ∘ a i) (fun j => ι ∘ B.slidFamily j) (ι z)
        (ι ∘ q) s := by
  exact SpinClass.exists_isGeneratorSpinClass_of_triangle he hH hι hemb hdι hrange ha hc hs hxc hxs
    hasm (fun i j => (finite_curves_inter hc hs hcs).subset (inter_subset_inter
      (subset_iUnion (fun i => range (B.coreCurve i)) i)
      (subset_iUnion (fun j => range (B.slidFamily j)) j)))
    B.graphCoordinates_shell B.range_bandCurve_shell (B.graphCoordinates_slidBand hs)
    (fun _ => rfl) B.isCompact_turnRegion (B.notMem_turnRegion hzK) B.shell_mem_turnRegion
    B.slidBand_mem_turnRegion (B.carriesTurns hι htop) (fun k => (htop k).1)
    (fun i j k q h1 h2 h3 => (eq_empty_iff_forall_notMem.1 (hno i j k)) q ⟨⟨h1, h2⟩, h3⟩)
    hza hT hw' hp hx

end FurtherProofs.RationalSurgery.FloerAnalysis.HS.SlideBase
