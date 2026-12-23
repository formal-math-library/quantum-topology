/-
The diagram map of a bundle of intervals on flat links.
-/
import Canon.Lemmas.FurtherTheorems.DiagramSkein.FlatThin
import Canon.Lemmas.Skein.RelFibred.DiagramMap
import Canon.Lemmas.Skein.RelFibred.SectionShadow
import Canon.Lemmas.MixedLemmas.Skein.LevelEnds

/-!
# The diagram map on flat links

Let `p : W → F` and `s : F → W` form a smooth bundle of intervals with zero section over a surface,
with framed points in standard position.  The map from the relative skein module of `W` to the
module of link diagrams of the surface sends the class of a link whose bands are immersed in the
surface and collared at their ends to the class of its diagram.

## Main results

* `Skein.RelFibred.exists_linearMap_eq_mk_of_flat`: the map.
* `Skein.RelFibred.IsRelBandGerm.isShadowDiagramOn_of_injOn`: the diagram of centre lines which do
  not cross.
-/

open scoped Manifold ContDiff Topology
open Function Set

noncomputable section

namespace Skein.RelFibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {p : W → F} {s : F → W} {k : ℕ} {ξ : Fin k → ℝ → W}
  {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}

/-- Centre lines with disjoint shadows have every diagram on these shadows. -/
theorem IsRelBandGerm.isShadowDiagramOn_of_injOn {o : Manifold.Orientation I W} {δ : ℝ} {n m : ℕ}
    {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} (h : IsRelBandGerm I s χ δ b a)
    (hinj : InjOn p (relCoreSet b a)) {B : Set F} {D : SurfaceDiagram B}
    (hD : D.carrier = p '' relCoreSet b a) :
    IsShadowDiagramOn o p (fun x σ => relGerm b a x (σ, 0)) (relPer n m) D := by
  refine ⟨?_, fun e ψ _ x y σ hσ σ' hσ' hxy _ hne =>
    absurd (h.sameParam_of_injOn hinj hσ hσ' hxy) hne⟩
  rw [hD]
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, σ, hσ, rfl⟩ := mem_relCoreSet_iff.1 hz
    exact ⟨x, σ, hσ, rfl⟩
  · rintro ⟨x, σ, hσ, rfl⟩
    exact ⟨_, mem_relCoreSet_iff.2 ⟨x, σ, hσ, rfl⟩, rfl⟩

/-- **The diagram map on flat links.**  In a bundle of intervals over a surface with framed points
in standard position, there is a linear map from the relative skein module to the module of link
diagrams which sends the class of every link with collared rectangles whose bands are immersed in
the surface along their centre lines, and whose centre lines have regular shadows, to the class of
its diagram. -/
theorem exists_linearMap_eq_mk_of_flat [T2Space W] [T2Space F] (hI : Module.finrank ℝ E = 3)
    (hE : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ)
    (hsrc : ∀ i, ∃ x₀ : W, s '' (χ i).source ⊆ (chartAt H x₀).source)
    (o : Manifold.Orientation I W) (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ Φ : Directed.RelSkeinModule o univ ξ R A →ₗ[R] LoopSkein Surface.BoundsSmoothDisk R A
        ((𝓡∂ 2).boundary F \ {x : F | ∃ i, s x = ξ i 0}),
      ∀ (δ : ℝ) (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W),
        IsRelLinkParam I univ ξ b a → IsCollared s χ δ a →
        (∀ x σ, window (relPer n m) x ∈ 𝓝 σ →
          Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => p (relGerm b a x q)) (σ, 0))) →
        IsRegularOverOn o p (fun x σ => relGerm b a x (σ, 0)) (relPer n m) univ →
        ∀ D : SurfaceDiagram ((𝓡∂ 2).boundary F \ {x : F | ∃ i, s x = ξ i 0}),
          IsShadowDiagramOn o p (fun x σ => relGerm b a x (σ, 0)) (relPer n m) D →
          Φ (Directed.RelSkeinModule.mk o univ ξ R A (bandSet b ∪ arcSet a)) =
            LoopSkein.mk Surface.BoundsSmoothDisk R A D := by
  classical
  have hp : Fibred.IsSmoothlyFibred o p :=
    Fibred.isSmoothlyFibred_of_isIBundleWithZeroSection hI hE o
  have hξ := MixedLemmas.Skein.isFramedPoints_of_isStandardEnds hE.isSectioned hst
  set V := fun L : Set W => if h : ∃ x, IsRelLinkValue I R A Surface.BoundsSmoothDisk
    (Bd := (𝓡∂ 2).boundary F \ {x : F | ∃ i, s x = ξ i 0}) o p s ξ χ L x then h.choose else 0
    with hV
  have hval : ∀ (δ : ℝ) (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W),
      IsRelLinkParam I univ ξ b a → IsCollared s χ δ a →
      IsRelLinkValue I R A Surface.BoundsSmoothDisk o p s ξ χ (bandSet b ∪ arcSet a)
        (V (bandSet b ∪ arcSet a)) := fun δ n m b a h hc => by
    have hex := exists_isRelLinkValue (R := R) (A := A) hp hE.isSectioned hst
      (T := Surface.BoundsSmoothDisk) (fun _ h => h) hξ h hc
    simp only [hV, dif_pos hex]
    exact hex.choose_spec
  obtain ⟨Φ, hΦ, -⟩ := exists_linearMap_of_isRelLinkValue hI hE hξ hst hsrc o rfl V hval
  refine ⟨Φ, fun δ n m b a h hc him hreg D hD => ?_⟩
  rw [hΦ δ n m b a h hc]
  exact (hval δ n m b a h hc).eq_mk_of_flat hp hE.isSectioned hst h hc him hreg hD

end Skein.RelFibred
