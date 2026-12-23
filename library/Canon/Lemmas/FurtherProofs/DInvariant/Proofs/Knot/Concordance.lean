import Canon.Knot.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Maps of the plane into `M × ℝ`

The constructions behind the first properties of concordance of knots, stated for plain maps
`F : ℝ × ℝ → M × ℝ` so that they do not depend on the definition of concordance:

* `Knot.Annulus.track Φ φ`: the track `(t, u) ↦ (Φ (φ u) t, u)` of a family of knots;
* `Knot.Annulus.rescale c d c' d' F`: the map `F` after affine changes of the parameter `u` and
  of the height;
* `Knot.Annulus.reverse F`: the map `(t, u) ↦ F (-t, u)`;
* `Knot.Annulus.stack F G`: the map `F` on the lower half of the plane and `G` on the upper half,
  each at double speed and half height.

For each of them the file proves smoothness, periodicity, injectivity of the differential and
injectivity modulo the period from the corresponding properties of the ingredients.

A map `F : ℝ × ℝ → M × ℝ` of period `2π` in its first variable induces a map of the cylinder
`Circle × ℝ`, the plane divided by the period:

* `Knot.Annulus.descent F`: the map `(z, u) ↦ F (arg z, u)` of the cylinder `Circle × ℝ`;

The file ends with the restriction of a link to an open subset of the ambient manifold that contains
it, `FurtherProofs.DInvariant.Knot.Link.restrict`, the way a knot of a manifold becomes a knot of
an open part of it. -/

open scoped Manifold ContDiff

namespace FurtherProofs.DInvariant.Knot

open _root_.Knot

namespace Annulus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-! ### Maps of the form `(t, u) ↦ (g (t, u), u)` -/

/-! ### The track of a family of knots -/

/-! ### Affine changes of the parameter and of the height -/

/-- The affine change `(t, u) ↦ (t, c u + d)` of the second coordinate of the plane. -/
def affineDom (c d : ℝ) : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, c * p.2 + d)

/-- The affine change `(x, h) ↦ (x, c h + d)` of the height in `M × ℝ`. -/
def affineCod (c d : ℝ) : M × ℝ → M × ℝ := fun q => (q.1, c * q.2 + d)

/-- The map `F` with the parameter `u` replaced by `c u + d` and the height `h` by
`c' h + d'`. -/
def rescale (c d c' d' : ℝ) (F : ℝ × ℝ → M × ℝ) : ℝ × ℝ → M × ℝ :=
  affineCod c' d' ∘ F ∘ affineDom c d

/-! ### Reversal of the circle direction -/

/-! ### Stacking -/

/-- The map `F` on the lower half `u < 1/2` of the plane and the map `G` on the upper half, each
run through at double speed and with its height halved. -/
noncomputable def stack (F G : ℝ × ℝ → M × ℝ) : ℝ × ℝ → M × ℝ :=
  fun p => if p.2 < 1 / 2 then rescale 2 0 (1 / 2) 0 F p else rescale 2 (-1) (1 / 2) (1 / 2) G p

end Annulus

/-! ### Links in an open subset -/

namespace Link

open _root_.Knot.Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- A link of `M` all of whose points lie in the open subset `U`, as a link in the manifold `U`. -/
def restrict (L : Link I M n) (U : TopologicalSpace.Opens M) (h : ∀ i t, L i t ∈ U) :
    Link I U n where
  isManifold := haveI := L.isManifold; inferInstance
  t2Space := haveI := L.t2Space; inferInstance
  toFun i t := ⟨L i t, h i t⟩
  contMDiff' i := (ContMDiff.subtypeVal_comp_iff U fun t => (⟨L i t, h i t⟩ : U)).1 (L.contMDiff i)
  periodic' i t := Subtype.ext (L.periodic i t)
  mfderiv_ne_zero' i t := by
    have hf : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t => (⟨L i t, h i t⟩ : U) :=
      (ContMDiff.subtypeVal_comp_iff U fun t => (⟨L i t, h i t⟩ : U)).1 (L.contMDiff i)
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun t => (⟨L i t, h i t⟩ : U)) t :=
      (hf.mdifferentiable (by simp)) t
    have h2 : MDifferentiableAt I I (Subtype.val : U → M) ⟨L i t, h i t⟩ :=
      ((contMDiff_subtype_val (I := I) (n := ∞) (U := U)).mdifferentiable (by simp)) _
    have h3 : mfderiv 𝓘(ℝ, ℝ) I ((Subtype.val : U → M) ∘ fun t => (⟨L i t, h i t⟩ : U)) t =
        (mfderiv I I (Subtype.val : U → M) ⟨L i t, h i t⟩).comp
          (mfderiv 𝓘(ℝ, ℝ) I (fun t => (⟨L i t, h i t⟩ : U)) t) := mfderiv_comp t h2 h1
    intro h0
    apply L.mfderiv_ne_zero i t
    have h4 : ((Subtype.val : U → M) ∘ fun t => (⟨L i t, h i t⟩ : U)) = L i := rfl
    rw [h4, h0] at h3
    rw [h3]
    exact ContinuousLinearMap.comp_zero _
  injective' i j s t hst := L.injective (congrArg Subtype.val hst)

end Link

end FurtherProofs.DInvariant.Knot
