/-
Basic properties of smooth ambient isotopy of maps.
-/
import Canon.Knot.Ambient
import Canon.Knot.SmoothAmbient

/-!
# Basic properties of smooth ambient isotopy

Smooth ambient isotopy of maps `X → M` into a Hausdorff smooth manifold is an equivalence
relation, it is kept by composition with a map into `X`, and it implies ambient isotopy of the
images.

## Main results

* `Knot.SmoothAmbientIsotopic.of_family`, `Knot.SmoothAmbientIsotopic.exists_family`,
  `Knot.smoothAmbientIsotopic_iff`: in a Hausdorff smooth manifold the relation is the existence
  of a smooth family of diffeomorphisms from the identity that carries the first map to the
  second.
* `Knot.SmoothAmbientIsotopic.refl`, `Knot.SmoothAmbientIsotopic.symm`,
  `Knot.SmoothAmbientIsotopic.trans`, `Knot.SmoothAmbientIsotopic.equivalence`.
* `Knot.SmoothAmbientIsotopic.comp_right`: both maps may be composed with a map into the source.
* `Knot.SmoothAmbientIsotopic.exists_diffeomorph`: a single diffeomorphism carries `f` to `g`.
* `Knot.SmoothAmbientIsotopic.ambientIsotopic_range`: the images are ambient isotopic subsets.
-/

open scoped Manifold ContDiff

namespace Knot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {X Y : Type*}

namespace SmoothAmbientIsotopic

/-- In a Hausdorff smooth manifold, a smooth family of diffeomorphisms which starts at the
identity and carries `f` to `g` at the time `1` makes `f` and `g` smoothly ambient isotopic. -/
theorem of_family [IsManifold I ∞ M] [T2Space M] {f g : X → M} (ψ : ℝ → M ≃ₘ⟮I, I⟯ M)
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => ψ p.1 p.2)
    (h0 : ψ 0 = Diffeomorph.refl I M ∞) (h1 : ψ 1 ∘ f = g) : SmoothAmbientIsotopic I f g :=
  ⟨‹_›, ‹_›, ψ, hψ, h0, h1⟩

/-- Smoothly ambient isotopic maps take their values in a smooth manifold. -/
theorem isManifold {f g : X → M} (h : SmoothAmbientIsotopic I f g) : IsManifold I ∞ M :=
  h.1

/-- Smoothly ambient isotopic maps take their values in a Hausdorff space. -/
theorem t2Space {f g : X → M} (h : SmoothAmbientIsotopic I f g) : T2Space M :=
  h.2.1

/-- Smoothly ambient isotopic maps are joined by a smooth family of diffeomorphisms of the
ambient manifold which starts at the identity. -/
theorem exists_family {f g : X → M} (h : SmoothAmbientIsotopic I f g) :
    ∃ ψ : ℝ → M ≃ₘ⟮I, I⟯ M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => ψ p.1 p.2) ∧
      ψ 0 = Diffeomorph.refl I M ∞ ∧ ψ 1 ∘ f = g :=
  h.2.2

/-- Every map into a Hausdorff smooth manifold is smoothly ambient isotopic to itself, by the
constant family. -/
theorem refl [IsManifold I ∞ M] [T2Space M] (f : X → M) : SmoothAmbientIsotopic I f f :=
  of_family (fun _ => Diffeomorph.refl I M ∞) contMDiff_snd rfl rfl

/-- Smooth ambient isotopy is symmetric: run the family backwards and divide by its end. -/
theorem symm {f g : X → M} (h : SmoothAmbientIsotopic I f g) : SmoothAmbientIsotopic I g f := by
  obtain ⟨hM, hT, ψ, hψ, h0, rfl⟩ := h
  refine ⟨hM, hT, fun t => (ψ 1).symm.trans (ψ (1 - t)), ?_, ?_, ?_⟩
  · have h1 : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × M => 1 - p.1 :=
      (contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_fst
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => (ψ 1).symm p.2 :=
      (ψ 1).symm.contMDiff.comp contMDiff_snd
    exact hψ.comp (h1.prodMk h2)
  · ext x
    simp
  · funext x
    simp [h0]

/-- Smooth ambient isotopy is transitive: compose the two families parameter by parameter. -/
theorem trans {f g k : X → M} (h : SmoothAmbientIsotopic I f g)
    (h' : SmoothAmbientIsotopic I g k) : SmoothAmbientIsotopic I f k := by
  obtain ⟨hM, hT, ψ, hψ, h0, rfl⟩ := h
  obtain ⟨-, -, θ, hθ, θ0, rfl⟩ := h'
  refine ⟨hM, hT, fun t => (ψ t).trans (θ t), ?_, ?_, ?_⟩
  · exact hθ.comp (contMDiff_fst.prodMk hψ)
  · ext x
    simp [h0, θ0]
  · funext x
    simp

/-- Composing both maps with a map into their source keeps them smoothly ambient isotopic. -/
theorem comp_right {f g : X → M} (h : SmoothAmbientIsotopic I f g) (u : Y → X) :
    SmoothAmbientIsotopic I (f ∘ u) (g ∘ u) := by
  obtain ⟨hM, hT, ψ, hψ, h0, rfl⟩ := h
  exact ⟨hM, hT, ψ, hψ, h0, rfl⟩

/-- A smooth ambient isotopy ends at a diffeomorphism carrying the first map to the second. -/
theorem exists_diffeomorph {f g : X → M} (h : SmoothAmbientIsotopic I f g) :
    ∃ e : M ≃ₘ⟮I, I⟯ M, e ∘ f = g := by
  obtain ⟨-, -, ψ, -, -, h1⟩ := h
  exact ⟨ψ 1, h1⟩

/-- Smoothly ambient isotopic maps identify the same pairs of points. -/
theorem apply_eq_iff {f g : X → M} (h : SmoothAmbientIsotopic I f g) {x y : X} :
    g x = g y ↔ f x = f y := by
  obtain ⟨e, rfl⟩ := h.exists_diffeomorph
  exact e.injective.eq_iff

/-- Smoothly ambient isotopic maps are injective together. -/
theorem injective_iff {f g : X → M} (h : SmoothAmbientIsotopic I f g) :
    Function.Injective g ↔ Function.Injective f :=
  ⟨fun hg _ _ hxy => hg (h.apply_eq_iff.2 hxy), fun hf _ _ hxy => hf (h.apply_eq_iff.1 hxy)⟩

/-- The images under smoothly ambient isotopic maps of a set are ambient isotopic subsets. -/
theorem ambientIsotopic_image {f g : X → M} (h : SmoothAmbientIsotopic I f g) (s : Set X) :
    AmbientIsotopic (f '' s) (g '' s) := by
  obtain ⟨-, -, ψ, hψ, h0, rfl⟩ := h
  refine ⟨fun t => (ψ t).toHomeomorph, ?_, ?_, ?_⟩
  · exact hψ.continuous.comp (continuous_subtype_val.prodMap continuous_id)
  · ext x
    simp [h0]
  · rw [Set.image_comp]
    rfl

/-- The images of smoothly ambient isotopic maps are ambient isotopic subsets. -/
theorem ambientIsotopic_range {f g : X → M} (h : SmoothAmbientIsotopic I f g) :
    AmbientIsotopic (Set.range f) (Set.range g) := by
  simpa using h.ambientIsotopic_image Set.univ

/-- The images of smoothly ambient isotopic maps are carried to each other by a homeomorphism of
the ambient manifold. -/
theorem coarseEquivalent_range {f g : X → M} (h : SmoothAmbientIsotopic I f g) :
    CoarseEquivalent (Set.range f) (Set.range g) := by
  obtain ⟨e, rfl⟩ := h.exists_diffeomorph
  exact ⟨e.toHomeomorph, by rw [Set.range_comp]; rfl⟩

/-- Smooth ambient isotopy is an equivalence relation on the maps from `X` to a Hausdorff smooth
manifold `M`. -/
theorem equivalence [IsManifold I ∞ M] [T2Space M] :
    Equivalence (SmoothAmbientIsotopic I (M := M) (X := X)) :=
  ⟨refl, symm, trans⟩

end SmoothAmbientIsotopic

/-- In a Hausdorff smooth manifold `M`, two maps `f` and `g` into `M` are smoothly ambient isotopic
if and only if a smooth family of diffeomorphisms of `M` which starts at the identity carries `f`
to `g` at the time `1`. -/
theorem smoothAmbientIsotopic_iff [IsManifold I ∞ M] [T2Space M] {f g : X → M} :
    SmoothAmbientIsotopic I f g ↔
      ∃ ψ : ℝ → M ≃ₘ⟮I, I⟯ M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => ψ p.1 p.2) ∧
        ψ 0 = Diffeomorph.refl I M ∞ ∧ ψ 1 ∘ f = g :=
  ⟨fun h => h.exists_family, fun ⟨ψ, hψ, h0, h1⟩ => .of_family ψ hψ h0 h1⟩

end Knot
