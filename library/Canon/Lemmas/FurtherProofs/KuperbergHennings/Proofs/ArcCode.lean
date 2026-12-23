/-
The crossings of the arcs of a page for an isotopy which ends in the monodromy.
-/
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.PageIsotopy

/-!
# The code of the arcs of a page

The Heegaard diagram of a planar open book is read from the page: its lower circles run through the
vertical lines above the slots, and its upper circles through the images of the lines below the
slots under the monodromy.

## Main definitions

* `FurtherProofs.KuperbergHennings.IsArcCode`: the crossings of these arcs, their order along the
  arcs and the directions of the images there.
* `FurtherProofs.KuperbergHennings.IsOrientedBook n φ o`: the space with the orientation `o` is the
  open book of the monodromy `φ`.
-/

open scoped ContDiff Manifold Topology
open Complex (I)
open Filter Set DefectTQFT.SurgeryHQFT.OpenBook ReshetikhinTuraev.BookValue

noncomputable section

namespace FurtherProofs.KuperbergHennings

/-- **The arcs of an isotopy of the page.** The end of the isotopy moves the vertical lines below
the slots; their images cross the lines above the slots horizontally, in the crossings which are
numbered by `Fin m`. The crossing `x` lies on the line above the slot `line x` at the height
`height x`, it is the image of the point of the line below the slot `image x` at the depth
`depth x`, and there the direction of the image has turned by `-N x` half-turns from the
horizontal. -/
structure IsArcCode {n m : ℕ} (Ψ : PageIsotopy n) (line image : Fin m → Fin n)
    (height depth : Fin m → ℝ) (lineList imageList : Fin n → List (Fin m)) (N : Fin m → ℤ) :
    Prop where
  height_pos : ∀ x, 0 < height x
  depth_pos : ∀ x, 0 < depth x
  toFun_eq : ∀ x, Ψ.toFun 1 ((image x).val - depth x * I) = (line x).val + height x * I
  label_injective : ∀ x y, line x = line y → height x = height y → x = y
  exists_label : ∀ (j k : Fin n) (s t : ℝ), 0 < s → 0 < t →
    Ψ.toFun 1 (k.val - t * I) = j.val + s * I →
      ∃ x, line x = j ∧ height x = s ∧ image x = k ∧ depth x = t
  pairwise_lineList : ∀ j, (lineList j).Pairwise fun x y => height x < height y
  mem_lineList : ∀ j x, x ∈ lineList j ↔ line x = j
  pairwise_imageList : ∀ k, (imageList k).Pairwise fun x y => depth y < depth x
  mem_imageList : ∀ k x, x ∈ imageList k ↔ image x = k
  exists_angle : ∀ k : Fin n, ∃ b : ℝ → ℝ, Continuous b ∧
    (∀ s : ℝ, deriv (fun s : ℝ => Ψ.toFun 1 (k.val + s * I)) s =
      ‖deriv (fun s : ℝ => Ψ.toFun 1 (k.val + s * I)) s‖ * Complex.exp (b s * I)) ∧
    (∀ s, 1 < |s| → b s = Real.pi / 2) ∧ (∀ s, |s| < 1 / 15 → b s = Real.pi / 2) ∧
    ∀ x, image x = k → b (-depth x) = -(Real.pi * N x)

/-- The space with the orientation `o` is the open book of the monodromy `φ`, and the page times the
interval reverses the orientation near one inner point away from the holes. -/
def IsOrientedBook {H M : Type*} [TopologicalSpace H]
    {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold J ∞ M] (n : ℕ) (φ : ℂ → ℂ) (o : Manifold.Orientation J M) : Prop :=
  ∃ Φ : ℂ × ℝ → M, IsBookMap n φ Φ ∧ ∃ y₀, (slab y₀).1 ∈ pageInterior n ∧
    (slab y₀).1 ∉ box n ∧ (slab y₀).2 ∈ Ioo (0 : ℝ) 1 ∧
    ∀ᶠ y in 𝓝 y₀, ContMDiffAt (𝓡 3) J ∞ (fun y => Φ (slab y)) y ∧
      (Manifold.Orientation.euclidean 3).PreservesAt (-o) (fun y => Φ (slab y)) y

end FurtherProofs.KuperbergHennings

end
