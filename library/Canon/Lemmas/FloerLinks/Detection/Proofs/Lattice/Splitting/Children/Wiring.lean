/-
The regions off the slab as children of a cut.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.CanSplit
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.Children.Assembly
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.Children.RegionHeight

/-!
# Children off the slab

The regions off the slab of a split have a height whose nonnegative part has their roundings as
components.  If a model of the cut parent with a free sign meets the pointwise conditions of the
comparison against this height, the regions off the slab model the children, by one
diffeomorphism under which they cover the cut.

## Main results

* `FloerLinks.Lattice.exists_offSlabHeight`
* `FloerLinks.Lattice.hasChildrenAt_of_sign`
-/

noncomputable section

open Set Canon.Sutured Grid.Cubical FloerLinks.Detection
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

/-- The cubes over a region off the slab of a split are a region with a height: its nonnegative
part has the roundings of the new regions as components. -/
theorem exists_offSlabHeight {N : ℕ} {κ : ℝ} {L : Layout} {c₀ : Vertex} {M : ℕ}
    {slab : Finset Vertex} {above : Vertex → Bool} (hN : 0 < N) (hM : 0 < M) (hκ : 0 < κ)
    (hκ₁ : κ ≤ 1) (hreg : (L.split M slab above).IsRegular) :
    ∃ u : SphereThree → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u ∧
      (∀ y, u (Canon.toSphereThree y) = overlapFun κ (L.split M slab above).sheets
        {c | SameRegion L.sheets c₀ (coarseCube M c) ∧ c ∉ slab}
          (latticeCoords (N * M) y) - 15 / 16) ∧
      (u SphereThree.northPole = -(15 / 16) ∨ u SphereThree.northPole = 1 / 16) ∧
      (∀ x, u x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x ≠ 0) ∧
      (∀ x, 0 ≤ u x → ∃ c ∈ {c | SameRegion L.sheets c₀ (coarseCube M c) ∧ c ∉ slab},
        x ∈ roundedSide (N * M) κ (L.split M slab above).sheets c) ∧
      ∀ c ∈ {c | SameRegion L.sheets c₀ (coarseCube M c) ∧ c ∉ slab}, ∃ x₀, 0 ≤ u x₀ ∧
        roundedSide (N * M) κ (L.split M slab above).sheets c =
          connectedComponentIn {x | 0 ≤ u x} x₀ ∧
        frontier (roundedSide (N * M) κ (L.split M slab above).sheets c) =
          connectedComponentIn {x | 0 ≤ u x} x₀ ∩ {x | u x = 0} ∧
        ∀ y w, Canon.toSphereThree y ∈
            frontier (roundedSide (N * M) κ (L.split M slab above).sheets c) →
          fderiv ℝ (fun z => u (Canon.toSphereThree z)) y w = 0 →
            fderiv ℝ (sectorValue (N * M) κ (L.split M slab above).sheets
              (vertexNear (N * M) y) (octantOf (N * M) y)) y w = 0 := by
  obtain ⟨u, hu, hform, hnorth, hu0, hcover, hcomp⟩ := exists_regionHeight
    (Nat.mul_pos hN hM) hκ hκ₁ hreg.acute (L.split M slab above).squares.finite_toSet
    (Layout.isRegion_notMem_slab (c₀ := c₀) hM)
  exact ⟨u, hu, hform, hnorth, hu0, hcover, hcomp⟩

/-- **The regions off the slab model children** from a model of the cut parent with a free sign:
`u` is the height of these regions, as `exists_offSlabHeight` gives it; `g` is the map of the
model's sheet read in space, on which `D` keeps the side. -/
theorem hasChildrenAt_of_sign {N : ℕ} {κ : ℝ} {P P₁ : Piece SphereThree}
    {φ φ₁ : SphereThree → ℂ} {ε δ' g₀ : ℝ} (hf : P.filled = ∅) (hφ : P.IsSheet φ)
    (hε : P.IsAdmissibleWidth φ ε) (hφ₁ : P₁.IsSheet φ₁) (hδ : P₁.IsAdmissibleWidth φ₁ δ')
    (hg₀ : 0 < g₀) {D : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree}
    (hD : CarriesSide D (P₁.cutHeight φ₁ δ') (P₁.cutSign φ₁) (P.cutHeight φ ε) (P.cutSign φ))
    {L : Layout} {c₀ : Vertex} {g : Space → ℂ} {M : ℕ} {R δ : ℝ} {l : ℝ × (Fin 3 → ℝ)}
    {u S : SphereThree → ℝ} (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u)
    (hS : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ S) (hκ : 0 < κ) (hκ' : κ ≤ 1)
    (hu0 : ∀ x, u x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x ≠ 0)
    (hcover : ∀ x, 0 ≤ u x → ∃ c ∈ {c | SameRegion L.sheets c₀ (coarseCube M c) ∧
        c ∉ slabCubes N M L c₀ g R δ l}, x ∈ roundedSide (N * M) κ
          (L.split M (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l)).sheets c)
    (hcomp : ∀ c ∈ {c | SameRegion L.sheets c₀ (coarseCube M c) ∧
        c ∉ slabCubes N M L c₀ g R δ l},
      let L' := L.split M (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l)
      ∃ x₀, 0 ≤ u x₀ ∧
        roundedSide (N * M) κ L'.sheets c = connectedComponentIn {x | 0 ≤ u x} x₀ ∧
        frontier (roundedSide (N * M) κ L'.sheets c) =
          connectedComponentIn {x | 0 ≤ u x} x₀ ∩ {x | u x = 0} ∧
        ∀ y w, Canon.toSphereThree y ∈ frontier (roundedSide (N * M) κ L'.sheets c) →
          fderiv ℝ (fun z => u (Canon.toSphereThree z)) y w = 0 →
            fderiv ℝ (sectorValue (N * M) κ L'.sheets (vertexNear (N * M) y)
              (octantOf (N * M) y)) y w = 0)
    (hnonneg : ∀ x, 0 ≤ u x → 0 ≤ P₁.height x ∧ g₀ < Piece.cutGauge φ₁ x)
    (hpos : ∀ x, 0 < u x → 0 < P₁.height x)
    (hraise : ∀ x, 0 < P₁.height x → 0 < Piece.cutGauge φ₁ x →
      u x * P₁.cutHeight φ₁ δ' x ≤ 0 →
      ∃ v, 0 ≤ mvfderiv (𝓡 3) u x v ∧ 0 < mvfderiv (𝓡 3) (P₁.cutHeight φ₁ δ') x v)
    (hframe : ∀ x, P₁.cutSign φ₁ x = 0 → (u x = 0 ∨ (0 < P₁.height x ∧
        0 < Piece.cutGauge φ₁ x ∧ u x * P₁.cutHeight φ₁ δ' x ≤ 0)) →
      HasFrame P₁ φ₁ δ' u (fun _ => ⊤) x)
    (hsame : ∀ x, u x = 0 → S x * P₁.cutSign φ₁ x ≤ 0 →
      ∃ w, mvfderiv (𝓡 3) u x w = 0 ∧ 0 < mvfderiv (𝓡 3) S x w ∧
        0 < Piece.cutGauge φ₁ x * mvfderiv (𝓡 3) (P₁.cutSign φ₁) x w -
          P₁.cutSign φ₁ x * mvfderiv (𝓡 3) (Piece.cutGauge φ₁) x w)
    (hneg : let L' := L.split M (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l)
      ∀ y, u (Canon.toSphereThree y) = 0 → IsPureAt (N * M) κ L' y true →
        S (Canon.toSphereThree y) < 0)
    (hposSign : let L' := L.split M (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l)
      ∀ y, u (Canon.toSphereThree y) = 0 → IsPureAt (N * M) κ L' y false →
        0 < S (Canon.toSphereThree y))
    (hmixed : let L' := L.split M (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l)
      ∀ y, u (Canon.toSphereThree y) = 0 → ¬IsPureAt (N * M) κ L' y true →
        ¬IsPureAt (N * M) κ L' y false → ∃ w : Space,
          (∀ p, ¬IsInOverlap (N * M) κ y p → w (axisIndex p) = 0) ∧
          fderiv ℝ (fun z => u (Canon.toSphereThree z)) y w = 0 ∧
            0 < fderiv ℝ (fun z => S (Canon.toSphereThree z)) y w ∧
            0 ≤ balanceSlope (N * M) κ L' y w)
    (hread : ∀ y, 0 ≤ P₁.height (Canon.toSphereThree y) → φ₁ (Canon.toSphereThree y) = g y)
    (hturn : (∀ x ∈ P.side, φ x ≠ -1) → (∀ x ∈ P₁.side, φ₁ x ≠ -1) ∧
      KeepsPositiveInside D (P₁.cutHeight φ₁ δ') (fun x => (φ₁ x).im) fun x => (φ x).im) :
    HasChildrenAt P φ ε N L c₀ g M R δ l := by
  obtain ⟨e, hcut, hkeep, hmodel⟩ := exists_isModel_of_sign hf hφ hε hφ₁ hδ hg₀ hD hu hS hκ hκ' hu0
    hnonneg hpos hraise hframe hsame hneg hposSign hmixed
  refine ⟨κ, e, fun c hc hcs => ?_, fun x hx => ?_, fun hne x hx y hy => ?_⟩
  · obtain ⟨x₀, h₀, hside, hedge, hlevel⟩ := hcomp c ⟨hc, hcs⟩
    exact hmodel c x₀ h₀ hside hedge hlevel
  · obtain ⟨c, ⟨hc, hcs⟩, hx'⟩ := hcover (e x) (hcut x hx)
    exact ⟨c, hc, hcs, hx'⟩
  · obtain ⟨hne₁, hD'⟩ := hturn hne
    have h := hkeep hne₁ hD' x hx
    simp only [← hy] at h
    rwa [hread y (by rw [hy]; exact (hnonneg _ (hcut x hx.le)).1)] at h

end FloerLinks.Lattice

end
