/-
Lemmas only: the slab of a sampled sheet and what a good sampling gives.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.SplitEdge
import Canon.Lemmas.FloerLinks.Detection.Lattice.SplitRegular
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.Coordinates
import Canon.Lemmas.FloerLinks.Detection.Sampling.FirstMoment

/-!
# The slab of a sampled sheet

After refining `M` times, a map to the circle is sampled with a small tilt of its imaginary part at
the centres of the fine cubes over a region.  The slab consists of the cubes inside a radius whose
tilted value is less than `δ` with positive real part, and the others are above or below by the
sign of their value.  A sampling is good if no value is a threshold, in every old sector that sees
the slab the values are close, and the slab is unate and keeps still along the free steps where old
sheets cross coarse lines.  Then the split by the slab is a regular balanced extension.

## Main definitions

* `FloerLinks.Lattice.IsSlabCube`, `FloerLinks.Lattice.slabCubes`,
  `FloerLinks.Lattice.sheetAbove`: the colour.
* `FloerLinks.Lattice.IsGoodSampling`.

## Main results

* `FloerLinks.Lattice.IsGoodSampling.isExtension`,
  `FloerLinks.Lattice.IsGoodSampling.isRegular`,
  `FloerLinks.Lattice.IsGoodSampling.isBalanced`.
-/

noncomputable section

open Set Grid.Cubical
open FloerLinks.Sampling (point tilt)
open Canon.Sutured

namespace FloerLinks.Lattice

/-- The point of space at the centre of a cube of the lattice refined `M` times. -/
def centrePoint (N M : ℕ) (c : Vertex) : Space :=
  latticeSpace N (point (M : ℝ)⁻¹ c)

/-- The tilted imaginary part of a map at the centre of a fine cube. -/
def sheetValue (N M : ℕ) (g : Space → ℂ) (l : ℝ × (Fin 3 → ℝ)) (c : Vertex) : ℝ :=
  (g (centrePoint N M c)).im + tilt l (point (M : ℝ)⁻¹ c)

/-- A fine cube over the region, inside the radius, with a small value and positive real part. -/
def IsSlabCube (N M : ℕ) (L : Layout) (c₀ : Vertex) (g : Space → ℂ) (R δ : ℝ)
    (l : ℝ × (Fin 3 → ℝ)) (c : Vertex) : Prop :=
  SameRegion L.sheets c₀ (coarseCube M c) ∧ ‖point (M : ℝ)⁻¹ c‖ ≤ R ∧
    |sheetValue N M g l c| < δ ∧ 0 < (g (centrePoint N M c)).re

open Classical in
/-- The cubes of the slab. -/
def slabCubes (N M : ℕ) (L : Layout) (c₀ : Vertex) (g : Space → ℂ) (R δ : ℝ)
    (l : ℝ × (Fin 3 → ℝ)) : Finset Vertex :=
  if h : {c | IsSlabCube N M L c₀ g R δ l c}.Finite then h.toFinset else ∅

/-- The side of a cube off the slab. -/
def sheetAbove (N M : ℕ) (g : Space → ℂ) (l : ℝ × (Fin 3 → ℝ)) (c : Vertex) : Bool :=
  decide (0 < sheetValue N M g l c)

variable {N M : ℕ} {L : Layout} {c₀ : Vertex} {g : Space → ℂ} {R δ : ℝ}
  {l : ℝ × (Fin 3 → ℝ)}

/-- The fine cubes with centres inside a radius are finitely many. -/
theorem finite_setOf_norm_point_le (hM : 0 < M) (R : ℝ) :
    {c : Vertex | ‖point (M : ℝ)⁻¹ c‖ ≤ R}.Finite := by
  obtain ⟨S, hS, -⟩ := Sampling.exists_cubes_of_norm_le (h := (M : ℝ)⁻¹) (R := max R 0)
    (by positivity) (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 hM)) (le_max_right _ _)
  exact S.finite_toSet.subset fun c hc => hS c (le_max_of_le_left hc)

/-- The slab cubes are the members of the slab. -/
theorem mem_slabCubes (hM : 0 < M) {c : Vertex} :
    c ∈ slabCubes N M L c₀ g R δ l ↔ IsSlabCube N M L c₀ g R δ l c := by
  have h : {c | IsSlabCube N M L c₀ g R δ l c}.Finite :=
    (finite_setOf_norm_point_le hM R).subset fun c hc => hc.2.1
  rw [slabCubes, dif_pos h, Set.Finite.mem_toFinset]
  rfl

/-- A good sampling of a sheet: the radius is beyond the slab, no value is a threshold, the values
in an old sector that sees the slab are close, and the slab is unate in each old sector and does not
change along free steps where old sheets cross coarse lines. -/
structure IsGoodSampling (N M : ℕ) (L : Layout) (c₀ : Vertex) (g : Space → ℂ) (R δ : ℝ)
    (l : ℝ × (Fin 3 → ℝ)) : Prop where
  /-- The lattice is refined. -/
  pos : 0 < M
  /-- The slab stays away from the radius. -/
  norm_le : ∀ c, IsSlabCube N M L c₀ g R δ l c → ‖point (M : ℝ)⁻¹ c‖ + 3 ≤ R
  /-- The tilt is small inside the radius. -/
  tilt_le : ∀ x, ‖x‖ ≤ R → |tilt l x| ≤ δ / 8
  /-- No value over the region is a threshold. -/
  ne : ∀ c, SameRegion L.sheets c₀ (coarseCube M c) → ‖point (M : ℝ)⁻¹ c‖ ≤ R →
    |sheetValue N M g l c| ≠ δ
  /-- The values in a sector that sees the slab are close and have positive real part. -/
  near : ∀ v a b, SameSector (L.refined M).sheets v a b →
    IsSlabCube N M L c₀ g R δ l (octantCube v a) →
      SameRegion L.sheets c₀ (coarseCube M (octantCube v b)) ∧
        ‖point (M : ℝ)⁻¹ (octantCube v b)‖ ≤ R ∧ 0 < (g (centrePoint N M (octantCube v b))).re ∧
          |sheetValue N M g l (octantCube v b) - sheetValue N M g l (octantCube v a)| ≤ δ / 2
  /-- The slab is unate in each sector. -/
  unate : ∀ v o, ∃ P : Set Vertex, IsUnateAt P v ∧ ∀ a, SameSector (L.refined M).sheets v o a →
    (octantCube v a ∈ slabCubes N M L c₀ g R δ l ↔ octantCube v a ∈ P)
  /-- The slab keeps still along free steps where old sheets cross coarse lines. -/
  line : ∀ v o e a p q, IsExposed (L.refined M).sheets v o e →
    SameSector (L.refined M).sheets v o a → p ≠ q → OnCoarse M v p → OnCoarse M v q →
      ¬IsExposed (L.refined M).sheets v a p →
        (octantCube v (a.flip p) ∈ slabCubes N M L c₀ g R δ l ↔
          octantCube v a ∈ slabCubes N M L c₀ g R δ l)

namespace IsGoodSampling

/-- In a sector that sees the slab the cubes off it are all above or all below. -/
theorem side (h : IsGoodSampling N M L c₀ g R δ l) (v : Vertex) (a b c : Octant)
    (hca : SameSector (L.refined M).sheets v c a) (hcb : SameSector (L.refined M).sheets v c b)
    (hc : octantCube v c ∈ slabCubes N M L c₀ g R δ l)
    (ha : octantCube v a ∉ slabCubes N M L c₀ g R δ l)
    (hb : octantCube v b ∉ slabCubes N M L c₀ g R δ l) :
    sheetAbove N M g l (octantCube v a) = sheetAbove N M g l (octantCube v b) := by
  rw [mem_slabCubes h.pos] at hc ha hb
  obtain ⟨a₁, a₂, a₃, a₄⟩ := h.near v c a hca hc
  obtain ⟨b₁, b₂, b₃, b₄⟩ := h.near v c b hcb hc
  have key : ∀ x : Vertex, ¬IsSlabCube N M L c₀ g R δ l x →
      SameRegion L.sheets c₀ (coarseCube M x) → ‖point (M : ℝ)⁻¹ x‖ ≤ R →
        0 < (g (centrePoint N M x)).re → δ ≤ |sheetValue N M g l x| :=
    fun x hx h₁ h₂ h₃ => not_lt.1 fun h₄ => hx ⟨h₁, h₂, h₄, h₃⟩
  have ka := key _ ha a₁ a₂ a₃
  have kb := key _ hb b₁ b₂ b₃
  have hv := abs_lt.1 hc.2.2.1
  rw [abs_le] at a₄ b₄
  rw [le_abs] at ka kb
  rw [sheetAbove, sheetAbove, decide_eq_decide]
  constructor <;> intro hpos
  · rcases kb with kb | kb
    · linarith
    · rcases ka with ka | ka <;> linarith
  · rcases ka with ka | ka
    · linarith
    · rcases kb with kb | kb <;> linarith

/-- The split by the slab is an extension over the region. -/
theorem isExtension (h : IsGoodSampling N M L c₀ g R δ l) :
    L.IsExtension (L.split M (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l)) M c₀ :=
  Layout.isExtension_split h.pos fun _ hc => ((mem_slabCubes h.pos).1 hc).1

/-- **A good sampling keeps regularity.** -/
theorem isRegular (h : IsGoodSampling N M L c₀ g R δ l) (hL : L.IsRegular) :
    (L.split M (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l)).IsRegular :=
  Layout.isRegular_split h.pos hL h.unate h.side h.line

/-- **A good sampling keeps balance.** -/
theorem isBalanced (h : IsGoodSampling N M L c₀ g R δ l) (hL : L.IsBalanced) :
    (L.split M (slabCubes N M L c₀ g R δ l) (sheetAbove N M g l)).IsBalanced :=
  hL.split h.pos h.side

end IsGoodSampling

end FloerLinks.Lattice

end
