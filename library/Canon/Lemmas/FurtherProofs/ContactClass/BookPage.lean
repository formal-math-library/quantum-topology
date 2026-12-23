/-
An open book with an explicit page.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.SlabChart

/-!
# An open book with an explicit page

The data from which a contact form adapted to an open book is built: a turn of the pages that is a
rotation near the binding, the page of angle `π`, and its coordinates in a disc with bands.

## Main definitions

* `ContactClass.IsBookPage`: the data and their laws.
* `ContactClass.seamAngle`: the angle between a page and the page of angle `π`.
* `ContactClass.pageCoord`: the coordinates of a point after it is turned to that page.
-/

open Set Function Module Manifold3 GaugeAnalysis.ContactExistence
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n}
  {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P]
  {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]

/-- The maps `H t` turn the pages of the open book with binding `L` and angle `π`, the map `j` is
its closed page of angle `π`, and the map `φ` from this page to a disc with bands keeps
orientations and sees the form `lam` positive along the closed tubes. -/
structure IsBookPage (o : Manifold.Orientation (𝓡 3) M) (π : M → ℂ) (T : Knot.Tube L)
    (H : ℝ → M → M) (j : P → M) (B : BandedPlane e Y)
    (lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ) (φ : P → Y) : Prop where
  /-- The open book. -/
  isOpenBook : IsSupportingOpenBook.IsOpenBook o L π
  /-- The tube is positive. -/
  preservesOrientation : T.PreservesOrientation o
  /-- The angle in the tube. -/
  angle_tube : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)
  /-- The turn is smooth. -/
  contMDiff_turn : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => H p.1 p.2
  /-- The turn starts at the identity. -/
  turn_zero : ∀ x, H 0 x = x
  /-- The turn is a one-parameter group. -/
  turn_add : ∀ s t x, H (s + t) x = H s (H t x)
  /-- The turn keeps the binding. -/
  turn_binding : ∀ t, ∀ x ∈ ⋃ i, range (L i), H t x = x
  /-- The turn moves the angle. -/
  angle_turn : ∀ (t : ℝ), ∀ x ∉ ⋃ i, range (L i), π (H t x) = Complex.exp (t * Complex.I) * π x
  /-- In the closed tubes the turn is a rotation. -/
  turn_tube : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → ∀ t : ℝ,
    H t (T i p) = T i (p.1, Complex.exp (t * Complex.I) * p.2)
  /-- The page is smooth. -/
  contMDiff_page : ContMDiff (𝓡∂ 2) (𝓡 3) ∞ j
  /-- The page is embedded. -/
  injective_page : Injective j
  /-- The page is immersed. -/
  injective_mfderiv_page : ∀ p, Injective (mfderiv (𝓡∂ 2) (𝓡 3) j p)
  /-- The page has the angle `π`. -/
  range_page : range j = (⋃ i, range (L i)) ∪ {x | π x = -1}
  /-- Maps to the page are smooth where they are smooth in the manifold. -/
  lift_page : ∀ {E K Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace K]
    {J : ModelWithCorners ℝ E K} [TopologicalSpace Z] [ChartedSpace K Z] {g : Z → P} {s : Set Z},
    ContMDiffOn J (𝓡 3) ∞ (j ∘ g) s → ContMDiffOn J (𝓡∂ 2) ∞ g s
  /-- The form is the Liouville form. -/
  isLiouville : B.IsLiouville lam
  /-- The coordinates are smooth. -/
  contMDiff_coord : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ φ
  /-- The coordinates separate points. -/
  injective_coord : Injective φ
  /-- The page is the part of height at least zero. -/
  range_coord : range φ = {y | 0 ≤ B.height y}
  /-- The binding has height zero. -/
  height_eq_zero_iff : ∀ p, B.height (φ p) = 0 ↔ j p ∈ ⋃ i, range (L i)
  /-- The coordinates keep the orientation. -/
  extDeriv_pos : ∀ p, j p ∉ ⋃ i, range (L i) → ∀ (a b : TangentSpace (𝓡∂ 2) p)
    (c : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) (j p))),
    c.orientation = o.toFun (j p) → frame c 0 = mfderiv (𝓡∂ 2) (𝓡 3) j p a →
    frame c 1 = mfderiv (𝓡∂ 2) (𝓡 3) j p b →
    0 < (conj (π (j p)) * dC π (j p) (frame c 2)).im → 0 < Manifold.extDeriv (𝓡 2) lam (φ p)
      ![mfderiv (𝓡∂ 2) (𝓡 2) φ p a, mfderiv (𝓡∂ 2) (𝓡 2) φ p b]
  /-- The form is positive along the closed tubes. -/
  apply_pos : ∀ i (t r : ℝ), 0 ≤ r → r ≤ 1 → ∀ p, j p = T i (t, -(r : ℂ)) →
    ∀ a : TangentSpace (𝓡∂ 2) p, mfderiv (𝓡∂ 2) (𝓡 3) j p a =
      (show Space3 from mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, -(r : ℂ)) ((1 : ℝ), (0 : ℂ))) →
      0 < lam (φ p) ![mfderiv (𝓡∂ 2) (𝓡 2) φ p a]

/-- The angle `τ` with `z = - exp (i τ)` that is smooth where `c z` is not a negative number. -/
def seamAngle (c z : ℂ) : ℝ := Complex.arg (c * z) - Complex.arg (-c)

/-- The coordinates of a point after it is turned to the page of angle `π`. -/
def pageCoord [Nonempty P] (π : M → ℂ) (H : ℝ → M → M) (j : P → M) (φ : P → Y) (c : ℂ) (x : M) :
    Y :=
  φ (invFun j (H (-seamAngle c (π x)) x))

end ContactClass
