/-
Twisted spaces which contain two copies of a product, joined along two edges.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PlanePieces

/-!
# Doubles and rings

A twisted space may contain two copies of the product of the plane without two points and a surface.
The copies are joined near the puncture zero and near infinity, and the remaining part of the space
is attached to both of them near the point one.

## Main definitions

* `FurtherProofs.PropertyP.SurfaceNeck.IsDouble`: two copies which are joined along two edges.
* `FurtherProofs.PropertyP.SurfaceNeck.IsRing`: the same space as the union of two parts, each of
  which contains both copies and one of the edges.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP.SurfaceNeck

variable (K : SurfaceNeck) (X : TwistedSpace) {O O' : Opens ℂ}

/-- The space `X` contains the two copies `χ 1` and `χ (-1)` of a part of the product of the plane
without zero and one and the surface.  Near zero the point `w` of one copy is the point `q / w` of
the other one, near infinity it is `1 / (q * w)`.  The rest of `X` is connected and meets both
copies, but only between these two edges.  The part is a ring without the point one, and `q` and
`1 / q` lie outside this ring, so no point over them needs a partner over one
(`IsDouble.notMem`). -/
structure IsDouble {h : IsPlaneLabelling ![fun w => 1 - w, fun w => w] O}
    (χ : ℤˣ → K.planePiece h → X.toPiece) (q ρ : ℝ) : Prop where
  pos : 0 < q
  lt_sq : q < ρ ^ 2
  radius_pos : 0 < ρ
  radius_lt_one : ρ < 1
  mem_iff (w : ℂ) : w ∈ O ↔ q / ρ < ‖w‖ ∧ ‖w‖ < ρ / q ∧ w ≠ 1
  isPart (s : ℤˣ) : Piece.IsPart (χ s)
  exists_inner (x : K.planePiece h) : ‖(K.planeBase h x).1‖ < ρ → ∃ y, χ (-1) y = χ 1 x ∧
    K.planeBase h y = (q / (K.planeBase h x).1, (K.planeBase h x).2)
  exists_outer (x : K.planePiece h) : ρ⁻¹ < ‖(K.planeBase h x).1‖ → ∃ y, χ (-1) y = χ 1 x ∧
    K.planeBase h y = ((q * (K.planeBase h x).1)⁻¹, (K.planeBase h x).2)
  eq_or_eq (x y : K.planePiece h) : χ (-1) y = χ 1 x →
    ‖(K.planeBase h x).1‖ < ρ ∧
      K.planeBase h y = (q / (K.planeBase h x).1, (K.planeBase h x).2) ∨
    ρ⁻¹ < ‖(K.planeBase h x).1‖ ∧
      K.planeBase h y = ((q * (K.planeBase h x).1)⁻¹, (K.planeBase h x).2)
  carriesField (s : ℤˣ) {U : Opens (K.planePiece h)} (hU : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U, g • x ∈ U) :
    (∀ x ∈ U, ρ < ‖(K.planeBase h x).1‖ ∧ ‖(K.planeBase h x).1‖ < ρ⁻¹) →
    Piece.CarriesField (X := (K.planePiece h).restrict U hU) (fun x : U => χ s x)
      (fun x : U => normalField K.normal (K.planeBase h x).2) X.complexField
  exists_rest : ∃ (Z : Piece (Fin 2 → ℤˣ) pairTwist) (ζ : Z → X.toPiece), Z.IsConnected ∧
    Piece.IsPart ζ ∧ (∀ p, p ∈ range ζ ∨ ∃ s, p ∈ range (χ s)) ∧ (∀ s, ∃ z x, ζ z = χ s x) ∧
    ∀ s z x, ζ z = χ s x → ρ < ‖(K.planeBase h x).1‖ ∧ ‖(K.planeBase h x).1‖ < ρ⁻¹

variable {K X} in
/-- The points `q` and `1 / q` of the plane, which would be joined to the missing point one, are not
in the part: it lies between the circles of radius `q / ρ` and `ρ / q`, and `ρ < 1`. -/
theorem IsDouble.notMem {h : IsPlaneLabelling ![fun w => 1 - w, fun w => w] O}
    {χ : ℤˣ → K.planePiece h → X.toPiece} {q ρ : ℝ} (H : K.IsDouble X χ q ρ) :
    (q : ℂ) ∉ O ∧ ((q : ℂ)⁻¹) ∉ O := by
  have h0 := H.pos
  have h1 := H.radius_pos
  have h2 := H.radius_lt_one
  rw [H.mem_iff, H.mem_iff, norm_inv, Complex.norm_of_nonneg h0.le]
  refine ⟨fun hq => ?_, fun hq => ?_⟩
  · have := (div_lt_iff₀ h1).1 hq.1
    nlinarith
  · have := (lt_div_iff₀ h0).1 hq.2.1
    rw [inv_mul_cancel₀ h0.ne'] at this
    linarith

/-- The space `X` contains the two parts `σ` and `τ` of products of the plane and the surface.
Together they are a ring which is closed up: outside the middle circle of `σ` the point `w` of `σ`
is the point `w` of `τ`, and inside this circle it is the point `w / q ^ 2` of `τ`. -/
structure IsRing {q : ℝ} {h : IsPlaneLabelling ![fun w => (1 - w) * (1 - q / w), fun w => w] O}
    {h' : IsPlaneLabelling ![fun w => (1 - w) * (1 - q * w), fun w => w] O'}
    (σ : K.planePiece h → X.toPiece) (τ : K.planePiece h' → X.toPiece) (ρ : ℝ) : Prop where
  pos : 0 < q
  lt_sq : q < ρ ^ 2
  radius_pos : 0 < ρ
  radius_lt_one : ρ < 1
  mem_iff (w : ℂ) : w ∈ O ↔ q * ρ < ‖w‖ ∧ ‖w‖ < ρ⁻¹ ∧ w ≠ 1 ∧ w ≠ q
  mem_iff' (w : ℂ) : w ∈ O' ↔ √q < ‖w‖ ∧ ‖w‖ < (q * √q)⁻¹ ∧ w ≠ 1 ∧ w ≠ (q : ℂ)⁻¹
  isPart : Piece.IsPart σ
  isPart' : Piece.IsPart τ
  carriesField : Piece.CarriesField σ (fun x => normalField K.normal (K.planeBase h x).2)
    X.complexField
  carriesField' : Piece.CarriesField τ (fun x => normalField K.normal (K.planeBase h' x).2)
    X.complexField
  exists_outer (x : K.planePiece h) : √q < ‖(K.planeBase h x).1‖ →
    ∃ y, τ y = σ x ∧ K.planeBase h' y = K.planeBase h x
  exists_inner (x : K.planePiece h) : ‖(K.planeBase h x).1‖ < √q →
    ∃ y, τ y = σ x ∧ K.planeBase h' y = ((K.planeBase h x).1 / q ^ 2, (K.planeBase h x).2)
  notMem (x : K.planePiece h) : ‖(K.planeBase h x).1‖ = √q → σ x ∉ range τ

end FurtherProofs.PropertyP.SurfaceNeck
