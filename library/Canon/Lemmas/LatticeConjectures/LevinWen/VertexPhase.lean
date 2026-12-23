import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-!
# The phase of a gauge transformation at a trivalent vertex

Let `w` be a normalised 3-cocycle of a group `G` with values in an abelian group. At a splitting
vertex of a string-net with group labels `a * b` into `a`, `b` there are three corners: `L` on
the left of `a`, `M` between `a` and `b`, and `R` on the right of `b`. A gauge transformation
gives a group element to each face, so elements `gL`, `gM`, `gR` to the corners, and an edge
with label `x` between faces `i` on its left and `j` on its right goes to `gi * x * gj⁻¹`.
`vertexPhase` is the product of the F-symbols met when the three corners act in the order
`L`, `M`, `R`. Two transformations compose up to factors that belong to the three edges
(`vertexPhase_mul`), so that on a closed surface these factors cancel.
-/

namespace LatticeConjectures.LevinWen

variable {G A : Type*} [Group G] [CommGroup A]

/-- The phase of the gauge values `gL`, `gM`, `gR` at the three corners of a splitting vertex with
outgoing labels `a`, `b`. -/
def vertexPhase (w : G → G → G → A) (gL gM gR a b : G) : A :=
  (w gL a b)⁻¹ * (w gM⁻¹ gM b * (w (gL * a) gM⁻¹ (gM * b))⁻¹) *
    w (gL * a * gM⁻¹) (gM * b) gR⁻¹

/-- The factor of an edge with label `x` in the composition of the gauge values `gL`, `gR` after
`hL`, `hR` on its left and on its right. -/
def edgePhase (w : G → G → G → A) (gL gR hL hR x : G) : A :=
  (w (hL * x) hR⁻¹ hR)⁻¹ * (w (gL * hL * x * hR⁻¹) gR⁻¹ gR)⁻¹ *
    w (gL * hL * x) (gR * hR)⁻¹ (gR * hR) * w gL hL x * (w gL (hL * x * hR⁻¹) hR)⁻¹ *
    w (gL * hL * x * hR⁻¹ * gR⁻¹) gR hR

/-- The homogeneous cochain of an inhomogeneous cochain `w`, written additively. -/
private def hom (w : G → G → G → A) (p q r s : G) : Additive A :=
  Additive.ofMul (w (p * q⁻¹) (q * r⁻¹) (r * s⁻¹))

/-- The cocycle identity for the homogeneous cochain of a cocycle. -/
private theorem hom_cocycle {w : G → G → G → A}
    (hw : ∀ x y z v, w (x * y) z v * w x y (z * v) = w x y z * w x (y * z) v * w y z v)
    (p q r s t : G) :
    hom w p r s t + hom w p q r t = hom w p q r s + hom w p q s t + hom w q r s t := by
  have h := congrArg Additive.ofMul (hw (p * q⁻¹) (q * r⁻¹) (r * s⁻¹) (s * t⁻¹))
  simpa [hom, ofMul_mul, mul_assoc, add_assoc] using h

/-- The composition law of the phases at a vertex: two gauge transformations, `h` first, give the
phase of their product times the factors of the two outgoing edges over that of the incoming
edge. -/
theorem vertexPhase_mul {w : G → G → G → A}
    (hw : ∀ x y z v, w (x * y) z v * w x y (z * v) = w x y z * w x (y * z) v * w y z v)
    (h₂ : ∀ a b, w a 1 b = 1) (h₃ : ∀ a b, w a b 1 = 1)
    (gL gM gR hL hM hR a b : G) :
    vertexPhase w gL gM gR (hL * a * hM⁻¹) (hM * b * hR⁻¹) * vertexPhase w hL hM hR a b =
      vertexPhase w (gL * hL) (gM * hM) (gR * hR) a b * edgePhase w gL gM hL hM a *
        edgePhase w gM gR hM hR b / edgePhase w gL gR hL hR (a * b) := by
  obtain ⟨x0, hx0⟩ : ∃ x, x = a * b := ⟨_, rfl⟩
  obtain ⟨y0, hy0⟩ : ∃ x, x = hL * (a * b) := ⟨_, rfl⟩
  obtain ⟨y1, hy1⟩ : ∃ x, x = hM * b := ⟨_, rfl⟩
  obtain ⟨z0, hz0⟩ : ∃ x, x = gL * (hL * (a * b)) := ⟨_, rfl⟩
  obtain ⟨z1, hz1⟩ : ∃ x, x = gM * (hM * b) := ⟨_, rfl⟩
  obtain ⟨z2, hz2⟩ : ∃ x, x = gR * hR := ⟨_, rfl⟩
  have e1 := hom_cocycle hw y0 y1 1 hR 1
  have e2 := hom_cocycle hw y0 b y1 b 1
  have e3 := hom_cocycle hw z0 z1 hR z2 hR
  have e4 := hom_cocycle hw z0 y1 z1 y1 hR
  have e5 := hom_cocycle hw z0 z1 1 z2 1
  have e6 := hom_cocycle hw z0 b z1 b 1
  have e7 := hom_cocycle hw z0 y0 x0 b 1
  have e8 := hom_cocycle hw z0 y0 y1 b 1
  have e9 := hom_cocycle hw z0 y0 y1 hR 1
  have e10 := hom_cocycle hw z0 z1 y1 b 1
  have e11 := hom_cocycle hw z0 z1 y1 hR 1
  have e12 := hom_cocycle hw z0 z1 z2 hR 1
  subst hx0 hy0 hy1 hz0 hz1 hz2
  apply Additive.ofMul.injective
  simp only [hom, mul_inv_rev, inv_one, mul_one, one_mul, mul_assoc, mul_inv_cancel,
    mul_inv_cancel_left, h₂, h₃, ofMul_one] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12
  simp only [vertexPhase, edgePhase, div_eq_mul_inv, mul_inv_rev, mul_assoc, inv_inv, ofMul_mul,
    ofMul_inv]
  linear_combination (norm := abel) -e1 - e2 - e3 - e4 + e5 + e6 + e7 - e8 + e9 + e10 - e11 + e12

/-- The unit gauge transformation has phase `1`. -/
theorem vertexPhase_one {w : G → G → G → A} (h₁ : ∀ a b, w 1 a b = 1)
    (h₂ : ∀ a b, w a 1 b = 1) (h₃ : ∀ a b, w a b 1 = 1) (a b : G) :
    vertexPhase w 1 1 1 a b = 1 := by
  simp [vertexPhase, h₁, h₂, h₃]

/-- At a vertex with vacuum labels and one gauge value `u` in its three corners the phase is the
inverse of `w u u⁻¹ u`. -/
theorem vertexPhase_vacuum {w : G → G → G → A} (h₁ : ∀ a b, w 1 a b = 1)
    (h₂ : ∀ a b, w a 1 b = 1) (h₃ : ∀ a b, w a b 1 = 1) (u : G) :
    vertexPhase w u u u 1 1 = (w u u⁻¹ u)⁻¹ := by
  simp [vertexPhase, h₁, h₂, h₃]

end LatticeConjectures.LevinWen
