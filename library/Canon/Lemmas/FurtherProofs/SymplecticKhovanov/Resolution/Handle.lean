/-
The resolution of a crossing: a bundle of spheres with a handle.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Cluster.BlockSphere
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.Arcs
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.Basic

/-!
# Handles

Three points `-η`, `0`, `η` are close together.  The small spheres over the two segments between them
meet in the points over `0`.  In the product with a plane a handle joins the product of the one with
the real axis to that of the other with the imaginary axis.  The matrices of the spheres have the entry
`a` along the kernel of a projection, and `u`, between `-1` and `1`, is the height on the sphere.

## Main definitions

* `SymplecticKhovanov.IsCross cap rise`, `SymplecticKhovanov.crossSpace`: the shape of the handle.
* `SymplecticKhovanov.Handle`, `SymplecticKhovanov.IsHandle η H`: the functions that describe it.
* `SymplecticKhovanov.crossMatrix P N a e q`: matrices with the entries `a` and `e`.
* `SymplecticKhovanov.handleSet`: the handle over a subset of the product with planes.
-/

open Set Metric SeidelSmith Filter
open scoped ContDiff ComplexConjugate InnerProductSpace

noncomputable section

namespace SymplecticKhovanov

/-- The surface `t ^ 2 + 1 = cap u + rise s`, for `u` between `-1` and `1`, is a strip with two ends
for `t` below zero and two for `t` above. -/
structure IsCross (cap rise : ℝ → ℝ) : Prop where
  contDiff_cap : ContDiff ℝ ∞ cap
  contDiff_rise : ContDiff ℝ ∞ rise
  cap_neg_one : cap (-1) = 0
  two_le_cap_one : 2 ≤ cap 1
  deriv_cap_pos : ∀ u ∈ Icc (-1 : ℝ) 1, 0 < deriv cap u
  rise_zero : rise 0 = 0
  rise_neg : ∀ s, rise (-s) = rise s
  deriv_rise_nonneg : ∀ s, 0 ≤ s → 0 ≤ deriv rise s
  deriv_rise_ne_zero : ∀ s, rise s ≠ 0 → deriv rise s ≠ 0
  tendsto_rise : Tendsto rise atTop atTop

/-- The points `(p, v, s, t)` over the subset `V`, with a point `v` of the sphere at the height
`⟪ν p, v⟫` over the direction `ν p`. -/
def crossSpace {F : Type*} (cap rise : ℝ → ℝ) (ν : F → EuclideanSpace ℝ (Fin 3)) (V : Set F) :
    Set (F × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ) :=
  {x | x.1 ∈ V ∧ ‖x.2.1‖ = 1 ∧ x.2.2.2 ^ 2 + 1 = cap ⟪ν x.1, x.2.1⟫_ℝ + rise x.2.2.1}

/-- The functions that describe a handle, of the height `u`, the time `t` and a coordinate `s` of the
plane. -/
structure Handle where
  /-- The entry of the matrix at `(u, t)`. -/
  entry : ℝ × ℝ → ℂ
  /-- The factor of its mixed blocks. -/
  block : ℝ × ℝ → ℂ
  /-- The side on which the plane is at the time `t`, from `-1` to `1`. -/
  side : ℝ → ℝ
  /-- The distance from the diagonal in the plane. -/
  spread : ℝ → ℝ
  cap : ℝ → ℝ
  rise : ℝ → ℝ

namespace Handle

variable (H : Handle)

/-- The coordinate in the plane. -/
def plane (s t : ℝ) : ℂ :=
  (1 + Complex.I) * (s + H.side t * H.spread s * Complex.I)

/-- The points `(u, s, t)` of the handle. -/
def surface : Set (ℝ × ℝ × ℝ) :=
  {x | x.1 ∈ Icc (-1) 1 ∧ x.2.2 ^ 2 + 1 = H.cap x.1 + H.rise x.2.1}

/-- The arc over which the spheres over the origin of the plane lie. -/
def arc : Set ℂ :=
  {x | ∃ u ∈ Icc (-1 : ℝ) 1, ∃ t, t ^ 2 + 1 = H.cap u ∧ x = -H.entry (u, t)}

end Handle

/-- The functions `H` describe a handle for the points `-η`, `0`, `η`. -/
structure IsHandle (η : ℝ) (H : Handle) : Prop extends IsCross H.cap H.rise where
  contDiff_entry : ContDiff ℝ ∞ H.entry
  contDiff_block : ContDiff ℝ ∞ H.block
  contDiff_side : ContDiff ℝ ∞ H.side
  contDiff_spread : ContDiff ℝ ∞ H.spread
  /-- The plane. -/
  abs_side_le : ∀ t, |H.side t| ≤ 1
  side_eq : ∀ t, 1 ≤ t → H.side t = 1 ∧ H.side (-t) = -1
  spread_mem : ∀ s, s * H.spread s ∈ Icc 0 (s ^ 2)
  exists_inner : ∃ ρ > 0, ∀ s, |s| ≤ ρ → H.spread s = 0 ∧ H.rise s = 0
  exists_outer : ∃ r > 0, ∀ s, r ≤ |s| → H.spread s = s ∧ 2 ≤ H.rise s
  /-- The matrices. -/
  sq_block : ∀ u ∈ Icc (-1 : ℝ) 1, ∀ t, H.cap u ≤ t ^ 2 + 1 → H.block (u, t) ≠ 0 ∧
    H.block (u, t) ^ 2 * (1 - u ^ 2) = H.entry (u, t) * (H.entry (u, t) ^ 2 - η ^ 2)
  norm_le : ∀ u ∈ Icc (-1 : ℝ) 1, ∀ t, H.cap u ≤ t ^ 2 + 1 →
    ‖H.entry (u, t)‖ ≤ η ∧ ‖H.block (u, t)‖ ≤ η
  entry_eq : ∀ u t, 1 ≤ t → H.entry (u, t) = (η / 2 * (1 + u) : ℝ) ∧
    H.entry (u, -t) = (-(η / 2 * (1 + u)) : ℝ)
  /-- Over the origin of the plane: an arc that passes above zero. -/
  exists_graph : ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, 0 ≤ f x) ∧ 0 < f 0 ∧
    (∃ ρ < η, ∀ x, ρ ≤ |x| → f x = 0) ∧ H.arc = graphArc f (-η) η
  /-- The surface is embedded by the entry and the plane. -/
  injOn : InjOn (fun x : ℝ × ℝ × ℝ => (H.entry (x.1, x.2.2), H.plane x.2.1 x.2.2)) H.surface
  immersive : ∀ x ∈ H.surface, ∀ w : ℝ × ℝ × ℝ,
    2 * x.2.2 * w.2.2 = deriv H.cap x.1 * w.1 + deriv H.rise x.2.1 * w.2.1 →
    fderiv ℝ H.entry (x.1, x.2.2) (w.1, w.2.2) = 0 →
    fderiv ℝ (fun z : ℝ × ℝ => H.plane z.1 z.2) x.2 w.2 = 0 → w = 0
  /-- It is exact for the forms that the potentials induce. -/
  exact : ∃ k : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ k ∧ ∀ x ∈ H.surface, ∀ w : ℝ × ℝ × ℝ,
    2 * x.2.2 * w.2.2 = deriv H.cap x.1 * w.1 + deriv H.rise x.2.1 * w.2.1 →
    2 * (conj (H.entry (x.1, x.2.2)) * fderiv ℝ H.entry (x.1, x.2.2) (w.1, w.2.2)).im +
      2 * (conj (H.entry (x.1, x.2.2) ^ 2 - η ^ 2) * (2 * H.entry (x.1, x.2.2) *
        fderiv ℝ H.entry (x.1, x.2.2) (w.1, w.2.2))).im +
      4 * (1 - x.1 ^ 2) * (conj (H.block (x.1, x.2.2)) *
        fderiv ℝ H.block (x.1, x.2.2) (w.1, w.2.2)).im +
      (conj (H.plane x.2.1 x.2.2) *
        fderiv ℝ (fun z : ℝ × ℝ => H.plane z.1 z.2) x.2 w.2).im / 2 = fderiv ℝ k x w

/-- The matrix with the entries `a` and `e` on the kernel and the image of `P` and the mixed blocks of
`N`, multiplied with `q`. -/
def crossMatrix (P N : Matrix (Fin 2) (Fin 2) ℂ) (a e q : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  a • (1 - P) + e • P + q • (P * N * (1 - P) + (1 - P) * N * P)

variable {E₀ E : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {N : ℕ}

/-- The matrix of the handle at a point `v` of the sphere and the time `t`; if `ε` is false, the entry
has the other sign. -/
def handleMatrix (ε : Bool) (η : ℝ) (H : Handle) (P : Matrix (Fin 2) (Fin 2) ℂ)
    (v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  crossMatrix P (splitPauli P v) ((if ε then 1 else -1) * H.entry (splitEntry P v, t))
    (H.entry (splitEntry P v, t) ^ 2 - η ^ 2)
    ((if ε then 1 else Complex.I) * H.block (splitEntry P v, t))

/-- The handle over the subset `V` of a product with `N` planes, in coordinates `Ψ` with matrices. -/
def handleSet (ε : Bool) (η : ℝ) (H : Handle) (P : E₀ → Matrix (Fin 2) (Fin 2) ℂ)
    (Ψ : E₀ × Matrix (Fin 2) (Fin 2) ℂ → E) (V : Set (PlaneSpace E₀ N)) :
    Set (PlaneSpace E (N + 1)) :=
  {w | ∃ p ∈ V, ∃ v ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ∃ s t,
    (splitEntry (P p.fst) v, s, t) ∈ H.surface ∧
      w = planePoint (Ψ (p.fst, handleMatrix ε η H (P p.fst) v t))
        (Fin.snoc (α := fun _ => ℂ) p.snd (H.plane s t))}

end SymplecticKhovanov
