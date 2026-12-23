/-
The angles at the corners of a triangulated sphere of circles.
-/
import Canon.Lemmas.Geometry.CirclePattern.Development
import Canon.Lemmas.Geometry.CirclePattern.Shrinking

/-!
# Corner angles of a circle pattern

Circles at the vertices of a triangulated sphere, meeting at exterior angles `θ` along edges,
give each corner an angle between centres.

## Main definitions and results

* `CirclePattern.Sphere.cornerAt`: the angle at the start of a dart.
* `CirclePattern.Sphere.cornerAt_sum`: the angles of a face sum to `π`.
* `CirclePattern.Sphere.share_eq_sum_cornerAt`: the share of a vertex in a face.
-/

noncomputable section

open Real Set
open scoped Real

namespace CirclePattern

namespace Sphere

variable {V F : Type*} [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F]
  (S : Sphere V F)

/-- The angle at the start of a dart, between the centres of the circles of its face. -/
def cornerAt (θ : V → V → ℝ) (r : V → ℝ) (d : F × Fin 3) : ℝ :=
  CirclePattern.corner (Real.cos (θ (S.head d) (S.head (next d)))) (Real.cos (θ (S.tail d) (S.head (next d))))
    (Real.cos (θ (S.tail d) (S.head d))) (r (S.tail d)) (r (S.head d)) (r (S.head (next d)))

variable {S} {θ : V → V → ℝ} {r : V → ℝ}

omit [DecidableEq V] [DecidableEq F] in
/-- A corner angle lies strictly between `0` and `π`. -/
theorem cornerAt_mem (hθ : ∀ u v, θ u v ∈ Icc 0 (π / 2)) (hr : ∀ v, 0 < r v) (d : F × Fin 3) :
    S.cornerAt θ r d ∈ Ioo (0 : ℝ) π :=
  corner_mem_Ioo (cos_mem_Icc (hθ _ _)) (cos_mem_Icc (hθ _ _)) (cos_mem_Icc (hθ _ _))
    (hr _) (hr _) (hr _)

omit [DecidableEq V] [DecidableEq F] in
/-- The corner angles of a face sum to `π`. -/
theorem cornerAt_sum (hθ : ∀ u v, θ u v ∈ Icc 0 (π / 2)) (hsymm : ∀ u v, θ u v = θ v u)
    (hr : ∀ v, 0 < r v) (f : F) :
    S.cornerAt θ r (f, 0) + S.cornerAt θ r (f, 1) + S.cornerAt θ r (f, 2) = π := by
  have e := corner_add_corner_add_corner (cos_mem_Icc (hθ (S.corner f 1) (S.corner f 2)))
    (cos_mem_Icc (hθ (S.corner f 0) (S.corner f 2)))
    (cos_mem_Icc (hθ (S.corner f 0) (S.corner f 1))) (hr (S.corner f 0)) (hr (S.corner f 1))
    (hr (S.corner f 2))
  simp only [cornerAt, tail, head, next]
  convert e using 3 <;>
    simp [hsymm (S.corner f 2) (S.corner f 0), hsymm (S.corner f 1) (S.corner f 0),
      hsymm (S.corner f 2) (S.corner f 1)]

omit [DecidableEq F] in
/-- The share of a vertex in a face is the sum of the corner angles there. -/
theorem share_eq_sum_cornerAt (hsymm : ∀ u v, θ u v = θ v u) (f : F) (v : V) :
    share {v} θ r (S.corner f 0, S.corner f 1, S.corner f 2) =
      ∑ i : Fin 3, if S.corner f i = v then S.cornerAt θ r (f, i) else 0 := by
  simp only [share, Fin.sum_univ_three, Finset.mem_singleton, cornerAt, tail, head, next]
  congr 2 <;> simp [hsymm (S.corner f 2) (S.corner f 0), hsymm (S.corner f 1) (S.corner f 0),
    hsymm (S.corner f 2) (S.corner f 1)]

end Sphere

end CirclePattern
