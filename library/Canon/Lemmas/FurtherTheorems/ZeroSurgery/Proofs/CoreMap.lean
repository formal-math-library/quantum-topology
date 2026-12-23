/-
The map on the edge of a piece that a map on its filling gives.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.OneCap
import Canon.Surgery.ZeroSurgery.Proofs.GenusBound

/-!
# The map of a filling on the edge of the piece

On the core of the edge a map on a filling of one suture is read in the piece; inside the annulus
about the filled suture it is minus one, as on the two discs.

## Main definitions

* `FurtherTheorems.ZeroSurgery.edgeMap`
-/

noncomputable section

open Set

namespace FurtherTheorems.ZeroSurgery

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {ι : N → M} {P : Canon.Sutured.Piece N} {c : Circle × ℝ → N} {α : M → ℂ}

open Classical in
omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- The map `α` on the filling read in the piece, minus one inside the annulus `c`. -/
def edgeMap (ι : N → M) (c : Circle × ℝ → N) (α : M → ℂ) (y : N) : ℂ :=
  if y ∈ c '' (univ ×ˢ Ioo (-1) 1) then -1 else α (ι y)

/-- On the core it is the map on the filling. -/
theorem edgeMap_of_mem {y : N} (hy : y ∈ coreEdge P c) : edgeMap ι c α y = α (ι y) :=
  if_neg hy.2

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- Inside the annulus it is minus one. -/
theorem edgeMap_annulus {z : Circle} {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    edgeMap ι c α (c (z, t)) = -1 :=
  if_pos (mem_image_of_mem c (mk_mem_prod (mem_univ z) ht))

end FurtherTheorems.ZeroSurgery
