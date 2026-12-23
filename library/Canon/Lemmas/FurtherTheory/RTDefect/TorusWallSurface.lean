/-
The flat torus with a wall along a circle, as defect surfaces.
-/
import Canon.DefectTQFT.RTDefect.Surface
import Canon.Lemmas.Bordism.TorusIntersectionForm
import Canon.Lemmas.DefectTQFT.RTDefect.OrderingSwap
import Canon.Lemmas.EulerStructure.TorusGridCanonical
import Canon.Lemmas.FurtherTheory.RTDefect.TorusWallComplex
import Canon.Lemmas.Manifold.Orientation.Descent

/-!
# Defect surfaces of genus one

The flat torus, triangulated by the grid of nine squares with their diagonals, with a wall along
the circle of the first column and one region on both of its sides, is a defect surface for every
line in its first cohomology: these surfaces differ only in their Lagrangian subspaces.

## Main definitions

* `FurtherTheory.RTDefect.torusWallSurface hx hu`: that defect surface with the line of `u`.

## Main results

* `FurtherTheory.RTDefect.isRealisation_torusWallComplex`: the grid is triangulated in the torus,
  with the signs of the standard orientation.
-/

open scoped Manifold ContDiff
open Finset
open DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect AbstractSimplicialComplex
open Manifold.FlatTorus (proj periodForm isLagrangian_periodForm_span_singleton)

noncomputable section

universe u

namespace FurtherTheory.RTDefect

/-- The corner coordinate of a vertex in the square `i`, `j`: whether it is in the column
`i + 1`, and whether in the row `j + 1`. -/
def squareCorner (i j : Fin 3) (k : Fin 9) : Fin 2 → ℤ :=
  ![if gridCol k = i + 1 then 1 else 0, if gridRow k = j + 1 then 1 else 0]

/-- The determinant of the two sides from the first vertex of a listed triangle of the square
`i`, `j`. -/
def squareDet (i j : Fin 3) (a : Fin 3 → Fin 9) : ℤ :=
  (squareCorner i j (a 1) 0 - squareCorner i j (a 0) 0) *
      (squareCorner i j (a 2) 1 - squareCorner i j (a 0) 1) -
    (squareCorner i j (a 2) 0 - squareCorner i j (a 0) 0) *
      (squareCorner i j (a 1) 1 - squareCorner i j (a 0) 1)

/-- The image in the plane of a vertex, less the corner of the square, is a third of its corner
coordinates. -/
theorem gridLinear_single (i j : Fin 3) (k : Fin 9) :
    gridLinear i j (Pi.single k 1) =
      WithLp.toLp 2 fun m => (squareCorner i j k m : ℝ) / 3 := by
  have h : (Pi.single k 1 : Fin 9 → ℝ) = Pi.single (gridVertex (gridCol k) (gridRow k)) 1 := by
    rw [gridVertex_gridCol_gridRow]
  rw [h, gridLinear_apply, gridColWeight_single, gridRowWeight_single]
  ext m
  fin_cases m <;> simp [squareCorner, eq_comm]

/-- A listing of a triangle of the square `i`, `j` with positive determinant is a positive
ordering in the oriented torus. -/
theorem isPositiveOrdering_torusGrid {i j : Fin 3} {a : Fin 3 → Fin 9} (ha : Function.Injective a)
    (h : univ.image a ⊆ gridLower i j ∨ univ.image a ⊆ gridUpper i j)
    (hdet : 0 < squareDet i j a) :
    Manifold.torusGridTriangulation.IsPositiveOrdering (Manifold.FlatTorus.orientation 2) a := by
  have hs : univ.image a ∈ torusGrid.faces := ⟨univ_nonempty.image a, i, j, h⟩
  let g : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun k => gridLinear i j (Pi.single (a k) 1)
  let c : EuclideanSpace ℝ (Fin 2) :=
    g 0 + WithLp.toLp 2 ![(((i : ℕ) : ℝ)) / 3, (((j : ℕ) : ℝ)) / 3]
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.proj (0 : Fin 2)).smulRight (g 1 - g 0) +
      (EuclideanSpace.proj (1 : Fin 2)).smulRight (g 2 - g 0)
  have hL : 0 < LinearMap.det (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
    have e : (squareDet i j a : ℝ) / 9 = (g 1 - g 0) 0 * (g 2 - g 0) 1 -
        (g 2 - g 0) 0 * (g 1 - g 0) 1 := by
      simp only [g, gridLinear_single, squareDet]
      push_cast
      simp
      ring
    have h0 : (0 : ℝ) < (squareDet i j a : ℝ) / 9 := div_pos (mod_cast hdet) (by norm_num)
    rw [e] at h0
    simpa [LinearMap.toMatrix_apply, L] using h0
  refine ⟨ha, hs, fun t => proj (L t.1 + c), fun t => ?_, fun t => ?_⟩
  · let y : torusGrid.stdRealization :=
      ⟨stdSimplex.map a (TriangulationB.barycentric t),
        torusGrid.map_mem_realization a hs (fun k => mem_image_of_mem a (mem_univ k)) _⟩
    have hy : ∀ c r, (c = i + 2 ∨ r = j + 2) → y.1 (gridVertex c r) = 0 := by
      intro c r hcr
      change (stdSimplex.map a _ : Fin 9 → ℝ) _ = 0
      rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
      refine Finset.sum_eq_zero fun k hk => absurd (mem_filter.1 hk).2 fun e => ?_
      have hk' : gridVertex c r ∈ univ.image a := mem_image.2 ⟨k, mem_univ k, e⟩
      rcases h with h | h
      · exact gridVertex_notMem_gridLower hcr (h hk')
      · exact gridVertex_notMem_gridUpper hcr (h hk')
    obtain ⟨-, -, hc, -, -, hr⟩ := gridWeight_of_square hy
    refine Eq.trans (congrArg proj ?_) (torusGridToTorus_eq y hc hr).symm
    have hsum : y.1 = ∑ k, (TriangulationB.barycentric t : Fin 3 → ℝ) k • Pi.single (a k) 1 := by
      funext v
      change (stdSimplex.map a _ : Fin 9 → ℝ) v = _
      rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_apply,
        Finset.sum_filter]
      exact Finset.sum_congr rfl fun k _ => by simp [Pi.single_apply, eq_comm]
    rw [gridAffine_eq, hsum, map_sum, Fin.sum_univ_three, map_smul, map_smul, map_smul]
    change L t.1 + c = (1 - ∑ k, t.1 k) • g 0 + t.1 0 • g 1 + t.1 1 • g 2 + _
    simp only [L, c, Fin.sum_univ_two]
    simp
    module
  · have hd : MDifferentiableAt (𝓡 2) (𝓡 2) (fun z => L z + c) t.1 :=
      (L.differentiableAt.add_const c).mdifferentiableAt
    have hp : MDifferentiableAt (𝓡 2) (𝓡 2) proj (L t.1 + c) :=
      (Manifold.FlatTorus.contMDiff_proj 1 _).mdifferentiableAt one_ne_zero
    have hf : mfderiv (𝓡 2) (𝓡 2) (fun z => proj (L z + c)) t.1 = L :=
      (mfderiv_comp (g := proj) (f := fun z => L z + c) t.1 hp hd).trans
        ((congrArg₂ ContinuousLinearMap.comp (Manifold.FlatTorus.mfderiv_proj _)
          ((L.hasFDerivAt.add_const c).hasMFDerivAt.mfderiv)).trans
            (ContinuousLinearMap.id_comp L))
    exact Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.preservesAt_of_det_mfderiv_pos (o := Manifold.Orientation.euclidean 2)
        (o₂ := Manifold.FlatTorus.orientation 2) rfl
        (Manifold.FlatTorus.orientation_toFun _ t.1) hf hL)
      ((Manifold.Orientation.euclidean 2).restrictOpens_preserves _ t) (hp.comp t.1 hd)
      ((contMDiff_subtype_val (n := 1) t).mdifferentiableAt one_ne_zero)

/-- An increasingly listed triangle of the grid is in the region, and its sign is that of its
determinant in the square. -/
theorem torusSign_triangle : ∀ a b c : Fin 9, a < b → b < c → ∀ i j : Fin 3,
    (({a, b, c} : Finset (Fin 9)) ⊆ gridLower i j ∨ {a, b, c} ⊆ gridUpper i j) →
      torusShade {a.val, b.val, c.val} = some (regionShade true) ∧
        (torusSign {a.val, b.val, c.val} = 1 ∧ 0 < squareDet i j ![a, b, c] ∨
          torusSign {a.val, b.val, c.val} = -1 ∧ 0 < squareDet i j ![a, c, b]) := by
  decide +kernel

variable {D : DefectData.{u} 3} (x : D.Label 2) (a : D.Label 3)

/-- The grid with its wall is triangulated in the flat torus, with the signs of the standard
orientation. -/
theorem isRealisation_torusWallComplex :
    IsRealisation (torusWallComplex.mapLabel (shadeMap x a a)) Manifold.torusGridTriangulation
      Fin.val (Manifold.FlatTorus.orientation 2) 2 := by
  refine ⟨⟨le_rfl, fun s hs => torusGridHomeomorph_smooth 1 hs⟩, Fin.val_injective, fun s => ?_,
    fun t ht => ?_, fun b hb hs => ?_⟩
  · rw [faces_mapLabel, mem_faces_torusWallComplex]
    exact and_congr image_nonempty.symm (exists₂_congr fun i j =>
      or_congr (image_subset_image_iff Fin.val_injective).symm
        (image_subset_image_iff Fin.val_injective).symm)
  · rw [faces_mapLabel] at ht
    exact fun k hk => ⟨⟨k, mem_range.1 (liesIn_torusWallComplex t ht hk)⟩, rfl⟩
  · obtain ⟨-, i, j, hij⟩ := hs
    have himg : univ.image b = ({b 0, b 1, b 2} : Finset (Fin 9)) := by
      ext k
      simp [Fin.exists_fin_succ, eq_comm]
      exact (mem_insert.trans (or_congr Iff.rfl (mem_insert.trans
        (or_congr Iff.rfl mem_singleton)))).symm
    have himg' : univ.image (Fin.val ∘ b) = ({(b 0).val, (b 1).val, (b 2).val} : Finset ℕ) := by
      ext k
      simp [Fin.exists_fin_succ, eq_comm]
    obtain ⟨hl, hsign⟩ := torusSign_triangle (b 0) (b 1) (b 2) (hb (by decide : (0 : Fin 3) < 1))
      (hb (by decide : (1 : Fin 3) < 2)) i j (himg ▸ hij)
    have hcard : ({(b 0).val, (b 1).val, (b 2).val} : Finset ℕ).card = 3 := by
      rw [← himg', card_image_of_injective _ hb.injective]
      rfl
    change HasSimplexSign _ _ b (torusWallComplex.orient (univ.image (Fin.val ∘ b)))
    rw [himg', hasSigns_torusWallComplex _ ⟨_, hl, by rw [hcard]; rfl⟩]
    have hb' : Function.Injective b := fun k l h => hb.injective (congrArg Fin.val h)
    rcases hsign with ⟨h, hd⟩ | ⟨h, hd⟩ <;> rw [h] <;> unfold HasSimplexSign
    · rw [if_pos rfl]
      exact isPositiveOrdering_torusGrid hb' hij
        (show 0 < squareDet i j b from by
          rwa [show (![b 0, b 1, b 2] : Fin 3 → Fin 9) = b by funext k; fin_cases k <;> rfl] at hd)
    · rw [if_neg (by decide : ¬ (-1 : ℤˣ) = 1)]
      refine isPositiveOrdering_neg_of_comp_swap
        (i := (0 : Fin 2)) (j := 1) (by decide) (isPositiveOrdering_torusGrid (i := i) (j := j)
          (hb'.comp (Equiv.injective _)) ?_ ?_)
      · have e : ∀ σ : Equiv.Perm (Fin 3), univ.image (b ∘ σ) = univ.image b := fun σ =>
          image_image.symm.trans (congrArg (image b) (image_univ_equiv σ))
        exact (e (Equiv.swap (Fin.succ 0) (Fin.succ 1))).symm ▸ hij
      · rwa [show (![b 0, b 2, b 1] : Fin 3 → Fin 9) =
          b ∘ Equiv.swap (Fin.succ (0 : Fin 2)) (Fin.succ 1) by
            funext k; fin_cases k <;> rfl] at hd

variable {x a}

/-- The flat torus with the wall `x` along a circle, the region `a` elsewhere and the line of the
class `v` as Lagrangian subspace. -/
def torusWallSurface (hx : D.adjacency 2 x 1 = Class.mk (twoPointSphere a a))
    {v : AlgebraicTopology.singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1} (hv : v ≠ 0) :
      DefectSurface D where
  toExtendedSurface :=
    ⟨BordismB.flatTorus, Submodule.span ℝ {v}, periodForm ℝ,
      BordismB.isIntersectionForm_flatTorus_periodForm ℝ,
      isLagrangian_periodForm_span_singleton hv⟩
  shape := torusWallObj hx
  triangulation := Manifold.torusGridTriangulation
  vertex k := k.val
  isRealisation := isRealisation_torusWallComplex x a

end FurtherTheory.RTDefect

end
