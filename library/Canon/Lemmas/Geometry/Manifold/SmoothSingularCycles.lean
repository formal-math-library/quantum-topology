/-
Cycles and boundaries of the smooth singular chain complex of a manifold.
-/
import Canon.Geometry.Manifold.SmoothSingularChains
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Cycles of the smooth singular chain complex

The cycles of `Manifold.smoothSingularChainComplex I M` in degree `k` are, through the inclusion
`iCycles`, the chains of degree `k` with zero boundary, and all chains for `k = 0`.  The boundary
of a smooth singular simplex is the alternating sum of its faces; the faces of a constant
simplex are constant, and the boundary of a simplex of dimension one is its end point minus its
starting point.
-/

open CategoryTheory
open scoped Manifold ContDiff

universe u

namespace Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type u) [TopologicalSpace M] [ChartedSpace H M]

namespace SmoothSimplex

/-- The constant smooth singular `k`-simplex at a point `p` of `M`. -/
def const (k : ℕ) (p : M) : SmoothSimplex I M k :=
  ⟨fun _ => p, Set.univ, fun _ => p, isOpen_univ, Set.subset_univ _, contMDiffOn_const,
    fun _ => rfl⟩

variable {I M}

/-- The constant simplex at `p` takes the value `p` at every point of the standard simplex. -/
theorem const_apply (k : ℕ) (p : M) (x : stdSimplex ℝ (Fin (k + 1))) :
    (const I M k p).1 x = p :=
  rfl

/-- The faces of a constant simplex are constant. -/
theorem comap_const {k m : ℕ} (f : Fin (m + 1) → Fin (k + 1)) (p : M) :
    (const I M k p).comap f = const I M m p :=
  rfl

/-- A smooth singular simplex of dimension zero is determined by its value at the vertex. -/
theorem eq_const_zero (σ : SmoothSimplex I M 0) :
    σ = const I M 0 (σ.1 (stdSimplex.vertex 0)) :=
  have : Subsingleton (stdSimplex ℝ (Fin (0 + 1))) :=
    inferInstanceAs (Subsingleton (stdSimplex ℝ (Fin 1)))
  Subtype.ext (funext fun _ => congrArg σ.1 (Subsingleton.elim _ _))

/-- The face of `σ` opposite the vertex `e_i` sends the vertices `e_0, …, e_k`, in order, to the
values of `σ` at the vertices other than `e_i`. -/
theorem comap_succAbove_vertex {k : ℕ} (σ : SmoothSimplex I M (k + 1)) (i : Fin (k + 2))
    (j : Fin (k + 1)) :
    (σ.comap i.succAbove).1 (stdSimplex.vertex j) = σ.1 (stdSimplex.vertex (i.succAbove j)) :=
  congrArg σ.1 (stdSimplex.map_vertex _ _)

/-- The unit interval as a smooth singular simplex of dimension one of the real line: the path
from `0` at the vertex `e_0` to `1` at the vertex `e_1`, given by the barycentric coordinate of
`e_1`. -/
def unitPath : SmoothSimplex 𝓘(ℝ, ℝ) ℝ 1 :=
  ⟨fun x => x.1 1, Set.univ, fun x => x 1, isOpen_univ, Set.subset_univ _,
    (contDiff_apply ℝ ℝ (1 : Fin 2)).contMDiff.contMDiffOn, fun _ => rfl⟩

/-- The simplex `unitPath` takes at a point `x` of the standard simplex the barycentric coordinate
`x 1`. -/
theorem unitPath_apply (x : stdSimplex ℝ (Fin 2)) : unitPath.1 x = x.1 1 :=
  rfl

/-- The simplex `unitPath` takes the value `0` at the vertex `0`. -/
theorem unitPath_vertex_zero : unitPath.1 (stdSimplex.vertex 0) = 0 := by
  simp [unitPath]

/-- The simplex `unitPath` takes the value `1` at the vertex `1`. -/
theorem unitPath_vertex_one : unitPath.1 (stdSimplex.vertex 1) = 1 := by
  simp [unitPath]

end SmoothSimplex

namespace smoothSingularChainComplex

variable [IsManifold I ∞ M]

/-- The boundary of a smooth singular simplex is the alternating sum of its faces. -/
theorem d_hom_single (k : ℕ) (σ : SmoothSimplex I M (k + 1)) :
    ((smoothSingularChainComplex I M).d (k + 1) k).hom (Finsupp.single σ 1) =
      ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (σ.comap i.succAbove) (1 : ℤ) := by
  have h1 : ((smoothSingularChainComplex I M).d (k + 1) k).hom =
      (∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • (smoothSingularChains I M).δ i).hom :=
    congrArg ModuleCat.Hom.hom (AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq _ k)
  have h2 : (∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • (smoothSingularChains I M).δ i).hom =
      ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • ((smoothSingularChains I M).δ i).hom := by
    rw [ModuleCat.hom_sum]
    exact Finset.sum_congr rfl fun i _ => ModuleCat.hom_zsmul _ _
  refine (LinearMap.congr_fun (h1.trans h2) _).trans ?_
  change (∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) •
    (Finsupp.lmapDomain ℤ ℤ (SmoothSimplex.comap i.succAbove) :
      (SmoothSimplex I M (k + 1) →₀ ℤ) →ₗ[ℤ] (SmoothSimplex I M k →₀ ℤ)))
        (Finsupp.single σ 1) = _
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]

/-- The boundary of a smooth singular simplex of dimension one is its end point minus its
starting point. -/
theorem d_hom_single_one (σ : SmoothSimplex I M 1) :
    ((smoothSingularChainComplex I M).d 1 0).hom (Finsupp.single σ 1) =
      Finsupp.single (SmoothSimplex.const I M 0 (σ.1 (stdSimplex.vertex 1))) 1 -
        Finsupp.single (SmoothSimplex.const I M 0 (σ.1 (stdSimplex.vertex 0))) 1 := by
  rw [d_hom_single, Fin.sum_univ_two, (σ.comap (Fin.succAbove 0)).eq_const_zero,
    (σ.comap (Fin.succAbove 1)).eq_const_zero, σ.comap_succAbove_vertex,
    σ.comap_succAbove_vertex]
  simp
  exact (sub_eq_add_neg _ _).symm

/-- A constant simplex of dimension one has boundary zero. -/
theorem d_hom_single_const_one (p : M) :
    ((smoothSingularChainComplex I M).d 1 0).hom
      (Finsupp.single (SmoothSimplex.const I M 1 p) 1) = 0 := by
  rw [d_hom_single_one]
  exact sub_self _

/-- The boundary of the constant simplex of dimension two at `p` is the constant simplex of
dimension one at `p`. -/
theorem d_hom_single_const_two (p : M) :
    ((smoothSingularChainComplex I M).d 2 1).hom
      (Finsupp.single (SmoothSimplex.const I M 2 p) 1) =
      Finsupp.single (SmoothSimplex.const I M 1 p) 1 := by
  rw [d_hom_single]
  simp [Fin.sum_univ_three, SmoothSimplex.comap_const]
  rfl

/-- The inclusion of the cycles in the chains is injective. -/
theorem iCycles_injective (k : ℕ) :
    Function.Injective ((smoothSingularChainComplex I M).iCycles k).hom :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

/-- The chain underlying the cycle `∂B` is the boundary of `B`. -/
theorem iCycles_toCycles (k : ℕ) (B : SmoothSimplex I M (k + 1) →₀ ℤ) :
    ((smoothSingularChainComplex I M).iCycles k).hom
      (((smoothSingularChainComplex I M).toCycles (k + 1) k).hom B) =
      ((smoothSingularChainComplex I M).d (k + 1) k).hom B :=
  congrArg (fun f => f.hom B) ((smoothSingularChainComplex I M).toCycles_i (k + 1) k)

end smoothSingularChainComplex

/-- In a chain complex of abelian groups, an element killed by the differential is the image of
a cycle. -/
theorem exists_iCycles_hom_eq {K : ChainComplex (ModuleCat.{u} ℤ) ℕ} {i j : ℕ}
    (hj : (ComplexShape.down ℕ).next i = j) (c : K.X i) (hc : (K.d i j).hom c = 0) :
    ∃ z : K.cycles i, (K.iCycles i).hom z = c := by
  subst hj
  have hg : (K.sc i).g.hom c = 0 := hc
  exact ⟨(K.sc i).moduleCatCyclesIso.inv.hom ⟨c, hg⟩,
    congrArg (fun f => f.hom ⟨c, hg⟩) (K.sc i).moduleCatCyclesIso_inv_iCycles⟩

namespace smoothSingularChainComplex

variable [IsManifold I ∞ M]

/-- A smooth singular chain of positive degree with zero boundary is a cycle. -/
theorem exists_iCycles_eq_succ (k : ℕ) (c : SmoothSimplex I M (k + 1) →₀ ℤ)
    (hc : ((smoothSingularChainComplex I M).d (k + 1) k).hom c = 0) :
    ∃ z : (smoothSingularChainComplex I M).cycles (k + 1),
      ((smoothSingularChainComplex I M).iCycles (k + 1)).hom z = c :=
  exists_iCycles_hom_eq (K := smoothSingularChainComplex I M) (ChainComplex.next_nat_succ k) c hc

/-- Every smooth singular chain of degree zero is a cycle. -/
theorem exists_iCycles_eq_zero (c : SmoothSimplex I M 0 →₀ ℤ) :
    ∃ z : (smoothSingularChainComplex I M).cycles 0,
      ((smoothSingularChainComplex I M).iCycles 0).hom z = c := by
  refine exists_iCycles_hom_eq (K := smoothSingularChainComplex I M) ChainComplex.next_nat_zero
    c ?_
  rw [(smoothSingularChainComplex I M).shape 0 0 (by simp)]
  rfl

end smoothSingularChainComplex

end Manifold
