/-
Vertices of polyhedra cut out by functionals with integral values on a lattice.
-/
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Vertices of polytopes and of rational polyhedra

A polytope, the convex hull of a finite set, is the convex hull of its vertices.  A polyhedron cut
out by finitely many inequalities `|ℓ x| ≤ 1`, with functionals `ℓ` that take integral values on a
lattice, may have no vertex at all, but it has finitely many and each of them is a rational point: a
positive multiple of it lies in the lattice.

## Main results

* `FurtherTheorems.ThurstonNorm.convexHull_extremePoints_of_finite`: a polytope is the convex hull of
  its vertices.
* `FurtherTheorems.ThurstonNorm.finite_extremePoints`: a polyhedron has finitely many vertices.
* `FurtherTheorems.ThurstonNorm.exists_smul_mem_span_int_of_mem_extremePoints`: the vertices of a
  polyhedron with integral coefficients are rational.
-/

open scoped Topology

namespace FurtherTheorems.ThurstonNorm

/-- The convex hull of a finite set of vectors is the convex hull of its extreme points. -/
theorem convexHull_extremePoints_of_finite {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] {P : Set W} (hP : P.Finite) :
    convexHull ℝ ((convexHull ℝ P).extremePoints ℝ) = convexHull ℝ P := by
  let e := (Module.finBasis ℝ W).equivFun
  refine e.injective.image_injective ?_
  have himg : ∀ s : Set W, e '' convexHull ℝ s = convexHull ℝ (e '' s) := fun s =>
    e.toLinearMap.image_convexHull s
  have hfin : (e '' P).Finite := hP.image e
  rw [himg, image_extremePoints, himg]
  have hext : ((convexHull ℝ (e '' P)).extremePoints ℝ).Finite :=
    hfin.subset extremePoints_convexHull_subset
  rw [← (hext.isClosed_convexHull ℝ).closure_eq]
  exact closure_convexHull_extremePoints (hfin.isCompact_convexHull ℝ) (convex_convexHull ℝ _)

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Finite ι] {ℓ : ι → V →ₗ[ℝ] ℝ}

/-- The functionals that attain the value `1` or `-1` at a vertex have no common zero but `0`. -/
theorem eq_zero_of_mem_extremePoints {v : V}
    (hv : v ∈ Set.extremePoints ℝ {x | ∀ k, |ℓ k x| ≤ 1}) {w : V}
    (hw : ∀ k, |ℓ k v| = 1 → ℓ k w = 0) : w = 0 := by
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ k, |ℓ k v| + ε * |ℓ k w| ≤ 1 := by
    refine Filter.eventually_all.2 fun k => ?_
    rcases (hv.1 k).eq_or_lt with h | h
    · filter_upwards with ε
      rw [h, hw k h, abs_zero, mul_zero, add_zero]
    · have hlim : Filter.Tendsto (fun ε : ℝ => |ℓ k v| + ε * |ℓ k w|) (𝓝[>] 0) (𝓝 |ℓ k v|) := by
        refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
        have hc : Continuous fun ε : ℝ => |ℓ k v| + ε * |ℓ k w| := by fun_prop
        simpa using hc.tendsto 0
      exact (hlim.eventually_lt_const h).mono fun ε hε => hε.le
  obtain ⟨ε, hε, hpos : 0 < ε⟩ := (hev.and self_mem_nhdsWithin).exists
  have hmem : ∀ s : ℝ, |s| = ε → v + s • w ∈ {x | ∀ k, |ℓ k x| ≤ 1} := fun s hs k => by
    rw [map_add, map_smul, smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, hs]
    exact hε k
  have h := hv.2 (hmem ε (abs_of_pos hpos)) (hmem (-ε) (by rw [abs_neg, abs_of_pos hpos]))
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  rw [add_eq_left, smul_eq_zero] at h
  exact h.resolve_left hpos.ne'

/-- A polyhedron that is cut out by finitely many inequalities `|ℓ x| ≤ 1` has finitely many
vertices: a vertex is determined by the functionals of value `1` and those of value `-1`. -/
theorem finite_extremePoints : (Set.extremePoints ℝ {x | ∀ k, |ℓ k x| ≤ 1}).Finite := by
  refine Set.Finite.of_finite_image
    (f := fun v => ({k | ℓ k v = 1}, {k | ℓ k v = -1})) (Set.toFinite _) fun v hv v' hv' h => ?_
  rw [← sub_eq_zero]
  refine eq_zero_of_mem_extremePoints hv fun k hk => ?_
  rw [map_sub, sub_eq_zero]
  rcases eq_or_eq_neg_of_abs_eq hk with h1 | h1 <;> rw [h1]
  · exact (((Prod.ext_iff.1 h).1.subset h1 : ℓ k v' = 1)).symm
  · exact (((Prod.ext_iff.1 h).2.subset h1 : ℓ k v' = -1)).symm

/-- **Vertices of a rational polyhedron.**  Let finitely many linear functionals take integral
values on a basis.  Every vertex of the polyhedron on which they are at most `1` in absolute value
has a positive multiple in the lattice spanned by the basis. -/
theorem exists_smul_mem_span_int_of_mem_extremePoints {d : ℕ} (b : Module.Basis (Fin d) ℝ V)
    (hℓ : ∀ k i, ∃ n : ℤ, ℓ k (b i) = n) {v : V}
    (hv : v ∈ Set.extremePoints ℝ {x | ∀ k, |ℓ k x| ≤ 1}) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) • v ∈ Submodule.span ℤ (Set.range b) := by
  -- a rational projection of the real numbers takes the coordinates of the vertex to themselves
  obtain ⟨π, hπ⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℝ).injective)
  have hπq : ∀ q : ℚ, π (q : ℝ) = q := fun q => LinearMap.congr_fun hπ q
  let q : Fin d → ℚ := fun i => π (b.repr v i)
  have hq : ∑ i, (q i : ℝ) • b i = v := by
    rw [← sub_eq_zero]
    refine eq_zero_of_mem_extremePoints hv fun k hk => ?_
    choose n hn using hℓ k
    have h1 : ℓ k v = ∑ i, (n i : ℚ) • b.repr v i := by
      conv_lhs => rw [← b.sum_repr v]
      simp only [map_sum, map_smul, hn, smul_eq_mul, Rat.smul_def, Rat.cast_intCast]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h2 : ℓ k (∑ i, (q i : ℝ) • b i) = (π (ℓ k v) : ℚ) := by
      rw [h1]
      simp only [map_sum, map_smul, hn, smul_eq_mul, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [map_sub, h2, sub_eq_zero]
    rcases eq_or_eq_neg_of_abs_eq hk with h | h <;> rw [h]
    · exact_mod_cast hπq 1
    · exact_mod_cast hπq (-1)
  refine ⟨∏ i, (q i).den, Finset.prod_pos fun i _ => (q i).den_pos, ?_⟩
  rw [← hq, Finset.smul_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  obtain ⟨m, hm⟩ : (q i).den ∣ ∏ i, (q i).den := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have he : ((∏ i, (q i).den : ℕ) : ℝ) * (q i : ℝ) = ((m * (q i).num : ℤ) : ℝ) := by
    rw [hm, Nat.cast_mul, Rat.cast_def]
    push_cast
    field_simp
  rw [smul_smul, he, Int.cast_smul_eq_zsmul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end FurtherTheorems.ThurstonNorm
