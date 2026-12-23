/-
Star-shaped neighbourhoods in a complex and their images under a piecewise linear map.
-/
import Canon.Lemmas.DefectTQFT.Bord.Retriangulation
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# Star-shaped neighbourhoods

Every point of the realisation of a complex has arbitrarily small neighbourhoods that are unions
of segments from it, each of which lies, up to the point itself, in one open simplex. A piecewise
linear map is linear on the segments of a small one.

## Main results

* `FurtherTheory.continuous_affine_val`: affine maps are continuous on the realisation.
* `FurtherTheory.exists_star_mem_nhds`: a star-shaped neighbourhood on whose segments a piecewise
  linear map is linear.
-/

open Set Topology Filter

noncomputable section

universe u

namespace FurtherTheory

open DefectTQFT StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P : StratifiedComplex L c}

/-- Affine maps are continuous on the realisation of a complex. -/
theorem continuous_affine_val {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] (a : (ℕ → ℝ) →ᵃ[ℝ] E) :
    Continuous fun x : P.Space => a x.1 := by
  have h : (fun x : P.Space => a x.1) =
      fun x => ∑ k ∈ P.vertexFinset, x.1 k • a.linear (Pi.single k 1) + a 0 := funext fun x => by
    have hx : x.1 = ∑ k ∈ P.vertexFinset, x.1 k • (Pi.single k 1 : ℕ → ℝ) := funext fun j => by
      by_cases hj : j ∈ P.vertexFinset
      · simp [Finset.sum_apply, Pi.single_apply, hj]
      · simp [Finset.sum_apply, Pi.single_apply, hj, x.2.2.1 j hj]
    conv_lhs => rw [hx, congrFun a.decomp _]
    simp [map_sum, map_smul]
  rw [h]
  exact (continuous_finsetSum _ fun k _ =>
    ((continuous_apply k).comp continuous_subtype_val).smul continuous_const).add continuous_const

/-- A point on the segment between two points of the complex, the second of which lies in a
simplex having the simplex of the first as a face. -/
theorem mem_points_segment {x y : P.Space} (hxy : P.support x.1 ⊆ P.support y.1) {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) 1) : x.1 + t • (y.1 - x.1) ∈ P.points ∧
      P.support (x.1 + t • (y.1 - x.1)) = P.support y.1 := by
  have hval : ∀ v, (x.1 + t • (y.1 - x.1)) v = (1 - t) * x.1 v + t * y.1 v := fun v => by
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have hsupp : P.support (x.1 + t • (y.1 - x.1)) = P.support y.1 := by
    ext v
    rw [mem_support, mem_support, hval]
    refine and_congr_right fun _ => not_congr ⟨fun h => ?_, fun h => ?_⟩
    · nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (x.2.1 v), mul_nonneg ht.1.le (y.2.1 v), x.2.1 v,
        y.2.1 v, ht.1, mul_pos ht.1 ht.1]
    · rw [h, eq_zero_of_support_subset x hxy fun hv => (mem_support.1 hv).2 h]
      ring
  refine ⟨mem_points_of_mem_faces y.2.2.2.1 (fun v => ?_) (fun v hv => ?_) ?_, hsupp⟩
  · rw [hval]
    exact add_nonneg (mul_nonneg (sub_nonneg.2 ht.2) (x.2.1 v)) (mul_nonneg ht.1.le (y.2.1 v))
  · rw [hval, eq_zero_of_support_subset x hxy hv, eq_zero_of_support_subset y subset_rfl hv]
    ring
  · simp only [hval, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_eq_one P x (subset_vertexFinset y.2.2.2.1) hxy,
      sum_eq_one P y (subset_vertexFinset y.2.2.2.1) subset_rfl]
    ring

/-- Every point of a complex has a neighbourhood that is a union of segments from it, each inside
one open simplex up to that point, on which a given piecewise linear map is linear. -/
theorem exists_star_mem_nhds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : P.Space → E} (hc : Continuous h) {x : P.Space}
    (hx : PL.IsAffineSelectionAt Subtype.val h x) :
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ t ∈ Ioc (0 : ℝ) 1, ∃ z ∈ U,
      P.support z.1 = P.support y.1 ∧ h z = h x + t • (h y - h x) := by
  classical
  obtain ⟨u, hu, A, hA⟩ := hx
  -- near the point only those affine maps occur that agree with `h` there
  have hfar : ∀ᶠ y in 𝓝 x, ∀ a ∈ A, a x.1 ≠ h x → h y ≠ a y.1 :=
    (Finset.eventually_all A).2 fun a _ => by
      by_cases ha : a x.1 = h x
      · exact Eventually.of_forall fun y hy => (hy ha).elim
      · have h1 : ∀ᶠ y in 𝓝 x, h y - a y.1 ≠ 0 :=
          (hc.sub (continuous_affine_val a)).continuousAt.eventually_ne
            (sub_ne_zero.2 fun h => ha h.symm)
        exact h1.mono fun y hy _ h => hy (sub_eq_zero.2 h)
  have hsupp : ∀ᶠ y in 𝓝 x, P.support x.1 ⊆ P.support y.1 := by
    have h1 : ∀ᶠ y in 𝓝 x, ∀ v ∈ P.support x.1, y.1 v ≠ 0 :=
      (Finset.eventually_all _).2 fun v hv =>
        ((continuous_apply v).comp continuous_subtype_val).continuousAt.eventually_ne
          (mem_support.1 hv).2
    exact h1.mono fun y hy v hv => (ne_zero_iff_mem_support y v).1 (hy v hv)
  obtain ⟨O, hO, hOu⟩ := mem_nhds_subtype _ _ _ |>.1 (inter_mem hu hfar)
  obtain ⟨W, ⟨hW, hconv⟩, hWO⟩ := (LocallyConvexSpace.convex_basis (𝕜 := ℝ) x.1).mem_iff.1 hO
  have hxW : x.1 ∈ W := mem_of_mem_nhds hW
  refine ⟨{y | y.1 ∈ W ∧ P.support x.1 ⊆ P.support y.1},
    inter_mem (continuous_subtype_val.continuousAt.preimage_mem_nhds hW) hsupp, ?_⟩
  rintro y ⟨hyW, hxy⟩ t ht
  -- the points of the segment
  have hseg : ∀ s ∈ Ioc (0 : ℝ) 1, x.1 + s • (y.1 - x.1) ∈ W := fun s hs =>
    hconv.add_smul_sub_mem hxW hyW ⟨hs.1.le, hs.2⟩
  let z : Ioc (0 : ℝ) 1 → P.Space := fun s => ⟨_, (mem_points_segment hxy s.2).1⟩
  have hz : ∀ s, ∃ a ∈ A, a x.1 = h x ∧ h (z s) = a (z s).1 := fun s => by
    have hs := hOu (show z s ∈ Subtype.val ⁻¹' O from hWO (hseg s.1 s.2))
    obtain ⟨a, ha, has⟩ := hA _ hs.1
    exact ⟨a, ha, by_contra fun h => hs.2 a ha h has, has⟩
  have hzc : Continuous z := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  -- the slope takes finitely many values
  let g : Ioc (0 : ℝ) 1 → E := fun s => (s : ℝ)⁻¹ • (h (z s) - h x)
  have hg : Continuous g :=
    (continuous_subtype_val.inv₀ fun s => s.2.1.ne').smul ((hc.comp hzc).sub continuous_const)
  have hgA : ∀ s, g s ∈ (A.image fun a => a.linear (y.1 - x.1) : Finset E) := fun s => by
    obtain ⟨a, ha, hax, has⟩ := hz s
    refine Finset.mem_image.2 ⟨a, ha, ?_⟩
    have h1 : a (z s).1 = (s : ℝ) • a.linear (y.1 - x.1) + a x.1 := by
      change a (x.1 + (s : ℝ) • (y.1 - x.1)) = _
      rw [add_comm, ← vadd_eq_add, a.map_vadd, map_smul, vadd_eq_add]
    simp only [g]
    rw [has, h1, hax, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ s.2.1.ne', one_smul]
  have hconst : ∀ s s', g s = g s' := by
    have hpre : PreconnectedSpace (Ioc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioc
    exact fun s s' => (isPreconnected_univ (α := Ioc (0 : ℝ) 1)).constant_of_mapsTo
      (Finset.finite_toSet _).isDiscrete hg.continuousOn (fun s _ => hgA s) (mem_univ s)
      (mem_univ s')
  refine ⟨z ⟨t, ht⟩, ⟨hseg t ht, ?_⟩, (mem_points_segment hxy ht).2, ?_⟩
  · exact hxy.trans_eq (mem_points_segment hxy ht).2.symm
  · have h1 := hconst ⟨t, ht⟩ ⟨1, one_pos, le_rfl⟩
    have h2 : z ⟨1, one_pos, le_rfl⟩ = y := Subtype.ext (by simp [z])
    simp only [g, h2, inv_one, one_smul] at h1
    rw [← h1, smul_smul, mul_inv_cancel₀ ht.1.ne', one_smul, add_sub_cancel]

end FurtherTheory

end
