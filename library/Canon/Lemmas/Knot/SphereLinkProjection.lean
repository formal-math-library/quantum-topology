import Canon.Knot.Sphere
import Canon.Knot.Complement
import Canon.Lemmas.Knot.SpherePlaneRotation
import Canon.Lemmas.Skein.SphereProjection
import Canon.Lemmas.Analysis.SphereGeneralPosition

/-!
# Links of the 3-sphere are projected to Euclidean 3-space

A compact proper subset of the 3-sphere misses a point, and the stereographic projection from
that point, cut off near it, is a smooth map of the sphere to `ℝ³` which is injective and
orientation preserving on a set containing the subset.  A link of the sphere inside that set is
carried to a link of `ℝ³`, and it is isotopic to the image of that link under the inverse
stereographic projection.

## Main results

* `Knot.Link.interior_carrier_sphere`, `Knot.Link.interior_carrier_union_union_sphere`: links of
  the 3-sphere have no interior points.
* `Knot.Link.exists_projection_sphere`: the projections of the 3-sphere, for links.
-/

open Set Function Metric
open scoped Manifold ContDiff

namespace Knot

namespace Link

/-- A link of the 3-sphere has no interior points. -/
theorem interior_carrier_sphere {n : ℕ}
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) : interior L.carrier = ∅ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
  obtain ⟨p, hp1, hpx, hp⟩ := GeneralPosition.exists_mem_sphere_notMem_range (F := ℝ)
    (G := fun i t => (L i t : EuclideanSpace ℝ (Fin 4)))
    (fun i => (L.contDiff_coe_sphere i).of_le (by simp))
    (by rw [Module.finrank_self, finrank_euclideanSpace_fin]; norm_num)
    (x := (x : EuclideanSpace ℝ (Fin 4))) (by simp) hδ
  have hmem : (⟨p, by simp [hp1]⟩ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ L.carrier :=
    interior_subset (hball (by simpa [Subtype.dist_eq] using hpx))
  obtain ⟨i, t, ht⟩ := mem_iUnion.1 hmem
  exact hp i ⟨t, congrArg Subtype.val ht⟩

/-- Three links of the 3-sphere together have no interior points. -/
theorem interior_carrier_union_union_sphere {n₁ n₂ n₃ : ℕ}
    (L₁ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁)
    (L₂ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₂)
    (L₃ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₃) :
    interior (L₁.carrier ∪ L₂.carrier ∪ L₃.carrier) = ∅ := by
  rw [interior_union_isClosed_of_interior_empty (L₁.isClosed_carrier.union L₂.isClosed_carrier)
    L₃.interior_carrier_sphere,
    interior_union_isClosed_of_interior_empty L₁.isClosed_carrier L₂.interior_carrier_sphere,
    L₁.interior_carrier_sphere]

/-- **The projections of the 3-sphere, for links.**  Every compact proper subset `C` of the
3-sphere lies in an open set `V` on which a smooth map `g` to `ℝ³` (a stereographic projection
from a point outside `C`, cut off near that point) is injective and preserves orientation; a link
`L` of the sphere inside `V` is carried by `g` to a link `K` of `ℝ³`, and `L` is isotopic to the
image of `K` under the inverse stereographic projection. -/
theorem exists_projection_sphere {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hC : IsCompact C) (hCne : C ≠ univ) :
    ∃ (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 3))
      (V : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      ContMDiff (𝓡 3) (𝓡 3) ∞ g ∧ IsOpen V ∧ C ⊆ V ∧ InjOn g V ∧
      (∀ y ∈ V, (Manifold.sphereOrientation 3).PreservesAt
        (Manifold.Orientation.euclidean 3) g y) ∧
      ∀ (n : ℕ) (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n), L.carrier ⊆ V →
        ∃ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, (∀ i t, K i t = g (L i t)) ∧
          L.IsotopicB K.toSphere := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hε : (1 : ℝ) * 1 = 1 := one_mul 1
  have hεo : (Manifold.Orientation.euclidean 3).Preserves (Manifold.sphereOrientation 3)
      (Skein.signedStereoInv 1) := by
    have h : Skein.signedStereoInv 1 = stereoInv := by
      funext x
      simp [Skein.signedStereoInv]
    rw [h]
    exact preserves_stereoInv
  obtain ⟨p, hp⟩ : ∃ p, p ∉ C := by
    by_contra h
    exact hCne (eq_univ_of_forall fun y => not_not.1 fun hy => h ⟨y, hy⟩)
  obtain ⟨R, hR0, hR1, hRs⟩ := Skein.exists_rotation_path_pole p
  have hA : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3)
      (Manifold.sphereEquiv (R 1)) :=
    Skein.preserves_sphereEquiv_of_det_pos _ (R 1) (Skein.det_pos_of_path hR0 hRs 1)
  have hcont : Continuous fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (R 1 (y : EuclideanSpace ℝ (Fin 4))) 3 :=
    (EuclideanSpace.proj 3).continuous.comp ((R 1).continuous.comp continuous_subtype_val)
  have hlt : ∀ y ∈ C, (R 1 (y : EuclideanSpace ℝ (Fin 4))) 3 < 1 := by
    intro y hy
    have hne : Manifold.sphereEquiv (R 1) y ≠ spherePole := by
      intro h
      have h1 : R 1 (y : EuclideanSpace ℝ (Fin 4)) = R 1 (p : EuclideanSpace ℝ (Fin 4)) := by
        rw [hR1]
        exact congrArg Subtype.val h
      exact hp (Subtype.ext ((R 1).injective h1) ▸ hy)
    have h3 : (R 1 (y : EuclideanSpace ℝ (Fin 4))) 3 ≠ 1 :=
      apply_three_ne_one_of_ne_spherePole hne
    have hle : (R 1 (y : EuclideanSpace ℝ (Fin 4))) 3 ≤ 1 := by
      have h4 := PiLp.norm_apply_le (R 1 (y : EuclideanSpace ℝ (Fin 4))) 3
      rw [LinearIsometryEquiv.norm_map, Real.norm_eq_abs] at h4
      have h5 : ‖(y : EuclideanSpace ℝ (Fin 4))‖ = 1 := by simp
      rw [h5] at h4
      exact (le_abs_self _).trans h4
    exact lt_of_le_of_ne hle h3
  obtain ⟨η, hη, hCη⟩ : ∃ η : ℝ, 0 < η ∧
      ∀ y ∈ C, (R 1 (y : EuclideanSpace ℝ (Fin 4))) 3 < 1 - 2 * η := by
    rcases C.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, fun y hy => absurd hy (notMem_empty y)⟩
    · obtain ⟨y₀, hy₀, hmax⟩ := hC.exists_isMaxOn hne hcont.continuousOn
      refine ⟨(1 - (R 1 (y₀ : EuclideanSpace ℝ (Fin 4))) 3) / 3, by linarith [hlt y₀ hy₀],
        fun y hy => ?_⟩
      have h1 : (R 1 (y : EuclideanSpace ℝ (Fin 4))) 3 ≤ (R 1 (y₀ : EuclideanSpace ℝ (Fin 4))) 3 :=
        hmax hy
      linarith [hlt y₀ hy₀]
  have hg : ContMDiff (𝓡 3) (𝓡 3) ∞ (Skein.cutoffProjection 1 η (R 1)) :=
    Skein.contMDiff_cutoffProjection 1 hη (R 1)
  have hV : InjOn (Skein.cutoffProjection 1 η (R 1))
      {y | (R 1 (y : EuclideanSpace ℝ (Fin 4))) 3 < 1 - 2 * η} :=
    Skein.injOn_cutoffProjection hε hη (R 1)
  have hgo : ∀ y ∈ {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (R 1 (y : EuclideanSpace ℝ (Fin 4))) 3 < 1 - 2 * η},
      (Manifold.sphereOrientation 3).PreservesAt (Manifold.Orientation.euclidean 3)
        (Skein.cutoffProjection 1 η (R 1)) y :=
    fun y hy => Skein.preservesAt_cutoffProjection hε hεo hη hA hy
  refine ⟨Skein.cutoffProjection 1 η (R 1),
    {y | (R 1 (y : EuclideanSpace ℝ (Fin 4))) 3 < 1 - 2 * η}, hg,
    Skein.isOpen_setOf_apply_three_lt η (R 1), hCη, hV, hgo, fun n L hLV => ?_⟩
  have hmem : ∀ i t, L i t ∈ {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (R 1 (y : EuclideanSpace ℝ (Fin 4))) 3 < 1 - 2 * η} :=
    fun i t => hLV (mem_iUnion.2 ⟨i, mem_range_self t⟩)
  obtain ⟨K, hK⟩ : ∃ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
      ∀ i t, K i t = Skein.cutoffProjection 1 η (R 1) (L i t) :=
    ⟨ofContDiff (fun i t => Skein.cutoffProjection 1 η (R 1) (L i t))
      (fun i => contMDiff_iff_contDiff.1 (hg.comp (L.contMDiff i)))
      (fun i t => congrArg _ (L.periodic i t))
      (fun i t => deriv_comp_ne_zero_of_injective_mfderiv (hg.mdifferentiable (by simp) _)
        ((L.contMDiff i).mdifferentiable (by simp) t)
        (Skein.injective_mfderiv_of_preservesAt (hgo _ (hmem i t))) (L.mfderiv_ne_zero i t))
      (fun i j s t h => L.injective (hV (hmem i s) (hmem j t) h)), fun i t => rfl⟩
  refine ⟨K, hK, ?_⟩
  have hrot : K.toSphere = L.rotate (R 1) := by
    refine Link.ext fun i t => ?_
    have h := Skein.signedStereoInv_cutoffProjection hε hη (R 1) (le_of_lt (hmem i t))
    rw [Skein.signedStereoInv, one_smul] at h
    rw [toSphere_apply, hK]
    exact h
  rw [hrot]
  exact L.isotopic_rotate_of_path hR0 hRs

end Link

end Knot
