/-
Every knot of Euclidean 3-space has a two-sided spanning surface.
-/
import Canon.Lemmas.Analysis.CircleValuedSard
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Knot.OrientedSpanComponent
import Canon.Lemmas.Knot.SeifertRegularLevel
import Canon.Lemmas.Knot.SolidAngleDecay
import Canon.Lemmas.Knot.SolidAngleSmooth
import Canon.Lemmas.Knot.TubeAngleEdge
import Canon.Lemmas.Knot.TubeAngleLift
import Canon.Lemmas.Knot.TubeAngleMap
import Canon.Lemmas.Knot.TubeAngleNormal
import Canon.Lemmas.Knot.TubeAngleSmooth
import Canon.Lemmas.Knot.TubeExistence

/-!
# Existence of two-sided spanning surfaces

Every knot `K` of Euclidean 3-space is the boundary curve of a compact connected smooth surface
that carries a continuous field of unit normals (`Knot.exists_isOrientedSpan`).

The surface is a level set.  The solid angle under which `K` is seen is a smooth map from the
complement of `K` to the circle `ℝ / 4π` that tends to `0` at infinity.  In a tube around `K`
whose parallel does not link `K` (`Knot.Tube.exists_linkingIntegral_parallel_eq_zero`) it is
twice the angle of the disc coordinate, up to the sign of the tube, plus a smooth real function;
subtracting that function, cut off away from the knot, gives a smooth map `ψ` to the circle that
is twice the angle near the knot and the solid angle far away.  By Sard's theorem `ψ` has a
regular value `c` away from `0`.  The level set `ψ = c`, together with `K`, is then compact, a
smooth surface off `K`, a smooth surface with boundary curve `K` near `K` (a level set of the
angle), and the normalised gradient of `ψ` is a continuous field of unit normals on it.  The
component of `K` in this set is the surface.
-/

open scoped Manifold ContDiff
open Set AddCircle

namespace Knot

namespace Tube

/-- In Euclidean 3-space every knot has a tube whose parallel does not link the knot: the Gauss
linking integral of the knot and the parallel `t ↦ T 0 (t, 1)` is zero. -/
theorem exists_linkingIntegral_parallel_eq_zero
    (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ T : Tube K, linkingIntegral (K 0) (fun t => T 0 (t, 1)) = 0 := by
  obtain ⟨T₀⟩ := Tube.nonempty K
  obtain ⟨k, hk, -⟩ := T₀.existsUnique_isZeroFramed_twist_euclidean
  refine ⟨T₀.twist k, ?_⟩
  set T := T₀.twist k
  have hγ : ContDiff ℝ 1 (fun t : ℝ => T 0 (t, 1)) :=
    ((T.contDiff_apply 0).comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
  have hne : ∀ u t, K 0 u ≠ T 0 (t, 1) := fun u t h =>
    T.apply_mem_compl_range 0 t one_ne_zero ⟨u, h⟩
  refine (T.abelianization_eq_one_iff 0 hγ hne (b := T.framingBase 0) rfl (T.parallelLoop 0)
    (fun s => ?_)).1 (hk 0)
  simp [parallelLoop]

end Tube

/-- **Every knot in Euclidean 3-space has a two-sided spanning surface**: a compact connected
smooth surface with boundary curve the knot and a continuous field of unit normals.  The surface
is the component of the knot in a regular level of a circle-valued map on the complement of the
knot that is the solid angle of the knot far away and the angle of a tube near the knot. -/
theorem exists_isOrientedSpan (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ F ν, IsOrientedSpan K F ν := by
  have hKr : K.carrier = range (K 0) := by
    ext x
    simp only [Link.carrier, mem_iUnion, mem_range]
    exact ⟨fun ⟨a, t, h⟩ => ⟨t, by rw [← h, Subsingleton.elim a 0]⟩, fun ⟨t, h⟩ => ⟨0, t, h⟩⟩
  have hC : ContDiff ℝ ∞ (K 0) := contMDiff_iff_contDiff.1 (K.contMDiff 0)
  obtain ⟨T, hT⟩ := Tube.exists_linkingIntegral_parallel_eq_zero K
  have hKc : IsCompact K.carrier := by
    have h := T.isCompact_image_prod 0 (isCompact_singleton (x := (0 : ℂ)))
    have h2 : T 0 '' (univ ×ˢ {(0 : ℂ)}) = K.carrier := by
      rw [hKr]
      ext x
      constructor
      · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
        rw [mem_singleton_iff] at hw
        subst hw
        exact ⟨t, (T.core 0 t).symm⟩
      · rintro ⟨t, rfl⟩
        exact ⟨(t, 0), ⟨mem_univ _, rfl⟩, T.core 0 t⟩
    rwa [h2] at h
  have hKcl : IsClosed K.carrier := hKc.isClosed
  have hpunct : T 0 '' (univ ×ˢ {w : ℂ | w ≠ 0}) ⊆ K.carrierᶜ := by
    rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    rw [hKr]
    exact T.apply_mem_compl_range 0 t hw
  -- the solid angle and the angle of the tube
  have h1 : HasSmoothLiftsOn (solidAngleAt (K 0)) K.carrierᶜ := by
    rw [hKr]
    exact hasSmoothLiftsOn_solidAngleAt hC (K.periodic 0)
  obtain ⟨σ, hσ, u, hu, hΩu⟩ := T.exists_continuousOn_solidAngleAt_eq_arg_add hT
  have hu' := T.contDiffOn_of_eq_arg_add (h1.mono hpunct) hu hΩu
  obtain ⟨ψ, hψ, hψT, hψfar⟩ := T.exists_angleMap_of_eq_arg_add h1 hu' hΩu
  -- far away the map is close to zero
  obtain ⟨R₀, hR₀⟩ := exists_forall_solidAngleAt_eq_coe_of_le_norm
    (hC.of_le (by simp)) (K.periodic 0) one_pos
  obtain ⟨R₁, hR₁⟩ :=
    (T.isCompact_image_prod 0 (isCompact_closedBall (0 : ℂ) 2)).isBounded.subset_closedBall 0
  have hfar : ∀ x : EuclideanSpace ℝ (Fin 3), max R₀ (R₁ + 1) ≤ ‖x‖ →
      ∃ s : ℝ, |s| < 1 ∧ (s : AddCircle (4 * Real.pi)) = ψ x := by
    intro x hx
    obtain ⟨s, hs, hsx⟩ := hR₀ x (le_trans (le_max_left _ _) hx)
    refine ⟨s, hs, ?_⟩
    rw [hsx, hψfar x]
    intro hmem
    have := hR₁ hmem
    rw [mem_closedBall_zero_iff] at this
    linarith [le_trans (le_max_right R₀ (R₁ + 1)) hx]
  -- a regular value away from zero
  have hIopen : IsOpen ((↑) '' Ioo (1 : ℝ) (4 * Real.pi - 1) : Set (AddCircle (4 * Real.pi))) :=
    QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hIne : ((↑) '' Ioo (1 : ℝ) (4 * Real.pi - 1) : Set (AddCircle (4 * Real.pi))).Nonempty :=
    ⟨_, ⟨2, ⟨by norm_num, by linarith [Real.pi_gt_three]⟩, rfl⟩⟩
  obtain ⟨c, ⟨c₀, hc₀, rfl⟩, hc⟩ := exists_mem_isRegularValueOn hψ hIopen hIne
  -- the level set with the knot
  set G : Set (EuclideanSpace ℝ (Fin 3)) :=
    K.carrier ∪ {x | ψ x = (c₀ : AddCircle (4 * Real.pi))} with hG
  have hGcl : IsClosed G := isClosed_union_levelSet_of_hasSmoothLiftsOn hKcl hψ _
  have hGb : Bornology.IsBounded G := by
    refine hKc.isBounded.union ?_
    refine (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin 3)))
      (r := max R₀ (R₁ + 1))).subset fun x hx => ?_
    rw [mem_ball_zero_iff]
    by_contra hle
    push Not at hle
    obtain ⟨s, hs, hsx⟩ := hfar x hle
    have hx' : ψ x = (c₀ : AddCircle (4 * Real.pi)) := hx
    rw [← hsx, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at hx'
    obtain ⟨m, hm⟩ := hx'
    rw [zsmul_eq_mul] at hm
    have hs' := abs_lt.1 hs
    have h1 : (-1 : ℝ) < m := by
      by_contra hcon
      have : (m : ℝ) ≤ -1 := not_lt.1 hcon
      nlinarith [hc₀.1, hc₀.2, Real.pi_pos]
    have h2 : (m : ℝ) < 1 := by
      by_contra hcon
      have : (1 : ℝ) ≤ m := not_lt.1 hcon
      nlinarith [hc₀.1, hc₀.2, Real.pi_pos]
    have h3 : m = 0 := by
      have h1' : (-1 : ℤ) < m := by exact_mod_cast h1
      have h2' : m < (1 : ℤ) := by exact_mod_cast h2
      omega
    rw [h3] at hm
    simp only [Int.cast_zero, zero_mul] at hm
    linarith [hc₀.1]
  have hGc : IsCompact G := Metric.isCompact_of_isClosed_isBounded hGcl hGb
  have hint : ∀ p ∈ G \ K.carrier, IsSurfaceAt G p := fun p hp =>
    isSurfaceAt_levelSet_of_isRegularValueOn hKcl hψ hc hp
  have hedge : ∀ p ∈ K.carrier, IsSurfaceWithEdgeAt G K.carrier p := fun p hp =>
    T.isSurfaceWithEdgeAt_of_angleMap hσ one_pos hψT _ hp
  obtain ⟨ν, hν, hν1, hνo⟩ := T.exists_normal_of_angleMap hσ one_pos hψ hψT hc
  -- the component of the knot
  exact ⟨_, ν, IsOrientedSpan.of_connectedComponentIn hGc hint hedge hν hν1 hνo⟩

end Knot
