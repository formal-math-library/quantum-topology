/-
Paths lifted up to homotopy near a point over which a map is standard.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.Basic
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.PathLift
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.StarPull

/-!
# Paths near a standard point

Let a map of closed four-manifolds be standard over a point `w` of the triangulated target, and let
`K` be a union of open simplices.  Near `w` every path off `K` between two values of the map is, up
to a homotopy off `K`, the image of a path: it is pulled to `w`, where the map has an inverse.

## Main result

* `HandleCalculus.Gompf.exists_path_of_isStandardAt`
-/

open Set Function Topology Metric
open HandleCalculus.Wall (ClosedFour)
open EulerVect (coords carrier)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

variable {M N : ClosedFour} {T : TriangulationB N.carrier}

/-- **Paths near a standard point** are lifted up to homotopy. -/
theorem exists_path_of_isStandardAt {f : C(M.carrier, N.carrier)} {w : N.carrier}
    (hw : IsStandardAt f w) {K : Set N.carrier} (hK : IsClosed K)
    (hKT : ∀ x y, carrier T x = carrier T y → x ∈ K → y ∈ K) {r : ℝ} (hr : 0 < r)
    (hrw : ∀ x ∈ coordsBall T w r, carrier T w ⊆ carrier T x) {V : Set M.carrier} (hV : IsOpen V)
    (hVc : IsPreconnected (V \ f ⁻¹' K)) (hVr : MapsTo f V (coordsBall T w r))
    (hVw : f ⁻¹' {w} ⊆ V) {p q : M.carrier} (hp : p ∈ V \ f ⁻¹' K) (hq : q ∈ V \ f ⁻¹' K)
    (α : Path (f p) (f q)) (hα : ∀ t, α t ∈ coordsBall T w r \ K) :
    ∃ (γ : Path p q) (h : C(unitInterval × unitInterval, N.carrier)),
      (∀ t, γ t ∈ V \ f ⁻¹' K) ∧ (∀ s, h (0, s) = f (γ s)) ∧ (∀ s, h (1, s) = α s) ∧
      (∀ t, h (t, 0) = f p) ∧ (∀ t, h (t, 1) = f q) ∧ ∀ x, h x ∈ coordsBall T w r \ K := by
  have : Nonempty M.carrier := ⟨p⟩
  have : Nonempty N.carrier := ⟨w⟩
  have : LocallyPathConnectedSpace M.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 4) M.carrier
  -- the inverse near the point
  obtain ⟨U, hU, hwU, hfU⟩ := IsStandardOver.exists_isOpen f.continuous (A := {w})
    fun q hq => mem_singleton_iff.1 hq ▸ hw
  obtain ⟨g, hfg, hgf, hg⟩ := hfU.exists_inverse hU
  have hgc : ContinuousOn g U := fun x hx => (hg x hx).1.contMDiffAt.continuousAt.continuousWithinAt
  obtain ⟨r₀, hr₀, hrU⟩ := exists_coordsBall_subset (T := T) (Filter.inter_mem
    (hU.mem_nhds (hwU rfl)) ((hgc.continuousAt (hU.mem_nhds (hwU rfl))).preimage_mem_nhds
      (hV.mem_nhds (hVw (hfg w (hwU rfl))))))
  -- the time at which everything is near the point
  set t₀ : ℝ := r / (r₀ + r) with ht₀
  have ht₀1 : 1 - t₀ = r₀ / (r₀ + r) := by
    rw [ht₀]
    field_simp
    ring
  have ht₀I : t₀ ∈ Ico (0 : ℝ) 1 := ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩
  have hI : ∀ t : unitInterval, (t : ℝ) * t₀ ∈ Ico (0 : ℝ) 1 := fun t =>
    ⟨mul_nonneg t.2.1 ht₀I.1, (mul_le_of_le_one_left ht₀I.1 t.2.2).trans_lt ht₀I.2⟩
  have hpull : ∀ y ∈ coordsBall T w r \ K, ∀ t ∈ Ico (0 : ℝ) 1,
      pull T w t y ∈ coordsBall T w r \ K := fun y hy t ht =>
    ⟨pull_mem_coordsBall (hrw y hy.1) ⟨ht.1, ht.2.le⟩ ((mul_le_of_le_one_left dist_nonneg
      (sub_le_self _ ht.1)).trans_lt hy.1),
      fun h => hy.2 (hKT _ _ (carrier_pull (hrw y hy.1) ht) h)⟩
  have hpull' : ∀ y ∈ coordsBall T w r, pull T w t₀ y ∈ U ∩ g ⁻¹' V := fun y hy => hrU <|
    pull_mem_coordsBall (hrw y hy) ⟨ht₀I.1, ht₀I.2.le⟩ <| by
      rw [ht₀1, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      have : dist (coords T y) (coords T w) < r := hy
      gcongr
      linarith
  have hpc : Continuous fun y : unitInterval × ↥(coordsBall T w r \ K) =>
      pull T w ((y.1 : ℝ) * t₀) y.2 := by
    refine continuousOn_pull.comp_continuous (f := fun y : unitInterval × ↥(coordsBall T w r \ K) =>
      ((y.1 : ℝ) * t₀, (y.2 : N.carrier))) (by fun_prop) fun y => ?_
    exact ⟨⟨(hI y.1).1, (hI y.1).2.le⟩, hrw _ y.2.2.1⟩
  -- the map has a section up to homotopy
  let F : C(↥(V \ f ⁻¹' K), ↥(coordsBall T w r \ K)) :=
    ⟨fun x => ⟨f x, hVr x.2.1, x.2.2⟩, by fun_prop⟩
  have hfS : ∀ y ∈ coordsBall T w r, f (g (pull T w t₀ y)) = pull T w t₀ y := fun y hy =>
    hfg _ (hpull' y hy).1
  have hpc₁ : Continuous fun y : ↥(coordsBall T w r \ K) => pull T w t₀ y :=
    continuousOn_pull.comp_continuous (f := fun y : ↥(coordsBall T w r \ K) =>
      (t₀, (y : N.carrier))) (by fun_prop) fun y => ⟨⟨ht₀I.1, ht₀I.2.le⟩, hrw _ y.2.1⟩
  let S : C(↥(coordsBall T w r \ K), ↥(V \ f ⁻¹' K)) :=
    ⟨fun y => ⟨g (pull T w t₀ y), (hpull' y y.2.1).2, fun h => (hpull y y.2 t₀ ht₀I).2
      (hfS y y.2.1 ▸ h)⟩, (hgc.comp_continuous hpc₁ fun y => (hpull' y y.2.1).1).subtype_mk _⟩
  have hFS : (F.comp S).Homotopic (.id _) := by
    refine .symm ⟨⟨⟨fun y => ⟨pull T w ((y.1 : ℝ) * t₀) y.2, hpull _ y.2.2 _ (hI y.1)⟩,
      hpc.subtype_mk _⟩, fun y => Subtype.ext ?_, fun y => Subtype.ext ?_⟩⟩
    · show pull T w (((0 : unitInterval) : ℝ) * t₀) y = y
      rw [Icc.coe_zero, zero_mul, pull_zero]
    · show pull T w (((1 : unitInterval) : ℝ) * t₀) y = f (g (pull T w t₀ y))
      rw [Icc.coe_one, one_mul, hfS y y.2.1]
  have hVo : IsOpen (V \ f ⁻¹' K) := hV.sdiff (hK.preimage f.continuous)
  have : PathConnectedSpace ↥(V \ f ⁻¹' K) := isPathConnected_iff_pathConnectedSpace.1
    (hVo.isConnected_iff_isPathConnected.1 ⟨⟨p, hp⟩, hVc⟩)
  obtain ⟨γ, ⟨h⟩⟩ := ContinuousMap.exists_map_homotopic hFS (x := ⟨p, hp⟩) (y := ⟨q, hq⟩)
    (⟨⟨fun t => ⟨α t, hα t⟩, by fun_prop⟩, Subtype.ext α.source, Subtype.ext α.target⟩ :
      Path (F ⟨p, hp⟩) (F ⟨q, hq⟩))
  refine ⟨γ.map continuous_subtype_val, ⟨fun x => h x, by fun_prop⟩, fun t => (γ t).2, fun s => ?_,
    fun s => ?_, fun t => ?_, fun t => ?_, fun x => (h x).2⟩
  · exact congrArg Subtype.val (h.apply_zero s)
  · exact congrArg Subtype.val (h.apply_one s)
  · exact congrArg Subtype.val (h.source t)
  · exact congrArg Subtype.val (h.target t)

end HandleCalculus.Gompf
