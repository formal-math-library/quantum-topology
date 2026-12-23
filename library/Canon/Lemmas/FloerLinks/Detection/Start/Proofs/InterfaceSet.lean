/-
Lemmas only: the levels of a rounded set of cubes are near its interface.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.Coordinates
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Coarse.SideValue
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.CurveWindowExists
import Mathlib.Topology.MetricSpace.Thickening

/-!
# The interface of a set of cubes

For a two-sided set the points where the rounded outside has the value `15/16` come within the
overlap of the interface, which is compact, so a zero of a continuous function close enough to it
is close to a zero on it.

## Main results

* `FloerLinks.Lattice.exists_mem_interfaceSet_near`
* `FloerLinks.Lattice.exists_zero_mem_interfaceSet_near`
-/

open Set Metric Grid.Cubical
open FloerLinks.Detection (outerFaces mem_outerFaces)

noncomputable section

namespace FloerLinks.Lattice

variable {N : ℕ} {P : Finset Vertex}

/-- A vector of space is no longer than the sum of its coordinates. -/
theorem norm_le_sum_abs (y : Space) : ‖y‖ ≤ |y 0| + |y 1| + |y 2| := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs]
  nlinarith [abs_nonneg (y 0), abs_nonneg (y 1), abs_nonneg (y 2)]

/-- **A level of the rounded outside runs within the overlap of the interface.** -/
theorem exists_mem_interfaceSet_near (hN : 0 < N) (hP : IsTwoSided P) {κ : ℝ} (hκ : 0 < κ)
    (hκ₁ : κ ≤ 1) {y : Space}
    (h : overlapFun κ ↑(outerFaces P) (↑P : Set Vertex)ᶜ (latticeCoords N y) = 15 / 16) :
    ∃ x ∈ interfaceSet N P, dist y x ≤ κ / N := by
  classical
  set p := latticeCoords N y with hp
  set v := nearestVertex p
  have hv : IsNear v p := isNear_nearestVertex p
  obtain ⟨o, ho, hF, e⟩ := exists_sector_of_lt_overlapFun hκ hκ₁ hP.acute
    (isRegion_compl P) hv (by rw [h]; norm_num)
  have hoP : octantCube v o ∉ P := ho
  have hs := hP.sectorValue_eq hκ hκ₁ hv o
  rw [sectorValue, magnified_eq_magnifyAt, ← hp, if_neg hoP, ← e, h,
    sideValue_eq_sum hκ hκ₁ hv, magnified_eq_magnifyAt, ← hp] at hs
  obtain ⟨a, ha, hwa⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ a ∈ Finset.univ.filter (fun a => octantCube v a ∈ P),
      octantWeight v a (magnifyAt κ v p) ≠ 0 by intro h0; rw [h0] at hs; norm_num at hs)
  obtain ⟨b, hb, hwb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ b ∈ sector (↑(outerFaces P) : Set Square) v o,
      octantWeight v b (magnifyAt κ v p) ≠ 0 by
        intro h0; rw [sectorFun, h0] at hF; norm_num at hF)
  have haP : octantCube v a ∈ P := (Finset.mem_filter.1 ha).2
  have hbP : octantCube v b ∉ P := fun hm => hoP (((hP.sameSector v o b).1 (mem_sector.1 hb)).2 hm)
  set f : Plane → ℝ := fun q =>
    if |(pointCoord q p - normalCoord q v) / κ| < 1 / 4 then (normalCoord q v : ℝ)
    else pointCoord q p with hf
  have hmem : ∀ o', octantWeight v o' (magnifyAt κ v p) ≠ 0 →
      ofCoord f ∈ closedCube (octantCube v o') := by
    intro o' hw q
    have hq : sideWeight (o'.side q) ((pointCoord q p - normalCoord q v) / κ) ≠ 0 := by
      have := Finset.prod_ne_zero_iff.1 hw q (mem_planes q)
      rwa [magnifyAt, pointCoord_ofCoord, add_sub_cancel_left] at this
    obtain ⟨d₁, d₂⟩ := abs_le.1 (abs_sub_nearestVertex p q)
    rw [pointCoord_ofCoord, normalCoord_octantCube, hf]
    beta_reduce
    have hsign : ¬|(pointCoord q p - normalCoord q v) / κ| < 1 / 4 →
        (o'.side q = true → 0 ≤ pointCoord q p - normalCoord q v) ∧
        (o'.side q = false → pointCoord q p - normalCoord q v ≤ 0) := fun hn => by
      constructor <;> intro hup <;> rw [hup] at hq <;> by_contra hd
      · refine hq (step_of_le ?_)
        have hneg := div_neg_of_neg_of_pos (not_le.1 hd) hκ
        rw [abs_of_neg hneg, not_lt] at hn
        linarith
      · refine hq (sub_eq_zero.2 (step_of_ge ?_).symm)
        rw [abs_of_pos (div_pos (not_le.1 hd) hκ), not_lt] at hn
        linarith
    cases hup : o'.side q <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
      split_ifs with hin <;> push_cast <;>
      first
        | constructor <;> linarith
        | (have := (hsign hin).2 hup; constructor <;> linarith)
        | (have := (hsign hin).1 hup; constructor <;> linarith)
  refine ⟨latticeSpace N (ofCoord f), ⟨⟨_, haP, ?_⟩, _, hbP, ?_⟩, ?_⟩
  · rw [latticeCoords_latticeSpace hN]
    exact hmem a hwa
  · rw [latticeCoords_latticeSpace hN]
    exact hmem b hwb
  · have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have key : ∀ q, |(y - latticeSpace N (ofCoord f)) (axisIndex q)| ≤ κ / (4 * N) := fun q => by
      rw [PiLp.sub_apply, latticeSpace_apply, pointCoord_ofCoord,
        show y (axisIndex q) = pointCoord q p / N by
          rw [hp, pointCoord_latticeCoords, mul_div_assoc, div_self hN'.ne', mul_one],
        ← sub_div, abs_div, Nat.abs_cast, ← div_div κ 4 (N : ℝ)]
      refine div_le_div_of_nonneg_right ?_ hN'.le
      rw [hf]
      beta_reduce
      split_ifs with hin
      · rw [abs_div, abs_of_pos hκ, div_lt_iff₀ hκ] at hin
        linarith
      · rw [sub_self, abs_zero]
        positivity
    rw [dist_eq_norm]
    refine (norm_le_sum_abs _).trans ?_
    have h₀ := key .xz
    have h₁ := key .yz
    have h₂ := key .xy
    simp only [axisIndex] at h₀ h₁ h₂
    have : κ / (4 * N) = κ / N / 4 := by ring
    have := div_pos hκ hN'
    linarith

/-- **A zero close to the interface is close to a zero on it.** -/
theorem exists_zero_mem_interfaceSet_near (hN : 0 < N) {g : Space → ℝ} (hg : Continuous g)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ, 0 < δ ∧ ∀ y, g y = 0 → (∃ x ∈ interfaceSet N P, dist y x ≤ δ) →
      ∃ z ∈ interfaceSet N P, g z = 0 ∧ dist y z < η := by
  have hS := isCompact_interfaceSet (P := P) hN
  set K := cthickening 1 (interfaceSet N P) ∩ {y | g y = 0} ∩
    ⋂ z ∈ interfaceSet N P ∩ {y | g y = 0}, {y | η ≤ dist y z}
  have hK : IsCompact K :=
    (hS.cthickening.inter_right (isClosed_eq hg continuous_const)).inter_right
    (isClosed_biInter fun z _ => isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hd : Disjoint K (interfaceSet N P) := disjoint_left.2 fun y hy hyS => by
    have := mem_iInter₂.1 hy.2 y ⟨hyS, hy.1.2⟩
    simp only [mem_ofPred_eq, dist_self] at this
    linarith
  obtain ⟨δ, hδ, hdis⟩ := hd.exists_thickenings hK hS.isClosed
  refine ⟨min (δ / 2) 1, lt_min (by linarith) one_pos, fun y hy ⟨x, hx, hxy⟩ => ?_⟩
  by_contra! hn
  refine disjoint_left.1 hdis (self_subset_thickening hδ K ⟨⟨?_, hy⟩, mem_iInter₂.2 fun z hz =>
    hn z hz.1 hz.2⟩) (mem_thickening_iff.2 ⟨x, hx, by linarith [min_le_left (δ / 2) 1]⟩)
  exact mem_cthickening_of_dist_le y x _ _ hx (hxy.trans (min_le_right _ _))

end FloerLinks.Lattice

end
