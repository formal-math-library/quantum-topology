/-
Lemmas only: the sign shares of the heavy sectors make one smooth function on space.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.Overlap
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.SignShare

/-!
# The sign share as a function on space

The sign share of a sector is defined about one vertex.  Weighting the sign shares at the
nearest vertex by the cut-off weights of their sectors gives a function which does not depend
on the near vertex.  It is smooth and equals the sign share of a sector where
that sector weighs at least `7/8`, at every overlap.

## Main results

* `FloerLinks.Lattice.contDiff_overlapSign`
* `FloerLinks.Lattice.overlapSign_eq_signShare`
-/

open Grid.Cubical Finset
open scoped ContDiff

noncomputable section

namespace FloerLinks.Lattice

/-- The cut-off divided by its variable. -/
def cutoffRatio (t : ℝ) : ℝ := cutoff t / t

/-- The sign shares at the nearest vertex, weighted by the cut-off weights of their sectors. -/
def signField (sheets : Set Square) (neg : Square → Bool) (p : ℝ × ℝ × ℝ) : ℝ :=
  ∑ o, octantWeight (nearestVertex p) o p *
    (cutoffRatio (sectorFun sheets (nearestVertex p) o p) *
      signShare sheets neg (nearestVertex p) o p)

/-- The sign field with overlap `κ`. -/
def overlapSign (κ : ℝ) (sheets : Set Square) (neg : Square → Bool) (p : ℝ × ℝ × ℝ) : ℝ :=
  signField sheets neg (shrinkPoint κ p)

variable {κ : ℝ} {sheets : Set Square} {neg : Square → Bool} {v v' : Vertex} {o o' : Octant}
  {p : ℝ × ℝ × ℝ}

/-- The cut-off divided by its variable is smooth, as the cut-off vanishes about zero. -/
theorem contDiff_cutoffRatio : ContDiff ℝ ∞ cutoffRatio := by
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  rcases eq_or_ne t 0 with rfl | ht
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 3 / 4 by norm_num)] with s hs
    rw [cutoffRatio, cutoff_of_le hs.le, zero_div]
  · exact contDiff_cutoff.contDiffAt.div contDiffAt_id ht

/-- Weighted sums at two near vertices agree when the terms agree on shared cubes. -/
theorem sum_octantWeight_mul_eq (hp : IsNear v p) (hp' : IsNear v' p) {g g' : Octant → ℝ}
    (h : ∀ a u, octantCube v a = octantCube v' u → g a = g' u) :
    ∑ a, octantWeight v a p * g a = ∑ u, octantWeight v' u p * g' u := by
  have key : ∀ {v v' : Vertex} {a : Octant}, IsNear v p → IsNear v' p → octantWeight v a p ≠ 0 →
      ∃ u, octantCube v a = octantCube v' u ∧ octantWeight v' u p = octantWeight v a p :=
    fun {v v' a} hp hp' ha => by
      obtain ⟨u, hu⟩ := exists_eq_octantCube_of_cubeWeight_ne_zero hp' (c := octantCube v a)
        (by rwa [cubeWeight_octantCube hp])
      exact ⟨u, hu, by rw [← cubeWeight_octantCube hp', ← cubeWeight_octantCube hp, hu]⟩
  refine sum_bij_ne_zero (fun a _ ha => (key hp hp' (left_ne_zero_of_mul ha)).choose)
    (fun _ _ _ => mem_univ _) (fun a _ ha b _ hb e => ?_) (fun u _ hu => ?_) fun a _ ha => ?_
  · obtain ⟨ea, -⟩ := (key hp hp' (left_ne_zero_of_mul ha)).choose_spec
    obtain ⟨eb, -⟩ := (key hp hp' (left_ne_zero_of_mul hb)).choose_spec
    exact octantCube_injective v (ea.trans ((congrArg (octantCube v') e).trans eb.symm))
  · obtain ⟨a, e, hw⟩ := key hp' hp (left_ne_zero_of_mul hu)
    have hne : octantWeight v a p * g a ≠ 0 := by rwa [hw, h a u e.symm]
    refine ⟨a, mem_univ a, hne, octantCube_injective v' ?_⟩
    exact (key hp hp' (left_ne_zero_of_mul hne)).choose_spec.1.symm.trans e.symm
  · obtain ⟨e, hw⟩ := (key hp hp' (left_ne_zero_of_mul ha)).choose_spec
    exact congrArg₂ (· * ·) hw.symm (h a _ e)

/-- Any near vertex gives the same weight of a sector. -/
theorem sectorFun_eq_of_octantCube_eq (hac : IsAcuteAt sheets v) (hac' : IsAcuteAt sheets v')
    (hp : IsNear v p) (hp' : IsNear v' p) (e : octantCube v o = octantCube v' o') :
    sectorFun sheets v o p = sectorFun sheets v' o' p := by
  classical
  have he : ∀ (v : Vertex) (o : Octant), sectorFun sheets v o p =
      ∑ a, octantWeight v a p * if a ∈ sector sheets v o then 1 else 0 := fun v o => by
    simp [sectorFun]
  rw [he, he]
  refine sum_octantWeight_mul_eq hp hp' fun a u hau => ?_
  simp only [mem_sector]
  exact if_congr ⟨fun h => sameSector_of_octantCube_eq hac h e hau,
    fun h => sameSector_of_octantCube_eq hac' h e.symm hau.symm⟩ rfl rfl

/-- **The sign field near a vertex.** -/
theorem signField_eq_sum (hac : ∀ w, IsAcuteAt sheets w) (hp : IsNear v p) :
    signField sheets neg p = ∑ o, octantWeight v o p *
      (cutoffRatio (sectorFun sheets v o p) * signShare sheets neg v o p) :=
  sum_octantWeight_mul_eq (isNear_nearestVertex p) hp fun a u e => by
    rw [sectorFun_eq_of_octantCube_eq (hac _) (hac _) (isNear_nearestVertex p) hp e,
      signShare_eq_of_octantCube_eq (hac _) (hac _) (isNear_nearestVertex p) hp e]

/-- **The local form.** Where a sector weighs at least `7/8`, the sign field is its sign share. -/
theorem signField_eq_signShare (hac : ∀ w, IsAcuteAt sheets w) (hp : IsNear v p)
    (h : 7 / 8 ≤ sectorFun sheets v o p) :
    signField sheets neg p = signShare sheets neg v o p := by
  rw [signField_eq_sum hac hp, ← sum_subset (subset_univ (sector sheets v o)) fun a _ ha => ?_]
  · have e : ∀ a ∈ sector sheets v o, octantWeight v a p *
        (cutoffRatio (sectorFun sheets v a p) * signShare sheets neg v a p) =
          octantWeight v a p * (signShare sheets neg v o p / sectorFun sheets v o p) :=
      fun a ha => by
      have hs := mem_sector.1 ha
      rw [signShare_congr hs, sectorFun, sector_eq_of_sameSector hs, ← sectorFun, cutoffRatio,
        cutoff_of_ge h, one_div, inv_mul_eq_div]
    rw [sum_congr rfl e, ← sum_mul, ← sectorFun, mul_div_cancel₀ _ (by linarith)]
  · rw [cutoffRatio, cutoff_of_le, zero_div, zero_mul, mul_zero]
    linarith [sectorFun_add_sectorFun_le (p := p) (fun hs => ha (mem_sector.2 hs))]

/-- The sign share is at most three in size. -/
theorem abs_signShare_le : |signShare sheets neg v o p| ≤ 3 := by
  have hside : ∀ (up : Bool) (t : ℝ), sideWeight up t ≤ 1 ∧ 0 ≤ sideWeight up t := fun up t => by
    cases up <;> simp [sideWeight, step_nonneg, step_le_one]
  have hw : ∀ f : Octant × Plane, |faceUnit sheets neg v f.1 f.2 * faceWeight v f.1 f.2 p| ≤
      octantWeight v f.1 p := fun f => by
    have h1 : |faceUnit sheets neg v f.1 f.2| = 1 := by
      rw [faceUnit]
      split_ifs <;> simp
    rw [abs_mul, h1, one_mul, faceWeight, abs_of_nonneg
      (mul_nonneg (octantWeight_nonneg v _ p) (hside _ _).2)]
    exact mul_le_of_le_one_right (octantWeight_nonneg v _ p) (hside _ _).1
  calc |signShare sheets neg v o p|
      ≤ ∑ f ∈ sectorFaces sheets v o, |faceUnit sheets neg v f.1 f.2 * faceWeight v f.1 f.2 p| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ f ∈ sectorFaces sheets v o, octantWeight v f.1 p := sum_le_sum fun f _ => hw f
    _ ≤ ∑ f ∈ univ ×ˢ planes, octantWeight v f.1 p :=
        sum_le_sum_of_subset_of_nonneg
          (fun f hf => mem_product.2 ⟨mem_univ _, mem_planes _⟩)
          fun f _ _ => octantWeight_nonneg v _ p
    _ = 3 := by
        rw [sum_product_right, sum_congr rfl fun r _ => sum_octantWeight v p]
        simp [planes]

/-- Near a vertex a shrunk point has the sign share of the magnified one. -/
theorem signShare_shrinkPoint (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (h : IsNear v p) :
    signShare sheets neg v o (shrinkPoint κ p) = signShare sheets neg v o (magnifyAt κ v p) := by
  refine sum_congr rfl fun f _ => ?_
  rw [faceWeight, faceWeight, octantWeight_shrinkPoint hκ hκ₁ h, shrinkPoint, magnifyAt,
    pointCoord_ofCoord, pointCoord_ofCoord, add_sub_cancel_left]
  simp only [sideWeight, (shrinkCoord_spec hκ hκ₁ (h f.2)).2]

/-- **The sign field is smooth.** -/
theorem contDiff_overlapSign (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hac : ∀ w, IsAcuteAt sheets w) :
    ContDiff ℝ ∞ (overlapSign κ sheets neg) := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  set v := nearestVertex p
  refine ContDiffAt.congr_of_eventuallyEq
    (f := fun p' => ∑ o, octantWeight v o (magnifyAt κ v p') *
      (cutoffRatio (sectorFun sheets v o (magnifyAt κ v p')) *
        signShare sheets neg v o (magnifyAt κ v p'))) ?_ ?_
  · exact (ContDiff.sum fun (o : Octant) _ => ((contDiff_octantWeight v o).mul
      ((contDiff_cutoffRatio.comp contDiff_sectorFun).mul contDiff_signShare)).comp
        (contDiff_magnifyAt κ v)).contDiffAt
  · filter_upwards [eventually_isNear (isNear_nearestVertex p)] with p' h
    rw [overlapSign, signField_eq_sum hac (isNear_shrinkPoint hκ hκ₁ h)]
    simp only [octantWeight_shrinkPoint hκ hκ₁ h, sectorFun_shrinkPoint hκ hκ₁ h,
      signShare_shrinkPoint hκ hκ₁ h, v]

/-- **Where a sector weighs at least `7/8`, the sign field is its sign share.** -/
theorem overlapSign_eq_signShare (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hac : ∀ w, IsAcuteAt sheets w)
    (h : IsNear v p) (hF : 7 / 8 ≤ sectorFun sheets v o (magnifyAt κ v p)) :
    overlapSign κ sheets neg p = signShare sheets neg v o (magnifyAt κ v p) := by
  rw [← sectorFun_shrinkPoint hκ hκ₁ h] at hF
  rw [overlapSign, signField_eq_signShare hac (isNear_shrinkPoint hκ hκ₁ h) hF,
    signShare_shrinkPoint hκ hκ₁ h]

/-- The local form holds near the point. -/
theorem eventually_overlapSign_eq (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hac : ∀ w, IsAcuteAt sheets w)
    (h : IsNear v p) (hF : 7 / 8 < sectorFun sheets v o (magnifyAt κ v p)) :
    overlapSign κ sheets neg =ᶠ[nhds p]
      fun p' => signShare sheets neg v o (magnifyAt κ v p') := by
  filter_upwards [eventually_isNear h, continuousAt_const.eventually_lt
    (contDiff_sectorFun.continuous.comp (contDiff_magnifyAt κ v).continuous).continuousAt hF]
    with p' h₁ h₂
  exact overlapSign_eq_signShare hκ hκ₁ hac h₁ h₂.le

end FloerLinks.Lattice

end
