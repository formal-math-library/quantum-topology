/-
Levels of holonomies and the region of the lift.
-/
import Canon.Lemmas.Hyperbolic.Branched.PieceMap

/-!
# The region of the lift by levels

The image of an end consists of the points that its holonomy moves least, and the tube of level
`1/20` of those moved by at most that level.  So a set of points described by the levels of the
holonomies about a point moved little by all of them lies in the region of the lift.

## Main results

* `Hyperbolic.Branched.IsEnd.image_eq`, `IsEnd.infDist_eq_radius`, `IsEnd.infDist_le_radius`.
* `Hyperbolic.Branched.IsEndSystem.mem_liftRegion`.
-/

open Real Set Metric HypConvex

noncomputable section

namespace Hyperbolic.Branched

variable {X ι : Type*} [MetricSpace X] [CompleteSpace X] {D : X → UpperHalfSpace} {Sing : Set X}

namespace IsEnd

variable {E : EndData X} (hE : IsEnd D Sing E)
include hE

/-- The image of an end is where the holonomy moves least. -/
theorem image_eq :
    D '' E.carrier = {u | sinh (dist u (E.hol • u) / 2) ≤ E.outer - E.inner} := by
  refine Subset.antisymm hE.displacement_mem fun u hu => ?_
  by_contra h
  rw [mem_ofPred_eq, hE.displacement u h, ← E.profile_zero] at hu
  exact absurd ((EndData.strictMono_profile hE.outer_pos hE.inner_nonneg).le_iff_le.1 hu)
    (not_le.2 ((hE.isClosed_image.notMem_iff_infDist_pos (hE.nonempty.image D)).1 h))

omit [CompleteSpace X] in
/-- The profile at the distance from the image is at most the displacement. -/
theorem profile_infDist_le {u : UpperHalfSpace} {t : ℝ} (h : sinh (dist u (E.hol • u) / 2) ≤ t)
    (ht : E.outer - E.inner ≤ t) : E.profile (infDist u (D '' E.carrier)) ≤ t := by
  by_cases hu : u ∈ D '' E.carrier
  · rwa [infDist_zero_of_mem hu, EndData.profile_zero]
  · rwa [← hE.displacement u hu]

omit [CompleteSpace X] in
/-- Points moved by at most a level lie within its radius. -/
theorem infDist_le_radius {u : UpperHalfSpace} {t : ℝ} (ht0 : 0 < t)
    (h : sinh (dist u (E.hol • u) / 2) ≤ t) (ht : E.outer - E.inner ≤ t) :
    infDist u (D '' E.carrier) ≤ E.radius t :=
  EndData.le_radius hE.outer_pos hE.inner_nonneg ht0 (hE.profile_infDist_le h ht)

omit [CompleteSpace X] in
/-- Points at a level above the least lie at its radius. -/
theorem infDist_eq_radius {u : UpperHalfSpace} {t : ℝ} (ht0 : 0 < t)
    (h : sinh (dist u (E.hol • u) / 2) = t) (ht : E.outer - E.inner < t) :
    infDist u (D '' E.carrier) = E.radius t := by
  have hu : u ∉ D '' E.carrier := fun hu => by
    have := hE.displacement_mem u hu; linarith
  exact (EndData.strictMono_profile hE.outer_pos hE.inner_nonneg).injective
    (by rw [EndData.profile_radius hE.outer_pos hE.inner_nonneg ht0, ← hE.displacement u hu, h])

end IsEnd

namespace IsEndSystem

variable {E : ι → EndData X} {t₁ : ℝ} (hS : IsEndSystem D Sing E t₁)
  (hX : ∀ (x : X) (r : ℝ), 0 < r → IsHypBall x r) {s : Finset ι} {x₀ : X}
  (hx₀ : ∀ i ∈ s, infDist x₀ (E i).carrier ≤ (E i).radius (1 / 20) + 140)
include hS hX hx₀

/-- A point moved by at most `2` by two of the holonomies is near the image of the centre. -/
theorem dist_le_of_sinh_le {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) {o : UpperHalfSpace}
    (hoi : sinh (dist o ((E i).hol • o) / 2) ≤ 2) (hoj : sinh (dist o ((E j).hol • o) / 2) ≤ 2) :
    dist o (D x₀) ≤ 433 := by
  have key : ∀ k, sinh (dist o ((E k).hol • o) / 2) ≤ 2 →
      infDist o (D '' (E k).carrier) ≤ (E k).radius (1 / 20) + 4 := fun k hk => by
    have hA := (hS.isEnd k).outer_pos
    have hB := (hS.isEnd k).inner_nonneg
    refine (EndData.strictMono_profile hA hB).le_iff_le.1
      (((hS.isEnd k).profile_infDist_le hk ?_).trans ?_)
    · linarith [hS.outer_le_forty k, (hS.isEnd k).inner_nonneg]
    refine le_trans ?_ (EndData.exp_mul_profile_le hB _ (by norm_num : (0 : ℝ) ≤ 4))
    rw [EndData.profile_radius hA hB (by norm_num)]
    have h1 : exp (4 : ℝ) = exp 1 ^ 4 := by rw [← exp_nat_mul]; norm_num
    have h2 : (27 / 10 : ℝ) ^ 4 ≤ exp 1 ^ 4 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 4
    linarith
  linarith [hS.dist_map_le_of_near hX hij (hx₀ i hi) (hx₀ j hj) le_rfl (key i hoi) (key j hoj)]

/-- **The region by levels**: about a point `o` moved by at most `2` by two of the holonomies, the
points within hyperbolic cosine `1000` of `o`, those moved least, and those on radial segments to
level `1/20` within that distance of `o` lie in the region of the lift. -/
theorem mem_liftRegion {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) {o u : UpperHalfSpace}
    (hoi : sinh (dist o ((E i).hol • o) / 2) ≤ 2) (hoj : sinh (dist o ((E j).hol • o) / 2) ≤ 2)
    (hu : cosh (dist o u) ≤ 1000 ∨ ∃ k ∈ s,
      sinh (dist u ((E k).hol • u) / 2) ≤ (E k).outer - (E k).inner ∨ ∃ z w,
        sinh (dist w ((E k).hol • w) / 2) = 1 / 20 ∧
        infDist u {v | sinh (dist v ((E k).hol • v) / 2) ≤ (E k).outer - (E k).inner} = dist z u ∧
        infDist w {v | sinh (dist v ((E k).hol • v) / 2) ≤ (E k).outer - (E k).inner} = dist z w ∧
        dist z u + dist u w = dist z w ∧ cosh (dist o w) ≤ 1000) :
    u ∈ liftRegion D E (D x₀) s := by
  have ho := hS.dist_le_of_sinh_le hX hx₀ hi hj hij hoi hoj
  have hball : ∀ v, cosh (dist o v) ≤ 1000 → v ∈ closedBall (D x₀) 1000 := fun v hv => by
    have h8 : dist o v ≤ 8 := by
      by_contra h
      rw [not_le] at h
      have h1 : cosh 8 < cosh (dist o v) := cosh_lt_cosh.2 (by
        rwa [abs_of_nonneg dist_nonneg, abs_of_pos (by norm_num)])
      have h2 : exp (8 : ℝ) = exp 1 ^ 8 := by rw [← exp_nat_mul]; norm_num
      have h3 : (27 / 10 : ℝ) ^ 8 ≤ exp 1 ^ 8 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 8
      rw [cosh_eq] at h1
      linarith [exp_pos (-8 : ℝ)]
    exact mem_closedBall.2 (by linarith [dist_triangle v o (D x₀), dist_comm o v])
  rcases hu with hu | ⟨k, hk, hu | ⟨z, w, hw, huz, hwz, hsum, hwo⟩⟩
  · exact Or.inl (hball u hu)
  · refine Or.inr (mem_iUnion₂.2 ⟨k, hk, Or.inl ?_⟩)
    rw [(hS.isEnd k).image_eq]
    exact hu
  · rw [← (hS.isEnd k).image_eq] at huz hwz
    have hR := (hS.isEnd k).infDist_eq_radius (by norm_num) hw
      (by linarith [hS.outer_le_forty k, (hS.isEnd k).inner_nonneg])
    refine Or.inr (mem_iUnion₂.2 ⟨k, hk, Or.inr ⟨w, hball w hwo, hR, ?_⟩⟩)
    rw [← hR, hwz, huz]
    linarith

end IsEndSystem

end Hyperbolic.Branched
