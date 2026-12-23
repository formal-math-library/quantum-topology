import Canon.Export.TQFT.StandardHandlebodies
import Canon.Lemmas.Analysis.SmoothFlow
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# A flow of space that carries the standard handlebodies into themselves

There is a smooth flow of `ℝ³` which carries the closure of the standard handlebodies of the listed
genera into the open handlebodies at every positive time.  Its field points inwards at every wall:
away from the holes, towards the axis, and towards the middle of each slab.

## Main results

* `Published2.BHMV.forall_pos_of_flow`: a flow that enters a region through its walls.
* `Published2.BHMV.isCompact_closure_standardHandlebodies`: the standard handlebodies are bounded.
* `Published2.BHMV.exists_contraction`: the flow.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Published2.BHMV

/-- **Entering through the walls.**  Let the region of a space be given by finitely many functions
`a i`, which are nonnegative on it.  If a flow increases `a i` at every point of the region where it
vanishes, then after any positive time a point of the region is off its walls. -/
theorem forall_pos_of_flow {X ι : Type*} [Finite ι] {Θ : ℝ → X → X} (h0 : ∀ x, Θ 0 x = x)
    {a d : ι → X → ℝ} (hd : ∀ i x t, HasDerivAt (fun s => a i (Θ s x)) (d i (Θ t x)) t)
    (hpos : ∀ x, (∀ i, 0 ≤ a i x) → ∀ i, a i x = 0 → 0 < d i x) {x : X} (hx : ∀ i, 0 ≤ a i x)
    {t : ℝ} (ht : 0 < t) (i : ι) : 0 < a i (Θ t x) := by
  have hsign : ∀ s, (∀ i, 0 ≤ a i (Θ s x)) → ∀ i, a i (Θ s x) = 0 →
      ∀ᶠ r in 𝓝 s, SignType.sign (a i (Θ r x)) = SignType.sign (r - s) := fun s hs i hi =>
    eventually_nhdsWithin_sign_eq_of_deriv_pos (f := fun r => a i (Θ r x))
      ((hd i x s).deriv ▸ hpos _ hs i hi) hi
  have hcont : ∀ i, Continuous fun s => a i (Θ s x) := fun i =>
    continuous_iff_continuousAt.2 fun s => (hd i x s).continuousAt
  have hall : Icc 0 t ⊆ {s | ∀ i, 0 ≤ a i (Θ s x)} := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ (by simpa [h0] using hx) fun s hs => ?_
    · refine IsClosed.inter ?_ isClosed_Icc
      simp only [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (hcont i)
    · refine eventually_all.2 fun i => ?_
      rcases (hs.1 i).eq_or_lt with hi | hi
      · filter_upwards [nhdsWithin_le_nhds (hsign s hs.1 i hi.symm), self_mem_nhdsWithin]
          with r hr hsr
        rw [sign_pos (sub_pos.2 hsr), sign_eq_one_iff] at hr
        exact hr.le
      · filter_upwards [nhdsWithin_le_nhds ((hcont i).continuousAt.eventually (lt_mem_nhds hi))]
          with r hr
        exact hr.le
  refine (hall ⟨ht.le, le_rfl⟩ i).lt_of_ne' fun hi => ?_
  have h1 : ∀ᶠ r in 𝓝[<] t, SignType.sign (a i (Θ r x)) = SignType.sign (r - t) :=
    nhdsWithin_le_nhds (hsign t (hall ⟨ht.le, le_rfl⟩) i hi)
  obtain ⟨r, hr, hrt, hr0⟩ := (h1.and (Ioo_mem_nhdsLT ht)).exists |>.imp
    fun r h => (⟨h.1, h.2.2, h.2.1⟩ : _ ∧ r < t ∧ 0 < r)
  rw [sign_neg (sub_neg.2 hrt), sign_eq_neg_one_iff] at hr
  exact absurd (hall ⟨hr0.le, hrt.le⟩ i) (not_le.2 hr)

variable {genera : List ℕ}

/-- The walls of the `k`-th standard handlebody: it is where all these functions are positive. -/
def wall (genera : List ℕ) (k : Fin genera.length) :
    Fin 3 ⊕ Fin (genera.get k) → EuclideanSpace ℝ (Fin 3) → ℝ
  | .inl 0, p => p 2 - 2 * (k : ℕ)
  | .inl 1, p => 2 * (k : ℕ) + 1 - p 2
  | .inl 2, p => (3 * (genera.get k : ℕ) + 2) ^ 2 - (p 0 ^ 2 + p 1 ^ 2)
  | .inr j, p => (p 0 - 3 * ((j : ℕ) + 1)) ^ 2 + p 1 ^ 2 - 1

theorem mem_standardHandlebodies_iff {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ Export.standardHandlebodies genera ↔ ∃ k, ∀ i, 0 < wall genera k i p := by
  refine exists_congr fun k => ?_
  have h1 : ‖Export.spacePlaneCoord p‖ < 3 * (genera.get k : ℕ) + 2 ↔
      p 0 ^ 2 + p 1 ^ 2 < (3 * (genera.get k : ℕ) + 2) ^ 2 := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (by positivity), Complex.sq_norm, Complex.normSq_apply]
    simp only [Export.spacePlaneCoord]
    rw [← sq, ← sq]
  have h2 : ∀ j : Fin (genera.get k), 1 < ‖Export.spacePlaneCoord p - 3 * ((j : ℕ) + 1)‖ ↔
      1 < (p 0 - 3 * ((j : ℕ) + 1)) ^ 2 + p 1 ^ 2 := fun j => by
    rw [← sq_lt_sq₀ zero_le_one (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply, one_pow]
    simp [Export.spacePlaneCoord, sq]
  constructor
  · rintro ⟨hz, hR, hj⟩ (i | j)
    · fin_cases i
      · exact sub_pos.2 hz.1
      · exact sub_pos.2 hz.2
      · exact sub_pos.2 (h1.1 hR)
    · exact sub_pos.2 ((h2 j).1 (hj j))
  · intro h
    exact ⟨⟨sub_pos.1 (h (.inl 0)), sub_pos.1 (h (.inl 1))⟩, h1.2 (sub_pos.1 (h (.inl 2))),
      fun j => (h2 j).2 (sub_pos.1 (h (.inr j)))⟩

theorem continuous_wall (k : Fin genera.length) (i : Fin 3 ⊕ Fin (genera.get k)) :
    Continuous (wall genera k i) := by
  have hc : ∀ i : Fin 3, Continuous fun p : EuclideanSpace ℝ (Fin 3) => p i := fun i =>
    PiLp.continuous_apply 2 _ i
  rcases i with i | j
  · fin_cases i
    · exact (hc 2).sub continuous_const
    · exact continuous_const.sub (hc 2)
    · exact continuous_const.sub (((hc 0).pow 2).add ((hc 1).pow 2))
  · exact ((((hc 0).sub continuous_const).pow 2).add ((hc 1).pow 2)).sub continuous_const

/-- A point of the closure of the standard handlebodies is on the inner side of the walls of one of
them, or on a wall. -/
theorem exists_wall_nonneg_of_mem_closure {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ closure (Export.standardHandlebodies genera : Set (EuclideanSpace ℝ (Fin 3)))) :
    ∃ k, ∀ i, 0 ≤ wall genera k i p := by
  have hc : IsClosed {p | ∃ k, ∀ i, 0 ≤ wall genera k i p} := by
    simp only [ofPred_exists, ofPred_forall]
    exact isClosed_iUnion_of_finite fun k => isClosed_iInter fun i =>
      isClosed_le continuous_const (continuous_wall k i)
  refine closure_minimal (fun q hq => ?_) hc hp
  obtain ⟨k, hk⟩ := mem_standardHandlebodies_iff.1 hq
  exact ⟨k, fun i => (hk i).le⟩

/-- The closure of the standard handlebodies is compact. -/
theorem isCompact_closure_standardHandlebodies (genera : List ℕ) :
    IsCompact (closure (Export.standardHandlebodies genera : Set (EuclideanSpace ℝ (Fin 3)))) := by
  refine Bornology.IsBounded.isCompact_closure ?_
  have h : (Export.standardHandlebodies genera : Set (EuclideanSpace ℝ (Fin 3))) ⊆
      ⋃ k, {p | ∀ i, 0 < wall genera k i p} := fun p hp => by
    simpa using mem_standardHandlebodies_iff.1 hp
  refine (Bornology.isBounded_iUnion.2 fun k => ?_).subset h
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 3)))
    (r := Real.sqrt ((3 * (genera.get k : ℕ) + 2) ^ 2 + (2 * (k : ℕ) + 1) ^ 2))).subset fun p hp => ?_
  rw [mem_closedBall_zero_iff]
  refine Real.le_sqrt_of_sq_le ?_
  have h1 : p 0 ^ 2 + p 1 ^ 2 < (3 * (genera.get k : ℕ) + 2) ^ 2 := sub_pos.1 (hp (.inl 2))
  have h2 : 2 * ((k : ℕ) : ℝ) < p 2 := sub_pos.1 (hp (.inl 0))
  have h3 : p 2 < 2 * ((k : ℕ) : ℝ) + 1 := sub_pos.1 (hp (.inl 1))
  have h4 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  nlinarith

/-- The square of the distance to the axis through the centre of the hole `j`. -/
private def holeSq (j : ℕ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (p 0 - 3 * (j + 1)) ^ 2 + p 1 ^ 2

/-- The weight of the hole `j` at a point: `1` near the hole and `0` off a larger disc. -/
private def holeWeight (j : ℕ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.smoothTransition (2 - holeSq j p)

private theorem holeWeight_nonneg (j : ℕ) (p : EuclideanSpace ℝ (Fin 3)) : 0 ≤ holeWeight j p :=
  Real.smoothTransition.nonneg _

private theorem holeWeight_eq_zero {j : ℕ} {p : EuclideanSpace ℝ (Fin 3)} (h : 2 ≤ holeSq j p) :
    holeWeight j p = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem holeWeight_eq_one {j : ℕ} {p : EuclideanSpace ℝ (Fin 3)} (h : holeSq j p ≤ 1) :
    holeWeight j p = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The field that points away from the holes and towards the axis, for `G` holes. -/
private def inward (G : ℕ) (p : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ
  | 0 => ∑ j ∈ Finset.range G, holeWeight j p * (p 0 - 3 * (j + 1)) - p 0 / (3 * G + 3)
  | 1 => ∑ j ∈ Finset.range G, holeWeight j p * p 1 - p 1 / (3 * G + 3)
  | 2 => Real.cos (Real.pi * p 2)

/-- The rate at which the field `u` increases the walls of the `k`-th handlebody. -/
private def wallRate (genera : List ℕ) (k : Fin genera.length) (u : Fin 3 → ℝ) :
    Fin 3 ⊕ Fin (genera.get k) → EuclideanSpace ℝ (Fin 3) → ℝ
  | .inl 0, _ => u 2
  | .inl 1, _ => -u 2
  | .inl 2, p => -(2 * p 0 * u 0 + 2 * p 1 * u 1)
  | .inr j, p => 2 * (p 0 - 3 * ((j : ℕ) + 1)) * u 0 + 2 * p 1 * u 1

private theorem hasDerivAt_wall (k : Fin genera.length) (i : Fin 3 ⊕ Fin (genera.get k))
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {u : Fin 3 → ℝ} {t : ℝ}
    (hγ : ∀ i, HasDerivAt (fun s => γ s i) (u i) t) :
    HasDerivAt (fun s => wall genera k i (γ s)) (wallRate genera k u i (γ t)) t := by
  rcases i with i | j
  · fin_cases i
    · exact (hγ 2).sub_const _
    · exact (hγ 2).const_sub _
    · refine ((((hγ 0).pow 2).add ((hγ 1).pow 2)).const_sub _).congr_deriv ?_
      simp [wallRate]
  · refine (((((hγ 0).sub_const (3 * ((j : ℕ) + 1) : ℝ)).pow 2).add ((hγ 1).pow 2)).sub_const
      1).congr_deriv ?_
    simp [wallRate]

/-- On the outer wall of a handlebody the field of a hole does not point outwards. -/
private theorem outer_term_nonpos {g : ℕ} {p : EuclideanSpace ℝ (Fin 3)}
    (h : p 0 ^ 2 + p 1 ^ 2 = (3 * (g : ℝ) + 2) ^ 2) (j : ℕ) :
    holeWeight j p * (p 0 * (p 0 - 3 * (j + 1)) + p 1 ^ 2) ≤ 0 := by
  rcases le_or_gt 2 (holeSq j p) with hj | hj
  · rw [holeWeight_eq_zero hj, zero_mul]
  refine mul_nonpos_of_nonneg_of_nonpos (holeWeight_nonneg j p) ?_
  rw [holeSq] at hj
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hp0 : p 0 ≤ 3 * (g : ℝ) + 2 := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (p 1)])
    (by positivity) |>.2
  rcases lt_or_ge j g with hjg | hjg
  · have h1 : (j : ℝ) + 1 ≤ g := by exact_mod_cast hjg
    have h2 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith [mul_le_mul_of_nonneg_left hp0 (by positivity : (0 : ℝ) ≤ 3 * (j + 1))]
  · have h1 : (g : ℝ) ≤ j := by exact_mod_cast hjg
    nlinarith

/-- On the wall of a hole, the other holes are far away. -/
private theorem two_le_holeSq {i j : ℕ} {p : EuclideanSpace ℝ (Fin 3)} (h : holeSq j p = 1)
    (hij : i ≠ j) : 2 ≤ holeSq i p := by
  rw [holeSq] at h ⊢
  have h0 : |p 0 - 3 * (j + 1)| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (p 1)])
    zero_le_one
  obtain ⟨h1, h2⟩ := abs_le.1 h0
  rcases lt_or_gt_of_ne hij with hij | hij
  · have h3 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    nlinarith
  · have h3 : (j : ℝ) + 1 ≤ i := by exact_mod_cast hij
    nlinarith

private theorem wallRate_pos {G : ℕ} (hG : ∀ g ∈ genera, g ≤ G) (k : Fin genera.length)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : ∀ i, 0 ≤ wall genera k i p)
    (i : Fin 3 ⊕ Fin (genera.get k)) (hi : wall genera k i p = 0) :
    0 < wallRate genera k (inward G p) i p := by
  have hgG : (genera.get k : ℕ) ≤ G := hG _ (List.get_mem _ _)
  have hgG' : ((genera.get k : ℕ) : ℝ) ≤ G := by exact_mod_cast hgG
  have hR : p 0 ^ 2 + p 1 ^ 2 ≤ (3 * (genera.get k : ℕ) + 2) ^ 2 := sub_nonneg.1 (hp (.inl 2))
  have hε : (0 : ℝ) < 3 * G + 3 := by positivity
  rcases i with i | j
  · fin_cases i
    · have h2 : p 2 = 2 * (k : ℕ) := sub_eq_zero.1 hi
      show 0 < Real.cos (Real.pi * p 2)
      rw [h2, show Real.pi * (2 * ((k : ℕ) : ℝ)) = ((k : ℕ) : ℝ) * (2 * Real.pi) by ring,
        Real.cos_nat_mul_two_pi]
      exact one_pos
    · have h2 : p 2 = 2 * (k : ℕ) + 1 := (sub_eq_zero.1 hi).symm
      show 0 < -Real.cos (Real.pi * p 2)
      rw [h2, show Real.pi * (2 * ((k : ℕ) : ℝ) + 1) = ((k : ℕ) : ℝ) * (2 * Real.pi) + Real.pi by
        ring, Real.cos_nat_mul_two_pi_add_pi]
      norm_num
    · have h2 : p 0 ^ 2 + p 1 ^ 2 = (3 * (genera.get k : ℕ) + 2) ^ 2 := (sub_eq_zero.1 hi).symm
      have hsum : ∑ j ∈ Finset.range G, holeWeight j p * (p 0 * (p 0 - 3 * (j + 1)) + p 1 ^ 2) ≤ 0 :=
        Finset.sum_nonpos fun j _ => outer_term_nonpos h2 j
      have key : wallRate genera k (inward G p) (.inl 2) p =
          2 * ((p 0 ^ 2 + p 1 ^ 2) / (3 * G + 3)) -
            2 * ∑ j ∈ Finset.range G, holeWeight j p * (p 0 * (p 0 - 3 * (j + 1)) + p 1 ^ 2) := by
        have h3 : ∑ j ∈ Finset.range G, holeWeight j p * (p 0 * (p 0 - 3 * (j + 1)) + p 1 ^ 2) =
            p 0 * ∑ j ∈ Finset.range G, holeWeight j p * (p 0 - 3 * (j + 1)) +
              p 1 * ∑ j ∈ Finset.range G, holeWeight j p * p 1 := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [h3]
        simp only [wallRate, inward]
        ring
      have h4 : 0 < (p 0 ^ 2 + p 1 ^ 2) / (3 * (G : ℝ) + 3) := by
        rw [h2]
        positivity
      refine lt_of_lt_of_eq ?_ key.symm
      linarith
  · have h1 : holeSq j p = 1 := sub_eq_zero.1 hi
    have hjG : (j : ℕ) < G := j.2.trans_le hgG
    have hsum : ∑ i ∈ Finset.range G, holeWeight i p *
        ((p 0 - 3 * (i + 1)) * (p 0 - 3 * ((j : ℕ) + 1)) + p 1 ^ 2) = 1 := by
      rw [Finset.sum_eq_single_of_mem (j : ℕ) (Finset.mem_range.2 hjG) fun i _ hij => by
        rw [holeWeight_eq_zero (two_le_holeSq h1 hij), zero_mul], holeWeight_eq_one h1.le, one_mul]
      rw [holeSq] at h1
      linarith
    have key : wallRate genera k (inward G p) (.inr j) p =
        2 * ∑ i ∈ Finset.range G, holeWeight i p *
            ((p 0 - 3 * (i + 1)) * (p 0 - 3 * ((j : ℕ) + 1)) + p 1 ^ 2) -
          2 * ((p 0 * (p 0 - 3 * ((j : ℕ) + 1)) + p 1 ^ 2) / (3 * G + 3)) := by
      have h3 : ∑ i ∈ Finset.range G, holeWeight i p *
            ((p 0 - 3 * (i + 1)) * (p 0 - 3 * ((j : ℕ) + 1)) + p 1 ^ 2) =
          (p 0 - 3 * ((j : ℕ) + 1)) *
              ∑ i ∈ Finset.range G, holeWeight i p * (p 0 - 3 * (i + 1)) +
            p 1 * ∑ i ∈ Finset.range G, holeWeight i p * p 1 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h3]
      simp only [wallRate, inward]
      ring
    have hlt : (p 0 * (p 0 - 3 * ((j : ℕ) + 1)) + p 1 ^ 2) / (3 * (G : ℝ) + 3) < 1 := by
      rw [div_lt_one hε]
      have hjG' : ((j : ℕ) : ℝ) + 1 ≤ G := by exact_mod_cast hjG
      have h5 : p 0 - 3 * ((j : ℕ) + 1) ≤ 1 := by
        rw [holeSq] at h1
        nlinarith [sq_nonneg (p 1), sq_nonneg (p 0 - 3 * ((j : ℕ) + 1) - 1)]
      have h6 : (3 * ((j : ℕ) + 1) : ℝ) * (p 0 - 3 * ((j : ℕ) + 1)) ≤ 3 * ((j : ℕ) + 1) * 1 :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
      rw [holeSq] at h1
      linarith [h1, h6]
    refine lt_of_lt_of_eq ?_ key.symm
    rw [hsum]
    linarith

private theorem contDiff_inward (G : ℕ) (i : Fin 3) : ContDiff ℝ ∞ fun p => inward G p i := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have hw : ∀ j : ℕ, ContDiff ℝ ∞ (holeWeight j) := fun j =>
    Real.smoothTransition.contDiff.comp (contDiff_const.sub
      ((((hc 0).sub contDiff_const).pow 2).add ((hc 1).pow 2)))
  fin_cases i
  · exact (ContDiff.sum fun j _ => (hw j).mul ((hc 0).sub contDiff_const)).sub
      ((hc 0).div_const _)
  · exact (ContDiff.sum fun j _ => (hw j).mul (hc 1)).sub ((hc 1).div_const _)
  · exact Real.contDiff_cos.comp (contDiff_const.mul (hc 2))

/-- **A flow into the standard handlebodies.**  There is a smooth flow of `ℝ³` which carries every
point of the closure of the standard handlebodies into the open handlebodies at every positive
time. -/
theorem exists_contraction (genera : List ℕ) :
    ∃ Θ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => Θ p.1 p.2) ∧ (∀ x, Θ 0 x = x) ∧
      (∀ s t x, Θ (s + t) x = Θ s (Θ t x)) ∧
      ∀ t, 0 < t → ∀ x ∈ closure (Export.standardHandlebodies genera :
        Set (EuclideanSpace ℝ (Fin 3))), Θ t x ∈ Export.standardHandlebodies genera := by
  set G := genera.sum with hGdef
  have hG : ∀ g ∈ genera, g ≤ G := fun g hg => List.single_le_sum (by simp) g hg
  set C : ℝ := (3 * G + 2) ^ 2 + (2 * genera.length) ^ 2 with hC
  let χ : EuclideanSpace ℝ (Fin 3) → ℝ := fun p => Real.smoothTransition (C + 1 - ‖p‖ ^ 2)
  let v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun p =>
    χ p • WithLp.toLp 2 (inward G p)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_norm_sq ℝ))
  have hv : ContDiff ℝ ∞ v := hχ.smul ((contDiff_piLp 2).2 fun i => contDiff_inward G i)
  have hsupp : HasCompactSupport v := by
    refine HasCompactSupport.intro (isCompact_closedBall 0 (Real.sqrt (C + 1))) fun p hp => ?_
    have h1 : Real.sqrt (C + 1) < ‖p‖ := by
      simpa [mem_closedBall_zero_iff] using hp
    have h2 : C + 1 < ‖p‖ ^ 2 := (Real.sqrt_lt' ((Real.sqrt_nonneg _).trans_lt h1)).1 h1
    show Real.smoothTransition _ • _ = _
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]
  obtain ⟨Θ, hΘ, h0, hd, hadd, -⟩ := SmoothFlow.exists_contDiff_flow hv hsupp
  refine ⟨Θ, hΘ, h0, hadd, fun t ht x hx => ?_⟩
  obtain ⟨k, hk⟩ := exists_wall_nonneg_of_mem_closure hx
  refine mem_standardHandlebodies_iff.2 ⟨k, fun i => forall_pos_of_flow h0
    (a := wall genera k) (d := fun i p => wallRate genera k (fun i => v p i) i p)
    (fun i p s => hasDerivAt_wall k i fun j => ?_) (fun p hp i hi => ?_) hk ht i⟩
  · exact (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
      (hd s p)
  · have hχ1 : χ p = 1 := by
      refine Real.smoothTransition.one_of_one_le ?_
      have h1 : p 0 ^ 2 + p 1 ^ 2 ≤ (3 * (genera.get k : ℕ) + 2) ^ 2 := sub_nonneg.1 (hp (.inl 2))
      have h2 : ((genera.get k : ℕ) : ℝ) ≤ G := by exact_mod_cast hG _ (List.get_mem _ _)
      have h3 : 2 * ((k : ℕ) : ℝ) ≤ p 2 := sub_nonneg.1 (hp (.inl 0))
      have h4 : p 2 ≤ 2 * ((k : ℕ) : ℝ) + 1 := sub_nonneg.1 (hp (.inl 1))
      have h5 : ((k : ℕ) : ℝ) + 1 ≤ genera.length := by exact_mod_cast k.2
      have h6 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
      have h7 : (0 : ℝ) ≤ (genera.get k : ℕ) := Nat.cast_nonneg _
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, hC]
      nlinarith
    have hvp : (fun i => v p i) = inward G p := funext fun i => by
      show χ p * inward G p i = _
      rw [hχ1, one_mul]
    show 0 < wallRate genera k (fun i => v p i) i p
    rw [hvp]
    exact wallRate_pos hG k hp i hi

end Published2.BHMV
