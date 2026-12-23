import Canon.Lemmas.GarsideBaxter.CATZero.LocalGeodesic
import Canon.Lemmas.GarsideBaxter.Orthoscheme.Fan.Local

/-!
# Points at which geodesics of a fan cannot turn

A point of a fan is turning when two subspaces of `P`, each comparable with all its levels, have
a sum or a meet outside `P`. Near a point that does not turn, the straight segment between two
points of the fan stays in the fan, so a geodesic of the fan without turning points inside is the
straight segment of weighted flags, and there is only one.

* `GarsideBaxter.Orthoscheme.Fan.IsTurning`: turning points.
* `GarsideBaxter.Orthoscheme.Fan.exists_dist_eq_of_not_isTurning`: the fan is convex near the
  other points.
* `GarsideBaxter.Orthoscheme.Fan.eqOn_of_not_isTurning`: geodesics without turning points are
  unique.
-/

open Module Set

namespace GarsideBaxter.Orthoscheme

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Finite V]

namespace WeightedFlag

/-- Weighted flags satisfy the midpoint inequality. -/
theorem isMidpointCN : CATZero.IsMidpointCN (WeightedFlag K V) := fun z x y γ L h => by
  have hm : L / 2 ∈ Icc 0 L := ⟨by linarith [h.1], by linarith [h.1]⟩
  have hl := CATZero.dist_geodesic h (left_mem_Icc.2 h.1) hm
  have hr := CATZero.dist_geodesic h hm (right_mem_Icc.2 h.1)
  rw [h.2.1, zero_sub, abs_neg, abs_of_nonneg hm.1] at hl
  rw [h.2.2.1, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hm.2)] at hr
  have hmid : γ (L / 2) = x.segment y (1 / 2) := eq_segment (by norm_num) (by norm_num)
    (by rw [hl, ← CATZero.length_eq_dist h]; ring) (by rw [hr, ← CATZero.length_eq_dist h]; ring)
  have key := dist_segment_sq_le (v := x) (w := y) (t := (1 / 2 : ℝ)) (by norm_num) (by norm_num) z
  rw [← hmid, ← CATZero.length_eq_dist h] at key
  simp only [← dist_edist]
  linarith

/-- A curve of speed at most one that is locally of speed one inside its interval of parameters
is the segment of its ends. -/
theorem eq_segment_of_locally_eq {c : ℝ → WeightedFlag K V} {L : ℝ} (hL : 0 < L)
    (hle : ∀ s t, 0 ≤ s → s ≤ t → t ≤ L → dist (c s) (c t) ≤ t - s)
    (hloc : ∀ t ∈ Ioo 0 L, ∃ δ > 0, ∀ u v, u ∈ Icc 0 L → v ∈ Icc 0 L → u ≤ v →
      |u - t| ≤ δ → |v - t| ≤ δ → dist (c u) (c v) = v - u)
    {t : ℝ} (ht : t ∈ Icc 0 L) : c t = (c 0).segment (c L) (t / L) := by
  have hfull : L ≤ dist (c 0) (c L) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set η := min (ε / 4) (L / 3)
    have hη : 0 < η := lt_min (by linarith) (by linarith)
    have hη' : η ≤ L / 3 := min_le_right _ _
    have hηε : η ≤ ε / 4 := min_le_left _ _
    have hηL : η ≤ L - η := by linarith
    have h1 := isMidpointCN.dist_eq_of_locally (α := fun u => c (η + u)) (L := L - 2 * η)
      zero_le_one (fun u hu => by
        obtain ⟨δ, hδ, h⟩ := hloc (η + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
        refine ⟨δ, hδ, fun x hx y hy hxu hyu => ?_⟩
        rw [one_mul]
        have hx' : η + x ∈ Icc 0 L := ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hy' : η + y ∈ Icc 0 L := ⟨by linarith [hy.1], by linarith [hy.2]⟩
        rcases le_total x y with hxy | hxy
        · rw [h _ _ hx' hy' (by linarith) (by simpa using hxu.le) (by simpa using hyu.le),
            abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hxy)]
          ring
        · rw [dist_comm, h _ _ hy' hx' (by linarith) (by simpa using hyu.le)
            (by simpa using hxu.le),
            abs_of_nonneg (sub_nonneg.2 hxy)]
          ring)
      (s := 0) (t := L - 2 * η) ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
    rw [one_mul, zero_sub, abs_neg, abs_of_nonneg (by linarith), add_zero,
      show η + (L - 2 * η) = L - η by ring] at h1
    have h2 := dist_triangle4 (c η) (c 0) (c L) (c (L - η))
    have h3 := hle 0 η le_rfl hη.le (by linarith)
    have h4 := hle (L - η) L (by linarith) (by linarith) le_rfl
    rw [dist_comm (c η) (c 0), dist_comm (c L)] at h2
    linarith
  have hL' : dist (c 0) (c L) = L :=
    le_antisymm ((hle 0 L le_rfl hL.le le_rfl).trans_eq (sub_zero L)) hfull
  have ha := hle 0 t le_rfl ht.1 ht.2
  have hb := hle t L ht.1 ht.2 le_rfl
  have hc := dist_triangle (c 0) (c t) (c L)
  refine eq_segment (div_nonneg ht.1 hL.le) ((div_le_one hL).2 ht.2) ?_ ?_
  · rw [hL', div_mul_cancel₀ _ hL.ne']
    linarith
  · rw [hL', sub_mul, one_mul, div_mul_cancel₀ _ hL.ne']
    linarith

end WeightedFlag

namespace Fan

variable {P : Set (Submodule K V)}

omit [Finite V] in
/-- The point `z` turns when two subspaces of `P`, each comparable with all levels of `z`, have
their sum or their meet outside `P`. -/
def IsTurning (z : Fan P) : Prop :=
  ∃ p ∈ P, ∃ q ∈ P, (∀ s, p ≤ z.flag.level s ∨ z.flag.level s ≤ p) ∧
    (∀ s, q ≤ z.flag.level s ∨ z.flag.level s ≤ q) ∧ ¬ (p ⊔ q ∈ P ∧ p ⊓ q ∈ P)

/-- Two points of the fan whose levels contain those of a point that does not turn are joined
inside the fan by their segment. -/
theorem level_segment_mem_of_not_isTurning {z v w : Fan P} (hz : ¬ z.IsTurning)
    (hv : ∀ s, ∃ r, z.flag.level s = v.flag.level r)
    (hw : ∀ s, ∃ r, z.flag.level s = w.flag.level r) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (s : ℝ) :
    (v.flag.segment w.flag t).level s ∈ P := by
  let S : Set (Submodule K V) :=
    {p | p ∈ P ∧ ∀ s, p ≤ z.flag.level s ∨ z.flag.level s ≤ p}
  have hclosed : ∀ p ∈ S, ∀ q ∈ S, p ⊔ q ∈ S ∧ p ⊓ q ∈ S := by
    rintro p ⟨hp, hp'⟩ q ⟨hq, hq'⟩
    obtain ⟨hs, hi⟩ := not_not.1 fun h => hz ⟨p, hp, q, hq, hp', hq', h⟩
    refine ⟨⟨hs, fun s => ?_⟩, hi, fun s => ?_⟩ <;>
      rcases hp' s with h | h <;> rcases hq' s with h' | h'
    · exact Or.inl (sup_le h h')
    · exact Or.inr (le_sup_of_le_right h')
    · exact Or.inr (le_sup_of_le_left h)
    · exact Or.inr (le_sup_of_le_left h)
    · exact Or.inl (inf_le_of_left_le h)
    · exact Or.inl (inf_le_of_left_le h)
    · exact Or.inl (inf_le_of_right_le h')
    · exact Or.inr (le_inf h h')
  have hmem : ∀ u : Fan P, (∀ s, ∃ r, z.flag.level s = u.flag.level r) →
      ∀ r, u.flag.level r ∈ S := fun u hu r => ⟨u.level_mem r, fun s => by
    obtain ⟨r', hr'⟩ := hu s
    rw [hr']
    exact (le_total r' r).imp (fun h => u.flag.level_antitone h) fun h => u.flag.level_antitone h⟩
  obtain ⟨s₀, hs₀⟩ := v.flag.exists_level_eq_bot
  exact (WeightedFlag.level_segment_mem h0 h1 (P := S) (hs₀ ▸ hmem v hv s₀)
    (fun p hp q hq => (hclosed p hp q hq).1)
    (fun α β => (hclosed _ (hmem v hv α) _ (hmem w hw β)).2) s).1

/-- Near a point that does not turn the distance of the fan is that of the flags. -/
theorem exists_dist_eq_of_not_isTurning {z : Fan P} (hz : ¬ z.IsTurning) :
    ∃ ε > 0, ∀ v w : Fan P, dist z v < ε → dist z w < ε → dist v w = dist v.flag w.flag := by
  obtain ⟨ε, hε, hgap⟩ := z.flag.exists_gap
  have hlev : ∀ u : Fan P, dist z u < ε → ∀ s, ∃ r, z.flag.level s = u.flag.level r :=
    fun u hu s => ((hgap u.flag ((dist_flag_le z u).trans_lt hu)).2 s).imp fun _ => Eq.symm
  exact ⟨ε, hε, fun v w hv hw => dist_eq_dist_flag fun t ht =>
    level_segment_mem_of_not_isTurning hz (hlev v hv) (hlev w hw) ht.1 ht.2⟩

/-- A geodesic of the fan without turning points inside is the segment of the flags of its
ends. -/
theorem flag_eq_segment_of_not_isTurning {g : ℝ → Fan P} {L : ℝ} {x y : Fan P} (hL : 0 < L)
    (hg : EMetric.IsGeodesic g L x y) (hn : ∀ t ∈ Ioo 0 L, ¬ (g t).IsTurning) {t : ℝ}
    (ht : t ∈ Icc 0 L) : (g t).flag = x.flag.segment y.flag (t / L) := by
  have hd : ∀ s t, s ∈ Icc 0 L → t ∈ Icc 0 L → dist (g s) (g t) = |s - t| :=
    fun s t hs ht => CATZero.dist_geodesic hg hs ht
  have h := WeightedFlag.eq_segment_of_locally_eq (c := fun t => (g t).flag) hL
    (fun s u hs hsu hu => (dist_flag_le _ _).trans_eq (by
      rw [hd s u ⟨hs, hsu.trans hu⟩ ⟨hs.trans hsu, hu⟩, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 hsu)]))
    (fun u hu => by
      obtain ⟨ε, hε, hnear⟩ := exists_dist_eq_of_not_isTurning (hn u hu)
      refine ⟨ε / 2, half_pos hε, fun p q hp hq hpq hp' hq' => ?_⟩
      have hu' : u ∈ Icc 0 L := Ioo_subset_Icc_self hu
      rw [← hnear (g p) (g q) (by rw [dist_comm, hd p u hp hu']; linarith)
          (by rw [dist_comm, hd q u hq hu']; linarith), hd p q hp hq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 hpq)])
    ht
  rwa [hg.2.1, hg.2.2.1] at h

/-- Two points are joined by at most one geodesic without turning points inside. -/
theorem eqOn_of_not_isTurning {g g' : ℝ → Fan P} {L : ℝ} {x y : Fan P}
    (hg : EMetric.IsGeodesic g L x y) (hg' : EMetric.IsGeodesic g' L x y)
    (hn : ∀ t ∈ Ioo 0 L, ¬ (g t).IsTurning) (hn' : ∀ t ∈ Ioo 0 L, ¬ (g' t).IsTurning) :
    EqOn g g' (Icc 0 L) := by
  rintro t ht
  rcases hg.1.eq_or_lt with h | hL
  · obtain rfl : t = 0 := le_antisymm (by linarith [ht.2]) ht.1
    rw [hg.2.1, hg'.2.1]
  · exact Fan.ext ((flag_eq_segment_of_not_isTurning hL hg hn ht).trans
      (flag_eq_segment_of_not_isTurning hL hg' hn' ht).symm)

end Fan

end GarsideBaxter.Orthoscheme
