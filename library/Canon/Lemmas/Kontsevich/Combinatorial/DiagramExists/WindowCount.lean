/-
The number of points of a level on the left of a point of a tangle, followed along the tangle.
-/
import Canon.Lemmas.Tangle.LevelWords
import Canon.Lemmas.Tangle.MorseWordStatics
import Canon.Lemmas.Tangle.MorseWordWindow

/-!
# The place of a point among the points of its level

The place of a point of a tangle is the number of points of its level on its left in a window of
the plane. This file shows that the place does not change along a tangle as long as the level
stays regular in the window, and that it determines the point.

* `TangleB.IsStrandWord.ncard_levelJets`: a level with a sign word has as many points as the word
  has letters.
* `TangleB.ncard_levelJets_split`: windows side by side add their numbers of points.
* `TangleB.IsLevelWord.eventually_place`: near a point of a regular level the place is constant,
  and it cuts the word of the level at the direction of the point.
-/

open Set Filter Topology

namespace TangleB

variable {a c : ℕ} {T : TangleB a c} {x₀ x₁ z : ℝ} {l : List Bool}

/-- A level with a sign word has finitely many points in its window. -/
theorem IsStrandWord.finite_levelJets (h : T.IsStrandWord x₀ x₁ z l) :
    (T.levelJets x₀ x₁ z).Finite := by
  obtain ⟨js, hm, -⟩ := h
  exact js.finite_toSet.subset fun j hj => (hm j).2 hj

/-- A level with a sign word has as many points in its window as the word has letters. -/
theorem IsStrandWord.ncard_levelJets (h : T.IsStrandWord x₀ x₁ z l) :
    (T.levelJets x₀ x₁ z).ncard = l.length := by
  classical
  obtain ⟨js, hm, hp, -, rfl⟩ := h
  have he : T.levelJets x₀ x₁ z = (js.toFinset : Set _) :=
    Set.ext fun j => by rw [List.coe_toFinset]; exact (hm j).symm
  rw [he, ncard_coe_finset, List.toFinset_card_of_nodup, jetSigns, List.length_map]
  exact hp.imp fun hlt e => hlt.ne (congrArg (fun j => j.1.1) e)

/-- A sign word of a window gives one of every smaller window. -/
theorem IsStrandWord.exists_restrict (h : T.IsStrandWord x₀ x₁ z l) {u v : ℝ} (hu : x₀ ≤ u)
    (hv : v ≤ x₁) : ∃ l', T.IsStrandWord u v z l' := by
  classical
  obtain ⟨js, hm, hp, hr, -⟩ := h
  refine ⟨_, js.filter fun j => decide (u < j.1.1 ∧ j.1.1 < v), fun j => ?_, hp.filter _,
    fun j hj => hr j (List.mem_of_mem_filter hj), rfl⟩
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨hj, hjx⟩ => ⟨((hm j).1 hj).1, ((hm j).1 hj).2.1, hjx⟩,
    fun hj => ⟨(hm j).2 ⟨hj.1, hj.2.1, hu.trans_lt hj.2.2.1, hj.2.2.2.trans_le hv⟩, hj.2.2⟩⟩

/-- A word of a regular level gives one of every smaller window whose sides are clear. -/
theorem IsLevelWord.exists_restrict (h : T.IsLevelWord x₀ x₁ z l) {u v : ℝ} (hu : x₀ ≤ u)
    (hv : v ≤ x₁) (hclear : T.IsClearLevel u v z) : ∃ l', T.IsLevelWord u v z l' :=
  (h.2.exists_restrict hu hv).imp fun _ hl => ⟨hclear, hl⟩

/-- The points of a level in a window are the points on the two sides of an abscissa over which
there is none. -/
theorem levelJets_eq_union {u : ℝ} (hu₀ : x₀ ≤ u) (hu₁ : u ≤ x₁)
    (hclear : ∀ j ∈ T.jets, j.1.2.2 = z → j.1.1 ≠ u) :
    T.levelJets x₀ x₁ z = T.levelJets x₀ u z ∪ T.levelJets u x₁ z := by
  ext j
  refine ⟨fun h => (lt_or_gt_of_ne (hclear j h.1 h.2.1)).imp
    (fun hlt => ⟨h.1, h.2.1, h.2.2.1, hlt⟩) fun hgt => ⟨h.1, h.2.1, hgt, h.2.2.2⟩, ?_⟩
  rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
  · exact ⟨h1, h2, h3, h4.trans_le hu₁⟩
  · exact ⟨h1, h2, hu₀.trans_lt h3, h4⟩

/-- Windows side by side add their numbers of points. -/
theorem ncard_levelJets_split {u : ℝ} (hu₀ : x₀ ≤ u) (hu₁ : u ≤ x₁)
    (hclear : ∀ j ∈ T.jets, j.1.2.2 = z → j.1.1 ≠ u) (hfin : (T.levelJets x₀ x₁ z).Finite) :
    (T.levelJets x₀ x₁ z).ncard = (T.levelJets x₀ u z).ncard + (T.levelJets u x₁ z).ncard := by
  rw [levelJets_eq_union hu₀ hu₁ hclear] at hfin ⊢
  refine ncard_union_eq ?_ (hfin.subset subset_union_left) (hfin.subset subset_union_right)
  exact disjoint_left.2 fun j hj hj' => lt_asymm hj.2.2.2 hj'.2.2.1

/-- Just left of an abscissa there are no points of a finite level, except possibly at the
abscissa itself. -/
theorem exists_free_left (hfin : (T.levelJets x₀ x₁ z).Finite) {x : ℝ} (hx₀ : x₀ < x)
    (hx₁ : x ≤ x₁) :
    ∃ u, x₀ < u ∧ u < x ∧ ∀ j ∈ T.jets, j.1.2.2 = z → u ≤ j.1.1 → j.1.1 < x → False := by
  have h1 : ∀ᶠ u in 𝓝[<] x, ∀ j ∈ T.levelJets x₀ x₁ z, j.1.1 < x → j.1.1 < u := by
    refine (hfin.eventually_all).2 fun j _ => ?_
    by_cases hjx : j.1.1 < x
    · exact ((eventually_gt_nhds hjx).filter_mono nhdsWithin_le_nhds).mono fun u hu _ => hu
    · exact Eventually.of_forall fun u h => absurd h hjx
  have h2 : ∀ᶠ u in 𝓝[<] x, x₀ < u := (eventually_gt_nhds hx₀).filter_mono nhdsWithin_le_nhds
  obtain ⟨u, hu1, hu2, hu3⟩ :=
    (h2.and ((eventually_mem_nhdsWithin (s := Iio x)).and h1)).exists
  refine ⟨u, hu1, hu2, fun j hj hjz hju hjx => ?_⟩
  exact absurd hju
    (not_le.2 (hu3 j ⟨hj, hjz, hu1.trans_le hju, hjx.trans_le hx₁⟩ hjx))

/-- Just right of an abscissa there are no points of a finite level, except possibly at the
abscissa itself. -/
theorem exists_free_right (hfin : (T.levelJets x₀ x₁ z).Finite) {x : ℝ} (hx₀ : x₀ ≤ x)
    (hx₁ : x < x₁) :
    ∃ u, x < u ∧ u < x₁ ∧ ∀ j ∈ T.jets, j.1.2.2 = z → x < j.1.1 → j.1.1 ≤ u → False := by
  have h1 : ∀ᶠ u in 𝓝[>] x, ∀ j ∈ T.levelJets x₀ x₁ z, x < j.1.1 → u < j.1.1 := by
    refine (hfin.eventually_all).2 fun j _ => ?_
    by_cases hjx : x < j.1.1
    · exact ((eventually_lt_nhds hjx).filter_mono nhdsWithin_le_nhds).mono fun u hu _ => hu
    · exact Eventually.of_forall fun u h => absurd h hjx
  have h2 : ∀ᶠ u in 𝓝[>] x, u < x₁ := (eventually_lt_nhds hx₁).filter_mono nhdsWithin_le_nhds
  obtain ⟨u, hu1, hu2, hu3⟩ :=
    (h2.and ((eventually_mem_nhdsWithin (s := Ioi x)).and h1)).exists
  refine ⟨u, hu2, hu1, fun j hj hjz hjx hju => ?_⟩
  exact absurd hju
    (not_le.2 (hu3 j ⟨hj, hjz, hx₀.trans_lt hjx, hju.trans_lt hu1⟩ hjx))

/-- A component at a parameter near a point has nearby coordinates. -/
theorem eventually_comp_fst_mem_Ioo (T : TangleB a c) (κ : Fin a ⊕ Fin c) {t u v : ℝ}
    (hu : u < (T.comp κ t).1) (hv : (T.comp κ t).1 < v) :
    ∀ᶠ τ in 𝓝 t, u < (T.comp κ τ).1 ∧ (T.comp κ τ).1 < v :=
  ((continuous_fst.comp (T.comp_contDiff κ).continuous).tendsto t).eventually
    (Ioo_mem_nhds hu hv)

/-- Two points of a regular level in a window at the same place are equal. -/
theorem IsStrandWord.eq_of_place_eq (h : T.IsStrandWord x₀ x₁ z l)
    {j j' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ T.levelJets x₀ x₁ z)
    (hj' : j' ∈ T.levelJets x₀ x₁ z)
    (he : (T.levelJets x₀ j.1.1 z).ncard = (T.levelJets x₀ j'.1.1 z).ncard) : j = j' := by
  have key : ∀ {i i' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}, i ∈ T.levelJets x₀ x₁ z →
      i' ∈ T.levelJets x₀ x₁ z → i.1.1 < i'.1.1 →
      (T.levelJets x₀ i.1.1 z).ncard < (T.levelJets x₀ i'.1.1 z).ncard := by
    intro i i' hi hi' hlt
    have hsub : T.levelJets x₀ i.1.1 z ⊆ T.levelJets x₀ i'.1.1 z :=
      fun q hq => ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.trans hlt⟩
    refine ncard_lt_ncard
      ((ssubset_iff_of_subset hsub).2
        ⟨i, ⟨hi.1, hi.2.1, hi.2.2.1, hlt⟩, fun h => lt_irrefl _ h.2.2.2⟩)
      (h.finite_levelJets.subset fun q hq =>
        ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.trans hi'.2.2.2⟩)
  obtain ⟨js, hm, hp, -⟩ := h
  rcases lt_trichotomy j.1.1 j'.1.1 with hlt | heq | hgt
  · exact absurd he (key hj hj' hlt).ne
  · by_contra hne
    exact fst_ne_of_pairwise_fst_lt hp ((hm j).2 hj) ((hm j').2 hj') hne heq
  · exact absurd he (key hj' hj hgt).ne'


/-- The heights of a closed tangle lie strictly inside the box. -/
theorem height_circle_mem_Ioo (T : TangleB a c) (κ : Fin c) (t : ℝ) :
    0 < (T.circle κ t).2.2 ∧ (T.circle κ t).2.2 < T.height :=
  (T.circle_mem_openBox κ t).2.2.2.2

/-- **The place along a regular level is constant.** Near a parameter of a closed curve whose
point lies on a regular level of a window, the number of points of the level of the curve on its
left in the window is constant; it is the number of letters on the left of the direction of the
point in the word of the level. -/
theorem IsLevelWord.eventually_place {κ : Fin c} {t : ℝ}
    (h : T.IsLevelWord x₀ x₁ (T.circle κ t).2.2 l) (hx₀ : x₀ < (T.circle κ t).1)
    (hx₁ : (T.circle κ t).1 < x₁) :
    ∃ L R, l = L ++ decide ((deriv (T.circle κ) t).2.2 < 0) :: R ∧
      T.IsStrandWord x₀ (T.circle κ t).1 (T.circle κ t).2.2 L ∧
      ∀ᶠ τ in 𝓝 t,
        (T.levelJets x₀ (T.circle κ τ).1 (T.circle κ τ).2.2).ncard = L.length := by
  have hj : (T.circle κ t, deriv (T.circle κ) t) ∈
      T.levelJets x₀ x₁ (T.circle κ t).2.2 := ⟨Or.inr ⟨κ, t, rfl⟩, rfl, hx₀, hx₁⟩
  obtain ⟨L, R, hlw, hL, -⟩ := h.2.split_of_mem hj
  refine ⟨L, R, hlw, hL, ?_⟩
  have hfin := h.2.finite_levelJets
  obtain ⟨u, hu₀, hu, hfree⟩ := exists_free_left hfin hx₀ hx₁.le
  obtain ⟨v, hv, hv₁, hfree'⟩ := exists_free_right hfin hx₀.le hx₁
  set p := T.circle κ t with hp
  set z₀ := p.2.2 with hz₀
  have hclearu : ∀ j ∈ T.jets, j.1.2.2 = z₀ → j.1.1 ≠ u := fun j hj hjz e =>
    hfree j hj hjz e.ge (e.trans_lt hu)
  have hclearv : ∀ j ∈ T.jets, j.1.2.2 = z₀ → j.1.1 ≠ v := fun j hj hjz e =>
    hfree' j hj hjz (hv.trans_eq e.symm) e.le
  obtain ⟨l₁, hl₁⟩ := h.exists_restrict (u := x₀) (v := u) le_rfl (hu.trans hx₁).le
    fun j hj hjz => ⟨(h.1 j hj hjz).1, hclearu j hj hjz⟩
  obtain ⟨l₂, hl₂⟩ := h.exists_restrict (u := u) (v := v) hu₀.le hv₁.le
    fun j hj hjz => ⟨hclearu j hj hjz, hclearv j hj hjz⟩
  have hone : T.levelJets u v z₀ = {(p, deriv (T.circle κ) t)} := by
    refine eq_singleton_iff_unique_mem.2 ⟨⟨hj.1, rfl, hu, hv⟩, fun q hq => ?_⟩
    have hq' : q ∈ T.levelJets x₀ x₁ z₀ :=
      ⟨hq.1, hq.2.1, hu₀.trans hq.2.2.1, hq.2.2.2.trans hv₁⟩
    obtain ⟨js, hm, hpw, -⟩ := h.2
    by_contra hne
    have hx := fst_ne_of_pairwise_fst_lt hpw ((hm q).2 hq') ((hm _).2 hj) hne
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · exact hfree q hq.1 hq.2.1 hq.2.2.1.le hlt
    · exact hfree' q hq.1 hq.2.1 hgt hq.2.2.2.le
  have hlen₂ : l₂.length = 1 := by rw [← hl₂.2.ncard_levelJets, hone, ncard_singleton]
  have hleft : T.levelJets x₀ p.1 z₀ = T.levelJets x₀ u z₀ := by
    ext q
    refine ⟨fun hq => ⟨hq.1, hq.2.1, hq.2.2.1, ?_⟩,
      fun hq => ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.trans hu⟩⟩
    by_contra hge
    exact hfree q hq.1 hq.2.1 (not_lt.1 hge) hq.2.2.2
  have hlen₁ : l₁.length = L.length := by
    rw [← hl₁.2.ncard_levelJets, ← hL.ncard_levelJets, hleft]
  have hc : Tendsto (fun τ => (T.circle κ τ).2.2) (𝓝 t) (𝓝 z₀) :=
    (continuous_snd.comp (continuous_snd.comp (T.circle_contDiff κ).continuous)).tendsto t
  filter_upwards [hc.eventually hl₁.eventually_nhds, hc.eventually hl₂.eventually_nhds,
    T.eventually_comp_fst_mem_Ioo (Sum.inr κ) (t := t) hu hv] with τ h₁ h₂ hτ
  have hbox : (T.circle κ τ).2.2 ∈ Icc 0 T.height :=
    ⟨(T.height_circle_mem_Ioo κ τ).1.le, (T.height_circle_mem_Ioo κ τ).2.le⟩
  have hxτ : u < (T.circle κ τ).1 ∧ (T.circle κ τ).1 < v := hτ
  set z' := (T.circle κ τ).2.2
  set x' := (T.circle κ τ).1
  have hjτ : (T.circle κ τ, deriv (T.circle κ) τ) ∈ T.levelJets u v z' :=
    ⟨Or.inr ⟨κ, τ, rfl⟩, rfl, hxτ⟩
  obtain ⟨q₀, hq₀⟩ := ncard_eq_one.1 ((h₂ hbox).2.ncard_levelJets.trans hlen₂)
  have hempty : T.levelJets u x' z' = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun q hq => ?_
    have h3 : q ∈ T.levelJets u v z' := ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.trans hxτ.2⟩
    rw [hq₀, mem_singleton_iff] at h3 hjτ
    exact hq.2.2.2.ne (by rw [h3, ← hjτ])
  rw [levelJets_eq_union hu₀.le hxτ.1.le fun q hq hqz => ((h₁ hbox).1 q hq hqz).2, hempty,
    union_empty, (h₁ hbox).2.ncard_levelJets, hlen₁]

end TangleB
