/-
The width of a knot: independence of the levels, and the sum over the critical levels.
-/
import Canon.Published2.ThinPosition
import Canon.Lemmas.Links2.Analysis.LevelCount
import Canon.Lemmas.Links2.ThinPosition.Period

/-!
# The width of a knot in general position

For a knot in general position with respect to a height, the number of its points at a level depends
only on the critical values below the level.  So the width, the sum of these numbers over levels
between consecutive critical values, does not depend on the levels.  It is also the sum, over the
critical points, of the number of points of the knot at the level of the critical point.

## Main results

* `Published2.ThinPosition.levelCount_eq_ncard`: the points of a level, counted by parameters.
* `Published2.ThinPosition.IsGeneric.heightWidth_eq_sum`: the width from any choice of levels.
* `Published2.ThinPosition.IsGeneric.heightWidth_eq_finsum`: the width from the critical levels.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Published2.ThinPosition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {K : Knot.Link I M 1} {h : C^∞⟮I, M; ℝ⟯}

/-- The height along a knot is a smooth function of the parameter. -/
theorem contDiff_comp (K : Knot.Link I M 1) (h : C^∞⟮I, M; ℝ⟯) :
    ContDiff ℝ ∞ fun s => h (K 0 s) :=
  contMDiff_iff_contDiff.1 (h.contMDiff.comp (K.contMDiff 0))

/-- The height along a knot is differentiable. -/
theorem differentiable_comp (K : Knot.Link I M 1) (h : C^∞⟮I, M; ℝ⟯) :
    Differentiable ℝ fun s => h (K 0 s) :=
  (contDiff_comp K h).differentiable (by simp)

/-- The height along a knot has the period of the knot. -/
theorem periodic_comp (K : Knot.Link I M 1) (h : C^∞⟮I, M; ℝ⟯) :
    Function.Periodic (fun s => h (K 0 s)) (2 * Real.pi) :=
  fun t => congrArg h (K.periodic 0 t)

/-- The number of points of a knot at a level is the number of parameters of a period at which the
height takes this value. -/
theorem levelCount_eq_ncard (K : Knot.Link I M 1) (h : C^∞⟮I, M; ℝ⟯) (a r : ℝ) :
    levelCount K h r = {t | t ∈ Ico a (a + 2 * Real.pi) ∧ h (K 0 t) = r}.ncard := by
  rw [levelCount, ← ((injOn_Ico K a).mono fun t ht => ht.1).ncard_image]
  congr 1
  ext p
  constructor
  · rintro ⟨hp, rfl⟩
    obtain ⟨t, rfl⟩ := mem_carrier_iff.1 hp
    obtain ⟨s, hs, he⟩ := exists_mem_Ico K a t
    exact ⟨s, ⟨hs, congrArg h he⟩, he⟩
  · rintro ⟨t, ⟨-, rfl⟩, rfl⟩
    exact ⟨mem_carrier_iff.2 ⟨t, rfl⟩, rfl⟩

/-- The critical points of the height on a knot, from the critical parameters of one period. -/
theorem criticalPoints_eq_image (K : Knot.Link I M 1) (h : C^∞⟮I, M; ℝ⟯) (a : ℝ) :
    criticalPoints K h =
      K 0 '' {t | t ∈ Ico a (a + 2 * Real.pi) ∧ deriv (fun s => h (K 0 s)) t = 0} := by
  ext p
  constructor
  · rintro ⟨t, rfl, ht⟩
    obtain ⟨u, hu, he⟩ := exists_mem_Ico K a t
    obtain ⟨-, m, hm⟩ := K.injective he
    have hp := (NondegenerateCritical.periodic_deriv (periodic_comp K h)).int_mul m
    refine ⟨u, ⟨hu, ?_⟩, he⟩
    rw [← ht, ← hp t]
    congr 1
    linarith
  · rintro ⟨t, ⟨-, ht⟩, rfl⟩
    exact ⟨t, rfl, ht⟩

/-- A knot in general position is cut by the critical points of the height into arcs on which the
height is monotone.  The critical points are listed in the order of the knot; the last one is the
first, met again after a period. -/
theorem IsGeneric.exists_arcs (hK : IsGeneric K h) :
    ∃ (k : ℕ) (s : Fin (k + 1) → ℝ), StrictMono s ∧ s (Fin.last k) = s 0 + 2 * Real.pi ∧
      (∀ i, deriv (fun s => h (K 0 s)) (s i) = 0) ∧
      ∀ i : Fin k, ∀ t ∈ Ioo (s i.castSucc) (s i.succ), deriv (fun s => h (K 0 s)) t ≠ 0 :=
  LevelCount.exists_arcs ((contDiff_comp K h).of_le (by norm_cast)) hK.nondegenerate
    Real.two_pi_pos (periodic_comp K h)

/-- The number of points of a knot at a level is the number of arcs at whose start the height has
this value, or on which the height passes it. -/
theorem levelCount_eq_arcs {k : ℕ} {s : Fin (k + 1) → ℝ} (hs : StrictMono s)
    (hper : s (Fin.last k) = s 0 + 2 * Real.pi)
    (hne : ∀ i : Fin k, ∀ t ∈ Ioo (s i.castSucc) (s i.succ), deriv (fun s => h (K 0 s)) t ≠ 0)
    (r : ℝ) :
    levelCount K h r = {i : Fin k | r = h (K 0 (s i.castSucc)) ∨
      r ∈ uIoo (h (K 0 (s i.castSucc))) (h (K 0 (s i.succ)))}.ncard := by
  rw [levelCount_eq_ncard K h (s 0), ← hper]
  exact LevelCount.ncard_level (differentiable_comp K h) hs hne r

/-- The number of points of a knot at a level is the same at two levels if there is no critical
value between them, ends included. -/
theorem IsGeneric.levelCount_congr (hK : IsGeneric K h) {r r' : ℝ}
    (hr : ∀ c ∈ h '' criticalPoints K h, (c < r ∧ c < r') ∨ (r < c ∧ r' < c)) :
    levelCount K h r = levelCount K h r' := by
  obtain ⟨k, s, hs, hper, hcrit, hne⟩ := hK.exists_arcs
  rw [levelCount_eq_arcs hs hper hne, levelCount_eq_arcs hs hper hne]
  congr 1
  ext i
  have hv : ∀ j, (h (K 0 (s j)) < r ∧ h (K 0 (s j)) < r') ∨
      (r < h (K 0 (s j)) ∧ r' < h (K 0 (s j))) := fun j =>
    hr _ ⟨_, ⟨s j, rfl, hcrit j⟩, rfl⟩
  have h1 := hv i.castSucc
  have h2 := hv i.succ
  simp only [mem_ofPred_eq, uIoo, mem_Ioo, inf_lt_iff, lt_sup_iff]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    simp [h1.1, h1.2, h2.1, h2.2, h1.1.ne, h1.1.ne', h1.2.ne, h1.2.ne', h1.1.not_gt, h1.2.not_gt,
      h2.1.not_gt, h2.2.not_gt]

/-- **The width does not depend on the levels.**  For a knot in general position, with the critical
values `c 0 < … < c n`, the width is the sum of the numbers of its points at any levels `r i` with
`c i < r i < c (i + 1)`. -/
theorem IsGeneric.heightWidth_eq_sum (hK : IsGeneric K h) {n : ℕ} {c : Fin (n + 1) → ℝ}
    {r : Fin n → ℝ} (hc : StrictMono c) (hrange : range c = h '' criticalPoints K h)
    (hr : ∀ i, c i.castSucc < r i ∧ r i < c i.succ) :
    heightWidth K h = ∑ i, levelCount K h (r i) := by
  have key : ∀ w, (∃ (n : ℕ) (c : Fin (n + 1) → ℝ) (r : Fin n → ℝ), StrictMono c ∧
      range c = h '' criticalPoints K h ∧ (∀ i, c i.castSucc < r i ∧ r i < c i.succ) ∧
      w = ∑ i, levelCount K h (r i)) ↔ w = ∑ i, levelCount K h (r i) := by
    intro w
    constructor
    · rintro ⟨n', c', r', hc', hrange', hr', rfl⟩
      have hn : n' = n := by
        have h1 : (range c').ncard = (range c).ncard := by rw [hrange', hrange]
        rw [← image_univ, ← image_univ, ncard_image_of_injective _ hc'.injective,
          ncard_image_of_injective _ hc.injective, ncard_univ, ncard_univ, Nat.card_fin,
          Nat.card_fin] at h1
        omega
      subst hn
      have hcc : c' = c := StrictMono.range_inj hc' hc |>.1 (hrange'.trans hrange.symm)
      subst hcc
      refine Finset.sum_congr rfl fun i _ => hK.levelCount_congr fun x hx => ?_
      rw [← hrange] at hx
      obtain ⟨j, rfl⟩ := hx
      rcases le_or_gt j i.castSucc with hj | hj
      · exact Or.inl ⟨(hc.monotone hj).trans_lt (hr' i).1, (hc.monotone hj).trans_lt (hr i).1⟩
      · have hj' := hc.monotone (Fin.castSucc_lt_iff_succ_le.1 hj)
        exact Or.inr ⟨(hr' i).2.trans_le hj', (hr i).2.trans_le hj'⟩
    · rintro rfl
      exact ⟨n, c, r, hc, hrange, hr, rfl⟩
  rw [heightWidth]
  simp only [key]
  exact csInf_singleton _

/-- The critical points of the height on a knot in general position, listed in the order of the knot
over one period. -/
theorem criticalPoints_eq_range {k : ℕ} {s : Fin (k + 1) → ℝ} (hs : StrictMono s)
    (hper : s (Fin.last k) = s 0 + 2 * Real.pi)
    (hcrit : ∀ i, deriv (fun s => h (K 0 s)) (s i) = 0)
    (hne : ∀ i : Fin k, ∀ t ∈ Ioo (s i.castSucc) (s i.succ), deriv (fun s => h (K 0 s)) t ≠ 0) :
    criticalPoints K h = range fun i : Fin k => K 0 (s i.castSucc) := by
  rw [criticalPoints_eq_image K h (s 0), ← hper]
  ext p
  constructor
  · rintro ⟨u, ⟨hu, hu0⟩, rfl⟩
    obtain ⟨i, hi⟩ := (LevelCount.mem_Ico_iff_exists_arc hs).1 hu
    refine ⟨i, ?_⟩
    rcases hi.1.eq_or_lt with h0 | h0
    · exact congrArg (K 0) h0
    · exact absurd hu0 (hne i u ⟨h0, hi.2⟩)
  · rintro ⟨i, rfl⟩
    exact ⟨_, ⟨⟨hs.monotone (Fin.zero_le _), hs (Fin.castSucc_lt_last i)⟩, hcrit _⟩, rfl⟩

/-- The starting points of the arcs of one period are different points of the knot. -/
theorem injective_arcs {k : ℕ} {s : Fin (k + 1) → ℝ} (hs : StrictMono s)
    (hper : s (Fin.last k) = s 0 + 2 * Real.pi) :
    Function.Injective fun i : Fin k => K 0 (s i.castSucc) := by
  intro i j hij
  have hmem : ∀ i : Fin k, s i.castSucc ∈ Ico (s 0) (s 0 + 2 * Real.pi) := fun i =>
    ⟨hs.monotone (Fin.zero_le _), hper ▸ hs (Fin.castSucc_lt_last i)⟩
  exact Fin.castSucc_injective k (hs.injective (injOn_Ico K (s 0) (hmem i) (hmem j) hij))

/-- **The width from the critical levels.**  For a knot in general position the width is the sum,
over the critical points of the height on the knot, of the number of points of the knot that lie at
the level of the critical point. -/
theorem IsGeneric.heightWidth_eq_finsum (hK : IsGeneric K h) :
    heightWidth K h = ∑ᶠ p ∈ criticalPoints K h, levelCount K h (h p) := by
  classical
  obtain ⟨k, s, hs, hper, hcrit, hne⟩ := hK.exists_arcs
  have hcp := criticalPoints_eq_range hs hper hcrit hne
  -- the critical points, in the order of the knot, and their heights
  have hinj := injective_arcs (K := K) hs hper
  have hvinj : Function.Injective fun i : Fin k => h (K 0 (s i.castSucc)) := fun i j hij =>
    hinj (hK.injOn (hcp ▸ mem_range_self i) (hcp ▸ mem_range_self j) hij)
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero ?_
    rintro rfl
    have h1 : s 0 = s 0 + 2 * Real.pi := hper
    linarith [Real.two_pi_pos]
  -- the critical values, in their own order, and levels between them
  set V := Finset.univ.image fun i : Fin (n + 1) => h (K 0 (s i.castSucc))
  have hV : V.card = n + 1 := by
    rw [Finset.card_image_of_injective _ hvinj, Finset.card_univ, Fintype.card_fin]
  set c := V.orderEmbOfFin hV
  have hrange : range c = range fun i : Fin (n + 1) => h (K 0 (s i.castSucc)) := by
    rw [Finset.range_orderEmbOfFin]
    simp [V]
  have hc : StrictMono c := c.strictMono
  have hr : ∀ i : Fin n, c i.castSucc < (c i.castSucc + c i.succ) / 2 ∧
      (c i.castSucc + c i.succ) / 2 < c i.succ := fun i => by
    have := hc (Fin.castSucc_lt_succ (i := i))
    constructor <;> linarith
  have hcmem : ∀ i : Fin (n + 2), ∃ p, c p = h (K 0 (s i)) := by
    intro i
    have hi : h (K 0 (s i)) ∈ range c := by
      rw [hrange]
      refine Fin.lastCases ?_ (fun j => ⟨j, rfl⟩) i
      refine ⟨0, ?_⟩
      rw [hper]
      exact ((periodic_comp K h) (s 0)).symm
    exact hi
  rw [hK.heightWidth_eq_sum hc (by rw [hrange, hcp, ← range_comp]; rfl) hr, hcp,
    finsum_mem_range hinj, finsum_eq_sum_of_fintype]
  simp only [levelCount_eq_arcs hs hper hne]
  -- count the pairs of a level and an arc that meets it
  have hswap : ∀ {m : ℕ} (f : Fin m → ℝ), ∑ l, {i : Fin (n + 1) | f l = h (K 0 (s i.castSucc)) ∨
      f l ∈ uIoo (h (K 0 (s i.castSucc))) (h (K 0 (s i.succ)))}.ncard =
      ∑ i : Fin (n + 1), {l : Fin m | f l = h (K 0 (s i.castSucc)) ∨
        f l ∈ uIoo (h (K 0 (s i.castSucc))) (h (K 0 (s i.succ)))}.ncard := by
    intro m f
    simp only [ncard_eq_toFinset_card', toFinset_ofPred, Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap, hswap]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨p, hp⟩ := hcmem i.castSucc
  obtain ⟨q, hq⟩ := hcmem i.succ
  rw [← hp, ← hq]
  have hpq : p ≠ q := by
    rintro rfl
    exact LevelCount.apply_ne_apply (differentiable_comp K h) (hs Fin.castSucc_lt_succ) (hne i)
      (hp.symm.trans hq)
  have e1 : {l : Fin n | (c l.castSucc + c l.succ) / 2 = c p ∨
      (c l.castSucc + c l.succ) / 2 ∈ uIoo (c p) (c q)} =
      {l : Fin n | (c l.castSucc + c l.succ) / 2 ∈ uIoo (c p) (c q)} := by
    ext l
    simp only [mem_ofPred_eq, or_iff_right_iff_imp]
    intro he
    have h1 := (hr l).1
    have h2 := (hr l).2
    rw [he, hc.lt_iff_lt] at h1 h2
    exact absurd (Fin.castSucc_lt_iff_succ_le.1 h1) (not_le.2 h2)
  rw [e1, LevelCount.ncard_gap hc hr hpq]
  -- both lists run through the critical values once
  have hbij : ∀ P : ℝ → Prop, {m : Fin (n + 1) | P (c m)}.ncard =
      {m : Fin (n + 1) | P (h (K 0 (s m.castSucc)))}.ncard := by
    intro P
    rw [← hc.injective.injOn.ncard_image, ← hvinj.injOn.ncard_image]
    congr 1
    ext x
    constructor
    · rintro ⟨m, hm, rfl⟩
      have hx : c m ∈ range c := mem_range_self m
      rw [hrange] at hx
      obtain ⟨j, hj⟩ := hx
      exact ⟨j, by simpa only [mem_ofPred_eq, hj] using hm, hj⟩
    · rintro ⟨m, hm, rfl⟩
      obtain ⟨j, hj⟩ := hcmem m.castSucc
      exact ⟨j, by simpa only [mem_ofPred_eq, hj] using hm, hj⟩
  exact hbij fun x => x = c p ∨ x ∈ uIoo (c p) (c q)

/-- A knot in general position has finitely many critical points, at least two, and its width is at
least their number. -/
theorem IsGeneric.two_le_ncard_criticalPoints (hK : IsGeneric K h) :
    2 ≤ (criticalPoints K h).ncard ∧ (criticalPoints K h).ncard ≤ heightWidth K h := by
  obtain ⟨k, s, hs, hper, hcrit, hne⟩ := hK.exists_arcs
  have hcp := criticalPoints_eq_range hs hper hcrit hne
  have hinj := injective_arcs (K := K) hs hper
  have hcard : (criticalPoints K h).ncard = k := by
    rw [hcp, ← image_univ, hinj.injOn.ncard_image, ncard_univ, Nat.card_fin]
  constructor
  · rw [hcard]
    by_contra hk
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hk' with rfl | rfl
    · have h1 : s 0 = s 0 + 2 * Real.pi := hper
      linarith [Real.two_pi_pos]
    · refine LevelCount.apply_ne_apply (differentiable_comp K h) (hs Fin.castSucc_lt_succ) (hne 0) ?_
      have h1 : s (Fin.succ 0) = s 0 + 2 * Real.pi := hper
      rw [h1]
      exact ((periodic_comp K h) (s 0)).symm
  · rw [hcard, hK.heightWidth_eq_finsum, hcp, finsum_mem_range hinj, finsum_eq_sum_of_fintype]
    calc k = ∑ _i : Fin k, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
        rw [levelCount_eq_arcs hs hper hne]
        exact (ncard_pos (toFinite _)).2 ⟨i, Or.inl rfl⟩

/-- The width of a knot in general position is at least two. -/
theorem IsGeneric.two_le_heightWidth (hK : IsGeneric K h) : 2 ≤ heightWidth K h :=
  hK.two_le_ncard_criticalPoints.1.trans hK.two_le_ncard_criticalPoints.2

/-- A knot in general position has width two exactly when it has two critical points. -/
theorem IsGeneric.heightWidth_eq_two_iff (hK : IsGeneric K h) :
    heightWidth K h = 2 ↔ (criticalPoints K h).ncard = 2 := by
  refine ⟨fun h2 => ?_, fun h2 => ?_⟩
  · have h1 := hK.two_le_ncard_criticalPoints
    omega
  obtain ⟨k, s, hs, hper, hcrit, hne⟩ := hK.exists_arcs
  have hcp := criticalPoints_eq_range hs hper hcrit hne
  have hinj := injective_arcs (K := K) hs hper
  obtain rfl : k = 2 := by
    rwa [hcp, ← image_univ, hinj.injOn.ncard_image, ncard_univ, Nat.card_fin] at h2
  have h01 : h (K 0 (s 0)) ≠ h (K 0 (s 1)) := by
    intro he
    have h1 : K 0 (s 0) = K 0 (s 1) :=
      hK.injOn (hcp ▸ mem_range_self (0 : Fin 2)) (hcp ▸ mem_range_self (1 : Fin 2)) he
    exact absurd (@hinj 0 1 h1) (by decide)
  have h2 : h (K 0 (s 2)) = h (K 0 (s 0)) := by
    change h (K 0 (s (Fin.last 2))) = _
    rw [hper]
    exact periodic_comp K h (s 0)
  have key : ∀ i : Fin 2, levelCount K h (h (K 0 (s i.castSucc))) = 1 := by
    intro i
    rw [levelCount_eq_arcs hs hper hne, ncard_eq_one]
    refine ⟨i, ext fun j => ?_⟩
    rw [mem_singleton_iff, mem_ofPred_eq]
    fin_cases i <;> fin_cases j
    · simp
    · change h (K 0 (s 0)) = h (K 0 (s 1)) ∨
        h (K 0 (s 0)) ∈ uIoo (h (K 0 (s 1))) (h (K 0 (s 2))) ↔ _
      simp [h2, h01]
    · change h (K 0 (s 1)) = h (K 0 (s 0)) ∨
        h (K 0 (s 1)) ∈ uIoo (h (K 0 (s 0))) (h (K 0 (s 1))) ↔ _
      simp [h01.symm]
    · simp
  rw [hK.heightWidth_eq_finsum, hcp, finsum_mem_range hinj, finsum_eq_sum_of_fintype,
    Fin.sum_univ_two, key, key]

end Published2.ThinPosition
