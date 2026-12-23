import Canon.Lemmas.GarsideBaxter.Orthoscheme.Filtration.Level

/-!
# Chambers of weighted flags

Two weighted flags share a chamber when their levels form one chain, that is, when no two vectors
are strictly ordered in opposite ways by them. On a segment between two such flags each level is
a level of an end, every segment of an apartment is made of finitely many segments within
chambers, and every flag close enough to a given one shares a chamber with it.

* `GarsideBaxter.Orthoscheme.WeightedFlag.Comonotone`: sharing a chamber.
* `GarsideBaxter.Orthoscheme.WeightedFlag.Comonotone.level_segment_mem`: segments in a chamber.
* `GarsideBaxter.Orthoscheme.WeightedFlag.apply_le_add_dist`: values are 1-Lipschitz.
* `GarsideBaxter.Orthoscheme.WeightedFlag.exists_gap`: the neighbourhood of a flag.
* `GarsideBaxter.Orthoscheme.WeightedFlag.exists_segment_subdivision`: pieces of a segment.
-/

open Module Finset

namespace GarsideBaxter.Orthoscheme.WeightedFlag

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {ι : Type*} [Fintype ι]
  {v w : WeightedFlag K V}

/-- Two flags share a chamber when no two vectors are strictly ordered in opposite ways by
them. -/
def Comonotone (v w : WeightedFlag K V) : Prop :=
  ∀ ⦃x y : V⦄, v x < v y → w x ≤ w y

omit [Fintype ι] in
/-- A flag shares a chamber with itself. -/
theorem comonotone_self (v : WeightedFlag K V) : Comonotone v v := fun _ _ h => h.le

/-- Sharing a chamber is symmetric. -/
theorem Comonotone.symm (h : Comonotone v w) : Comonotone w v := fun _ _ hlt =>
  le_of_not_gt fun hgt => (h hgt).not_gt hlt

/-- The levels of two flags in one chamber are nested. -/
theorem Comonotone.level_total (h : Comonotone v w) (s r : ℝ) :
    v.level s ≤ w.level r ∨ w.level r ≤ v.level s := by
  by_contra hc
  simp only [not_or, SetLike.not_le_iff_exists, mem_level, not_le] at hc
  obtain ⟨⟨x, hx, hx'⟩, y, hy, hy'⟩ := hc
  exact (h (hy'.trans_le hx)).not_gt (hx'.trans_le hy)

omit [Fintype ι] in
/-- In a common adapted basis the values of two flags in one chamber are not ordered in opposite
ways. -/
theorem Comonotone.apply_le (h : Comonotone v w) {b : Basis ι K V} {a c : ι → ℝ}
    (hv : v.Adapted b a) (hw : w.Adapted b c) {i j : ι} (hij : a i < a j) : c i ≤ c j := by
  simpa [hv.apply_basis, hw.apply_basis, hij] using h (x := b i) (y := b j)

omit [Fintype ι] in
/-- In a common adapted basis two flags share a chamber as soon as their values do. -/
theorem Adapted.comonotone {b : Basis ι K V} {a c : ι → ℝ} (hv : v.Adapted b a)
    (hw : w.Adapted b c) (h : ∀ i j, a i < a j → c i ≤ c j) : Comonotone v w := by
  intro x y hxy
  have hx : (b.repr x).support.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hv x, hne, Finset.inf_empty] at hxy
    exact not_top_lt hxy
  obtain ⟨i, hi, hix⟩ := Finset.exists_mem_eq_inf _ hx fun i => ((a i : ℝ) : WithTop ℝ)
  rw [hw y]
  refine Finset.le_inf fun j hj => (hw.apply_le (Finsupp.mem_support_iff.1 hi)).trans ?_
  refine WithTop.coe_le_coe.2 (h i j (WithTop.coe_lt_coe.1 ?_))
  calc ((a i : ℝ) : WithTop ℝ) = v x := ((hv x).trans hix).symm
    _ < v y := hxy
    _ ≤ a j := hv.apply_le (Finsupp.mem_support_iff.1 hj)

/-- On a segment within a chamber each level is a level of one of the ends. -/
theorem Comonotone.exists_level_eq (h : Comonotone v w) {b : Basis ι K V} {a c : ι → ℝ}
    (hv : v.Adapted b a) (hw : w.Adapted b c) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (s : ℝ) :
    ∃ r : ℝ, (ofBasis b fun i => (1 - t) * a i + t * c i).level s = v.level r ∨
      (ofBasis b fun i => (1 - t) * a i + t * c i).level s = w.level r := by
  classical
  set m : ι → ℝ := fun i => (1 - t) * a i + t * c i
  have hord : ∀ i j, a i + c i ≤ a j + c j → a i ≤ a j ∧ c i ≤ c j := fun i j hij => by
    have := h.apply_le hv hw (i := i) (j := j)
    have := h.apply_le hv hw (i := j) (j := i)
    constructor <;> by_contra! hlt
    · linarith [this hlt]
    · rcases lt_or_ge (a i) (a j) with h' | h'
      · linarith [‹a i < a j → c i ≤ c j› h']
      · linarith
  have key : ∀ (f : ι → ℝ) (u : WeightedFlag K V), u.Adapted b f → ∀ r : ℝ,
      (∀ i, s ≤ m i ↔ r ≤ f i) → (ofBasis b m).level s = u.level r := by
    intro f u hu r hr
    simp only [(adapted_ofBasis b m).level_eq, hu.level_eq, hr]
  rcases ({i | s ≤ m i} : Finset ι).eq_empty_or_nonempty with hS | hS
  · obtain ⟨r, hr⟩ := Finite.exists_le a
    refine ⟨r + 1, Or.inl (key a v hv _ fun i => ?_)⟩
    have hi : ¬ s ≤ m i := Finset.filter_eq_empty_iff.1 hS (mem_univ i)
    simp only [hi, false_iff, not_le]
    linarith [hr i]
  obtain ⟨i₀, hi₀, hmin⟩ := exists_min_image _ (fun i => a i + c i) hS
  have hs₀ := (mem_filter.1 hi₀).2
  have hge : ∀ i, s ≤ m i → a i₀ ≤ a i ∧ c i₀ ≤ c i := fun i hi =>
    hord _ _ (hmin i (mem_filter.2 ⟨mem_univ i, hi⟩))
  have hm : ∀ i, a i₀ ≤ a i → c i₀ ≤ c i → s ≤ m i := fun i ha hc => hs₀.trans
    (add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.2 h1))
      (mul_le_mul_of_nonneg_left hc h0))
  rcases ({i | ¬ s ≤ m i} : Finset ι).eq_empty_or_nonempty with hT | hT
  · refine ⟨a i₀, Or.inl (key a v hv _ fun i => ⟨fun hi => (hge i hi).1, fun _ => ?_⟩)⟩
    by_contra hi
    exact Finset.filter_eq_empty_iff.1 hT (mem_univ i) hi
  obtain ⟨j₀, hj₀, hmax⟩ := exists_max_image _ (fun i => a i + c i) hT
  have hle : ∀ i, ¬ s ≤ m i → a i ≤ a j₀ ∧ c i ≤ c j₀ := fun i hi =>
    hord _ _ (hmax i (mem_filter.2 ⟨mem_univ i, hi⟩))
  by_cases ha : a j₀ < a i₀
  · refine ⟨a i₀, Or.inl (key a v hv _ fun i => ⟨fun hi => (hge i hi).1, fun hi => ?_⟩)⟩
    by_contra hi'
    linarith [(hle i hi').1]
  · refine ⟨c i₀, Or.inr (key c w hw _ fun i => ⟨fun hi => (hge i hi).2, fun hi => ?_⟩)⟩
    by_contra hi'
    exact (mem_filter.1 hj₀).2 (hm j₀ (not_lt.1 ha) (hi.trans (hle i hi').2))

/-- A flag shares a chamber with every flag that has all its levels among the levels. -/
theorem comonotone_of_level (h : ∀ s : ℝ, ∃ r : ℝ, w.level r = v.level s) : Comonotone v w := by
  intro x y hxy
  rcases eq_or_ne y 0 with rfl | hy
  · rw [w.map_zero']
    exact le_top
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 (v.map_ne_top' y hy)
  obtain ⟨r, hr⟩ := h s
  refine le_of_not_gt fun hlt => ?_
  have hyr : y ∈ w.level r := hr ▸ v.mem_level.2 hs.le
  have hxr : x ∈ v.level s := hr ▸ w.mem_level.2 (le_trans hyr hlt.le)
  exact (lt_of_lt_of_le hxy (hs.ge.trans hxr)).false

variable [Finite V]

omit [Fintype ι] in
/-- The value of a vector is 1-Lipschitz in the flag. -/
theorem apply_le_add_dist (v w : WeightedFlag K V) (x : V) :
    v x ≤ w x + ((dist v w : ℝ) : WithTop ℝ) := by
  obtain ⟨b, a, c, hv, hw⟩ := exists_common_adapted v w
  rcases (b.repr x).support.eq_empty_or_nonempty with h | h
  · simp [hw x, h]
  obtain ⟨i, hi, hix⟩ := Finset.exists_mem_eq_inf _ h fun i => ((c i : ℝ) : WithTop ℝ)
  have hai := hv.abs_sub_le_dist hw i
  rw [hw x, hix, ← WithTop.coe_add]
  exact (hv.apply_le (Finsupp.mem_support_iff.1 hi)).trans
    (WithTop.coe_le_coe.2 (by linarith [(abs_le.1 hai).2]))

/-- Close to a flag all flags share a chamber with it and have its levels among theirs. -/
theorem exists_gap (v : WeightedFlag K V) :
    ∃ ε > (0 : ℝ), ∀ w : WeightedFlag K V, dist v w < ε →
      Comonotone v w ∧ ∀ s : ℝ, ∃ r : ℝ, w.level r = v.level s := by
  classical
  have hfin : (Set.range fun x => (v x).untopD 0).Finite := Set.finite_range _
  let T : Finset ℝ := hfin.toFinset
  obtain ⟨ε, hε, hgap⟩ : ∃ ε > (0 : ℝ), ∀ r ∈ T, ∀ r' ∈ T, r < r' → r + 2 * ε ≤ r' := by
    let D : Finset ℝ := ((T ×ˢ T).filter fun p => p.1 < p.2).image fun p => (p.2 - p.1) / 2
    obtain ⟨ε, hε, h⟩ : ∃ ε > (0 : ℝ), ∀ g ∈ D, ε ≤ g := by
      rcases D.eq_empty_or_nonempty with h | h
      · exact ⟨1, one_pos, by simp [h]⟩
      · refine ⟨D.min' h, ?_, fun g hg => D.min'_le g hg⟩
        obtain ⟨p, hp, hp'⟩ := mem_image.1 (D.min'_mem h)
        linarith [(mem_filter.1 hp).2]
    refine ⟨ε, hε, fun r hr r' hr' hlt => ?_⟩
    linarith [h _ (mem_image.2 ⟨(r, r'), mem_filter.2 ⟨mem_product.2 ⟨hr, hr'⟩, hlt⟩, rfl⟩)]
  refine ⟨ε, hε, fun w hw => ?_⟩
  obtain ⟨b, a, c, hva, hwc⟩ := exists_common_adapted v w
  have hnear : ∀ i, |a i - c i| < ε := fun i => (hva.abs_sub_le_dist hwc i).trans_lt hw
  have hmem : ∀ i, a i ∈ T := fun i => hfin.mem_toFinset.2 ⟨b i, by simp [hva.apply_basis]⟩
  suffices h : ∀ s : ℝ, ∃ r : ℝ, w.level r = v.level s from ⟨comonotone_of_level h, h⟩
  intro s
  rcases ({i | s ≤ a i} : Finset _).eq_empty_or_nonempty with h₀ | h₀
  · refine ⟨s + ε, ?_⟩
    rw [hva.level_eq, hwc.level_eq]
    congr 2
    ext i
    have hi := Finset.filter_eq_empty_iff.1 h₀ (mem_univ i)
    simp only [Set.mem_ofPred_eq, hi, iff_false, not_le]
    linarith [(abs_lt.1 (hnear i)).1]
  obtain ⟨j, hj, hmin⟩ := exists_min_image _ a h₀
  refine ⟨a j - ε, ?_⟩
  rw [hva.level_eq, hwc.level_eq]
  congr 2
  ext i
  simp only [Set.mem_ofPred_eq]
  constructor <;> intro h
  · by_contra hi
    linarith [hgap _ (hmem i) _ (hmem j) ((not_le.1 hi).trans_le (mem_filter.1 hj).2),
      (abs_lt.1 (hnear i)).1]
  · linarith [(abs_lt.1 (hnear i)).2, hmin i (mem_filter.2 ⟨mem_univ i, h⟩)]

/-- The segment within a chamber keeps the levels of its ends. -/
theorem Comonotone.level_segment_mem (h : Comonotone v w) {P : Set (Submodule K V)}
    (hv : ∀ s, v.level s ∈ P) (hw : ∀ s, w.level s ∈ P) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (s : ℝ) : (v.segment w t).level s ∈ P := by
  obtain ⟨b, a, c, hva, hwc⟩ := exists_common_adapted v w
  rw [(adapted_segment hva hwc h0 h1).eq (adapted_ofBasis b _)]
  obtain ⟨r, hr | hr⟩ := h.exists_level_eq hva hwc h0 h1 s <;> rw [hr]
  exacts [hv r, hw r]

omit [Finite V] in
/-- A segment in an apartment is made of finitely many segments within chambers. -/
theorem exists_comonotone_subdivision (b : Basis ι K V) (a c : ι → ℝ) :
    ∃ (N : ℕ) (τ : ℕ → ℝ), Monotone τ ∧ τ 0 = 0 ∧ τ N = 1 ∧ (∀ k, τ k ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ k < N, Comonotone (ofBasis b fun i => (1 - τ k) * a i + τ k * c i)
        (ofBasis b fun i => (1 - τ (k + 1)) * a i + τ (k + 1) * c i) := by
  classical
  let T : Finset ℝ := insert 0 (insert 1 (((univ : Finset (ι × ι)).image fun p =>
    (a p.1 - a p.2) / ((a p.1 - a p.2) - (c p.1 - c p.2))).filter (· ∈ Set.Icc (0 : ℝ) 1)))
  have hT : ∀ z ∈ T, z ∈ Set.Icc (0 : ℝ) 1 := fun z hz => by
    rcases mem_insert.1 hz with rfl | hz
    · simp
    rcases mem_insert.1 hz with rfl | hz
    · simp
    exact (mem_filter.1 hz).2
  have hpos : 0 < T.card := card_pos.2 ⟨0, mem_insert_self _ _⟩
  let o := T.orderIsoOfFin rfl
  let τ : ℕ → ℝ := fun k => o ⟨min k (T.card - 1), by omega⟩
  have hmono : Monotone τ := fun k l h => o.monotone (show min k _ ≤ min l _ by omega)
  have hsurj : ∀ z ∈ T, ∃ k ≤ T.card - 1, τ k = z := fun z hz => by
    have hlt := (o.symm ⟨z, hz⟩).2
    refine ⟨o.symm ⟨z, hz⟩, by omega, ?_⟩
    have : (⟨min (o.symm ⟨z, hz⟩ : ℕ) (T.card - 1), by omega⟩ : Fin T.card) = o.symm ⟨z, hz⟩ :=
      Fin.ext (by change min _ _ = _; omega)
    simp only [τ, this, OrderIso.apply_symm_apply]
  have hmem : ∀ k, τ k ∈ T := fun k => (o _).2
  refine ⟨T.card - 1, τ, hmono, ?_, ?_, fun k => hT _ (hmem k), fun k hk => ?_⟩
  · obtain ⟨k, -, hk⟩ := hsurj 0 (mem_insert_self _ _)
    exact le_antisymm (hk ▸ hmono (Nat.zero_le k)) (hT _ (hmem 0)).1
  · obtain ⟨k, hk', hk⟩ := hsurj 1 (mem_insert_of_mem (mem_insert_self _ _))
    exact le_antisymm (hT _ (hmem _)).2 (hk ▸ hmono hk')
  refine (adapted_ofBasis b _).comonotone (adapted_ofBasis b _) fun i j hij => ?_
  by_contra! hji
  -- the two values cross strictly inside the piece
  have hd : (a i - a j) - (c i - c j) < 0 := by nlinarith [hmono (Nat.le_succ k)]
  set z := (a i - a j) / ((a i - a j) - (c i - c j))
  have hz : z * ((a i - a j) - (c i - c j)) = a i - a j := div_mul_cancel₀ _ hd.ne
  have hz1 : τ k < z := by nlinarith
  have hz2 : z < τ (k + 1) := by nlinarith
  have hzI : z ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [(hT _ (hmem k)).1], by linarith [(hT _ (hmem (k + 1))).2]⟩
  obtain ⟨l, -, hl⟩ := hsurj z (mem_insert_of_mem (mem_insert_of_mem
    (mem_filter.2 ⟨mem_image.2 ⟨(i, j), mem_univ _, rfl⟩, hzI⟩)))
  rcases le_or_gt l k with h | h
  · linarith [hmono h]
  · linarith [hmono (show k + 1 ≤ l by omega)]

/-- A segment is made of finitely many segments within chambers. -/
theorem exists_segment_subdivision (v w : WeightedFlag K V) :
    ∃ (N : ℕ) (τ : ℕ → ℝ), Monotone τ ∧ τ 0 = 0 ∧ τ N = 1 ∧ (∀ k, τ k ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ k < N, Comonotone (v.segment w (τ k)) (v.segment w (τ (k + 1))) := by
  obtain ⟨b, a, c, hv, hw⟩ := exists_common_adapted v w
  obtain ⟨N, τ, hτ, h0, h1, hI, hk⟩ := exists_comonotone_subdivision b a c
  refine ⟨N, τ, hτ, h0, h1, hI, fun k hkN => ?_⟩
  rw [(adapted_segment hv hw (hI k).1 (hI k).2).eq (adapted_ofBasis b _),
    (adapted_segment hv hw (hI (k + 1)).1 (hI (k + 1)).2).eq (adapted_ofBasis b _)]
  exact hk k hkN

end GarsideBaxter.Orthoscheme.WeightedFlag
