/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.LatticeBoxes
import Canon.Lemmas.KTheory.Sections.HalfSpace

/-!
# Boxes with a half-closed ray have no groups

A side that is a point, an open interval or a closed ray is the increasing union of sides of
bounded boxes without some of their facets, relatively open in it.  So a box with one closed ray
is exhausted by boxes that keep exactly one end in that direction, which have no groups.

## Main results

* `KTheory.CompactOperatorBundle.halfBoxesVanish`: the half boxes of a twisting vanish.
-/

open Function Set Topology

noncomputable section

namespace KTheory

/-- The interval from `a` to `b` without its lower end when `l` and without its upper one when
`u`. -/
private def cutSide (l u : Bool) (a b : ℝ) : Set ℝ :=
  {t | (a ≤ t ∧ t ≤ b) ∧ (l = true → a < t) ∧ (u = true → t < b)}

/-- The set `A` is exhausted by bounded sides with the ends `l` and `u` removed. -/
private def IsExhausted (A : Set ℝ) (l u : Bool) : Prop :=
  ∃ a b : ℕ → ℝ, (∀ n, a n ≤ b n) ∧
    (∀ m n, m ≤ n → cutSide l u (a m) (b m) ⊆ cutSide l u (a n) (b n)) ∧
    (∀ n, cutSide l u (a n) (b n) ⊆ A) ∧
    (∀ n, ∃ V, IsOpen V ∧ cutSide l u (a n) (b n) = A ∩ V) ∧
    ∀ t ∈ A, ∃ n, t ∈ cutSide l u (a n) (b n)

private theorem cutSide_open (a b : ℝ) : cutSide true true a b = Ioo a b :=
  Set.ext fun _ => ⟨fun h => ⟨h.2.1 rfl, h.2.2 rfl⟩,
    fun h => ⟨⟨h.1.le, h.2.le⟩, fun _ => h.1, fun _ => h.2⟩⟩

private theorem isExhausted_singleton (p : ℝ) : IsExhausted {p} false false := by
  have h : cutSide false false p p = {p} := Set.ext fun t => by
    simp only [cutSide, Bool.false_eq_true, false_implies, and_true, mem_ofPred_eq,
      mem_singleton_iff]
    exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩
  exact ⟨fun _ => p, fun _ => p, fun _ => le_rfl, fun _ _ _ => subset_rfl, fun _ => h.subset,
    fun _ => ⟨univ, isOpen_univ, by rw [h, inter_univ]⟩, fun t ht => ⟨0, h.symm ▸ ht⟩⟩

private theorem isExhausted_open {A : Set ℝ} (ho : IsOpen A) (hA : A.OrdConnected) :
    IsExhausted A true true := by
  simp only [IsExhausted, cutSide_open]
  suffices ∃ a b : ℕ → ℝ, (∀ n, a n ≤ b n) ∧ Antitone a ∧ Monotone b ∧
      (∀ n, Ioo (a n) (b n) ⊆ A) ∧ ∀ t ∈ A, ∃ n, t ∈ Ioo (a n) (b n) by
    obtain ⟨a, b, hab, ha, hb, hsub, hcov⟩ := this
    exact ⟨a, b, hab, fun m n h => Ioo_subset_Ioo (ha h) (hb h), hsub,
      fun n => ⟨Ioo (a n) (b n), isOpen_Ioo, (inter_eq_right.2 (hsub n)).symm⟩, hcov⟩
  rcases A.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact ⟨fun _ => 0, fun _ => 0, fun _ => le_rfl, antitone_const, monotone_const,
      fun _ => by simp, fun t ht => absurd ht (notMem_empty t)⟩
  let K : ℕ → Set ℝ := fun n => A ∩ Icc (p - n) (p + n)
  have hpK : ∀ n, p ∈ K n := fun n => ⟨hp, by simp, by simp⟩
  have hKm : ∀ {m n}, m ≤ n → K m ⊆ K n := fun {m n} h => inter_subset_inter_right _
    (Icc_subset_Icc (sub_le_sub_left (Nat.cast_le.2 h) _) (add_le_add le_rfl (Nat.cast_le.2 h)))
  have hlo : ∀ n, BddBelow (K n) := fun n => bddBelow_Icc.mono inter_subset_right
  have hup : ∀ n, BddAbove (K n) := fun n => bddAbove_Icc.mono inter_subset_right
  refine ⟨fun n => sInf (K n), fun n => sSup (K n),
    fun n => (csInf_le (hlo n) (hpK n)).trans (le_csSup (hup n) (hpK n)),
    fun m n h => csInf_le_csInf (hlo n) ⟨p, hpK m⟩ (hKm h),
    fun m n h => csSup_le_csSup (hup n) ⟨p, hpK m⟩ (hKm h), fun n t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨u, hu, hut⟩ := exists_lt_of_csInf_lt ⟨p, hpK n⟩ ht.1
    obtain ⟨v, hv, htv⟩ := exists_lt_of_lt_csSup ⟨p, hpK n⟩ ht.2
    exact hA.out hu.1 hv.1 ⟨hut.le, htv.le⟩
  · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 ho t ht
    obtain ⟨n, hn⟩ := exists_nat_gt (|t - p| + δ)
    have h2 : ∀ s, |s - t| ≤ δ / 2 → s ∈ K n := fun s hs => by
      refine ⟨hball (Metric.mem_ball.2 ?_), ?_, ?_⟩
      · rw [Real.dist_eq]
        linarith
      all_goals linarith [abs_le.1 hs, le_abs_self (t - p), neg_abs_le (t - p)]
    have h₁ := h2 (t - δ / 2) (by simp [abs_of_pos hδ, abs_div])
    have h₃ := h2 (t + δ / 2) (by simp [abs_of_pos hδ, abs_div])
    exact ⟨n, lt_of_le_of_lt (csInf_le (hlo n) h₁) (by linarith),
      lt_of_lt_of_le (by linarith) (le_csSup (hup n) h₃)⟩

private theorem isExhausted_Ici (a : ℝ) : IsExhausted (Ici a) false true := by
  have h : ∀ b, cutSide false true a b = Ici a ∩ Iio b := fun b => Set.ext fun t => by
    simp only [cutSide, Bool.false_eq_true, false_implies, true_and, forall_const, mem_ofPred_eq,
      mem_inter_iff, mem_Ici, mem_Iio]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le⟩, h.2⟩⟩
  refine ⟨fun _ => a, fun n => a + n, fun n => by simp, fun m n hmn => ?_,
    fun n => (h _).symm ▸ inter_subset_left, fun n => ⟨_, isOpen_Iio, h _⟩, fun t ht => ?_⟩
  · rw [h, h]
    exact inter_subset_inter_right _ (Iio_subset_Iio (by simpa using hmn))
  · obtain ⟨n, hn⟩ := exists_nat_gt (t - a)
    exact ⟨n, (h _).symm ▸ ⟨ht, show t < a + n by linarith⟩⟩

private theorem isExhausted_Iic (b : ℝ) : IsExhausted (Iic b) true false := by
  have h : ∀ a, cutSide true false a b = Iic b ∩ Ioi a := fun a => Set.ext fun t => by
    simp only [cutSide, Bool.false_eq_true, false_implies, and_true, forall_const, mem_ofPred_eq,
      mem_inter_iff, mem_Iic, mem_Ioi]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.le, h.1⟩, h.2⟩⟩
  refine ⟨fun n => b - n, fun _ => b, fun n => by simp, fun m n hmn => ?_,
    fun n => (h _).symm ▸ inter_subset_left, fun n => ⟨_, isOpen_Ioi, h _⟩, fun t ht => ?_⟩
  · rw [h, h]
    exact inter_subset_inter_right _ (Ioi_subset_Ioi (sub_le_sub_left (Nat.cast_le.2 hmn) b))
  · obtain ⟨n, hn⟩ := exists_nat_gt (b - t)
    exact ⟨n, (h _).symm ▸ ⟨ht, show b - n < t by linarith⟩⟩

namespace CompactOperatorBundle

variable {G ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [Fintype ι] [DecidableEq ι] {H Q : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [TopologicalSpace Q] [MulAction G Q]

/-- **The half boxes of a twisting on a coordinate space have no groups.** -/
theorem halfBoxesVanish (σ : CompactOperatorBundle G (WithTrivialAction G (ι → ℝ)) H Q) :
    σ.HalfBoxesVanish := by
  intro s k a₀ hs A hA j x
  have hside : ∀ i, ∃ l u : Bool, IsExhausted (update s k A i) l u ∧ (i = k → l ≠ u) := fun i => by
    rcases eq_or_ne i k with rfl | hi
    · rw [update_self]
      rcases hA with rfl | rfl
      · exact ⟨false, true, isExhausted_Ici a₀, fun _ => Bool.false_ne_true⟩
      · exact ⟨true, false, isExhausted_Iic a₀, fun _ => Bool.false_ne_true.symm⟩
    · rw [update_of_ne hi]
      rcases hs i hi with ⟨p, hp⟩ | ⟨ho, hc⟩
      · exact ⟨false, false, hp ▸ isExhausted_singleton p, fun h => absurd h hi⟩
      · exact ⟨true, true, isExhausted_open ho hc, fun h => absurd h hi⟩
  choose l u hex hlu using hside
  choose a b hab hmono hsub hopen hcov using hex
  let T : ℕ → ι → Set ℝ := fun n i => cutSide (l i) (u i) (a i n) (b i n)
  have := locallyCompactSpace_coords (G := G) (ι := ι)
  have : LocallyCompactSpace (coordBox (G := G) (update s k A)) :=
    locallyCompactSpace_coordBox (isLocallyClosed_update hs (by
      rcases hA with rfl | rfl
      exacts [isClosed_Ici.isLocallyClosed, isClosed_Iic.isLocallyClosed]))
  refine eq_zero_of_exhaustion (fun n => coordBox (T n))
    (fun n => coordBox_mono fun i => hsub i n)
    (fun n => isOpenEmbedding_coordBox (fun i => hsub i n) fun i => hopen i n)
    (fun {m n} h => coordBox_mono fun i => hmono i m n h) (fun z hz => ?_) (fun n => ?_) x
  · choose N hN using fun i => hcov i _ (hz i)
    exact ⟨Finset.univ.sup N, fun i =>
      hmono i _ _ (Finset.le_sup (Finset.mem_univ i)) (hN i)⟩
  · have hG : ∀ (g : G) (z : WithTrivialAction G (ι → ℝ)), (g • z).out = z.out := fun _ _ => rfl
    have hc : IsEmbedding fun z : WithTrivialAction G (ι → ℝ) => z.out :=
      (Homeomorph.refl (ι → ℝ)).isEmbedding
    have e : coordBox (G := G) (T n) = coordPart (fun z => z.out) hG
        (cutBox (fun i => a i n) (fun i => b i n) (Finset.univ.filter fun i => l i = true)
          (Finset.univ.filter fun i => u i = true)) := SetLike.ext fun z => by
      simp only [mem_coordBox, mem_coordPart, mem_cutBox, Finset.mem_filter, Finset.mem_univ,
        true_and, T, cutSide, mem_ofPred_eq]
      exact ⟨fun h => ⟨⟨fun i => (h i).1.1, fun i => (h i).1.2⟩, fun i => (h i).2.1,
        fun i => (h i).2.2⟩, fun h i => ⟨⟨h.1.1 i, h.1.2 i⟩, h.2.1 i, h.2.2 i⟩⟩
    rw [e]
    exact fun y => σ.cutBox_eq_zero hG hc (fun v _ => ⟨v, rfl⟩) le_rfl (fun i => hab i n) le_rfl
      (i := k) (by
        have hne := hlu k rfl
        cases hl : l k <;> cases hu : u k <;> simp_all [Xor]) y

end CompactOperatorBundle

end KTheory
