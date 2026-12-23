/-
Every element of the division closure is representable.
-/
import Canon.Lemmas.GroupTheory.VirtualFibring.Chain

/-!
# Representability of the whole division closure

Along a chain with Kielak's condition every element of the division closure of the first term is
approximable on a stable family of open sets that is rich at some level.  Only inverses need work.
For a sum of group elements one inducts on the number of terms, and on the first level at which
two of them differ; for a general element on the level at which it is representable.  Each step
writes the element as a leading part times one plus an element of positive valuation.

## Main results

* `VirtualFibring.IsChain.representable_inv_of_mem_cosetSpan`: inverses of sums of group elements.
* `VirtualFibring.IsChain.representable_inv`: inverses of representable elements.
* `VirtualFibring.IsChain.representable`: all elements are representable.
-/

open Set

namespace VirtualFibring

variable {Γ D : Type*} [Group Γ] [DivisionRing D] {ι : Γ →* D}

/-- An element of a coset span is a sum over distinct cosets with nonzero coefficients. -/
theorem exists_sum_eq_ne_zero {N H : Subgroup Γ} {x : D} (hx : x ∈ cosetSpan ι N H) :
    ∃ (s : Finset Γ) (a : Γ → D), (∀ g ∈ s, g ∈ H ∧ a g ≠ 0 ∧ a g ∈ divClosure ι N) ∧
      (∀ g ∈ s, ∀ g' ∈ s, g⁻¹ * g' ∈ N → g = g') ∧ ∑ g ∈ s, ι g * a g = x := by
  classical
  obtain ⟨s, a, hs, ha, hd, he⟩ := exists_sum_eq hx
  refine ⟨s.filter fun g => a g ≠ 0, a, fun g hg => ?_, fun g hg g' hg' =>
    hd g (Finset.mem_filter.1 hg).1 g' (Finset.mem_filter.1 hg').1,
    (Finset.sum_filter_of_ne fun g _ h => right_ne_zero_of_mul h).trans he⟩
  obtain ⟨hg, hg0⟩ := Finset.mem_filter.1 hg
  exact ⟨hs g hg, hg0, ha g hg⟩

/-- An element closer to `x` than the valuation of `x` has the same valuation. -/
theorem val_eq_of_lt (hι : CosetIndependent ι) {H : Subgroup Γ} {ψ : RealChars H} {x a : D}
    (hx : x ∈ divClosure ι H) (ha : a ∈ divClosure ι H) {r : ℝ} (hv : val ι ψ x = r)
    (hlt : (r : WithTop ℝ) < val ι ψ (x - a)) : val ι ψ a = r := by
  have h1 := min_val_le_val_add (ψ := ψ) hι hx (neg_mem (sub_mem hx ha))
  rw [← sub_eq_add_neg, sub_sub_cancel, val_neg hι, hv, min_eq_left hlt.le] at h1
  have h2 := min_val_le_val_add (ψ := ψ) hι (sub_mem hx ha) ha
  rw [sub_add_cancel, hv] at h2
  rcases min_le_iff.1 h2 with h3 | h3
  · exact absurd h3 (not_le.2 hlt)
  · exact le_antisymm h3 h1

namespace IsChain

/-- The inverse of a sum of boundedly many group elements is representable. -/
theorem representable_inv_sum (hι : CosetIndependent ι) :
    ∀ (k : ℕ) {G : ℕ → Subgroup Γ} (h : IsChain G) (s : Finset Γ) (c : Γ → D), s.card ≤ k →
      (∀ g ∈ s, g ∈ G 0 ∧ c g ≠ 0 ∧ c g ∈ divClosure ι (⊥ : Subgroup Γ)) →
      h.Representable ι univ (∑ g ∈ s, ι g * c g)⁻¹ := by
  classical
  intro k
  induction k with
  | zero =>
    intro G h s c hk _
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hk), Finset.sum_empty, inv_zero]
    exact h.representable_of_mem_cosetSpan hι (zero_mem _)
  | succ k ih =>
    -- the first level at which two terms differ
    have hsep : ∀ (j : ℕ) {G : ℕ → Subgroup Γ} (h : IsChain G) (s : Finset Γ) (c : Γ → D),
        s.card ≤ k + 1 → (∀ g ∈ s, g ∈ G 0 ∧ c g ≠ 0 ∧ c g ∈ divClosure ι (⊥ : Subgroup Γ)) →
        (1 : Γ) ∈ s → (∃ g ∈ s, g ∉ G j) →
        h.Representable ι univ (∑ g ∈ s, ι g * c g)⁻¹ := by
      intro j
      induction j with
      | zero =>
        intro G h s c _ hs _ ⟨g, hg, hgG⟩
        exact absurd (hs g hg).1 hgG
      | succ j ihj =>
        intro G h s c hk hs h1 hex
        by_cases hrad : ∀ g ∈ s, g ∈ charRadical (G 0)
        · have hr := ihj h.tail s c hk
            (fun g hg => ⟨h.radical_le 0 (hrad g hg), (hs g hg).2⟩) h1 hex
          exact Representable.of_tail h hι isOpen_univ isOpen_univ subset_closure
            (V₁ := univ) (by simp) hr
        push Not at hrad
        obtain ⟨g₀, hg₀, hg₀r⟩ := hrad
        set x := ∑ g ∈ s, ι g * c g
        have hxS : x ∈ cosetSpan ι (⊥ : Subgroup Γ) (G 0) :=
          AddSubgroup.sum_mem _ fun g hg => mem_cosetSpan_of (hs g hg).1 (hs g hg).2.2
        have hxD := cosetSpan_le_divClosure bot_le hxS
        -- chambers: the set of terms of least value
        let C : Finset Γ → Set (RealChars (G 0)) := fun v =>
          {ψ | ∀ g ∈ v, (∀ g' ∈ v, charEval ψ g' = charEval ψ g) ∧
            ∀ g' ∈ s, g' ∉ v → charEval ψ g < charEval ψ g'}
        let I := s.powerset.filter fun v => v.Nonempty ∧ v ≠ s
        refine h.exists_representable_inv_of_chambers hι isOpen_univ
          (h.representable_of_mem_cosetSpan hι hxS) I C (fun v => ∑ g ∈ v, ι g * c g) ?_ ?_ ?_
        · obtain ⟨-, hd⟩ := dense_setOf_separated (H := G 0) {((1 : Γ), g₀)} (by
            simpa using ⟨(hs g₀ hg₀).1, hg₀r⟩)
          refine (hd.mono fun ψ hψ => ?_).closure_eq.ge
          simp only [mem_ofPred_eq, Finset.mem_singleton, forall_eq] at hψ
          obtain ⟨m, hm, hmin⟩ := s.exists_min_image (charEval ψ) ⟨1, h1⟩
          let v := s.filter fun g => charEval ψ g = charEval ψ m
          refine mem_biUnion (x := v) (Finset.mem_filter.2
            ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _),
              ⟨m, Finset.mem_filter.2 ⟨hm, rfl⟩⟩, fun e => hψ ?_⟩) fun g hg => ?_
          · have e1 := (Finset.mem_filter.1 (e.symm ▸ h1 : (1 : Γ) ∈ v)).2
            have e2 := (Finset.mem_filter.1 (e.symm ▸ hg₀ : g₀ ∈ v)).2
            rw [e1, e2]
          · have hgm := (Finset.mem_filter.1 hg).2
            refine ⟨fun g' hg' => (Finset.mem_filter.1 hg').2.trans hgm.symm, fun g' hg' hgv => ?_⟩
            rw [hgm]
            exact lt_of_le_of_ne (hmin g' hg') fun e =>
              hgv (Finset.mem_filter.2 ⟨hg', e.symm⟩)
        · intro v hv
          obtain ⟨hvs, -, hne⟩ := Finset.mem_filter.1 hv
          rw [Finset.mem_powerset] at hvs
          refine ih h v c ?_ fun g hg => hs g (hvs hg)
          have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hvs, hne⟩)
          omega
        · intro v hv ψ hψ
          obtain ⟨hvs, ⟨m, hm⟩, -⟩ := Finset.mem_filter.1 hv
          rw [Finset.mem_powerset] at hvs
          have hL := isLead_sum (ψ := ψ) hι bot_le hs
            (fun g _ g' _ hgg => inv_mul_eq_one.1 (Subgroup.mem_bot.1 hgg)) hvs hm
            (hψ m hm).1 (hψ m hm).2
          exact val_inv_mul_sub_one_pos hι hxD hL.mem_divClosure
            ((isLead_of_mem_gradedPart hL.lead_mem hL.lead_ne_zero).val_eq hι)
            (hL.val_sub_lead hι)
    intro G h s c hk hs
    rcases s.eq_empty_or_nonempty with rfl | ⟨g, hg⟩
    · simpa using h.representable_of_mem_cosetSpan hι (zero_mem _)
    -- move one term to the identity
    let s' := s.image (g⁻¹ * ·)
    let c' : Γ → D := fun u => c (g * u)
    have hsum : ∑ u ∈ s, ι u * c u = ι g * ∑ u ∈ s', ι u * c' u := by
      simp only [s', c', Finset.mul_sum, Finset.sum_image (fun a _ b _ e => mul_left_cancel e),
        mul_inv_cancel_left]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← mul_assoc, ← map_mul, mul_inv_cancel_left]
    have hs' : ∀ u ∈ s', u ∈ G 0 ∧ c' u ≠ 0 ∧ c' u ∈ divClosure ι (⊥ : Subgroup Γ) := by
      intro u hu
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hu
      simp only [c', mul_inv_cancel_left]
      exact ⟨(G 0).mul_mem ((G 0).inv_mem (hs g hg).1) (hs v hv).1, (hs v hv).2⟩
    have h1 : (1 : Γ) ∈ s' := Finset.mem_image.2 ⟨g, hg, inv_mul_cancel g⟩
    rw [hsum, mul_inv_rev, inv_map_eq]
    refine Representable.mul h hι isOpen_univ ?_
      (h.representable_of_mem_cosetSpan hι (map_mem_cosetSpan ((G 0).inv_mem (hs g hg).1)))
    by_cases hex : ∃ u ∈ s', u ≠ 1
    · obtain ⟨u, hu, hu1⟩ := hex
      obtain ⟨j, hj⟩ := not_forall.1 fun hall => hu1 (h.separated u hall)
      exact hsep j h s' c' (Finset.card_image_le.trans hk) hs' h1 ⟨u, hu, hj⟩
    · push Not at hex
      rw [Finset.eq_singleton_iff_unique_mem.2 ⟨h1, hex⟩, Finset.sum_singleton, map_one, one_mul]
      refine h.representable_of_mem_cosetSpan hι ?_
      simpa using mem_cosetSpan_of (ι := ι) (G 0).one_mem (inv_mem (hs' 1 h1).2.2)

variable {G : ℕ → Subgroup Γ} (h : IsChain G)
include h

/-- The inverse of a sum of group elements is representable. -/
theorem representable_inv_of_mem_cosetSpan (hι : CosetIndependent ι) {x : D}
    (hx : x ∈ cosetSpan ι (⊥ : Subgroup Γ) (G 0)) : h.Representable ι univ x⁻¹ := by
  obtain ⟨s, a, hs, -, rfl⟩ := exists_sum_eq_ne_zero hx
  exact representable_inv_sum hι _ h s a le_rfl hs

omit h in
/-- **Inverses of representable elements are representable**, by induction on the level. -/
theorem representable_inv_aux (hι : CosetIndependent ι) :
    ∀ (n : ℕ) {G : ℕ → Subgroup Γ} (h : IsChain G) {O : Set (RealChars (G 0))}, IsOpen O →
      ∀ {x : D}, h.RepresentableAt ι n O x → h.Representable ι O x⁻¹ := by
  classical
  intro n
  induction n with
  | zero =>
    intro G h O hO x hx
    rcases eq_or_ne x 0 with rfl | hx0
    · rw [inv_zero]
      exact h.representable_of_mem_cosetSpan hι (zero_mem _)
    obtain ⟨hxD, A, hA, hr, happ⟩ := hx
    obtain ⟨s, t, hsne, htne, a, b, hs, ht, hds, hdt, hexp⟩ := exists_expansion hι hxD hx0
    let C : Γ × Γ → Set (RealChars (G 0)) := fun p => A 0 ∩
      {ψ | (∀ g ∈ s, g ≠ p.1 → charEval ψ p.1 < charEval ψ g) ∧
        ∀ g ∈ t, g ≠ p.2 → charEval ψ p.2 < charEval ψ g}
    let y : Γ × Γ → D := fun p => ι p.1 * a p.1 * (ι p.2 * b p.2)⁻¹
    let r : Γ × Γ → RealChars (G 0) → ℝ := fun p ψ => charEval ψ p.1 - charEval ψ p.2
    let I := (s ×ˢ t).filter fun p => (C p).Nonempty
    have hlead : ∀ p ∈ s ×ˢ t, ∀ ψ ∈ C p, IsLead ι ψ x (r p ψ) (y p) := by
      intro p hp ψ hψ
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
      refine (hexp ψ p.1 hp1 p.2 hp2 (fun g hg => ?_) (fun g hg => ?_)).2 hψ.2.1 hψ.2.2
      · rcases eq_or_ne g p.1 with rfl | hne
        exacts [le_rfl, (hψ.2.1 g hg hne).le]
      · rcases eq_or_ne g p.2 with rfl | hne
        exacts [le_rfl, (hψ.2.2 g hg hne).le]
    refine h.exists_representable_inv_of_chambers hι hO ⟨0, hxD, A, hA, hr, happ⟩ I C y ?_ ?_ ?_
    · let P := (s ×ˢ s ∪ t ×ˢ t).filter fun p => p.1 ≠ p.2
      obtain ⟨-, hdense⟩ := dense_setOf_separated (H := G 0) P fun p hp => by
        obtain ⟨hp, hne⟩ := Finset.mem_filter.1 hp
        rcases Finset.mem_union.1 hp with hp | hp <;> obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
        · exact ⟨(hs _ h1).1, (hs _ h2).1, fun hr => hne (hds _ h1 _ h2 hr)⟩
        · exact ⟨(ht _ h1).1, (ht _ h2).1, fun hr => hne (hdt _ h1 _ h2 hr)⟩
      refine hr.2.trans (closure_minimal ?_ isClosed_closure)
      refine (hdense.open_subset_closure_inter (hA.1 0)).trans (closure_mono ?_)
      rintro ψ ⟨hψA, hψ⟩
      obtain ⟨g, hg, hgm⟩ := s.exists_min_image (charEval ψ) hsne
      obtain ⟨k, hk, hkm⟩ := t.exists_min_image (charEval ψ) htne
      have hmem : ψ ∈ C (g, k) := ⟨hψA,
        fun g' hg' hne => lt_of_le_of_ne (hgm g' hg') (hψ (g, g') (Finset.mem_filter.2
          ⟨Finset.mem_union_left _ (Finset.mem_product.2 ⟨hg, hg'⟩), hne.symm⟩)),
        fun k' hk' hne => lt_of_le_of_ne (hkm k' hk') (hψ (k, k') (Finset.mem_filter.2
          ⟨Finset.mem_union_right _ (Finset.mem_product.2 ⟨hk, hk'⟩), hne.symm⟩))⟩
      exact mem_biUnion (x := (g, k))
        (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hg, hk⟩, ψ, hmem⟩) hmem
    · intro p hp
      obtain ⟨hp, ψ, hψ⟩ := Finset.mem_filter.1 hp
      have hL := hlead p hp ψ hψ
      set R := h.transversal 0
      have he : R.entry ι x 1 1 = x := by
        have hone : R.reps = {1} := Finset.eq_singleton_iff_unique_mem.2
          ⟨R.one_mem_reps, fun g hg => R.eq_of_mem g hg 1 R.one_mem_reps
            (by simpa using R.subset g hg)⟩
        exact R.entry_eq_of_sum hι hxD R.one_mem_reps (a := fun _ => x) (fun _ _ => hxD)
          (by simp [hone]) R.one_mem_reps
      obtain ⟨z, hz, hxz⟩ :=
        (he ▸ (happ 0 le_rfl ψ hψ.1).2 1 R.one_mem_reps 1 R.one_mem_reps :
          IsValApproximable ι ψ x) (r p ψ + 1)
      have hlt : (r p ψ : WithTop ℝ) < val ι ψ (x - z) :=
        lt_of_lt_of_le (WithTop.coe_lt_coe.2 (lt_add_one _)) hxz
      have hzD := cosetSpan_le_divClosure bot_le hz
      have hvz := val_eq_of_lt hι hxD hzD (hL.val_eq hι) hlt
      obtain ⟨u, e, hu, hud, rfl⟩ := exists_sum_eq_ne_zero hz
      have hune : u.Nonempty := by
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty, val_zero hι] at hvz
        exact WithTop.top_ne_coe hvz
      obtain ⟨m, hm, hmin⟩ := u.exists_min_image (charEval ψ) hune
      let v := u.filter fun g => charEval ψ g = charEval ψ m
      have hL' := isLead_sum (ψ := ψ) hι bot_le hu hud (Finset.filter_subset _ _)
        (Finset.mem_filter.2 ⟨hm, rfl⟩ : m ∈ v) (fun g hg => (Finset.mem_filter.1 hg).2)
        fun g hg hgv => lt_of_le_of_ne (hmin g hg) fun e =>
          hgv (Finset.mem_filter.2 ⟨hg, e.symm⟩)
      rw [← (hL.eq_of_lt hι hxD hzD hlt hL').2]
      exact (h.representable_inv_of_mem_cosetSpan hι (AddSubgroup.sum_mem _ fun g hg =>
        mem_cosetSpan_of (hu g (Finset.mem_filter.1 hg).1).1
          (hu g (Finset.mem_filter.1 hg).1).2.2)).mono_base h (subset_univ _)
    · intro p hp ψ hψ
      have hL := hlead p (Finset.mem_filter.1 hp).1 ψ hψ
      exact val_inv_mul_sub_one_pos hι hxD hL.mem_divClosure
        ((isLead_of_mem_gradedPart hL.lead_mem hL.lead_ne_zero).val_eq hι) (hL.val_sub_lead hι)
  | succ n ih =>
    intro G h O hO x hx
    rcases eq_or_ne x 0 with rfl | hx0
    · rw [inv_zero]
      exact h.representable_of_mem_cosetSpan hι (zero_mem _)
    obtain ⟨hxD, A, hA, hr, happ⟩ := hx
    obtain ⟨V₀, V₁, hV₀, hOV, hV₁, hVV, hr₁⟩ := hr.exists_tail
    set T := h.transversal 1
    -- the coefficients at the second term have representable inverses
    have hcoeff : ∀ d ∈ T.reps, h.Representable ι O (T.entry ι x 1 d)⁻¹ := fun d hd =>
      Representable.of_tail h hι hO hV₀ hOV hVV (ih h.tail hV₁
        ⟨T.entry_mem x 1 d, fun m => A (m + 1),
          ⟨fun m => hA.1 (m + 1), fun m hm => hA.2 (m + 1) (Nat.succ_le_succ hm)⟩, hr₁,
          fun m hm ψ hψ => (h.transversal (m + 1)).isApproximable_entry hι (h.tail.transversal m)
            T hd (happ (m + 1) (Nat.succ_le_succ hm) ψ hψ)⟩)
    obtain ⟨s, t, hsne, htne, a, b, hs, ht, hds, hdt, hexp⟩ := exists_expansion hι hxD hx0
    let C : Γ × Γ → Set (RealChars (G 0)) := fun p =>
      {ψ | (∀ g ∈ s, g ≠ p.1 → charEval ψ p.1 < charEval ψ g) ∧
        ∀ g ∈ t, g ≠ p.2 → charEval ψ p.2 < charEval ψ g}
    -- the coset in which the leading part lies
    have hrep : ∀ p ∈ s ×ˢ t, ∃ d ∈ T.reps, p.1 * p.2⁻¹ * d⁻¹ ∈ G 1 := fun p hp =>
      T.exists_rep _ ((G 0).mul_mem (hs _ (Finset.mem_product.1 hp).1).1
        ((G 0).inv_mem (ht _ (Finset.mem_product.1 hp).2).1))
    choose! d hd hdG using hrep
    refine h.exists_representable_inv_of_chambers hι hO ⟨n + 1, hxD, A, hA, hr, happ⟩ (s ×ˢ t) C
      (fun p => T.entry ι x 1 (d p) * ι (d p)) ?_ ?_ ?_
    · let P := (s ×ˢ s ∪ t ×ˢ t).filter fun p => p.1 ≠ p.2
      obtain ⟨-, hdense⟩ := dense_setOf_separated (H := G 0) P fun p hp => by
        obtain ⟨hp, hne⟩ := Finset.mem_filter.1 hp
        rcases Finset.mem_union.1 hp with hp | hp <;> obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
        · exact ⟨(hs _ h1).1, (hs _ h2).1, fun hr => hne (hds _ h1 _ h2 hr)⟩
        · exact ⟨(ht _ h1).1, (ht _ h2).1, fun hr => hne (hdt _ h1 _ h2 hr)⟩
      refine fun φ _ => closure_mono ?_ (hdense φ)
      intro ψ hψ
      obtain ⟨g, hg, hgm⟩ := s.exists_min_image (charEval ψ) hsne
      obtain ⟨k, hk, hkm⟩ := t.exists_min_image (charEval ψ) htne
      exact mem_biUnion (x := (g, k)) (Finset.mem_product.2 ⟨hg, hk⟩)
        ⟨fun g' hg' hne => lt_of_le_of_ne (hgm g' hg') (hψ (g, g') (Finset.mem_filter.2
          ⟨Finset.mem_union_left _ (Finset.mem_product.2 ⟨hg, hg'⟩), hne.symm⟩)),
        fun k' hk' hne => lt_of_le_of_ne (hkm k' hk') (hψ (k, k') (Finset.mem_filter.2
          ⟨Finset.mem_union_right _ (Finset.mem_product.2 ⟨hk, hk'⟩), hne.symm⟩))⟩
    · intro p hp
      rw [mul_inv_rev, inv_map_eq]
      exact Representable.mul h hι hO (h.representable_of_mem_cosetSpan hι
        (map_mem_cosetSpan ((G 0).inv_mem (T.subset _ (hd p hp))))) (hcoeff _ (hd p hp))
    · intro p hp ψ hψ
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
      obtain ⟨hval, hlead⟩ := hexp ψ p.1 hp1 p.2 hp2
        (fun g hg => by
          rcases eq_or_ne g p.1 with rfl | hne
          exacts [le_rfl, (hψ.1 g hg hne).le])
        (fun g hg => by
          rcases eq_or_ne g p.2 with rfl | hne
          exacts [le_rfl, (hψ.2 g hg hne).le])
      have hL := hlead hψ.1 hψ.2
      set c₀ := d p
      set y := ι p.1 * a p.1 * (ι p.2 * b p.2)⁻¹
      have hc₀ : c₀ ∈ T.reps := hd p hp
      let y' := y * ι c₀⁻¹
      have hy' : y' ∈ divClosure ι (G 1) := by
        have e : y' = ι p.1 * (a p.1 * (b p.2)⁻¹) * ι p.1⁻¹ * ι (p.1 * p.2⁻¹ * c₀⁻¹) := by
          simp only [y', y, mul_inv_rev, inv_map_eq, map_mul, mul_assoc]
          rw [← mul_assoc (ι p.1⁻¹) (ι p.1), ← map_mul ι p.1⁻¹ p.1, inv_mul_cancel, map_one, one_mul]
        rw [e]
        refine mul_mem ?_ (map_mem_divClosure (hdG p hp))
        exact conj_mem_divClosure (h.normalised 1 p.1 (hs _ hp1).1) (mul_mem
          (divClosure_mono (h.radical_le 0) (hs _ hp1).2.2)
          (inv_mem (divClosure_mono (h.radical_le 0) (ht _ hp2).2.2)))
      have hy : y' * ι c₀ = y := by
        rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
      have hyD : y ∈ divClosure ι (G 0) := hL.mem_divClosure
      have hz := sub_mem hxD hyD
      have hentry : ∀ c ∈ T.reps, T.entry ι (x - y) 1 c =
          T.entry ι x 1 c - if c = c₀ then y' else 0 := by
        intro c hc
        refine T.entry_eq_of_sum hι hz T.one_mem_reps
          (a := fun c => T.entry ι x 1 c - if c = c₀ then y' else 0)
          (fun u _ => sub_mem (T.entry_mem x 1 u) (by split_ifs; exacts [hy', zero_mem _])) ?_ hc
        simp only [sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', hc₀,
          if_true, T.sum_entry hxD T.one_mem_reps, map_one, one_mul, hy]
      set w := T.entry ι x 1 c₀ * ι c₀
      have hwD : w ∈ divClosure ι (G 0) :=
        mul_mem (divClosure_mono T.le (T.entry_mem x 1 c₀)) (map_mem_divClosure (T.subset _ hc₀))
      have hxw : x - w = ∑ c ∈ T.reps.erase c₀, T.entry ι x 1 c * ι c := by
        conv_lhs => rw [← one_mul x, ← map_one ι, ← T.sum_entry hxD T.one_mem_reps,
          ← Finset.add_sum_erase _ _ hc₀, add_sub_cancel_left]
      have hlt : ((charEval ψ p.1 - charEval ψ p.2 : ℝ) : WithTop ℝ) < val ι ψ (x - w) := by
        refine lt_of_lt_of_le (hL.val_sub_lead hι) ?_
        rw [hxw]
        refine le_val_sum hι _ _ (fun c hc => mul_mem (divClosure_mono T.le (T.entry_mem x 1 c))
          (map_mem_divClosure (T.subset c (Finset.mem_of_mem_erase hc)))) fun c hc => ?_
        have hc' := Finset.mem_of_mem_erase hc
        have := T.val_le_val_entry_mul hι (ψ := ψ) hz hc'
        rwa [hentry c hc', if_neg (Finset.ne_of_mem_erase hc), sub_zero] at this
      exact val_inv_mul_sub_one_pos hι hxD hwD (val_eq_of_lt hι hxD hwD hval hlt) hlt

/-- The inverse of a representable element is representable. -/
theorem representable_inv (hι : CosetIndependent ι) {O : Set (RealChars (G 0))} (hO : IsOpen O)
    {x : D} (hx : h.Representable ι O x) : h.Representable ι O x⁻¹ :=
  representable_inv_aux hι hx.choose h hO hx.choose_spec

/-- **Every element of the division closure is representable.** -/
theorem representable (hι : CosetIndependent ι) {x : D} (hx : x ∈ divClosure ι (G 0)) :
    h.Representable ι univ x := by
  induction hx using Subfield.closure_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    exact h.representable_of_mem_cosetSpan hι (map_mem_cosetSpan hg)
  | one => exact h.representable_of_mem_cosetSpan hι one_mem_cosetSpan
  | add u v _ _ hu hv => exact Representable.add h hι isOpen_univ hu hv
  | neg u _ hu => exact Representable.neg h hι hu
  | inv u _ hu => exact h.representable_inv hι isOpen_univ hu
  | mul u v _ _ hu hv => exact Representable.mul h hι isOpen_univ hu hv

end IsChain

end VirtualFibring
