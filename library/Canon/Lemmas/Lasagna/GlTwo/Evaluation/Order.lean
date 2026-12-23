/-
Ranks of ordered balls, and renumbering of the points of a capped system.
-/
import Canon.Lasagna.Theory
import Canon.Lemmas.Lasagna.KoszulSign
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.Value

/-!
# Orders of balls and values of renumbered systems

An order of finitely many symbols ranks each of them by the number of symbols below it.  With these
ranks on both sides, renumbering a list changes the sign of sorting it by the Koszul sign of the
renumbering.  A capped system can be renumbered along a bijection of its points, which changes its
values by this sign.

## Main definitions and results

* `Lasagna.GlTwo.orderRank`, and its behaviour in `sumOrder` and `optionOrder`;
* `Lasagna.GlTwo.neg_one_zpow_koszulExp_map`: the change of sign of a renumbering;
* `Lasagna.GlTwo.CappedSystem.reindex`, `CappedSystem.value_reindex`.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Lasagna.GlTwo

variable {ι ι' : Type}

/-- The number of symbols below a symbol. -/
def orderRank [Fintype ι] [LinearOrder ι] (i : ι) : ℕ :=
  (Finset.univ.filter (· < i)).card

theorem orderRank_strictMono [Fintype ι] [LinearOrder ι] : StrictMono (orderRank (ι := ι)) :=
  fun i j h => Finset.card_lt_card <| Finset.ssubset_iff_of_subset
    (fun _ hx => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2.trans h⟩)
    |>.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, by simp⟩

theorem orderRank_lt_orderRank [Fintype ι] [LinearOrder ι] {i j : ι} :
    orderRank i < orderRank j ↔ i < j :=
  orderRank_strictMono.lt_iff_lt

theorem orderRank_injective [Fintype ι] [LinearOrder ι] :
    Function.Injective (orderRank (ι := ι)) :=
  orderRank_strictMono.injective

theorem koszulExp_map (d : ι' → ℤ) (r : ι' → ℕ) (f : ι → ι') :
    ∀ l : List ι, koszulExp d r (l.map f) = koszulExp (d ∘ f) (r ∘ f) l
  | [] => rfl
  | i :: l => by
    simp [koszulExp, koszulExp_map d r f l, List.filter_map, List.map_map, Function.comp_def]

section Sign

variable {k : Type} [Field k]

theorem neg_one_zpow_list_sum (l : List ℤ) :
    (-1 : k) ^ l.sum = (l.map fun n => (-1 : k) ^ n).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [zpow_add₀, ih]

/-- The sign of sorting a list by a second order is that by the first, times the signs of the
pairs that the two orders rank differently. -/
theorem neg_one_zpow_koszulExp_comp [Fintype ι] [LinearOrder ι] [Fintype ι'] [LinearOrder ι']
    (e : ι ≃ ι') (c : ι → ℤ) : ∀ {l : List ι}, l.Nodup →
      (-1 : k) ^ koszulExp c (orderRank ∘ e) l =
        (∏ i ∈ l.toFinset, ∏ j ∈ l.toFinset,
          if i < j ∧ e j < e i then (-1 : k) ^ (c i * c j) else 1) *
        (-1 : k) ^ koszulExp c orderRank l
  | [], _ => by simp [koszulExp]
  | a :: l, hl => by
    obtain ⟨ha, hl'⟩ := List.nodup_cons.1 hl
    have hne : (-1 : k) ≠ 0 := neg_ne_zero.2 one_ne_zero
    have hsum : ∀ r : ι → ℕ,
        (-1 : k) ^ (c a * ((l.filter fun j => decide (r j < r a)).map c).sum) =
        ∏ j ∈ l.toFinset, if r j < r a then (-1 : k) ^ (c a * c j) else 1 := fun r => by
      rw [← List.sum_map_mul_left, neg_one_zpow_list_sum, List.map_map, ← List.prod_toFinset _
        (hl'.filter _), List.toFinset_filter, Finset.prod_filter]
      simp
    rw [koszulExp, koszulExp, zpow_add₀ hne, zpow_add₀ hne, hsum, hsum,
      neg_one_zpow_koszulExp_comp e c hl', List.toFinset_cons,
      Finset.prod_insert (by simpa using ha), Finset.prod_congr rfl fun i _ =>
        Finset.prod_insert (s := l.toFinset)
          (f := fun j => if i < j ∧ e j < e i then (-1 : k) ^ (c i * c j) else 1)
          (by simpa using ha),
      Finset.prod_mul_distrib, Finset.prod_insert (by simpa using ha)]
    simp only [lt_self_iff_false, false_and, if_false, one_mul, Function.comp_apply,
      orderRank_lt_orderRank]
    have hj : (∏ j ∈ l.toFinset, if e j < e a then (-1 : k) ^ (c a * c j) else 1) =
        ((∏ j ∈ l.toFinset, if a < j ∧ e j < e a then (-1 : k) ^ (c a * c j) else 1) *
          ∏ j ∈ l.toFinset, if j < a ∧ e a < e j then (-1 : k) ^ (c j * c a) else 1) *
            ∏ j ∈ l.toFinset, if j < a then (-1 : k) ^ (c a * c j) else 1 := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j hj => ?_
      have hja : j ≠ a := fun h => ha (h ▸ List.mem_toFinset.1 hj)
      rcases lt_or_gt_of_ne hja with h | h <;>
        rcases lt_or_gt_of_ne (e.injective.ne hja) with h' | h'
      · simp [h, h', h.not_gt, h'.not_gt]
      · simp [h, h', h.not_gt, h'.not_gt, mul_comm (c j), ← mul_zpow]
      · simp [h, h', h.not_gt, h'.not_gt]
      · simp [h, h', h.not_gt, h'.not_gt]
    rw [hj]
    ring

/-- **Renumbering a list of all the symbols changes the sign of sorting it by the Koszul sign.** -/
theorem neg_one_zpow_koszulExp_map [Fintype ι] [LinearOrder ι] [Fintype ι'] [LinearOrder ι']
    (e : ι ≃ ι') (d : ι → ℤ × ℤ) {l : List ι} (hl : l.Nodup) (hall : ∀ i, i ∈ l) :
    (-1 : k) ^ koszulExp (fun j => (d (e.symm j)).1) orderRank (l.map e) =
      ((koszulSign e d : ℤ) : k) * (-1 : k) ^ koszulExp (fun i => (d i).1) orderRank l := by
  rw [koszulExp_map]
  simp only [Function.comp_def, Equiv.symm_apply_apply]
  rw [show (fun i => orderRank (e i)) = orderRank ∘ e from rfl,
    neg_one_zpow_koszulExp_comp e _ hl, show l.toFinset = Finset.univ by ext; simp [hall]]
  congr 1
  set φ : ℤˣ →* k := (Int.castRingHom k).toMonoidHom.comp (Units.coeHom ℤ)
  have hφ : φ (-1) = -1 := by simp [φ]
  rw [koszulSign]
  show _ = φ _
  simp only [map_prod]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  split_ifs
  · rw [map_zpow, hφ]
  · rw [map_one]

end Sign

section Orders

variable [Fintype ι] [Fintype ι'] [LinearOrder ι] [LinearOrder ι']

theorem orderRank_inl_lt_inl (a b : ι) :
    letI := sumOrder ι ι'
    orderRank (Sum.inl a : ι ⊕ ι') < orderRank (Sum.inl b : ι ⊕ ι') ↔
      orderRank a < orderRank b :=
  letI := sumOrder ι ι'
  (orderRank_lt_orderRank.trans Sum.Lex.inl_lt_inl_iff).trans orderRank_lt_orderRank.symm

theorem orderRank_inr_lt_inr (a b : ι') :
    letI := sumOrder ι ι'
    orderRank (Sum.inr a : ι ⊕ ι') < orderRank (Sum.inr b : ι ⊕ ι') ↔
      orderRank a < orderRank b :=
  letI := sumOrder ι ι'
  (orderRank_lt_orderRank.trans Sum.Lex.inr_lt_inr_iff).trans orderRank_lt_orderRank.symm

theorem orderRank_inl_lt_inr (a : ι) (b : ι') :
    letI := sumOrder ι ι'
    orderRank (Sum.inl a : ι ⊕ ι') < orderRank (Sum.inr b : ι ⊕ ι') :=
  letI := sumOrder ι ι'
  orderRank_lt_orderRank.2 (Sum.Lex.inl_lt_inr a b)

theorem orderRank_some_lt_some (a b : ι') :
    letI := optionOrder ι'
    orderRank (some a) < orderRank (some b) ↔ orderRank a < orderRank b :=
  letI := optionOrder ι'
  (orderRank_lt_orderRank.trans WithBot.coe_lt_coe).trans orderRank_lt_orderRank.symm

theorem orderRank_none_lt_some (a : ι') :
    letI := optionOrder ι'
    orderRank (none : Option ι') < orderRank (some a) :=
  letI := optionOrder ι'
  orderRank_lt_orderRank.2 (WithBot.bot_lt_coe a)

end Orders

namespace CappedSystem

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [DecidableEq ι] [DecidableEq ι']

/-- The system with its points renumbered along a bijection. -/
@[reducible]
def reindex (Y : CappedSystem P ι') (e : ι ≃ ι') : CappedSystem P ι where
  height i := Y.height (e i)
  height_contDiff' i := Y.height_contDiff' (e i)
  cap i := Y.cap (e i)
  cap_continuous' i := Y.cap_continuous' (e i)
  cap_pos' i := Y.cap_pos' (e i)
  centre i := Y.centre (e i)
  centre_contDiff' i := Y.centre_contDiff' (e i)
  radius i := Y.radius (e i)
  radius_contDiff' i := Y.radius_contDiff' (e i)
  radius_pos' i := Y.radius_pos' (e i)
  family J := Y.family (J.map e.toEmbedding)
  dom_family' J q := by
    rw [Y.dom_family', Finset.forall_mem_map, e.surjective.forall]
    simp
  isSurfaceOver' _ := Y.isSurfaceOver' _
  sect i := Y.sect (e i)
  dom_sect' i := Y.dom_sect' (e i)
  sect_regular' i := Y.sect_regular' (e i)
  sect_mem_ball' i := Y.sect_mem_ball' (e i)
  family_notMem_ball' J i hi :=
    Y.family_notMem_ball' _ (e i) (Finset.mem_map_of_mem e.toEmbedding hi)
  isUnion' J i hi := by
    rw [Finset.map_erase]
    exact Y.isUnion' _ (e i) (Finset.mem_map_of_mem e.toEmbedding hi)
  balls_disjoint' i j h := Y.balls_disjoint' _ _ (e.injective.ne h)
  exists_empty' p₀ := by
    obtain ⟨U, hU, t₀, h⟩ := Y.exists_empty' p₀
    exact ⟨U, hU, t₀, fun p hp t ht J => h p hp t ht _⟩

variable (Y : CappedSystem P ι') (e : ι ≃ ι') {p : P} {a : ι' → ℝ}

theorem isLevel_reindex {J : Finset ι} {q : P × ℝ} :
    (Y.reindex e).IsLevel J q ↔ Y.IsLevel (J.map e.toEmbedding) q :=
  ⟨fun h => ⟨h.mem, h.isRegular⟩, fun h => ⟨h.mem, h.isRegular⟩⟩

/-- Schedules of the renumbered system are renumbered schedules. -/
theorem isSchedule_reindex : ∀ {J : Finset ι} {t : ℝ} {l : List ι} {τ : ℝ},
    (Y.reindex e).IsSchedule p (fun i => a (e i)) J t l τ ↔
      Y.IsSchedule p a (J.map e.toEmbedding) t (l.map e) τ
  | J, t, [], τ => by
    simp only [List.map_nil, IsSchedule, isLevel_reindex, Finset.map_empty, Finset.map_eq_empty]
  | J, t, i :: l, τ => by
    simp only [List.map_cons, IsSchedule, isLevel_reindex]
    rw [show (J.map e.toEmbedding).erase (e i) = (J.erase i).map e.toEmbedding from
      (Finset.map_erase e.toEmbedding J i).symm, isSchedule_reindex]
    simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply]

variable [FiniteDimensional ℝ P] {k : Type} [Field k] {A : SpaceTheory k} (B : BallProduct A)

omit [FiniteDimensional ℝ P] in
/-- Comparisons of equal sets commute with the identification. -/
theorem linkCast_relabel {K K' : Finset ι'} (hK : K = K') {q : P × ℝ}
    (hr : (Y.family K).IsRegular q) (hr' : (Y.family K').IsRegular q) {L : SpaceLink}
    (h₀ : (Y.family K).IsLevelLink q L) (h₀' : (Y.family K').IsLevelLink q L)
    (hL : Y.IsLevel K q) (hL' : Y.IsLevel K' q) (n : ℤ) (x : A.space L n) :
    Y.linkCast A hK hL hL' n (A.relabel hr h₀ (Y.isLevelLink_link hL) n x) =
      A.relabel hr' h₀' (Y.isLevelLink_link hL') n x := by
  subst hK
  rfl

/-- Composites along renumbered schedules agree. -/
theorem fold_reindex (ha : ∀ j, (p, a j) ∈ (Y.sect j).dom) {d : ι' → ℤ}
    (w : ∀ j, A.space (Y.sectLink (ha j)) (d j)) : ∀ {J : Finset ι} {K : Finset ι'}
    (hK : J.map e.toEmbedding = K) {t : ℝ} {l : List ι} {τ : ℝ}
    (hs : (Y.reindex e).IsSchedule p (fun i => a (e i)) J t l τ)
    (hs' : Y.IsSchedule p a K t (l.map e) τ)
    {n m : ℤ} (h : n + (l.map fun i => d (e i)).sum = m) (h' : n + ((l.map e).map d).sum = m)
    (x : A.space ((Y.reindex e).link hs.start) n),
    Y.fold B ha w K t (l.map e) τ hs' h'
        (Y.linkCast A hK ((isLevel_reindex Y e).1 hs.start) hs'.start n x) =
      (Y.reindex e).fold B (fun i => ha (e i)) (fun i => w (e i)) J t l τ hs h x
  | J, K, hK, t, [], τ, hs, hs', n, m, h, h', x => by
    subst hK
    obtain rfl : J = ∅ := hs.1
    rfl
  | J, K, hK, t, i :: l, τ, hs, hs', n, m, h, h', x => by
    subst hK
    simp only [fold, LinearMap.comp_apply]
    refine Eq.trans ?_ (fold_reindex ha w (Finset.map_erase e.toEmbedding J i) hs.2.2.2.2.2
      hs'.2.2.2.2.2 (n := n + d (e i)) (m := m) (by simpa [add_assoc] using h)
      (by simpa [add_assoc] using h') _)
    refine congrArg (Y.fold B ha w _ (a (e i)) (l.map e) τ hs'.2.2.2.2.2 (n := n + d (e i))
      (m := m) _) ?_
    exact (Y.linkCast_relabel (Finset.map_erase e.toEmbedding J i) _ _ _ _ _ _ _ _).symm

variable [Fintype ι] [Fintype ι'] [LinearOrder ι] [LinearOrder ι'] {τ : ℝ}

/-- **The values of a renumbered system are those of the system times the Koszul sign.** -/
theorem value_reindex (D : ι → ℤ × ℤ) {d : ι' → ℤ} (hD : ∀ i, (D i).1 = d (e i))
    (hτ : (Y.reindex e).IsLevel ∅ (p, τ)) (hτ' : Y.IsLevel ∅ (p, τ))
    (ha : ∀ j, (p, a j) ∈ (Y.sect j).dom) {m : ℤ} (h : ∑ i, d (e i) = m)
    (h' : ∑ j, d j = m)
    (w : ∀ j, A.space (Y.sectLink (ha j)) (d j)) :
    (Y.reindex e).value B (a := fun i => a (e i)) (fun i => ha (e i)) hτ orderRank h
        (fun i => w (e i)) =
      (koszulSign e D : ℤ) • Y.value B ha hτ' orderRank h' w := by
  obtain ⟨a', t, l', ha', hrun⟩ := Y.exists_run hτ'
  obtain ⟨l, rfl⟩ : ∃ l : List ι, l' = l.map e :=
    ⟨l'.map e.symm, by simp [List.map_map, Function.comp_def]⟩
  have hu : (Finset.univ : Finset ι).map e.toEmbedding = Finset.univ := Finset.map_univ_equiv e
  have hrun' : (Y.reindex e).IsRun p τ (fun i => a' (e i)) t l := by
    refine ⟨(isSchedule_reindex Y e).2 (hu.symm ▸ hrun.1), fun s hs x hx => hrun.2 s hs x ?_⟩
    rw [← hu]
    exact hx
  rw [(Y.reindex e).value_eq B _ hτ orderRank_injective h (fun i => ha' (e i)) hrun',
    Y.value_eq B ha hτ' orderRank_injective h' ha' hrun]
  have hd : d = fun j => (D (e.symm j)).1 := funext fun j => by simp [hD]
  have hs := neg_one_zpow_koszulExp_map (k := k) e D hrun'.1.nodup
    fun i => (hrun'.1.mem_iff i).2 (Finset.mem_univ i)
  rw [← hd, show (fun i => (D i).1) = fun i => d (e i) from funext hD] at hs
  simp only [runValue, MultilinearMap.coe_mk]
  rw [← Int.cast_smul_eq_zsmul k, smul_smul, hs, ← mul_assoc, ← Int.cast_mul,
    koszulSign_mul_self, Int.cast_one, one_mul]
  congr 1
  have key := fold_reindex Y e B ha' (fun j => Y.sectMove A (ha j) (ha' j) (d j) (w j)) hu
    hrun'.1 hrun.1 (sum_run _ hrun'.1.nodup hrun'.1.toFinset_eq.2 h)
    (sum_run d hrun.1.nodup hrun.1.toFinset_eq.2 h') (B.one _ hrun'.link_fst_eq_zero)
  refine key.symm.trans (congrArg _ ?_)
  have : ∀ {K : Finset ι'} (hK : (Finset.univ : Finset ι).map e.toEmbedding = K)
      (h₁ : Y.IsLevel _ (p, t)) (h₂ : Y.IsLevel K (p, t)) (z₁ : (Y.link h₁).1 = 0)
      (z₂ : (Y.link h₂).1 = 0),
      Y.linkCast A hK h₁ h₂ 0 (B.one _ z₁) = B.one _ z₂ := by
    intro K hK h₁ h₂ z₁ z₂
    subst hK
    rfl
  exact this hu _ _ _ _

end CappedSystem

end Lasagna.GlTwo

end
