/-
Moves of configurations that keep the values.
-/
import Canon.Lemmas.LMOV.Cable.Refinement
import Canon.Lemmas.LMOV.Configuration.Error
import Canon.Lemmas.LMOV.Cumulant.Recursion

/-!
# Values that do not change

In a valid configuration the decoration of a marked class may sit on any of its positions, the
word may be read from any point of it, and moves of words do not change the values; so the
cumulants do not change either.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

noncomputable section

namespace LMOV.Configuration.Config

open Congruence Cable HeckeAlgebraB Braid

variable (C : Config) {R : Type*} [CommRing R] (P : Setting R) {n N : ℕ} {S F G : Finset ℕ}

/-! ### Sizes and strands -/

/-- The class of a position occurs. -/
theorem lab_mem_classes {p : ℕ} (hp : p < C.k) : C.lab p ∈ C.classes :=
  Finset.mem_image_of_mem _ (Finset.mem_range.2 hp)

/-- There are no strands beyond the positions. -/
theorem sizes_of_le (n : ℕ) (S : Finset ℕ) {p : ℕ} (hp : C.k ≤ p) : C.sizes n S p = 0 :=
  if_neg fun h => absurd h.1 (by omega)

/-- The bundle of a marked position in the sublink has `n` strands. -/
theorem sizes_marked {p : ℕ} (hp : p < C.k) (hS : C.lab p ∈ S) (hm : C.marked (C.lab p) = true) :
    C.sizes n S p = n := by
  rw [sizes, if_pos ⟨hp, hS⟩, if_pos hm]

/-- The sublink of more classes has more strands. -/
theorem strands_le_strands {S S' : Finset ℕ} (h : ∀ p < C.k, C.lab p ∈ S → C.lab p ∈ S') :
    C.strands n S ≤ C.strands n S' := by
  refine Finset.sum_le_sum fun p hp => ?_
  have hp := Finset.mem_range.1 hp
  by_cases hS : C.lab p ∈ S
  · simp [sizes, hp, hS, h p hp hS]
  · simp [sizes, hS]

/-- No sublink has more strands than the whole link. -/
theorem strands_le_strands_classes : C.strands n S ≤ C.strands n C.classes :=
  C.strands_le_strands fun _ hp _ => C.lab_mem_classes hp

/-- The bundle of a position fits on the strands. -/
theorem offset_sizes_add_le (hN : C.strands n S ≤ N) {p : ℕ} (hp : p < C.k) :
    offset (C.sizes n S) p + C.sizes n S p ≤ N :=
  (offset_add_le _ hp).trans hN

variable {C}

/-- A word fixes the positions beyond its own. -/
theorem wordPerm_eq_self {k : ℕ} {w : List (ℕ × Bool)} (hw : IsWordOn k w) {p : ℕ} (hp : k ≤ p) :
    wordPerm w p = p := by
  have h := sizesAfter_apply_of_le hw (fun q => q) hp
  rwa [sizesAfter_eq] at h

/-- The sizes below a word between two labellings. -/
theorem sizes_eq_sizesAfter {D : Config} {u : List (ℕ × Bool)} (hu : IsWordOn C.k u)
    (hk : D.k = C.k) (hlab : ∀ p < C.k, D.lab p = C.lab (wordPerm u p))
    (hm : D.marked = C.marked) (n : ℕ) (S : Finset ℕ) :
    D.sizes n S = sizesAfter u (C.sizes n S) := by
  funext p
  rcases Nat.lt_or_ge p C.k with hp | hp
  · rw [sizesAfter_eq]
    simp only [sizes, Function.comp_apply, hk, hm, hlab p hp, hp, wordPerm_lt hu hp, true_and]
  · rw [sizesAfter_apply_of_le hu _ hp, sizes_of_le _ _ _ hp, sizes_of_le _ _ _ (hk ▸ hp)]

/-- The word of a valid configuration keeps the sizes. -/
theorem IsValid.sizesAfter_sizes (hC : C.IsValid) (n : ℕ) (S : Finset ℕ) :
    sizesAfter C.word (C.sizes n S) = C.sizes n S :=
  (sizes_eq_sizesAfter hC.isWordOn rfl (fun p hp => (hC.lab_perm p hp).symm) rfl n S).symm

/-- Two positions on one cycle of a word differ by a power of its permutation. -/
theorem exists_pow_wordPerm_eq {k : ℕ} {w : List (ℕ × Bool)} (hw : IsWordOn k w) {p q : ℕ}
    (hp : p < k) (hq : q < k) (h : (wordPerm w).SameCycle p q) :
    ∃ j : ℕ, (wordPerm w ^ j) p = q := by
  have hiff : ∀ x, wordPerm w x < k ↔ x < k := fun x => by
    refine ⟨fun hx => ?_, fun hx => wordPerm_lt hw hx⟩
    by_contra hxk
    rw [wordPerm_eq_self hw (not_lt.1 hxk)] at hx
    exact hxk hx
  have : Finite {x : ℕ // x < k} :=
    Finite.of_injective (fun x => (⟨x.1, x.2⟩ : Fin k)) fun a b e =>
      Subtype.ext (congrArg Fin.val e)
  obtain ⟨j, -, hj⟩ := Equiv.Perm.SameCycle.exists_pow_eq'
    ((Equiv.Perm.sameCycle_subtypePerm (h := hiff) (x := (⟨p, hp⟩ : {x : ℕ // x < k}))
      (y := ⟨q, hq⟩)).2 h)
  refine ⟨j, ?_⟩
  rw [Equiv.Perm.subtypePerm_pow] at hj
  exact congrArg Subtype.val hj

variable (C)

/-! ### Decorations -/

/-- The decorations are a product of commuting factors. -/
theorem commute_decoFactor (hF : ∀ p ∈ F, p < C.k → C.lab p ∈ S → C.marked (C.lab p) = true)
    {p q : ℕ} (hp : p < C.k) (hq : q < C.k) :
    Commute (if p ∈ F ∧ C.lab p ∈ S then
        slot _ _ N (offset (C.sizes P.n S) p) P.deco else (1 : Hk P.s N))
      (if q ∈ F ∧ C.lab q ∈ S then slot _ _ N (offset (C.sizes P.n S) q) P.deco else 1) := by
  split_ifs with h h'
  · rcases lt_trichotomy p q with hlt | rfl | hlt
    · refine commute_slot _ _ ?_ _ _
      have := offset_add_le (C.sizes P.n S) hlt
      rwa [C.sizes_marked hp h.2 (hF p h.1 hp h.2)] at this
    · exact Commute.refl _
    · refine (commute_slot _ _ ?_ _ _).symm
      have := offset_add_le (C.sizes P.n S) hlt
      rwa [C.sizes_marked hq h'.2 (hF q h'.1 hq h'.2)] at this
  · exact Commute.one_right _
  · exact Commute.one_left _
  · exact Commute.one_left _

/-- One decoration is taken out of the product, and commutes with the others. -/
theorem decoProd_eq_mul (hF : ∀ p ∈ F, p < C.k → C.lab p ∈ S → C.marked (C.lab p) = true)
    {p : ℕ} (hp : p < C.k) (hpF : p ∈ F) (hS : C.lab p ∈ S) :
    C.decoProd P N S F =
        slot _ _ N (offset (C.sizes P.n S) p) P.deco * C.decoProd P N S (F.erase p) ∧
      Commute (slot _ _ N (offset (C.sizes P.n S) p) P.deco : Hk P.s N)
        (C.decoProd P N S (F.erase p)) := by
  set f : ℕ → Hk P.s N := fun q => if q ∈ F ∧ C.lab q ∈ S then
    slot _ _ N (offset (C.sizes P.n S) q) P.deco else 1 with hf
  set g : ℕ → Hk P.s N := fun q => if q ∈ F.erase p ∧ C.lab q ∈ S then
    slot _ _ N (offset (C.sizes P.n S) q) P.deco else 1 with hg
  have hfp : f p = slot _ _ N (offset (C.sizes P.n S) p) P.deco := if_pos ⟨hpF, hS⟩
  have hgp : g p = 1 := if_neg fun h => (Finset.mem_erase.1 h.1).1 rfl
  have hfg : ∀ q, q ≠ p → g q = f q := fun q hq => by
    simp only [hf, hg, Finset.mem_erase, hq, ne_eq, not_false_eq_true, true_and]
  have hperm : (List.range C.k).Perm (p :: (List.range C.k).erase p) :=
    List.perm_cons_erase (List.mem_range.2 hp)
  have hne : ∀ q ∈ (List.range C.k).erase p, q ≠ p := fun q hq =>
    ((List.nodup_range).mem_erase_iff.1 hq).1
  have hrest : ((List.range C.k).erase p).map g = ((List.range C.k).erase p).map f :=
    List.map_congr_left fun q hq => hfg q (hne q hq)
  have hpw : ∀ (F' : Finset ℕ), F' ⊆ F → ((List.range C.k).map fun q =>
      if q ∈ F' ∧ C.lab q ∈ S then
        slot _ _ N (offset (C.sizes P.n S) q) P.deco else (1 : Hk P.s N)).Pairwise Commute := by
    intro F' hF'
    refine List.pairwise_map.2 (List.pairwise_of_forall_mem_list fun a ha b hb => ?_)
    exact C.commute_decoFactor P (fun q hq => hF q (hF' hq)) (List.mem_range.1 ha)
      (List.mem_range.1 hb)
  have h₁ : C.decoProd P N S F = f p * (((List.range C.k).erase p).map f).prod := by
    rw [← List.prod_cons, ← List.map_cons]
    exact (hperm.map f).prod_eq' (hpw F subset_rfl)
  have h₂ : C.decoProd P N S (F.erase p) = (((List.range C.k).erase p).map f).prod := by
    rw [← one_mul (((List.range C.k).erase p).map f).prod, ← hgp, ← hrest, ← List.prod_cons,
      ← List.map_cons]
    exact (hperm.map g).prod_eq' (hpw _ (Finset.erase_subset _ _))
  refine ⟨by rw [h₁, h₂, hfp], ?_⟩
  rw [h₂, ← hfp]
  refine Commute.list_prod_right _ _ fun x hx => ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
  exact C.commute_decoFactor P hF hp (List.mem_range.1 (List.erase_subset hq))

/-- Only the decorated positions of the sublink matter. -/
theorem decoProd_congr (h : ∀ p < C.k, C.lab p ∈ S → (p ∈ F ↔ p ∈ G)) :
    C.decoProd P N S F = C.decoProd P N S G := by
  refine congrArg List.prod (List.map_congr_left fun p hp => if_congr ?_ rfl rfl)
  exact and_congr_left fun hS => h p (List.mem_range.1 hp) hS

/-- Without decorated positions in the sublink the product is one. -/
theorem decoProd_eq_one (h : ∀ p < C.k, C.lab p ∈ S → p ∉ F) : C.decoProd P N S F = 1 :=
  List.prod_eq_one fun x hx => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact if_neg fun e => h p (List.mem_range.1 hp) e.2 e.1

/-- The decorations slide through the braid of a word. -/
theorem crossHom_mul_decoProd {D : Config} {u : List (ℕ × Bool)} (hu : IsWordOn C.k u)
    (hk : D.k = C.k) (hlab : ∀ p < C.k, D.lab p = C.lab (wordPerm u p))
    (hm : D.marked = C.marked) (hN : C.strands P.n S ≤ N)
    (hG : ∀ q ∈ G, q < C.k ∧ D.lab q ∈ S ∧ D.marked (D.lab q) = true) :
    (crossHom P.s N (wordBraid N u (C.sizes P.n S)) : Hk P.s N) * D.decoProd P N S G =
      C.decoProd P N S (G.image (wordPerm u)) *
        crossHom P.s N (wordBraid N u (C.sizes P.n S)) := by
  induction G using Finset.induction_on with
  | empty =>
    rw [D.decoProd_eq_one P (by simp), C.decoProd_eq_one P (by simp), mul_one, one_mul]
  | insert q G hq ih =>
    obtain ⟨hqk, hqS, hqm⟩ := hG q (Finset.mem_insert_self _ _)
    have hm' : ∀ p ∈ insert q G, p < D.k → D.lab p ∈ S → D.marked (D.lab p) = true :=
      fun p hp _ _ => (hG p hp).2.2
    have hm'' : ∀ p ∈ (insert q G).image (wordPerm u), p < C.k → C.lab p ∈ S →
        C.marked (C.lab p) = true := fun p hp _ _ => by
      obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨hk', -, hp''⟩ := hG p' hp'
      rwa [hm, hlab p' hk'] at hp''
    have hsz := sizes_eq_sizesAfter hu hk hlab hm P.n S
    rw [(D.decoProd_eq_mul P hm' (hk.symm ▸ hqk) (Finset.mem_insert_self _ _) hqS).1,
      Finset.erase_insert hq,
      (C.decoProd_eq_mul P hm'' (wordPerm_lt hu hqk)
        (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)) (hlab q hqk ▸ hqS)).1,
      Finset.image_insert, Finset.erase_insert (fun h => hq (by
        obtain ⟨x, hx, e⟩ := Finset.mem_image.1 h
        rwa [(wordPerm u).injective e] at hx)),
      mul_assoc, ← ih fun p hp => hG p (Finset.mem_insert_of_mem hp), ← mul_assoc, ← mul_assoc]
    congr 1
    rw [hsz]
    exact crossHom_wordBraid_mul_slot P.s hu hN hqk
      (by rw [← hsz]; exact D.sizes_marked (hk.symm ▸ hqk) hqS hqm) P.deco

/-! ### The position of a decoration -/

/-- `F` takes one position of each marked class of `S` and none of the other classes of `S`. -/
def IsChoice (S F : Finset ℕ) : Prop :=
  ∀ p < C.k, C.lab p ∈ S → (p ∈ F → C.marked (C.lab p) = true) ∧
    (C.marked (C.lab p) = true → ∃! q, q < C.k ∧ C.lab q = C.lab p ∧ q ∈ F)

/-- The first positions are a choice. -/
theorem isChoice_firstPositions (S : Finset ℕ) : C.IsChoice S C.firstPositions := by
  intro p hp _
  simp only [firstPositions, Finset.mem_filter, Finset.mem_range]
  refine ⟨fun h => h.2.1, fun hm => ?_⟩
  have hne : ∃ q, q < C.k ∧ C.lab q = C.lab p := ⟨p, hp, rfl⟩
  obtain ⟨hq, hqp⟩ := Nat.find_spec hne
  refine ⟨Nat.find hne, ⟨hq, hqp, hq, by rwa [hqp], fun q hlt e => ?_⟩, fun q hq' => ?_⟩
  · exact Nat.find_min hne hlt ⟨by omega, e.trans hqp⟩
  · obtain ⟨hqk, hql, -, -, hfirst⟩ := hq'
    refine le_antisymm (not_lt.1 fun hlt => hfirst _ hlt (hqp.trans hql.symm)) ?_
    exact Nat.find_min' hne ⟨hqk, hql⟩

variable {C}

/-- A decoration moves to any position of its class. -/
theorem IsChoice.move (hF : C.IsChoice S F) {p q : ℕ} (hpF : p ∈ F) (hp : p < C.k)
    (hS : C.lab p ∈ S) (hq : q < C.k) (hpq : C.lab q = C.lab p) :
    C.IsChoice S (insert q (F.erase p)) := by
  have hm := (hF p hp hS).1 hpF
  intro x hx hxS
  refine ⟨fun h => ?_, fun hxm => ?_⟩
  · rcases Finset.mem_insert.1 h with rfl | h
    · rwa [hpq]
    · exact (hF x hx hxS).1 (Finset.mem_of_mem_erase h)
  · obtain ⟨y, ⟨hy, hyl, hyF⟩, huniq⟩ := (hF x hx hxS).2 hxm
    by_cases hc : C.lab x = C.lab p
    · refine ⟨q, ⟨hq, hpq.trans hc.symm, Finset.mem_insert_self _ _⟩, fun z hz => ?_⟩
      obtain ⟨hz, hzl, hzF⟩ := hz
      rcases Finset.mem_insert.1 hzF with rfl | hzF
      · rfl
      · have e₁ := huniq z ⟨hz, hzl, Finset.mem_of_mem_erase hzF⟩
        have e₂ := huniq p ⟨hp, hc.symm, hpF⟩
        exact absurd (e₁.trans e₂.symm) (Finset.mem_erase.1 hzF).1
    · refine ⟨y, ⟨hy, hyl, Finset.mem_insert_of_mem (Finset.mem_erase.2
        ⟨fun e => hc (by rw [← hyl, e]), hyF⟩)⟩, fun z hz => ?_⟩
      obtain ⟨hz, hzl, hzF⟩ := hz
      rcases Finset.mem_insert.1 hzF with rfl | hzF
      · exact absurd (hzl.symm.trans hpq) hc
      · exact huniq z ⟨hz, hzl, Finset.mem_of_mem_erase hzF⟩

/-- Another chosen position of the class is no other position. -/
theorem IsChoice.eq_of_lab_eq (hF : C.IsChoice S F) {p q : ℕ} (hp : p < C.k) (hS : C.lab p ∈ S)
    (hpF : p ∈ F) (hq : q < C.k) (hqF : q ∈ F) (h : C.lab q = C.lab p) : q = p := by
  obtain ⟨y, -, huniq⟩ := (hF p hp hS).2 ((hF p hp hS).1 hpF)
  exact (huniq q ⟨hq, h, hqF⟩).trans (huniq p ⟨hp, rfl, hpF⟩).symm

/-- A decoration may be moved one step along its component. -/
theorem valueAt_step (hC : C.IsValid) (hN : C.strands P.n S ≤ N) (hF : C.IsChoice S F) {p : ℕ}
    (hp : p < C.k) (hpF : p ∈ F) (hS : C.lab p ∈ S) :
    C.valueAt P N S (insert (wordPerm C.word p) (F.erase p)) = C.valueAt P N S F := by
  have hp' : wordPerm C.word p < C.k := wordPerm_lt hC.isWordOn hp
  have hl : C.lab (wordPerm C.word p) = C.lab p := hC.lab_perm p hp
  have hnot : wordPerm C.word p ∉ F.erase p := fun h => (Finset.mem_erase.1 h).1
    (hF.eq_of_lab_eq hp hS hpF hp' (Finset.mem_of_mem_erase h) hl)
  obtain ⟨e₁, -⟩ := C.decoProd_eq_mul P (N := N) (fun q hq hqk hqS => (hF q hqk hqS).1 hq) hp hpF hS
  obtain ⟨e₂, c₂⟩ := C.decoProd_eq_mul P (N := N)
    (fun q hq hqk hqS => ((hF.move hpF hp hS hp' hl) q hqk hqS).1 hq) hp'
    (Finset.mem_insert_self _ _) (hl.symm ▸ hS)
  rw [Finset.erase_insert hnot] at e₂ c₂
  have hslide : (crossHom P.s N (wordBraid N C.word (C.sizes P.n S)) : Hk P.s N) *
      slot _ _ N (offset (C.sizes P.n S) p) P.deco =
        slot _ _ N (offset (C.sizes P.n S) (wordPerm C.word p)) P.deco *
          crossHom P.s N (wordBraid N C.word (C.sizes P.n S)) := by
    have h := crossHom_wordBraid_mul_slot P.s hC.isWordOn hN hp
      (by rw [hC.sizesAfter_sizes, C.sizes_marked hp hS ((hF p hp hS).1 hpF)]) P.deco
    rwa [hC.sizesAfter_sizes] at h
  unfold valueAt
  rw [e₁, e₂, mul_assoc (slot _ _ N (offset (C.sizes P.n S) p) P.deco),
    Induced.family_comm P.param N (slot _ _ N (offset (C.sizes P.n S) p) P.deco),
    mul_assoc (C.decoProd P N S (F.erase p)), hslide, ← mul_assoc (C.decoProd P N S (F.erase p)),
    c₂.symm.eq]

/-- A decoration may be moved along its component. -/
theorem valueAt_pow (hC : C.IsValid) (hN : C.strands P.n S ≤ N) (hF : C.IsChoice S F) {p : ℕ}
    (hp : p < C.k) (hpF : p ∈ F) (hS : C.lab p ∈ S) :
    ∀ j : ℕ, (wordPerm C.word ^ j) p < C.k ∧ C.lab ((wordPerm C.word ^ j) p) = C.lab p ∧
      C.valueAt P N S (insert ((wordPerm C.word ^ j) p) (F.erase p)) = C.valueAt P N S F
  | 0 => by simp [Finset.insert_erase hpF, hp]
  | j + 1 => by
    obtain ⟨hk, hl, hv⟩ := valueAt_pow hC hN hF hp hpF hS j
    rw [pow_succ', Equiv.Perm.mul_apply]
    refine ⟨wordPerm_lt hC.isWordOn hk, (hC.lab_perm _ hk).trans hl, ?_⟩
    have hF' := hF.move hpF hp hS hk hl
    have hnot : (wordPerm C.word ^ j) p ∉ F.erase p := fun h => (Finset.mem_erase.1 h).1
      (hF.eq_of_lab_eq hp hS hpF hk (Finset.mem_of_mem_erase h) hl)
    have := valueAt_step P hC hN hF' hk (Finset.mem_insert_self _ _) (hl.symm ▸ hS)
    rw [Finset.erase_insert hnot] at this
    exact this.trans hv

/-- **The value does not depend on the decorated positions.** -/
theorem valueAt_eq_valueAt (hC : C.IsValid) (hN : C.strands P.n S ≤ N) {F F' : Finset ℕ}
    (hF : C.IsChoice S F) (hF' : C.IsChoice S F') :
    C.valueAt P N S F = C.valueAt P N S F' := by
  induction hd : ((Finset.range C.k).filter fun p => C.lab p ∈ S ∧ p ∈ F ∧ p ∉ F').card using
    Nat.strong_induction_on generalizing F with
  | _ d ih =>
    rcases Finset.eq_empty_or_nonempty
      ((Finset.range C.k).filter fun p => C.lab p ∈ S ∧ p ∈ F ∧ p ∉ F') with he | ⟨p, hp⟩
    · unfold valueAt
      rw [C.decoProd_congr P fun p hp hS => ⟨fun hpF => ?_, fun hpF' => ?_⟩]
      · by_contra hn
        exact Finset.notMem_empty p
          (he ▸ Finset.mem_filter.2 ⟨Finset.mem_range.2 hp, hS, hpF, hn⟩)
      · obtain ⟨q, ⟨hq, hql, hqF⟩, -⟩ := (hF p hp hS).2 ((hF' p hp hS).1 hpF')
        have hqF' : q ∈ F' := by
          by_contra hn
          exact Finset.notMem_empty q
            (he ▸ Finset.mem_filter.2 ⟨Finset.mem_range.2 hq, hql.symm ▸ hS, hqF, hn⟩)
        rwa [← hF'.eq_of_lab_eq hp hS hpF' hq hqF' hql]
    · obtain ⟨hpk, hS, hpF, hpF'⟩ := Finset.mem_filter.1 hp
      have hpk := Finset.mem_range.1 hpk
      have hm := (hF p hpk hS).1 hpF
      obtain ⟨q, ⟨hq, hql, hqF'⟩, -⟩ := (hF' p hpk hS).2 hm
      obtain ⟨j, hj⟩ := exists_pow_wordPerm_eq hC.isWordOn hpk hq
        (hC.sameCycle p hpk q hq hql.symm hm)
      obtain ⟨-, -, hv⟩ := valueAt_pow P hC hN hF hpk hpF hS j
      rw [hj] at hv
      rw [← hv]
      refine ih _ ?_ (hF.move hpF hpk hS hq hql) rfl
      rw [← hd]
      refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun x hx => ?_) |>.2 ⟨p, hp, ?_⟩)
      · obtain ⟨hxk, hxS, hxF, hxF'⟩ := Finset.mem_filter.1 hx
        rcases Finset.mem_insert.1 hxF with rfl | hxF
        · exact absurd hqF' hxF'
        · exact Finset.mem_filter.2 ⟨hxk, hxS, Finset.mem_of_mem_erase hxF, hxF'⟩
      · intro h
        obtain ⟨-, -, hxF, -⟩ := Finset.mem_filter.1 h
        rcases Finset.mem_insert.1 hxF with rfl | hxF
        · exact hpF' hqF'
        · exact (Finset.mem_erase.1 hxF).1 rfl

/-- The value with any choice of decorated positions. -/
theorem valueAt_eq_value (hC : C.IsValid) (hN : C.strands P.n S ≤ N) (hF : C.IsChoice S F) :
    C.valueAt P N S F = C.value P N S :=
  valueAt_eq_valueAt P hC hN hF (C.isChoice_firstPositions S)

/-! ### Reading the word from another point -/

variable {u v : List (ℕ × Bool)}

/-- The labels after rotating. -/
theorem rotate_lab (p : ℕ) : (C.rotate u v).lab p = C.lab (wordPerm u p) :=
  congrFun (sizesAfter_eq u C.lab) p

/-- A rotated configuration is valid. -/
theorem IsValid.rotate (hC : C.IsValid) (hw : C.word = u ++ v) : (C.rotate u v).IsValid := by
  obtain ⟨hu, hv⟩ := isWordOn_append.1 (hw ▸ hC.isWordOn)
  refine ⟨isWordOn_append.2 ⟨hv, hu⟩, fun p hp => ?_, fun p hp q hq e hm => ?_⟩
  · change p < C.k at hp
    rw [rotate_lab, rotate_lab, show (C.rotate u v).word = v ++ u from rfl, wordPerm_append]
    have h := hC.lab_perm _ (wordPerm_lt hu hp)
    rw [hw, wordPerm_append] at h
    exact h
  · change p < C.k at hp
    change q < C.k at hq
    rw [rotate_lab, rotate_lab] at e
    rw [rotate_lab] at hm
    have h := hC.sameCycle _ (wordPerm_lt hu hp) _ (wordPerm_lt hu hq) e hm
    rw [hw] at h
    rw [show (C.rotate u v).word = v ++ u from rfl,
      show wordPerm (v ++ u) = (wordPerm u)⁻¹ * wordPerm (u ++ v) * ((wordPerm u)⁻¹)⁻¹ by
        rw [wordPerm_append, wordPerm_append, inv_inv, inv_mul_cancel_left],
      Equiv.Perm.sameCycle_conj, inv_inv]
    exact h

/-- The positions with a property of their class are moved by the word. -/
theorem card_filter_rotate (hC : C.IsValid) (hw : C.word = u ++ v) (φ : ℕ → Prop)
    [DecidablePred φ] :
    ((Finset.range C.k).filter fun p => φ ((C.rotate u v).lab p)).card =
      ((Finset.range C.k).filter fun p => φ (C.lab p)).card := by
  obtain ⟨hu, -⟩ := isWordOn_append.1 (hw ▸ hC.isWordOn)
  rw [← Finset.card_map (wordPerm u).toEmbedding]
  congr 1
  ext p
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_range, rotate_lab,
    Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨q, ⟨hq, hφ⟩, rfl⟩
    exact ⟨wordPerm_lt hu hq, hφ⟩
  · rintro ⟨hp, hφ⟩
    refine ⟨(wordPerm u).symm p, ⟨?_, by simpa using hφ⟩, by simp⟩
    by_contra hn
    have := wordPerm_eq_self hu (not_lt.1 hn)
    rw [Equiv.apply_symm_apply] at this
    omega

/-- Rotating keeps the classes. -/
theorem rotate_classes (hC : C.IsValid) (hw : C.word = u ++ v) :
    (C.rotate u v).classes = C.classes := by
  ext c
  have h := card_filter_rotate hC hw (· = c)
  simp only [classes, Finset.mem_image, Finset.mem_range,
    show (C.rotate u v).k = C.k from rfl]
  constructor <;> rintro ⟨p, hp, rfl⟩
  · have hpos : 0 < ((Finset.range C.k).filter fun q => C.lab q = (C.rotate u v).lab p).card :=
      h ▸ Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨Finset.mem_range.2 hp, rfl⟩⟩
    obtain ⟨q, hq⟩ := Finset.card_pos.1 hpos
    obtain ⟨hq, e⟩ := Finset.mem_filter.1 hq
    exact ⟨q, Finset.mem_range.1 hq, e⟩
  · have hpos : 0 < ((Finset.range C.k).filter fun q => (C.rotate u v).lab q = C.lab p).card :=
      h.symm ▸ Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨Finset.mem_range.2 hp, rfl⟩⟩
    obtain ⟨q, hq⟩ := Finset.card_pos.1 hpos
    obtain ⟨hq, e⟩ := Finset.mem_filter.1 hq
    exact ⟨q, Finset.mem_range.1 hq, e⟩

/-- Rotating keeps the marked positions. -/
theorem rotate_markedPositions (hC : C.IsValid) (hw : C.word = u ++ v) :
    (C.rotate u v).markedPositions = C.markedPositions :=
  card_filter_rotate hC hw fun c => C.marked c = true

/-- The sizes after rotating. -/
theorem rotate_sizes (hC : C.IsValid) (hw : C.word = u ++ v) (n : ℕ) (S : Finset ℕ) :
    (C.rotate u v).sizes n S = sizesAfter u (C.sizes n S) :=
  sizes_eq_sizesAfter (C := C) (D := C.rotate u v)
    (isWordOn_append.1 (hw ▸ hC.isWordOn)).1 rfl (fun p _ => rotate_lab p) rfl
    n S

/-- Rotating keeps the strands. -/
theorem rotate_strands (hC : C.IsValid) (hw : C.word = u ++ v) (n : ℕ) (S : Finset ℕ) :
    (C.rotate u v).strands n S = C.strands n S := by
  show offset ((C.rotate u v).sizes n S) C.k = offset (C.sizes n S) C.k
  rw [rotate_sizes hC hw, offset_sizesAfter (isWordOn_append.1 (hw ▸ hC.isWordOn)).1]

/-- **Rotating keeps the values.** -/
theorem value_rotate (hC : C.IsValid) (hw : C.word = u ++ v) (hN : C.strands P.n S ≤ N) :
    (C.rotate u v).value P N S = C.value P N S := by
  obtain ⟨hu, -⟩ := isWordOn_append.1 (hw ▸ hC.isWordOn)
  set D := C.rotate u v with hD
  set G := D.firstPositions.filter fun q => D.lab q ∈ S with hGdef
  have hG : ∀ q ∈ G, q < C.k ∧ D.lab q ∈ S ∧ D.marked (D.lab q) = true := fun q hq => by
    obtain ⟨hq₁, hq₂⟩ := Finset.mem_filter.1 hq
    obtain ⟨hqk, hqm, -⟩ := Finset.mem_filter.1 hq₁
    exact ⟨Finset.mem_range.1 hqk, hq₂, hqm⟩
  have hchoice : C.IsChoice S (G.image (wordPerm u)) := by
    intro p hp hS
    obtain ⟨p', rfl⟩ := (wordPerm u).surjective p
    have hp' : p' < C.k := by
      by_contra hn
      rw [wordPerm_eq_self hu (not_lt.1 hn)] at hp
      exact hn hp
    rw [← rotate_lab (C := C) (u := u) (v := v) p'] at hS ⊢
    obtain ⟨h₁, h₂⟩ := D.isChoice_firstPositions S p' hp' hS
    refine ⟨fun h => ?_, fun hm => ?_⟩
    · obtain ⟨x, hx, e⟩ := Finset.mem_image.1 h
      rw [(wordPerm u).injective e] at hx
      exact (hG p' hx).2.2
    · obtain ⟨q, ⟨hq, hql, hqF⟩, huniq⟩ := h₂ hm
      refine ⟨wordPerm u q, ⟨wordPerm_lt hu hq, (rotate_lab q).symm.trans hql,
        Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hqF, hql.symm ▸ hS⟩)⟩, ?_⟩
      rintro y ⟨-, hyl, hyF⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hyF
      exact congrArg _ (huniq x
        ⟨(hG x hx).1, (rotate_lab x).trans hyl, (Finset.mem_filter.1 hx).1⟩)
  have hslide := C.crossHom_mul_decoProd P (D := D) hu rfl (fun p _ => rotate_lab p) rfl hN hG
  have hv : wordBraid N D.word (D.sizes P.n S) =
      wordBraid N v (sizesAfter u (C.sizes P.n S)) * wordBraid N u (C.sizes P.n S) := by
    rw [hD, rotate_sizes hC hw, show (C.rotate u v).word = v ++ u from rfl, wordBraid_append,
      ← sizesAfter_append, ← hw, hC.sizesAfter_sizes]
  have hweight : D.weightProd P S = C.weightProd P S := by
    have hmc : D.markedClasses = C.markedClasses := by
      rw [markedClasses, markedClasses, hD, rotate_classes hC hw]
      rfl
    rw [weightProd, weightProd, hmc]
    exact Finset.prod_congr rfl fun c _ => congrArg (fun e => P.weight ^ (e - 1))
      (card_filter_rotate hC hw (· = c))
  rw [← valueAt_eq_value P hC hN hchoice, value, valueAt, valueAt, hweight,
    show D.strands P.n S = C.strands P.n S from rotate_strands hC hw _ _, hv, hw,
    wordBraid_append, map_mul (crossHom P.s N), map_mul (crossHom P.s N), Units.val_mul,
    Units.val_mul,
    D.decoProd_congr P (G := G) fun p _ hS =>
      ⟨fun h => Finset.mem_filter.2 ⟨h, hS⟩, fun h => (Finset.mem_filter.1 h).1⟩,
    ← mul_assoc, Induced.family_comm P.param N _ (crossHom P.s N (wordBraid N u _) : Hk P.s N),
    ← mul_assoc, hslide,
    mul_assoc (C.decoProd P N S (G.image (wordPerm u)))]

/-- **Rotating keeps the cumulants.** -/
theorem khat_rotate (hC : C.IsValid) (hw : C.word = u ++ v)
    (hN : C.strands P.n C.classes ≤ N) (A : Finset ℕ) :
    (C.rotate u v).khat P N A = C.khat P N A :=
  Cumulant.cumulant_congr fun _ _ _ =>
    value_rotate P hC hw (C.strands_le_strands_classes.trans hN)

/-! ### Moves of words -/

variable {w : List (ℕ × Bool)}

/-- A move of words keeps the permutation. -/
theorem wordPerm_eq_of_wordMove {k : ℕ} (h : WordMove k u w) : wordPerm u = wordPerm w :=
  Equiv.ext fun p => by
    have := congrFun (h.sizesAfter_eq fun q : ℕ => q) p
    rwa [sizesAfter_eq, sizesAfter_eq] at this

/-- A move of words keeps validity. -/
theorem IsValid.withWord_move (hC : C.IsValid) (h : WordMove C.k C.word w) :
    (C.withWord w).IsValid := by
  refine ⟨h.isWordOn hC.isWordOn, fun p hp => ?_, fun p hp q hq e hm => ?_⟩
  · have := hC.lab_perm p hp
    rwa [wordPerm_eq_of_wordMove h] at this
  · have := hC.sameCycle p hp q hq e hm
    rwa [wordPerm_eq_of_wordMove h] at this

/-- **A move of words keeps the values.** -/
theorem value_withWord_move (hC : C.IsValid) (h : WordMove C.k C.word w)
    (hN : C.strands P.n S ≤ N) : (C.withWord w).value P N S = C.value P N S := by
  show C.weightProd P S * P.circle ^ C.strands P.n S *
      Induced.family P.param N (C.decoProd P N S C.firstPositions *
        (crossHom P.s N (wordBraid N w (C.sizes P.n S)) : Hk P.s N)) = _
  rw [← h.wordBraid_eq hC.isWordOn (sz := C.sizes P.n S) hN]
  rfl

/-- **A move of words keeps the cumulants.** -/
theorem khat_withWord_move (hC : C.IsValid) (h : WordMove C.k C.word w)
    (hN : C.strands P.n C.classes ≤ N) (A : Finset ℕ) :
    (C.withWord w).khat P N A = C.khat P N A :=
  Cumulant.cumulant_congr fun _ _ _ =>
    value_withWord_move P hC h (C.strands_le_strands_classes.trans hN)

/-! ### The empty sublink and classes that do not occur -/

/-- Bundles without strands are not braided. -/
theorem wordBraid_eq_one (N : ℕ) : ∀ (w : List (ℕ × Bool)) (sz : ℕ → ℕ),
    (∀ p, sz p = 0) → wordBraid N w sz = 1
  | [], _, _ => rfl
  | l :: w, sz, h => by
    rw [wordBraid, letterBraid_eq_one N (Or.inl (h l.1)),
      wordBraid_eq_one N w (sz ∘ swapPos l.1) fun p => h _, mul_one]

variable (C) in
/-- The empty sublink has value one. -/
theorem value_empty (N : ℕ) : C.value P N ∅ = 1 := by
  have hsz : ∀ p, C.sizes P.n ∅ p = 0 := fun p => if_neg fun h => by simp at h
  rw [value, valueAt, C.decoProd_eq_one P (by simp), wordBraid_eq_one N _ _ hsz,
    show C.strands P.n ∅ = 0 from Finset.sum_eq_zero fun p _ => hsz p, weightProd]
  simp [Induced.family_one]

variable (C) in
/-- Only the classes that occur matter. -/
theorem value_congr {S S' : Finset ℕ} (N : ℕ) (h : ∀ p < C.k, C.lab p ∈ S ↔ C.lab p ∈ S') :
    C.value P N S = C.value P N S' := by
  have hsz : C.sizes P.n S = C.sizes P.n S' := funext fun p => by
    unfold sizes
    exact if_congr (and_congr_right fun hp => h p hp) rfl rfl
  have hdeco : C.decoProd P N S C.firstPositions = C.decoProd P N S' C.firstPositions := by
    unfold decoProd
    rw [hsz]
    exact congrArg List.prod (List.map_congr_left fun p hp =>
      if_congr (and_congr_right fun _ => h p (List.mem_range.1 hp)) rfl rfl)
  have hw : C.weightProd P S = C.weightProd P S' := by
    unfold weightProd
    refine Finset.prod_congr (Finset.filter_congr fun c hc => ?_) fun _ _ => rfl
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hc).1
    exact h p (Finset.mem_range.1 hp)
  rw [value, value, valueAt, valueAt, hdeco, hw, strands, strands, hsz]

end LMOV.Configuration.Config
