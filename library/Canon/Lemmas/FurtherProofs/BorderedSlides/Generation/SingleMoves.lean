/-
Splitting a move of one strand off a diagram without locked strands.
-/
import Canon.Lemmas.BorderedFloer.ChordAlgebra.MovingStrands
import Canon.Lemmas.FurtherProofs.BorderedSlides.Generation.Locked

/-!
# Moving one strand first

Let `y` be a point of a free pair and `p` the last point below it whose strand ends at `y` or
above.  Moving the strand from `p` to `y` first and the rest afterwards makes no double crossing.
If no moving strand of the diagram is locked, then for one of the two points of a free pair none
is locked in the rest either.

## Main results

* `FurtherProofs.Generation.IsLastBelow.composable_rest`: the move and the rest are composable.
* `FurtherProofs.Generation.exists_move`: a move that locks no moving strand.
-/

namespace FurtherProofs.Generation

open BorderedFloer Strand Finset PointedMatchedCircle

section Rest

variable {n : ℕ}

/-- Moving the value at `p` up to the free place `y` undoes the inversions with the places between
them, if the values there are at most `y`. -/
theorem card_inversions_move {v : Fin n → ℕ} {p y : Fin n} (hpy : p < y) (hy : v y = 0)
    (hp : (y : ℕ) < v p) (h : ∀ q, p < q → q < y → v q ≤ y) :
    (inversions v).card = (univ.filter fun q => p < q ∧ q < y ∧ 0 < v q).card +
      (inversions (swapValues v (p, y))).card := by
  rw [← Finset.card_filter_add_card_filter_not (fun q => q.1 = p ∧ q.2 < y)]
  refine congrArg₂ (· + ·) (Finset.card_nbij' Prod.snd (fun q => (p, q)) ?_ ?_ ?_ ?_)
    (Finset.card_nbij' (fun q => (Equiv.swap p y q.1, Equiv.swap p y q.2))
      (fun q => (Equiv.swap p y q.1, Equiv.swap p y q.2)) ?_ ?_ ?_ ?_)
  · rintro ⟨a, b⟩ hq
    simp only [coe_filter, mem_inversions, Set.mem_ofPred_eq, mem_univ, true_and] at hq ⊢
    grind
  · rintro q hq
    simp only [coe_filter, mem_inversions, Set.mem_ofPred_eq, mem_univ, true_and] at hq ⊢
    have := h q hq.1 hq.2.1
    grind
  · rintro ⟨a, b⟩ hq
    simp only [coe_filter, mem_inversions, Set.mem_ofPred_eq] at hq ⊢
    grind
  · intro q _
    rfl
  · rintro ⟨a, b⟩ hq
    simp only [coe_filter, mem_inversions, Set.mem_ofPred_eq, mem_coe, swapValues,
      Equiv.swap_apply_self] at hq ⊢
    simp only [Equiv.swap_apply_def]
    grind
  · rintro ⟨a, b⟩ hq
    simp only [coe_filter, mem_inversions, Set.mem_ofPred_eq, mem_coe, swapValues] at hq ⊢
    simp only [Equiv.swap_apply_def] at hq ⊢
    grind
  · intro q _
    simp
  · intro q _
    simp

variable {f g : Strand n} {p y : Fin n}

/-- The rest of a diagram after the strand from `p` has moved to the free point `y`. -/
theorem IsLastBelow.exists_rest (hp : IsLastBelow f y p) (hy : y ∉ f.source) :
    ∃ g : Strand n, g.1 = fun m => f.1 (Equiv.swap p y m) := by
  obtain ⟨b, hb, hyb⟩ := hp.2.1
  have hy' : f.1 y = none := Option.eq_none_iff_forall_not_mem.2 fun j hj =>
    hy (mem_source.2 ⟨j, hj⟩)
  refine ⟨⟨fun m => f.1 (Equiv.swap p y m), fun i j hij => ?_, fun i i' j h h' =>
    (Equiv.swap p y).injective (f.inj h h')⟩, rfl⟩
  simp only [Equiv.swap_apply_def] at hij
  split_ifs at hij with h₁ h₂
  · simp [hy'] at hij
  · rw [h₂]
    exact Option.some.inj (hb.symm.trans hij) ▸ hyb
  · exact f.le hij

/-- The ends of the rest. -/
theorem rest_source_target (hg : g.1 = fun m => f.1 (Equiv.swap p y m)) (hp : p ∈ f.source)
    (hy : y ∉ f.source) : g.source = insert y (f.source.erase p) ∧ g.target = f.target := by
  have hne : p ≠ y := fun e => hy (e ▸ hp)
  constructor
  · ext m
    rw [mem_source, hg, ← mem_source (f := f), Equiv.swap_apply_def, mem_insert, mem_erase]
    split_ifs with h₁ h₂
    · simp [h₁, hy, hne]
    · simp [h₂, hp]
    · simp [h₁, h₂]
  · ext m
    rw [mem_target, mem_target, hg]
    exact ⟨fun ⟨i, hi⟩ => ⟨_, hi⟩, fun ⟨i, hi⟩ => ⟨Equiv.swap p y i, by simpa using hi⟩⟩

/-- **The move and the rest** have no double crossing. -/
theorem IsLastBelow.composable_rest (hp : IsLastBelow f y p) (hy : y ∉ f.source)
    (hg : g.1 = fun m => f.1 (Equiv.swap p y m)) :
    ∃ m : Strand n, m.source = f.source ∧ m.moving = {(p, y)} ∧ Composable m g ∧ m.comp g = f := by
  obtain ⟨hpy, ⟨b, hb, hyb⟩, hlast⟩ := hp
  have hps : p ∈ f.source := mem_source.2 ⟨b, hb⟩
  have hy' : f.1 y = none := Option.eq_none_iff_forall_not_mem.2 fun j hj =>
    hy (mem_source.2 ⟨j, hj⟩)
  obtain ⟨hs, hm, ht⟩ := moveOne_spec (σ := (p, y)) hpy hps hy
  have hmt : (moveOne f.source (p, y) hpy hy).target = g.source := by
    rw [ht, (rest_source_target hg hps hy).1]
  have hcomp : (moveOne f.source (p, y) hpy hy).comp g = f := by
    ext i : 1
    rw [comp_apply]
    change (if i = p then some y else if i ∈ f.source then some i else none).bind g.1 = f.1 i
    rw [hg]
    split_ifs with h₁ h₂
    · simp [h₁]
    · have h₃ : i ≠ y := fun e => hy (e ▸ h₂)
      simp [Equiv.swap_apply_of_ne_of_ne h₁ h₃]
    · exact (Option.eq_none_iff_forall_not_mem.2 fun j hj => h₂ (mem_source.2 ⟨j, hj⟩)).symm
  refine ⟨moveOne f.source (p, y) hpy hy, hs, hm, ⟨hmt, ?_⟩, hcomp⟩
  have hv : g.value = swapValues f.value (p, y) := by
    funext m
    simp only [value, hg, swapValues]
  have hpos : ∀ q, 0 < f.value q ↔ q ∈ f.source := fun q => by
    rw [mem_source]
    rcases h : f.1 q with _ | j <;> simp [value, h]
  rw [hcomp, inv_of_moving_singleton hm, hs, Strand.inv, Strand.inv, hv,
    card_inversions_move (v := f.value) hpy (by simp [value, hy']) (by simp [value, hb]; omega)
      fun q h₁ h₂ => ?_]
  · congr 2
    ext q
    simp only [between, mem_filter, mem_univ, true_and, hpos]
    tauto
  · rcases h : f.1 q with _ | j
    · simp [value, h]
    · have := hlast q h₁ h₂ j h
      simp only [value, h, Option.elim]
      omega

end Rest

variable {k : ℕ} {Z : PointedMatchedCircle k} {f g : Strand (4 * k)} {p y : Fin (4 * k)}
  {D : Finset (Fin (2 * k))}

/-- Where nothing is covered the strands on kept pairs are horizontal. -/
theorem IsKept.eq_of_covered (hD : IsKept Z f D) (h0 : covered Z f = ∅) {i j : Fin (4 * k)}
    (hij : f.1 i = some j) (hi : Z.matching i ∈ D) : i = j := by
  by_contra hne
  have : j ∈ covered Z f :=
    mem_covered.2 ⟨i, j, hij, hD.subset_locked hi, lt_of_le_of_ne (f.le hij) hne, le_rfl⟩
  simp [h0] at this

variable (Z) in
/-- After the strand from `p` has moved to `y`, it and the strands on the pairs `D` run only over
points of these pairs and of the pair of `y`, and one of them still moves. -/
def IsStuck (f : Strand (4 * k)) (y p : Fin (4 * k)) (D : Finset (Fin (2 * k))) : Prop :=
  D ⊆ f.source.image Z.matching ∧ Z.matching p ∉ D ∧
    (∀ i j, f.1 i = some j → Z.matching i ∈ D → ∀ z, i < z → z ≤ j →
      Z.matching z ∈ D ∨ Z.matching z = Z.matching y) ∧
    (∀ j, f.1 p = some j → ∀ z, y < z → z ≤ j →
      Z.matching z ∈ D ∨ Z.matching z = Z.matching y) ∧
    ((∃ j, f.1 p = some j ∧ y < j) ∨ ∃ i j, f.1 i = some j ∧ Z.matching i ∈ D ∧ i ≠ j)

/-- If the rest has locked moving strands, then these are stuck. -/
theorem exists_isStuck (hf : Z.IsSection f) (h0 : covered Z f = ∅)
    (hy : Z.matching y ∉ f.source.image Z.matching) (hp : p ∈ f.source)
    (hg : g.1 = fun m => f.1 (Equiv.swap p y m)) (hne : covered Z g ≠ ∅) :
    ∃ D, IsStuck Z f y p D := by
  classical
  have hys : y ∉ f.source := fun h => hy (mem_image_of_mem _ h)
  have hpy : p ≠ y := fun e => hys (e ▸ hp)
  have hmp : Z.matching p ≠ Z.matching y := fun e => hy (e ▸ mem_image_of_mem _ hp)
  have hgp : g.1 p = none := by
    rw [hg]
    simpa using Option.eq_none_iff_forall_not_mem.2 fun j hj => hys (mem_source.2 ⟨j, hj⟩)
  have hgy : g.1 y = f.1 p := by rw [hg]; simp
  have hgo : ∀ i, i ≠ p → i ≠ y → g.1 i = f.1 i := fun i h₁ h₂ => by
    rw [hg]
    simp only
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  have hsy : ∀ i ∈ f.source, i ≠ y := fun i hi e => hys (e ▸ hi)
  obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.2 hne
  obtain ⟨i₀, j₀, h₀, hi₀, hz₁, hz₂⟩ := mem_covered.1 hz
  have hL := isKept_locked Z g
  set L := locked Z g
  have hLP : ∀ a ∈ L, a ≠ Z.matching y → a ∈ f.source.image Z.matching := fun a ha hay => by
    obtain ⟨i, hi, rfl⟩ := mem_image.1 (hL.1 ha)
    rw [(rest_source_target hg hp hys).1] at hi
    rcases mem_insert.1 hi with rfl | hi
    · exact absurd rfl hay
    · exact mem_image_of_mem _ (mem_of_mem_erase hi)
  have hpL : Z.matching p ∉ L := fun h => by
    obtain ⟨i, hi, e⟩ := mem_image.1 (hL.1 h)
    rw [(rest_source_target hg hp hys).1] at hi
    rcases mem_insert.1 hi with rfl | hi
    · exact hmp e.symm
    · exact (mem_erase.1 hi).1 (hf.1 (mem_of_mem_erase hi) hp e)
  have hyL : Z.matching y ∈ L := by
    by_contra hyL
    have hk : IsKept Z f L := by
      refine ⟨fun a ha => hLP a ha fun e => hyL (e ▸ ha), fun i j hij hi => ?_⟩
      have hs := mem_source.2 ⟨j, hij⟩
      exact hL.2 i j ((hgo i (fun e => hpL (e ▸ hi)) (hsy i hs)).trans hij) hi
    have h₁ : i₀ ≠ p := fun e => by rw [e, hgp] at h₀; simp at h₀
    have h₂ : i₀ ≠ y := fun e => hyL (e ▸ hi₀)
    exact (hz₁.trans_le hz₂).ne (hk.eq_of_covered h0 ((hgo i₀ h₁ h₂).symm.trans h₀) hi₀)
  have hor : ∀ a ∈ L, a ∈ L.erase (Z.matching y) ∨ a = Z.matching y := fun a ha => by
    by_cases e : a = Z.matching y
    · exact .inr e
    · exact .inl (mem_erase.2 ⟨e, ha⟩)
  refine ⟨L.erase (Z.matching y), fun a ha => hLP a (mem_of_mem_erase ha) (mem_erase.1 ha).1,
    fun h => hpL (mem_of_mem_erase h), fun i j hij hi z h₁ h₂ => hor _ ?_,
    fun j hj z h₁ h₂ => hor _ (hL.2 y j (hgy.trans hj) hyL z h₁ h₂), ?_⟩
  · have hs := mem_source.2 ⟨j, hij⟩
    have hi' := mem_of_mem_erase hi
    exact hL.2 i j ((hgo i (fun e => hpL (e ▸ hi')) (hsy i hs)).trans hij) hi' z h₁ h₂
  · by_cases h₂ : i₀ = y
    · subst h₂
      exact .inl ⟨j₀, hgy.symm.trans h₀, hz₁.trans_le hz₂⟩
    · have h₁ : i₀ ≠ p := fun e => by rw [e, hgp] at h₀; simp at h₀
      have h₃ := (hgo i₀ h₁ h₂).symm.trans h₀
      exact .inr ⟨i₀, j₀, h₃, mem_erase.2
        ⟨fun e => hy (e ▸ mem_image_of_mem _ (mem_source.2 ⟨j₀, h₃⟩)), hi₀⟩, (hz₁.trans_le hz₂).ne⟩

namespace IsStuck

/-- Points of the diagram in the range of a stuck strand are on the stuck pairs. -/
theorem mem_of_source (h : IsStuck Z f y p D) (hy : Z.matching y ∉ f.source.image Z.matching)
    {i j q : Fin (4 * k)} (hij : f.1 i = some j) (hi : Z.matching i ∈ D) (hq : q ∈ f.source)
    (h₁ : i ≤ q) (h₂ : q ≤ j) : Z.matching q ∈ D := by
  rcases h₁.eq_or_lt with rfl | h₁
  · exact hi
  · exact (h.2.2.1 i j hij hi q h₁ h₂).resolve_right fun e => hy (e ▸ mem_image_of_mem _ hq)

/-- No stuck strand runs over the point `y`. -/
theorem not_over (h : IsStuck Z f y p D) (hy : Z.matching y ∉ f.source.image Z.matching)
    (hp : IsLastBelow f y p) {i j : Fin (4 * k)} (hij : f.1 i = some j) (hi : Z.matching i ∈ D)
    (h₁ : i < y) : ¬ y ≤ j := fun h₂ => by
  obtain ⟨hpy, ⟨b, hb, hyb⟩, hlast⟩ := hp
  have hle : i ≤ p := not_lt.1 fun hlt => (hlast i hlt h₁ j hij).not_ge h₂
  exact h.2.1 (h.mem_of_source hy hij hi (mem_source.2 ⟨b, hb⟩) hle (hpy.le.trans h₂))

/-- Some stuck strand runs over the partner of `y`, or the strand from `p` ends there. -/
theorem exists_over (h : IsStuck Z f y p D) (hf : Z.IsSection f) (h0 : covered Z f = ∅)
    (hy : Z.matching y ∉ f.source.image Z.matching) (hp : IsLastBelow f y p) :
    (∃ i j, f.1 i = some j ∧ Z.matching i ∈ D ∧ i < Z.partner y ∧ Z.partner y ≤ j) ∨
      f.1 p = some (Z.partner y) ∧ y < Z.partner y := by
  by_contra hno
  push Not at hno
  obtain ⟨hno₁, hno₂⟩ := hno
  have hk : IsKept Z f D := by
    refine ⟨h.1, fun i j hij hi z h₁ h₂ => (h.2.2.1 i j hij hi z h₁ h₂).resolve_right fun e => ?_⟩
    rcases Z.eq_or_eq_partner e with rfl | rfl
    · exact h.not_over hy hp hij hi h₁ h₂
    · exact (hno₁ i j hij hi h₁).not_ge h₂
  rcases h.2.2.2.2 with ⟨j, hj, hyj⟩ | ⟨i, j, hij, hi, hne⟩
  · rcases h.2.2.2.1 j hj j hyj le_rfl with hD | e
    · obtain ⟨i, hi, e⟩ := mem_image.1 (h.1 hD)
      obtain ⟨j', hj'⟩ := mem_source.1 hi
      obtain rfl := hk.eq_of_covered h0 hj' (e ▸ hD)
      obtain rfl := hf.2 (mem_target.2 ⟨_, hj'⟩) (mem_target.2 ⟨_, hj⟩) e
      exact h.2.1 (f.inj hj' hj ▸ hD)
    · rcases Z.eq_or_eq_partner e with rfl | rfl
      · exact hyj.ne rfl
      · exact (hno₂ hj).not_gt hyj
  · exact hne (hk.eq_of_covered h0 hij hi)

end IsStuck

/-- **One of the two points works**: not both leave stuck strands. -/
theorem not_isStuck_partner {p' : Fin (4 * k)} {D' : Finset (Fin (2 * k))} (hf : Z.IsSection f)
    (h0 : covered Z f = ∅) (hy : Z.matching y ∉ f.source.image Z.matching)
    (hp : IsLastBelow f y p) (hp' : IsLastBelow f (Z.partner y) p') (h : IsStuck Z f y p D)
    (h' : IsStuck Z f (Z.partner y) p' D') : False := by
  classical
  have hy' : Z.matching (Z.partner y) ∉ f.source.image Z.matching := by
    rwa [Z.matching_partner]
  have hpp := Z.partner_partner y
  obtain ⟨b, hb, hyb⟩ := hp.2.1
  obtain ⟨b', hb', hyb'⟩ := hp'.2.1
  -- a strand over one of the points starts at or below the last one
  have hlast : ∀ {y p i j : Fin (4 * k)}, IsLastBelow f y p → f.1 i = some j → i < y → y ≤ j →
      i ≤ p := fun hp hij h₁ h₂ => not_lt.1 fun hlt => (hp.2.2 _ hlt h₁ _ hij).not_ge h₂
  rcases h.exists_over hf h0 hy hp with ⟨i, j, hij, hi, h₁, h₂⟩ | ⟨e, hlt⟩
  · have hpD : Z.matching p' ∈ D := h.mem_of_source hy hij hi (mem_source.2 ⟨b', hb'⟩)
      (hlast hp' hij h₁ h₂) (hp'.1.le.trans h₂)
    rcases h'.exists_over hf h0 hy' hp' with ⟨i', j', hij', hi', h₁', h₂'⟩ | ⟨e', hlt'⟩
    · rw [hpp] at h₁' h₂'
      have hpD' : Z.matching p ∈ D' := h'.mem_of_source hy' hij' hi' (mem_source.2 ⟨b, hb⟩)
        (hlast hp hij' h₁' h₂') (hp.1.le.trans h₂')
      -- the common pairs are kept
      have hk : IsKept Z f (D ∩ D') := by
        refine ⟨fun a ha => h.1 (mem_of_mem_inter_left ha), fun i j hij hi z hz₁ hz₂ => ?_⟩
        obtain ⟨hi₁, hi₂⟩ := mem_inter.1 hi
        have hz : Z.matching z ≠ Z.matching y := fun e => by
          rcases Z.eq_or_eq_partner e with e | e
          · exact h.not_over hy hp hij hi₁ (e ▸ hz₁) (e ▸ hz₂)
          · exact h'.not_over hy' hp' hij hi₂ (e ▸ hz₁) (e ▸ hz₂)
        exact mem_inter.2 ⟨(h.2.2.1 i j hij hi₁ z hz₁ hz₂).resolve_right hz,
          (h'.2.2.1 i j hij hi₂ z hz₁ hz₂).resolve_right fun e =>
            hz (e.trans (Z.matching_partner y))⟩
      -- so no strand can end on them from elsewhere
      have hend : ∀ {q t : Fin (4 * k)}, f.1 q = some t → q ≠ t → Z.matching t ∉ D ∩ D' := by
        intro q t hqt hne ht
        obtain ⟨i, hi, e⟩ := mem_image.1 (hk.1 ht)
        obtain ⟨j, hj⟩ := mem_source.1 hi
        obtain rfl := hk.eq_of_covered h0 hj (e ▸ ht)
        obtain rfl := hf.2 (mem_target.2 ⟨_, hj⟩) (mem_target.2 ⟨_, hqt⟩) e
        exact hne (f.inj hqt hj)
      have e' : b' = Z.partner y := by
        by_contra hne
        have hlt : Z.partner y < b' := lt_of_le_of_ne hyb' (Ne.symm hne)
        have hby : Z.matching b' ≠ Z.matching y := fun e => by
          rcases Z.eq_or_eq_partner e with rfl | rfl
          · exact h.not_over hy hp hb' hpD (hp'.1.trans hlt) le_rfl
          · exact hne rfl
        exact hend hb' (hp'.1.trans hlt).ne (mem_inter.2
          ⟨(h.2.2.1 _ _ hb' hpD b' (hp'.1.trans hlt) le_rfl).resolve_right hby,
            (h'.2.2.2.1 _ hb' b' hlt le_rfl).resolve_right fun e =>
              hby (e.trans (Z.matching_partner y))⟩)
      have e : b = y := by
        by_contra hne
        have hlt : y < b := lt_of_le_of_ne hyb (Ne.symm hne)
        have hby : Z.matching b ≠ Z.matching y := fun e => by
          rcases Z.eq_or_eq_partner e with rfl | rfl
          · exact hne rfl
          · exact h'.not_over hy' hp' hb hpD' (hp.1.trans hlt) le_rfl
        exact hend hb (hp.1.trans hlt).ne (mem_inter.2
          ⟨(h.2.2.2.1 _ hb b hlt le_rfl).resolve_right hby,
            (h'.2.2.1 _ _ hb hpD' b (hp.1.trans hlt) le_rfl).resolve_right fun e =>
              hby (e.trans (Z.matching_partner y))⟩)
      subst e e'
      exact Z.partner_ne b (hf.2 (mem_target.2 ⟨_, hb'⟩) (mem_target.2 ⟨_, hb⟩)
        (Z.matching_partner b))
    · rw [hpp] at e' hlt'
      exact h.not_over hy hp e' hpD (hp'.1.trans hlt') le_rfl
  · rcases h'.exists_over hf h0 hy' hp' with ⟨i', j', hij', hi', h₁', h₂'⟩ | ⟨e', hlt'⟩
    · rw [hpp] at h₁' h₂'
      have hpD' : Z.matching p ∈ D' := h'.mem_of_source hy' hij' hi' (mem_source.2 ⟨b, hb⟩)
        (hlast hp hij' h₁' h₂') (hp.1.le.trans h₂')
      exact h'.not_over hy' hp' e hpD' (hp.1.trans hlt) le_rfl
    · rw [hpp] at hlt'
      exact lt_asymm hlt hlt'

/-- **A move that locks nothing.**  If no moving strand is locked and some strand moves, then some
strand can move to a free pair so that no moving strand of the rest is locked. -/
theorem exists_move (hf : Z.IsSection f) (h0 : covered Z f = ∅) (hm : f.moving.Nonempty) :
    ∃ (y p : Fin (4 * k)) (g : Strand (4 * k)), IsLastBelow f y p ∧
      Z.matching y ∉ f.source.image Z.matching ∧ (g.1 = fun m => f.1 (Equiv.swap p y m)) ∧
        covered Z g = ∅ := by
  -- some strand runs over a free pair
  obtain ⟨i, j, y, hij, h₁, h₂, hy⟩ : ∃ i j y, f.1 i = some j ∧ i < y ∧ y ≤ j ∧
      Z.matching y ∉ f.source.image Z.matching := by
    by_contra hno
    push Not at hno
    have hk : IsKept Z f (f.source.image Z.matching) :=
      ⟨subset_rfl, fun i j hij _ y h₁ h₂ => hno i j y hij h₁ h₂⟩
    obtain ⟨c, hc⟩ := hm
    obtain ⟨hc₁, hc₂⟩ := mem_moving.1 hc
    exact hc₂ (hk.eq_of_covered h0 hc₁ (mem_image_of_mem _ (mem_source.2 ⟨_, hc₁⟩)))
  have hsrc : ∀ {y p : Fin (4 * k)}, IsLastBelow f y p → p ∈ f.source := fun hp => by
    obtain ⟨b, hb, -⟩ := hp.2.1
    exact mem_source.2 ⟨b, hb⟩
  have hys : ∀ {y : Fin (4 * k)}, Z.matching y ∉ f.source.image Z.matching → y ∉ f.source :=
    fun hy h => hy (mem_image_of_mem _ h)
  obtain ⟨p, hp, -⟩ := exists_isLastBelow h₁ hij h₂
  obtain ⟨g, hg⟩ := hp.exists_rest (hys hy)
  by_cases hcg : covered Z g = ∅
  · exact ⟨y, p, g, hp, hy, hg, hcg⟩
  obtain ⟨D, hD⟩ := exists_isStuck hf h0 hy (hsrc hp) hg hcg
  have hy' : Z.matching (Z.partner y) ∉ f.source.image Z.matching := by
    rwa [Z.matching_partner]
  obtain ⟨p', hp'⟩ : ∃ p', IsLastBelow f (Z.partner y) p' := by
    rcases hD.exists_over hf h0 hy hp with ⟨i, j, hij, -, h₁, h₂⟩ | ⟨e, hlt⟩
    · obtain ⟨p', hp', -⟩ := exists_isLastBelow h₁ hij h₂
      exact ⟨p', hp'⟩
    · obtain ⟨p', hp', -⟩ := exists_isLastBelow (hp.1.trans hlt) e le_rfl
      exact ⟨p', hp'⟩
  obtain ⟨g', hg'⟩ := hp'.exists_rest (hys hy')
  refine ⟨Z.partner y, p', g', hp', hy', hg', ?_⟩
  by_contra hcg'
  obtain ⟨D', hD'⟩ := exists_isStuck hf h0 hy' (hsrc hp') hg' hcg'
  exact not_isStuck_partner hf h0 hy hp hp' hD hD'

end FurtherProofs.Generation
