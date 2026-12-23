import Canon.Lemmas.GaussDiagram.Goussarov.Extension
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Data.Nat.Choose.Sum

/-!
# The coefficients of the Gauss diagram formula vanish above the order

The coefficient of a diagram is the alternating sum of the extension over its subdiagrams with
the same chords, `c = v ∘ I⁻¹`.  It vanishes when there are more arrows and chords than the order,
and the extension is the sum of the coefficients of the subdiagrams.

## Main results

* `GaussWord.Theory.coeff_eq_zero`: the coefficients vanish above the order.
* `GaussWord.Theory.sum_coeff_drop`: the extension is the sum of the coefficients.
-/

namespace GaussWord

open Finset

variable {A : Type*} [AddCommGroup A]

/-- The alternating sum of a function of finite sets over the subsets of `N`, each joined with
`U`. -/
def altSum (F : Finset ℕ → A) (N U : Finset ℕ) : A :=
  ∑ T ∈ N.powerset, (-1 : ℤ) ^ T.card • F (U ∪ T)

/-- Splitting an alternating sum at one element. -/
theorem altSum_insert (F : Finset ℕ → A) {N U : Finset ℕ} {a : ℕ} (ha : a ∉ N) :
    altSum F (insert a N) U = altSum F N U - altSum F N (insert a U) := by
  rw [altSum, Finset.sum_powerset_insert ha, altSum, altSum, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun T hT => ?_)
  rw [Finset.card_insert_of_notMem fun h => ha (Finset.mem_powerset.1 hT h), pow_succ,
    mul_neg_one, neg_smul, Finset.union_insert, Finset.insert_union]

/-- Summing the alternating sums over the subsets of a part `K` removes that part. -/
theorem sum_altSum (F : Finset ℕ → A) (K N : Finset ℕ) (h : K ⊆ N) :
    ∑ U ∈ K.powerset, altSum F (N \ U) U = altSum F (N \ K) ∅ := by
  induction K using Finset.induction generalizing N with
  | empty => simp
  | insert a K ha ih =>
    have haN : a ∈ N := h (mem_insert_self _ _)
    have hK : K ⊆ N.erase a := fun b hb =>
      mem_erase.2 ⟨fun e => ha (e ▸ hb), h (mem_insert_of_mem hb)⟩
    rw [Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib,
      show N \ insert a K = N.erase a \ K by ext b; simp; tauto, ← ih _ hK]
    refine Finset.sum_congr rfl fun U hU => ?_
    have haU : a ∉ U := fun e => ha (mem_powerset.1 hU e)
    have e₁ : N \ U = insert a (N.erase a \ U) := by
      ext b; simp only [mem_sdiff, mem_insert, mem_erase]; grind
    have e₂ : N \ insert a U = N.erase a \ U := by ext b; simp; tauto
    rw [e₁, e₂, altSum_insert _ (by simp), sub_add_cancel]

namespace Theory

variable (θ : Theory A)

/-- The coefficient of a diagram: the alternating sum of the extension over the subdiagrams with
the same chords. -/
noncomputable def coeff (w : List Pt) : A :=
  altSum (fun T => θ.ext (drop w T)) (arr w) ∅

/-- The coefficient of a subdiagram, as an alternating sum over the subsets of the kept arrows. -/
theorem coeff_drop (w : List Pt) (U : Finset ℕ) :
    θ.coeff (drop w U) = altSum (fun T => θ.ext (drop w T)) (arr w \ U) U := by
  simp only [coeff, altSum, arr_drop, drop_drop, Finset.empty_union]

/-- The extension is the sum of the coefficients of the subdiagrams. -/
theorem sum_coeff_drop (w : List Pt) :
    ∑ U ∈ (arr w).powerset, θ.coeff (drop w U) = θ.ext w := by
  rw [Finset.sum_congr rfl fun U _ => θ.coeff_drop w U,
    sum_altSum _ _ _ (Finset.Subset.refl _), Finset.sdiff_self]
  simp [altSum]

/-- The coefficient, with the subdiagrams paired at one arrow. -/
theorem coeff_eq_erase {w : List Pt} {a : ℕ} (ha : a ∈ arr w) :
    θ.coeff w = ∑ T ∈ ((arr w).erase a).powerset,
      (-1 : ℤ) ^ T.card • (θ.ext (drop w T) - θ.ext (drop w (insert a T))) := by
  rw [coeff, show arr w = insert a ((arr w).erase a) from (insert_erase ha).symm,
    altSum_insert _ (notMem_erase a _), erase_insert (notMem_erase a _), altSum, altSum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun T _ => by
    simp [smul_sub]

/-- The coefficient of a word does not depend on the names. -/
theorem coeff_map_rename (w : List Pt) (hw : IsValid w) (σ : Equiv.Perm ℕ) :
    θ.coeff (w.map (rename σ)) = θ.coeff w := by
  have h : (arr w).powerset.map
      ⟨fun T => T.image σ, Finset.image_injective σ.injective⟩ =
      ((arr w).image σ).powerset := by
    ext T
    simp only [Finset.mem_map, mem_powerset, Function.Embedding.coeFn_mk]
    refine ⟨fun ⟨S, hS, e⟩ => e ▸ image_subset_image hS, fun hT => ?_⟩
    obtain ⟨S, hS, rfl⟩ := Finset.subset_image_iff.1 hT
    exact ⟨S, hS, rfl⟩
  simp only [coeff, altSum, arr_map_rename, Finset.empty_union]
  rw [← h, Finset.sum_map]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Function.Embedding.coeFn_mk, Finset.card_image_of_injective _ σ.injective, drop_map_rename,
    θ.ext_map_rename _ (hw.drop T)]

/-- The skein relation at the first leftward arrow passes to the coefficients. -/
theorem coeff_of_firstLeft {w : List Pt} (hw : IsValid w) (hn : (chd w).card ≤ θ.n) {x : Pt}
    (h : FirstLeft w x) :
    θ.coeff w = θ.coeff (flip x.name w) + (x.sign : ℤ) • θ.coeff (toChord x.name w) := by
  have hk : x.kind ≠ none := by obtain ⟨_, _, -, hk, -⟩ := h; simp [hk]
  have hxa : x.name ∈ arr w := mem_arr.2 ⟨x, h.mem, hk, rfl⟩
  have hterm : ∀ T ∈ ((arr w).erase x.name).powerset,
      θ.ext (drop w T) - θ.ext (drop w (insert x.name T)) =
        (θ.ext (drop (flip x.name w) T) - θ.ext (drop (flip x.name w) (insert x.name T))) +
          (x.sign : ℤ) • θ.ext (drop (toChord x.name w) T) := by
    intro T hT
    have hxT : x.name ∉ T := fun e => by simpa using mem_powerset.1 hT e
    have hchd : (chd (drop w T)).card ≤ θ.n := le_trans (card_le_card (by simp [chd_drop])) hn
    rw [θ.ext_of_firstLeft (hw.drop T) hchd (h.drop hxT), drop_flip, drop_flip, drop_toChord,
      flip_of_not_mem (w := drop w (insert x.name T)) (by simp [names_drop])]
    abel
  rw [θ.coeff_eq_erase hxa, θ.coeff_eq_erase (w := flip x.name w) (arr_flip x.name w ▸ hxa),
    arr_flip, coeff, arr_toChord, altSum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [hterm T hT, smul_add, Finset.empty_union, smul_comm]

/-- The arrows after a slide: two new ones. -/
theorem arr_finger {pre post : List Pt} {x y : Pt} {b₁ b₂ : ℕ}
    (hw : IsValid (pre ++ x :: y :: post)) (hx : x.kind ≠ none) (hy : y.kind = none) :
    arr (finger b₁ b₂ (pre, x, y, post)) =
      insert b₁ (insert b₂ (arr (pre ++ x :: y :: post))) := by
  have hzk : x.kind.map (!·) ≠ none := by simpa using hx
  ext a
  simp only [Finset.mem_insert, mem_arr, finger, List.mem_append, List.mem_cons,
    List.mem_flatMap]
  constructor
  · rintro ⟨z, hz, hk, rfl⟩
    rcases hz with ⟨p, hp, hz⟩ | rfl | rfl | ⟨p, hp, hz⟩
    · rcases mem_expand hz with rfl | ⟨h | h, -⟩
      · exact .inr (.inr ⟨z, .inl hp, hk, rfl⟩)
      · exact .inl h
      · exact .inr (.inl h)
    · exact absurd hy hk
    · exact .inr (.inr ⟨z, by simp, hk, rfl⟩)
    · rcases mem_expand hz with rfl | ⟨h | h, -⟩
      · exact .inr (.inr ⟨z, by simp [hp], hk, rfl⟩)
      · exact .inl h
      · exact .inr (.inl h)
  · obtain ⟨l₁, -⟩ := filter_length_one hw hx hy
    obtain ⟨q, hq⟩ := List.length_eq_one_iff.1 l₁
    have hq' : q ∈ (pre ++ post).filter fun p => p.name = x.name := by rw [hq]; simp
    obtain ⟨hqm, hqx⟩ := List.mem_filter.1 hq'
    have hqx' : q.name = x.name := of_decide_eq_true hqx
    have hq₁ : ∀ z, z ∈ expand b₁ b₂ x y q → (∃ p ∈ pre, z ∈ expand b₁ b₂ x y p) ∨
        z = y ∨ z = x ∨ ∃ p ∈ post, z ∈ expand b₁ b₂ x y p := fun z hz => by
      rcases List.mem_append.1 hqm with h | h
      · exact .inl ⟨q, h, hz⟩
      · exact .inr (.inr (.inr ⟨q, h, hz⟩))
    rintro (rfl | rfl | ⟨z, hz, hk, rfl⟩)
    · exact ⟨⟨a, x.kind.map (!·), fingerSign x y⟩, hq₁ _ (by simp [expand, hqx']), hzk, rfl⟩
    · exact ⟨⟨a, x.kind.map (!·), -fingerSign x y⟩, hq₁ _ (by simp [expand, hqx']), hzk, rfl⟩
    · refine ⟨z, ?_, hk, rfl⟩
      rcases hz with hz | rfl | rfl | hz
      · exact .inl ⟨z, hz, self_mem_expand z⟩
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inr ⟨z, hz, self_mem_expand z⟩))

/-- At the first prohibited pair the coefficient is the sum of the coefficients of the seven
diagrams with at least one of the three arrows at the double point. -/
theorem coeff_of_firstPair {w pre post : List Pt} {x y : Pt} {b₁ b₂ : ℕ} (hw : IsValid w)
    (hn : (chd w).card ≤ θ.n) (hR : AllRight w) (hq : FirstPair w (pre, x, y, post))
    (h₁ : b₁ ∉ names w) (h₂ : b₂ ∉ names w) (hb : b₁ ≠ b₂) :
    θ.coeff w = ∑ U ∈ ({x.name, b₁, b₂} : Finset ℕ).powerset.erase {x.name, b₁, b₂},
      θ.coeff (drop (finger b₁ b₂ (pre, x, y, post)) U) := by
  obtain ⟨rfl, hx, hy, hyn, hP⟩ := id hq
  dsimp only at hx hy hyn hP ⊢
  set w := pre ++ x :: y :: post with hwdef
  set K : Finset ℕ := {x.name, b₁, b₂} with hK
  set N := (arr w).erase x.name with hN
  set F : Finset ℕ → A := fun T => θ.ext (drop (finger b₁ b₂ (pre, x, y, post)) T) with hF
  have hxa : x.name ∈ arr w := mem_arr.2 ⟨x, by simp [hwdef], hx, rfl⟩
  have hbx₁ : b₁ ≠ x.name := fun e => h₁ (e ▸ name_mem_names (by simp [hwdef]))
  have hbx₂ : b₂ ≠ x.name := fun e => h₂ (e ▸ name_mem_names (by simp [hwdef]))
  have hsub : arr w ⊆ names w := by rw [names_eq_arr_union_chd]; exact subset_union_left
  have hy' : y.name ∉ arr w :=
    Finset.disjoint_right.1 hw.disjoint_arr_chd (mem_chd.2 ⟨y, by simp [hwdef], hy, rfl⟩)
  have harr : arr (finger b₁ b₂ (pre, x, y, post)) = K ∪ N := by
    rw [arr_finger hw hx hy, ← hwdef]
    ext a
    simp only [hK, hN, mem_insert, mem_union, mem_erase, mem_singleton]
    by_cases ha : a = x.name <;> simp [ha, hxa, or_assoc]
  have hdisj : ∀ T ⊆ N, x.name ∉ T ∧ y.name ∉ T ∧ b₁ ∉ T ∧ b₂ ∉ T := fun T hT =>
    ⟨fun e => (mem_erase.1 (hT e)).1 rfl, fun e => hy' (mem_erase.1 (hT e)).2,
      fun e => h₁ (hsub (mem_erase.1 (hT e)).2), fun e => h₂ (hsub (mem_erase.1 (hT e)).2)⟩
  have hA : θ.coeff w = altSum F N ∅ - altSum F N K := by
    rw [θ.coeff_eq_erase hxa, altSum, altSum, ← Finset.sum_sub_distrib, ← hN]
    refine Finset.sum_congr rfl fun T hT => ?_
    obtain ⟨hxT, hyT, h₁T, h₂T⟩ := hdisj T (mem_powerset.1 hT)
    rw [smul_sub]
    congr 2
    · rw [hF, Finset.empty_union]
      dsimp only
      rw [drop_finger hxT hyT h₁T h₂T]
      have hTchd : Disjoint T (chd w) := Finset.disjoint_left.2 fun a ha ha' =>
        Finset.disjoint_left.1 hw.disjoint_arr_chd (mem_erase.1 (mem_powerset.1 hT ha)).2 ha'
      have hdrop : drop w T = drop pre T ++ x :: y :: drop post T := by
        rw [hwdef, drop_append, drop_cons_of_not_mem _ _ hxT, drop_cons_of_not_mem _ _ hyT]
      refine θ.ext_finger (hw.drop T) (le_trans (card_le_card (by simp [chd_drop])) hn)
        (hR.drop T) ⟨hdrop, hx, hy, by simp [names_drop, hyn], ?_⟩
        (by simp [names_drop, h₁]) (by simp [names_drop, h₂]) hb
      dsimp only
      have e : drop pre T ++ [x] = drop (pre ++ [x]) T := by
        rw [drop_append, drop_cons_of_not_mem _ _ hxT]; rfl
      rw [e]
      have hmem : ∀ p ∈ pre ++ [x], p ∈ w := fun p hp => by
        simp only [List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl <;> simp [*]
      refine fun hpr => hP (pair_of_pair_drop
        (fun p hp q hq => hw.kind_none_iff (hmem p hp) (hmem q hq))
        (Finset.disjoint_left.2 fun a ha ha' => ?_) hpr)
      obtain ⟨p, hp, hk, rfl⟩ := mem_chd.1 ha'
      exact Finset.disjoint_left.1 hTchd ha (mem_chd.2 ⟨p, hmem p hp, hk, rfl⟩)
    · rw [hF]
      dsimp only
      have hyK : y.name ∉ K ∪ T := by
        simp only [hK, mem_union, mem_insert, mem_singleton, hyT, or_false, not_or]
        exact ⟨fun e => hy' (e ▸ hxa), fun e => h₁ (e ▸ name_mem_names (by simp [hwdef])),
          fun e => h₂ (e ▸ name_mem_names (by simp [hwdef]))⟩
      rw [drop_finger_all (by simp [hK]) (by simp [hK]) (by simp [hK]) hyK]
      congr 1
      refine List.filter_congr fun p hp => ?_
      have hp' := name_mem_names hp
      have e₁ : p.name ≠ b₁ := fun e => h₁ (e ▸ hp')
      have e₂ : p.name ≠ b₂ := fun e => h₂ (e ▸ hp')
      simp [hK, e₁, e₂]
  have hsum : ∑ U ∈ K.powerset, θ.coeff (drop (finger b₁ b₂ (pre, x, y, post)) U) =
      altSum F N ∅ := by
    rw [Finset.sum_congr rfl fun U _ => θ.coeff_drop _ U, harr,
      sum_altSum _ _ _ subset_union_left]
    congr 1
    ext a
    simp only [mem_sdiff, mem_union]
    refine ⟨fun h => h.1.resolve_left h.2, fun h => ⟨.inr h, fun hK' => ?_⟩⟩
    obtain ⟨-, -, e₁, e₂⟩ := hdisj {a} (by simpa using h)
    simp only [hK, mem_insert, mem_singleton] at hK' e₁ e₂
    rcases hK' with e | e | e
    · exact (mem_erase.1 h).1 e
    · exact e₁ e.symm
    · exact e₂ e.symm
  have hlast : θ.coeff (drop (finger b₁ b₂ (pre, x, y, post)) K) = altSum F N K := by
    rw [θ.coeff_drop, harr]
    congr 1
    ext a
    simp only [mem_sdiff, mem_union]
    refine ⟨fun h => h.1.resolve_left h.2, fun h => ⟨.inr h, fun hK' => ?_⟩⟩
    obtain ⟨-, -, e₁, e₂⟩ := hdisj {a} (by simpa using h)
    simp only [hK, mem_insert, mem_singleton] at hK' e₁ e₂
    rcases hK' with e | e | e
    · exact (mem_erase.1 h).1 e
    · exact e₁ e.symm
    · exact e₂ e.symm
  rw [hA, ← hsum, ← hlast, eq_comm, eq_sub_iff_add_eq]
  exact Finset.sum_erase_add _ _ (mem_powerset.2 (Finset.Subset.refl K))

/-- **The coefficients vanish on diagrams with more arrows and chords than the order.** -/
theorem coeff_eq_zero (w : List Pt) (hw : IsValid w) (hsize : θ.n < (names w).card) :
    θ.coeff w = 0 := by
  induction w using (InvImage.wf θ.measure smaller_wf).induction with
  | h w ih =>
    rw [hw.card_names] at hsize
    by_cases hn : θ.n < (chd w).card
    · rw [coeff, altSum]
      refine Finset.sum_eq_zero fun T hT => ?_
      rw [mem_powerset] at hT
      rw [θ.ext_of_lt, smul_zero]
      rw [Finset.empty_union, chd_drop, Finset.sdiff_eq_self_iff_disjoint.2]
      · exact hn
      · exact (Disjoint.mono_left hT hw.disjoint_arr_chd).symm
    push Not at hn
    rcases cases_of_le (w := w) with ⟨x, hx⟩ | ⟨hR, pre, x, y, post, hq⟩ | hd
    · rw [θ.coeff_of_firstLeft hw hn hx, ih _ (θ.smaller_flip hx) (hw.flip _),
        ih _ (θ.smaller_toChord hw hn hx) (hw.toChord _), smul_zero, add_zero]
      · rw [names_toChord, hw.card_names]; exact hsize
      · rw [names_flip, hw.card_names]; exact hsize
    · have h₁ := fresh_add_not_mem w 0
      have h₂ := fresh_add_not_mem w 1
      rw [θ.coeff_of_firstPair hw hn hR hq h₁ h₂ (by omega)]
      refine Finset.sum_eq_zero fun U hU => ?_
      rw [mem_erase, mem_powerset] at hU
      refine ih _ (θ.smaller_drop_finger hw hR hq h₁ h₂ (by omega) hU.2) ?_ ?_
      · obtain ⟨e, hxk, hyk, -⟩ := hq
        dsimp only at e hxk hyk
        subst e
        exact (hw.finger hxk hyk h₁ h₂ (by omega)).drop U
      · obtain ⟨e, hxk, hyk, -⟩ := hq
        dsimp only at e hxk hyk
        subst e
        have hv := (hw.finger hxk hyk h₁ h₂ (by omega)).drop U
        obtain ⟨a, haK, haU⟩ : ∃ a ∈ ({x.name, fresh (pre ++ x :: y :: post) + 0,
            fresh (pre ++ x :: y :: post) + 1} : Finset ℕ), a ∉ U := by
          by_contra h
          push Not at h
          exact hU.1 (Finset.Subset.antisymm hU.2 h)
        rw [hv.card_names, chd_drop, chd_finger hxk, arr_drop, arr_finger hw hxk hyk]
        have hc : (chd (pre ++ x :: y :: post) \ U).card = (chd (pre ++ x :: y :: post)).card := by
          congr 1
          rw [Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_left]
          intro c hc hcU
          have hcn : c ∈ names (pre ++ x :: y :: post) := by
            rw [names_eq_arr_union_chd]; exact mem_union_right _ hc
          have := hU.2 hcU
          simp only [mem_insert, mem_singleton] at this
          rcases this with rfl | rfl | rfl
          · exact Finset.disjoint_left.1 hw.disjoint_arr_chd
              (mem_arr.2 ⟨x, by simp, hxk, rfl⟩) hc
          · exact h₁ hcn
          · exact h₂ hcn
        have hrest : insert a ((arr (pre ++ x :: y :: post)).erase x.name) ⊆
            insert (fresh (pre ++ x :: y :: post) + 0)
              (insert (fresh (pre ++ x :: y :: post) + 1) (arr (pre ++ x :: y :: post))) \ U := by
          intro c hcm
          simp only [mem_insert, mem_singleton] at haK
          rcases mem_insert.1 hcm with rfl | hcm
          · refine mem_sdiff.2 ⟨?_, haU⟩
            rcases haK with rfl | rfl | rfl
            · exact mem_insert_of_mem (mem_insert_of_mem (mem_arr.2 ⟨x, by simp, hxk, rfl⟩))
            · simp
            · simp
          · obtain ⟨hcx, hca⟩ := mem_erase.1 hcm
            refine mem_sdiff.2 ⟨by simp [hca], fun hcU => ?_⟩
            have hcn : c ∈ names (pre ++ x :: y :: post) := by
              rw [names_eq_arr_union_chd]; exact mem_union_left _ hca
            have := hU.2 hcU
            simp only [mem_insert, mem_singleton] at this
            rcases this with rfl | rfl | rfl
            · exact hcx rfl
            · exact h₁ hcn
            · exact h₂ hcn
        have hcard := card_le_card hrest
        have hxa : x.name ∈ arr (pre ++ x :: y :: post) := mem_arr.2 ⟨x, by simp, hxk, rfl⟩
        have hane : a ∉ (arr (pre ++ x :: y :: post)).erase x.name := by
          intro h
          have hcn : a ∈ names (pre ++ x :: y :: post) := by
            rw [names_eq_arr_union_chd]; exact mem_union_left _ (mem_erase.1 h).2
          simp only [mem_insert, mem_singleton] at haK
          rcases haK with rfl | rfl | rfl
          · exact (mem_erase.1 h).1 rfl
          · exact h₁ hcn
          · exact h₂ hcn
        rw [card_insert_of_notMem hane, card_erase_of_mem hxa] at hcard
        have := card_pos.2 ⟨x.name, hxa⟩
        omega
    · have hne : (arr w).Nonempty := card_pos.1 (by omega)
      rw [coeff, altSum]
      have hconst : ∀ T ∈ (arr w).powerset, θ.ext (drop w (∅ ∪ T)) = θ.base w := by
        intro T hT
        rw [mem_powerset] at hT
        have hdis : Disjoint T (chd w) := Disjoint.mono_left hT hw.disjoint_arr_chd
        rw [Finset.empty_union, θ.ext_of_descending (le_trans (card_le_card (by simp [chd_drop]))
          hn) ⟨hd.1.drop T, fun h =>
            hd.2 (pair_of_pair_drop (fun _ hp _ hq => hw.kind_none_iff hp hq) hdis h)⟩]
        refine θ.base_congr ⟨Equiv.refl ℕ, ?_⟩
        have : rename (Equiv.refl ℕ) = id := rfl
        rw [this, List.map_id, skel, skel, drop, List.filter_filter]
        refine List.filter_congr fun p hp => ?_
        by_cases hk : p.kind = none
        · simp [hk, Finset.disjoint_right.1 hdis (mem_chd.2 ⟨p, hp, hk, rfl⟩)]
        · simp [Option.isNone_iff_eq_none, hk]
      rw [Finset.sum_congr rfl fun T hT => by rw [hconst T hT], ← Finset.sum_smul,
        Finset.sum_powerset_neg_one_pow_card_of_nonempty hne, zero_smul]

end Theory

end GaussWord
