/-
How two-point moves and handle slides change the words of the curves of a trisection datum.
-/
import Canon.Lemmas.Links2.TrisectionCode.Holonomy
import Canon.Published2.TrisectionCode.Moves

/-!
# Moves on trisection data and the holonomy of curves

A two-point move does not change the word that a curve reads from its crossings with the curves of
another colour, up to conjugation. A handle slide of the curve `i` over the curve `j` changes the
words of the curves of the other colours by an elementary Nielsen transformation, which multiplies
the letter of `j` by that of `i` or its inverse, and it multiplies the word of the curve `i` by a
conjugate of the word of the curve `j` or its inverse.

## Main results

* `Published2.TrisectionCode.IsTwoPointMove.isConj_holonomy`.
* `Published2.TrisectionCode.IsHandleSlide.exists_holonomy`.
-/

open Trisection

namespace Published2.TrisectionCode

attribute [local instance] lawfulBEq_sum

variable {g : ℕ} {D D' : Code g} {G : Type*} [Group G]

/-- If a crossing lies on all curves through another one, these are all its curves. -/
theorem mem_iff_of_forall_mem {x : Crossing D} {y : Crossing D'}
    (h : ∀ c k, x ∈ crossings D c k → y ∈ crossings D' c k) (c : Fin 3) (k : Fin g) :
    y ∈ crossings D' c k ↔ x ∈ crossings D c k := by
  refine ⟨fun hy => ?_, h c k⟩
  by_cases hc : c = missed D x
  · have key : ∀ d, d ≠ missed D x → d ≠ missed D' y := fun d hd => by
      obtain ⟨k', hk', -⟩ := existsUnique_mem_crossings x hd
      exact ne_missed_of_mem (h d k' hk')
    have hy' := ne_missed_of_mem hy
    rw [hc] at hy'
    exact absurd ((by decide : ∀ m m' : Fin 3, (∀ d, d ≠ m → d ≠ m') → m ≠ m' → False)
      _ _ key hy') id
  · obtain ⟨k', hk', -⟩ := existsUnique_mem_crossings x hc
    exact eq_of_mem hy (h c k' hk') ▸ hk'

/-- Crossings on the same curves with the same sign have the same letter. -/
theorem letter_eq {c d : Fin 3} {a : Fin g → G} {x : Crossing D} {y : Crossing D'}
    (h : ∀ k, y ∈ crossings D' c k ↔ x ∈ crossings D c k) (hs : sign D' y = sign D x) :
    letter D' c d a y = letter D c d a x := by
  simp only [letter, h, hs]

/-- Crossings on the same curves with opposite signs have inverse letters. -/
theorem letter_eq_inv {c d : Fin 3} {a : Fin g → G} {x : Crossing D} {y : Crossing D'}
    (h : ∀ k, y ∈ crossings D' c k ↔ x ∈ crossings D c k) (hs : sign D' y = -sign D x) :
    letter D' c d a y = (letter D c d a x)⁻¹ := by
  by_cases hx : ∃ k, x ∈ crossings D c k
  · obtain ⟨k, hx⟩ := hx
    rw [letter_of_mem hx, letter_of_mem ((h k).2 hx), hs, ← zpow_neg]
    congr 1
    split_ifs <;> simp
  · rw [letter_of_notMem fun k hk => hx ⟨k, hk⟩, letter_of_notMem fun k hk => hx ⟨k, (h k).1 hk⟩,
      inv_one]

/-- Equal elements are conjugate. -/
theorem isConj_of_eq {x y : G} (h : x = y) : IsConj x y :=
  h ▸ IsConj.refl x

/-- A product along a list in which every entry is replaced by several ones. -/
theorem prod_map_flatMap {X Y : Type*} {L : List X} {f : X → List Y} {φ : X → G} {ψ : Y → G}
    (h : ∀ x ∈ L, ((f x).map ψ).prod = φ x) : ((L.flatMap f).map ψ).prod = (L.map φ).prod := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [List.flatMap_cons, List.map_append, List.prod_append, h x List.mem_cons_self,
      ih fun y hy => h y (List.mem_cons_of_mem _ hy), List.map_cons, List.prod_cons]

/-- The product of the inverses in the opposite order. -/
theorem prod_map_reverse_inv {X : Type*} (L : List X) (φ : X → G) :
    (L.reverse.map fun x => (φ x)⁻¹).prod = (L.map φ).prod⁻¹ := by
  rw [List.prod_inv_reverse, List.map_map, ← List.map_reverse]
  rfl

/-- Filtered rotated lists are rotated. -/
theorem isRotated_filter {X : Type*} {l l' : List X} (h : l.IsRotated l') (p : X → Bool) :
    (l.filter p).IsRotated (l'.filter p) := by
  obtain ⟨n, rfl⟩ := h
  rw [List.rotate_eq_drop_append_take_mod, List.filter_append]
  conv_lhs => rw [← List.take_append_drop (n % l.length) l, List.filter_append]
  exact List.isRotated_append

/-- Removing a bigon keeps the holonomy of every curve. -/
theorem IsBigonRemoval.isConj_holonomy (h : IsBigonRemoval D D') (c d : Fin 3) (a : Fin g → G)
    (l : Fin g) : IsConj (holonomy D c d a l) (holonomy D' c d a l) := by
  obtain ⟨x, y, e, ⟨hs, hxy⟩, hsign, hlist⟩ := h
  have hmem : ∀ z c k, e z ∈ crossings D c k ↔ z ∈ crossings D' c k := fun z =>
    mem_iff_of_forall_mem fun c k hz =>
      (List.mem_filter.1 ((hlist c k).mem_iff.1 (List.mem_map_of_mem hz))).1
  have hxy' : ∀ c k, y ∈ crossings D c k ↔ x ∈ crossings D c k :=
    mem_iff_of_forall_mem fun c k hx => by
      obtain ⟨t, ht | ht⟩ := hxy c k hx <;> exact ht.mem_iff.2 (by simp)
  have h₁ : holonomy D' c d a l = (((crossings D' d l).map e).map (letter D c d a)).prod := by
    rw [List.map_map]
    exact congrArg List.prod (List.map_congr_left fun z _ =>
      letter_eq (fun k => (hmem z c k).symm) (hsign z))
  refine IsConj.trans ?_ (h₁ ▸ (isConj_prod_of_isRotated ((hlist d l).map _)).symm)
  by_cases hx : x ∈ crossings D d l
  · have hl : letter D c d a y = (letter D c d a x)⁻¹ := letter_eq_inv (hxy' c) hs
    obtain ⟨t, ht⟩ := hxy d l hx
    have hnd := nodup_crossings (D := D) d l
    have ht' : x ∉ t ∧ y ∉ t := by
      rcases ht with ht | ht <;> rw [ht.nodup_iff] at hnd <;> simp at hnd <;> tauto
    have hfilter : t.filter (fun z => decide (z ≠ x ∧ z ≠ y)) = t :=
      List.filter_eq_self.2 fun z hz => decide_eq_true
        ⟨fun e => ht'.1 (e ▸ hz), fun e => ht'.2 (e ▸ hz)⟩
    rcases ht with ht | ht
    all_goals
      have := isRotated_filter ht fun z => decide (z ≠ x ∧ z ≠ y)
      simp only [List.filter_cons, hfilter] at this
      refine (isConj_holonomy_of_isRotated ht).trans ?_
      simpa [hl] using isConj_prod_of_isRotated (this.symm.map (letter D c d a))
  · rw [List.filter_eq_self.2 fun z hz => decide_eq_true
      ⟨fun e => hx (e ▸ hz), fun e => hx ((hxy' d l).1 (e ▸ hz))⟩]
    exact IsConj.refl _

/-- A **two-point move** keeps the holonomy of every curve, up to conjugation. -/
theorem IsTwoPointMove.isConj_holonomy (h : IsTwoPointMove D D') (c d : Fin 3) (a : Fin g → G)
    (l : Fin g) : IsConj (holonomy D c d a l) (holonomy D' c d a l) :=
  h.elim (fun h => h.isConj_holonomy c d a l) fun h => (h.isConj_holonomy c d a l).symm

variable {c : Fin 3} {i j : Fin g}

/-- The crossings after a handle slide, and the curves through them. -/
theorem IsHandleSlide.exists_maps (h : IsHandleSlide D D' c i j) :
    ∃ (δ ε : ℤˣ) (u v : List (Crossing D)) (old new : Crossing D → Crossing D'),
      (crossings D c i).IsRotated u ∧ (crossings D c j).IsRotated v ∧
      (crossings D' c i).IsRotated
        (u.map old ++ (if δ = 1 then v else v.reverse).map new) ∧
      (∀ k, k ≠ i → (crossings D' c k).IsRotated ((crossings D c k).map old)) ∧
      (∀ d, d ≠ c → ∀ k, (crossings D' d k).IsRotated
        ((crossings D d k).flatMap (doubled old new v (if d = c + 1 then ε else -ε)))) ∧
      (∀ x, sign D' (old x) = sign D x) ∧
      (∀ x d k, old x ∈ crossings D' d k ↔ x ∈ crossings D d k) ∧
      ∀ x ∈ v, sign D' (new x) = δ * sign D x ∧ new x ∈ crossings D' c i ∧
        ∀ d, d ≠ c → ∀ k, new x ∈ crossings D' d k ↔ x ∈ crossings D d k := by
  obtain ⟨-, δ, ε, u, v, old, new, hold, hnew, hu, hv, hi, hother, h₁, h₂⟩ := h
  have hlist : ∀ d, d ≠ c → ∀ k, (crossings D' d k).IsRotated
      ((crossings D d k).flatMap (doubled old new v (if d = c + 1 then ε else -ε))) := by
    intro d hd k
    rcases (by decide : ∀ d c : Fin 3, d ≠ c → d = c + 1 ∨ d = c + 2) d c hd with rfl | rfl
    · simpa using h₁ k
    · simpa using h₂ k
  refine ⟨δ, ε, u, v, old, new, hu, hv, hi, hother, hlist, hold, fun x =>
    mem_iff_of_forall_mem fun d k hx => ?_, fun x hx => ?_⟩
  · by_cases hd : d = c
    · subst hd
      by_cases hk : k = i
      · subst hk
        exact hi.mem_iff.2 (List.mem_append_left _ (List.mem_map_of_mem (hu.mem_iff.1 hx)))
      · exact (hother k hk).mem_iff.2 (List.mem_map_of_mem hx)
    · refine (hlist d hd k).mem_iff.2 (List.mem_flatMap.2 ⟨x, hx, ?_⟩)
      unfold doubled
      split_ifs <;> simp
  · have hi' : new x ∈ crossings D' c i :=
      hi.mem_iff.2 (List.mem_append_right _ (List.mem_map_of_mem (by split_ifs <;> simpa)))
    have hd' : ∀ d, d ≠ c → ∀ k, x ∈ crossings D d k → new x ∈ crossings D' d k :=
      fun d hd k hxk => by
        refine (hlist d hd k).mem_iff.2 (List.mem_flatMap.2 ⟨x, hxk, ?_⟩)
        unfold doubled
        split_ifs <;> simp
    refine ⟨hnew x hx, hi', fun d hd k => ⟨fun h => ?_, hd' d hd k⟩⟩
    by_cases hdx : d = missed D x
    · obtain ⟨e, he⟩ := (by decide : ∀ c d : Fin 3, ∃ e, e ≠ c ∧ e ≠ d) c d
      obtain ⟨k', hk', -⟩ := existsUnique_mem_crossings x (hdx ▸ he.2)
      exact ((by decide : ∀ c d e m : Fin 3, d ≠ c → e ≠ c → e ≠ d →
        c ≠ m → d ≠ m → e ≠ m → False) c d e _ hd he.1 he.2 (ne_missed_of_mem hi')
          (ne_missed_of_mem h) (ne_missed_of_mem (hd' e he.1 k' hk'))).elim
    · obtain ⟨k', hk', -⟩ := existsUnique_mem_crossings x hdx
      exact eq_of_mem h (hd' d hd k' hk') ▸ hk'

/-- A **handle slide** of the curve `i` over the curve `j` changes the words of the curves of the
other colours by an elementary Nielsen transformation, and multiplies the word of the curve `i` by
a conjugate of the word of the curve `j` or of its inverse. -/
theorem IsHandleSlide.exists_holonomy (h : IsHandleSlide D D' c i j) : ∃ δ ε : ℤˣ,
    ∀ (G : Type*) [Group G] (a : Fin g → G) (d : Fin 3), d ≠ c →
      (∀ l, IsConj (holonomy D' c d a l) (holonomy D c d (Function.update a j
        (if ε = 1 then a j * a i ^ (δ : ℤ) else a i ^ (δ : ℤ) * a j)) l)) ∧
      (∃ p q, IsConj p (holonomy D d c a i) ∧ IsConj q (holonomy D d c a j) ∧
        IsConj (holonomy D' d c a i) (p * q ^ (δ : ℤ))) ∧
      ∀ k, k ≠ i → IsConj (holonomy D' d c a k) (holonomy D d c a k) := by
  obtain ⟨δ, ε, u, v, old, new, hu, hv, hi, hother, hlist, hold, hmem, hnew⟩ := h.exists_maps
  refine ⟨δ, ε, fun G _ a d hd => ?_⟩
  have hletter_old : ∀ e e' x, letter D' e e' a (old x) = letter D e e' a x := fun e e' x =>
    letter_eq (hmem x e) (hold x)
  refine ⟨fun l => ?_, ⟨(u.map (letter D d c a)).prod, (v.map (letter D d c a)).prod,
    (isConj_holonomy_of_isRotated hu).symm, (isConj_holonomy_of_isRotated hv).symm, ?_⟩,
    fun k hk => ?_⟩
  · refine (isConj_holonomy_of_isRotated (hlist d hd l)).trans (isConj_of_eq ?_)
    refine prod_map_flatMap fun x _ => ?_
    by_cases hx : x ∈ v
    · have hxj := hv.mem_iff.2 hx
      have hlo := hletter_old c d x
      have hln := letter_of_mem (c := c) (d := d) (a := a) (hnew x hx).2.1
      rw [letter_of_mem hxj] at hlo ⊢
      rw [(hnew x hx).1] at hln
      rw [Function.update_self]
      simp only [doubled, if_pos hx]
      by_cases hdc : d = c + 1 <;> simp only [hdc, if_true, if_false] at hlo hln ⊢ <;>
        rcases Int.units_eq_one_or (sign D x) with hs | hs <;>
        rcases Int.units_eq_one_or ε with rfl | rfl <;>
        rcases Int.units_eq_one_or δ with rfl | rfl <;>
        simp [hs, hlo, hln]
    · simp only [doubled, if_neg hx, List.map_singleton, List.prod_singleton, hletter_old]
      by_cases hk : ∃ k, x ∈ crossings D c k
      · obtain ⟨k, hk⟩ := hk
        rw [letter_of_mem hk, letter_of_mem hk, Function.update_of_ne]
        rintro rfl
        exact hx (hv.mem_iff.1 hk)
      · rw [letter_of_notMem fun k h => hk ⟨k, h⟩, letter_of_notMem fun k h => hk ⟨k, h⟩]
  · refine (isConj_holonomy_of_isRotated hi).trans (isConj_of_eq ?_)
    rw [List.map_append, List.prod_append, List.map_map, List.map_map]
    refine congrArg₂ (· * ·) (congrArg List.prod (List.map_congr_left fun x _ =>
      hletter_old d c x)) ?_
    rcases Int.units_eq_one_or δ with rfl | rfl
    · simp only [if_true, Units.val_one, zpow_one]
      exact congrArg List.prod (List.map_congr_left fun x hx =>
        letter_eq ((hnew x hx).2.2 d hd) ((hnew x hx).1.trans (one_mul _)))
    · rw [if_neg (by decide), Units.val_neg, Units.val_one, zpow_neg_one,
        ← prod_map_reverse_inv]
      exact congrArg List.prod (List.map_congr_left fun x hx =>
        letter_eq_inv ((hnew x (List.mem_reverse.1 hx)).2.2 d hd)
          ((hnew x (List.mem_reverse.1 hx)).1.trans (neg_one_mul _)))
  · refine (isConj_holonomy_of_isRotated (hother k hk)).trans (isConj_of_eq ?_)
    rw [List.map_map]
    exact congrArg List.prod (List.map_congr_left fun x _ => hletter_old d c x)

/-- The number of crossings grows in a handle slide by the number of crossings on the curve `j`. -/
theorem IsHandleSlide.card_crossing (h : IsHandleSlide D D' c i j) :
    Fintype.card (Crossing D') = Fintype.card (Crossing D) + (crossings D c j).length := by
  have hij := h.1
  obtain ⟨δ, ε, u, v, old, new, hu, hv, hi, hother, hlist, hold, hmem, hnew⟩ := h.exists_maps
  have hcolour : ∀ m : Fin 3, ∃ d, d ≠ c ∧ d ≠ m := fun m =>
    (by decide : ∀ c m : Fin 3, ∃ d, d ≠ c ∧ d ≠ m) c m
  have hsame : ∀ {d k x y z}, d ≠ c → x ∈ crossings D d k → y ∈ crossings D d k →
      z ∈ doubled old new v (if d = c + 1 then ε else -ε) x →
      z ∈ doubled old new v (if d = c + 1 then ε else -ε) y → x = y := by
    intro d k x y z hd hx hy hzx hzy
    have hnd := nodup_crossings (D := D') d k
    rw [(hlist d hd k).nodup_iff, List.nodup_flatMap] at hnd
    have : Std.Symm (Function.onFun List.Disjoint
      (doubled old new v (if d = c + 1 then ε else -ε))) := ⟨fun _ _ h => h.symm⟩
    by_contra hxy
    exact hnd.2.forall hx hy hxy hzx hzy
  have hold' : ∀ x ε', old x ∈ doubled old new v ε' x := fun x ε' => by
    unfold doubled; split_ifs <;> simp
  have hnew' : ∀ x ∈ v, ∀ ε', new x ∈ doubled old new v ε' x := fun x hx ε' => by
    rw [doubled, if_pos hx]; split_ifs <;> simp
  have hne : ∀ x, ∀ y ∈ v, old x ≠ new y := fun x y hy hxy => by
    obtain ⟨d, hd, hdx⟩ := hcolour (missed D x)
    obtain ⟨k, hk, -⟩ := existsUnique_mem_crossings x hdx
    obtain rfl := hsame hd hk (((hnew y hy).2.2 d hd k).1 (hxy ▸ (hmem x d k).2 hk)) (hold' x _)
      (hxy ▸ hnew' y hy _)
    exact hij (eq_of_mem ((hmem x c i).1 (hxy ▸ (hnew x hy).2.1)) (hv.mem_iff.2 hy))
  have hf : Function.Bijective
      (Sum.elim old fun x => new x.1 : Crossing D ⊕ {x // x ∈ v} → Crossing D') := by
    refine ⟨Function.Injective.sumElim (fun x y hxy => ?_) (fun x y hxy => Subtype.ext ?_)
      fun x y => hne x y.1 y.2, fun z => ?_⟩
    · obtain ⟨d, hd, hdx⟩ := hcolour (missed D x)
      obtain ⟨k, hk, -⟩ := existsUnique_mem_crossings x hdx
      exact hsame hd hk ((hmem y d k).1 (hxy ▸ (hmem x d k).2 hk)) (hold' x _) (hxy ▸ hold' y _)
    · obtain ⟨d, hd, hdx⟩ := hcolour (missed D x.1)
      obtain ⟨k, hk, -⟩ := existsUnique_mem_crossings x.1 hdx
      have hxy : new x.1 = new y.1 := hxy
      exact hsame hd hk (((hnew y.1 y.2).2.2 d hd k).1 (hxy ▸ ((hnew x.1 x.2).2.2 d hd k).2 hk))
        (hnew' x.1 x.2 _) (hxy ▸ hnew' y.1 y.2 _)
    · obtain ⟨d, hd, hdz⟩ := hcolour (missed D' z)
      obtain ⟨k, hk, -⟩ := existsUnique_mem_crossings z hdz
      obtain ⟨x, -, hx⟩ := List.mem_flatMap.1 ((hlist d hd k).mem_iff.1 hk)
      have hx : z = old x ∨ x ∈ v ∧ z = new x := by
        unfold doubled at hx
        split_ifs at hx <;> simp at hx <;> tauto
      exact hx.elim (fun h => ⟨.inl x, h.symm⟩) fun h => ⟨.inr ⟨x, h.1⟩, h.2.symm⟩
  rw [← Fintype.card_of_bijective hf, Fintype.card_sum, hv.perm.length_eq,
    ← List.toFinset_card_of_nodup (hv.nodup_iff.1 (nodup_crossings c j)),
    Fintype.card_of_subtype v.toFinset fun x => List.mem_toFinset]

/-- The number of crossings falls by two when a bigon is removed. -/
theorem IsBigonRemoval.card_crossing (h : IsBigonRemoval D D') :
    Fintype.card (Crossing D) = Fintype.card (Crossing D') + 2 := by
  obtain ⟨x, y, e, ⟨hs, -⟩, -, hlist⟩ := h
  have hxy : x ≠ y := fun h => by
    rw [h] at hs
    exact absurd hs (by rcases Int.units_eq_one_or (sign D y) with h | h <;> rw [h] <;> decide)
  have hcurve : ∀ {D : Code g} (z : Crossing D), ∃ c k, z ∈ crossings D c k := fun z => by
    obtain ⟨c, hc⟩ := (by decide : ∀ m : Fin 3, ∃ c, c ≠ m) (missed _ z)
    exact ⟨c, (existsUnique_mem_crossings z hc).exists⟩
  have hmem : ∀ z c k, e z ∈ crossings D c k ↔ z ∈ crossings D' c k := fun z =>
    mem_iff_of_forall_mem fun c k hz =>
      (List.mem_filter.1 ((hlist c k).mem_iff.1 (List.mem_map_of_mem hz))).1
  have hinj : Function.Injective e := fun z z' h => by
    obtain ⟨c, k, hz⟩ := hcurve z
    exact List.inj_on_of_nodup_map ((hlist c k).nodup_iff.2 ((nodup_crossings c k).filter _)) hz
      ((hmem z' c k).1 (h ▸ (hmem z c k).2 hz)) h
  have hrange : Finset.univ.map ⟨e, hinj⟩ = (Finset.univ.erase x).erase y := by
    ext w
    obtain ⟨c, k, hw⟩ := hcurve w
    have h₁ : w ∈ (crossings D' c k).map e ↔ w ≠ x ∧ w ≠ y := by
      rw [(hlist c k).mem_iff, List.mem_filter]
      simp [hw]
    have h₂ : (∃ z, e z = w) ↔ w ∈ (crossings D' c k).map e :=
      ⟨fun ⟨z, hz⟩ => List.mem_map.2 ⟨z, (hmem z c k).1 (hz ▸ hw), hz⟩,
        fun h => (List.mem_map.1 h).imp fun _ h => h.2⟩
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, h₂, h₁,
      Finset.mem_erase, and_true]
    exact and_comm
  have hcard := congrArg Finset.card hrange
  rw [Finset.card_map, Finset.card_erase_of_mem (by simp [hxy.symm]),
    Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Finset.card_univ] at hcard
  have : 2 ≤ Fintype.card (Crossing D) := by
    rw [← Finset.card_pair hxy]
    exact Finset.card_le_univ _
  omega

end Published2.TrisectionCode
