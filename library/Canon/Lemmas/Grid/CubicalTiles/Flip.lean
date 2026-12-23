/-
Lemmas only: a square of a layer moved into the first layer across an edge of the curve.
-/
import Canon.Lemmas.Grid.CubicalTiles.LayeredSquares
import Mathlib.GroupTheory.Perm.Support

/-!
# Flips

Let an edge `u → u'` of a lattice curve lie on a square of a higher layer, oriented along it, and
let the other two vertices `p`, `q` of the square be off the curve.  The curve may then run
`u → p → q → u'` and the square join the first layer with the opposite sign: this is a curve with
two vertices more, and the squares are again layers over it with one square more in the first
(`Grid.Cubical.IsLayers.flip`).  So the difference between the squares of the first layer and half
the number of vertices is kept while two vertices of a sheet come onto the curve.
-/

namespace Grid.Cubical

variable {S : Finset Vertex} {next : Equiv.Perm Vertex} {u p q : Vertex}

open Classical in
/-- The successor that runs from `u` through `p` and `q` back to the curve, and fixes the other
vertices off the curve. -/
noncomputable def flipNext (S : Finset Vertex) (next : Equiv.Perm Vertex)
    (h : ∀ v, next v ∈ S ↔ v ∈ S) (u p q : Vertex) : Equiv.Perm Vertex :=
  Equiv.Perm.ofSubtype (next.subtypePerm (p := fun v => v ∈ S) h) * Equiv.swap u q *
    Equiv.swap u p

variable (h : ∀ v, next v ∈ S ↔ v ∈ S)

section

variable (hu : u ∈ S) (hp : p ∉ S) (hq : q ∉ S) (hpq : p ≠ q)
include hu hp hq hpq

open Classical in
/-- The values of the successor of a flip. -/
theorem flipNext_values :
    flipNext S next h u p q u = p ∧ flipNext S next h u p q p = q ∧
      flipNext S next h u p q q = next u ∧
        ∀ v ∈ S, v ≠ u → flipNext S next h u p q v = next v := by
  have hup : u ≠ p := fun e => hp (e ▸ hu)
  have huq : u ≠ q := fun e => hq (e ▸ hu)
  refine ⟨?_, ?_, ?_, fun v hv hvu => ?_⟩
  · simp [flipNext, Equiv.swap_apply_of_ne_of_ne hup.symm hpq,
      Equiv.Perm.ofSubtype_apply_of_not_mem (next.subtypePerm (p := fun v => v ∈ S) h) hp]
  · simp [flipNext, Equiv.Perm.ofSubtype_apply_of_not_mem
      (next.subtypePerm (p := fun v => v ∈ S) h) hq]
  · simp [flipNext, Equiv.swap_apply_of_ne_of_ne huq.symm hpq.symm,
      Equiv.Perm.ofSubtype_apply_of_mem (next.subtypePerm (p := fun v => v ∈ S) h) hu]
  · have hvp : v ≠ p := fun e => hp (e ▸ hv)
    have hvq : v ≠ q := fun e => hq (e ▸ hv)
    simp [flipNext, Equiv.swap_apply_of_ne_of_ne hvu hvp, Equiv.swap_apply_of_ne_of_ne hvu hvq,
      Equiv.Perm.ofSubtype_apply_of_mem (next.subtypePerm (p := fun v => v ∈ S) h) hv]

/-- The curve of a flip. -/
theorem IsCurve.flip (hcv : IsCurve S next) (hup : Adjacent u p) (hadj : Adjacent p q)
    (hqu : Adjacent q (next u)) :
    IsCurve (insert p (insert q S)) (flipNext S next h u p q) := by
  obtain ⟨e₁, e₂, e₃, e₄⟩ := flipNext_values h hu hp hq hpq
  set N := flipNext S next h u p q with hN
  have hmem : ∀ v ∈ insert p (insert q S), N v ∈ insert p (insert q S) := by
    intro v hv
    simp only [Finset.mem_insert] at hv ⊢
    rcases hv with rfl | rfl | hv
    · exact Or.inr (Or.inl e₂)
    · exact Or.inr (Or.inr (e₃ ▸ (hcv.mem u).1 hu))
    · rcases eq_or_ne v u with rfl | hvu
      · exact Or.inl e₁
      · exact Or.inr (Or.inr (e₄ v hv hvu ▸ (hcv.mem v).1 hv))
  have himage : (insert p (insert q S)).image N = insert p (insert q S) :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 hmem)
      (Finset.card_image_of_injective _ N.injective).ge
  refine ⟨fun v => ⟨hmem v, fun hv => ?_⟩, fun v hv => ?_, fun v hv => ?_⟩
  · rw [← himage] at hv
    obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 hv
    rwa [← N.injective hwv]
  · simp only [Finset.mem_insert] at hv
    rcases hv with rfl | rfl | hv
    · rwa [e₂]
    · rwa [e₃]
    · rcases eq_or_ne v u with rfl | hvu
      · rwa [e₁]
      · rw [e₄ v hv hvu]
        exact hcv.adjacent v hv
  · simp only [Finset.mem_insert] at hv
    have hu' : next u ∈ S := (hcv.mem u).1 hu
    rcases hv with rfl | rfl | hv
    · rw [e₂, e₃]
      exact fun e => hp (e ▸ hu')
    · rw [e₃]
      rcases eq_or_ne (next u) u with he | he
      · exact absurd (by rw [he, he]) (hcv.not_back u hu)
      · rw [e₄ _ hu' he]
        exact fun e => hq (e ▸ (hcv.mem _).1 hu')
    · rcases eq_or_ne v u with rfl | hvu
      · rw [e₁, e₂]
        exact fun e => hq (e ▸ hu)
      · rw [e₄ v hv hvu]
        rcases eq_or_ne (next v) u with he | he
        · rw [he, e₁]
          exact fun e => hp (e ▸ hv)
        · rw [e₄ _ ((hcv.mem v).1 hv) he]
          exact hcv.not_back v hv

/-- The chain of the curve of a flip. -/
theorem curveChain_flip (x y : Vertex) :
    curveChain (insert p (insert q S)) (flipNext S next h u p q) x y =
      curveChain S next x y - (edgeChain u (next u) x y + edgeChain (next u) q x y +
        edgeChain q p x y + edgeChain p u x y) := by
  obtain ⟨e₁, e₂, e₃, e₄⟩ := flipNext_values h hu hp hq hpq
  have key : ∀ x y : Vertex,
      ((if x ∈ insert p (insert q S) ∧ flipNext S next h u p q x = y then 1 else 0) : ℤ) =
        (if x ∈ S ∧ next x = y then 1 else 0) - (if x = u ∧ y = next u then 1 else 0) +
          (if x = u ∧ y = p then 1 else 0) + (if x = p ∧ y = q then 1 else 0) +
            (if x = q ∧ y = next u then 1 else 0) := by
    intro x y
    have hup : u ≠ p := fun e => hp (e ▸ hu)
    have huq : u ≠ q := fun e => hq (e ▸ hu)
    rcases eq_or_ne x u with rfl | hxu
    · simp [hu, e₁, hup, huq, eq_comm]
    rcases eq_or_ne x p with rfl | hxp
    · simp [hp, e₂, hpq, hxu, eq_comm]
    rcases eq_or_ne x q with rfl | hxq
    · simp [hq, e₃, hpq.symm, hxu, eq_comm]
    by_cases hx : x ∈ S
    · simp [hx, e₄ x hx hxu, hxu, hxp, hxq]
    · simp [hx, hxu, hxp, hxq]
  simp only [curveChain, edgeChain, key, and_comm]
  ring

/-- The new edges are edges of the new curve. -/
theorem curveChain_flip_ne_zero (hu' : next u ≠ u) {x y : Vertex}
    (hxy : (x = u ∧ y = p) ∨ (x = p ∧ y = q) ∨ (x = q ∧ y = next u)) :
    curveChain (insert p (insert q S)) (flipNext S next h u p q) x y ≠ 0 ∧
      curveChain (insert p (insert q S)) (flipNext S next h u p q) y x ≠ 0 := by
  obtain ⟨e₁, e₂, e₃, e₄⟩ := flipNext_values h hu hp hq hpq
  have hu'' : next u ∈ S := (h u).2 hu
  have hup : u ≠ p := fun e => hp (e ▸ hu)
  have huq : u ≠ q := fun e => hq (e ▸ hu)
  have hne : p ≠ next u := fun e => hp (e ▸ hu'')
  have hnq : q ≠ next u := fun e => hq (e ▸ hu'')
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [curveChain, hu, e₁, e₂, huq.symm]
  · simp [curveChain, e₂, e₃, hne.symm]
  · have hback : flipNext S next h u p x (next u) ≠ x := by
      rw [e₄ _ hu'' hu']
      exact fun e => hq (e ▸ (h _).2 hu'')
    simp [curveChain, e₃, hback]

end

omit h in
/-- Two vertices more. -/
theorem card_insert_insert (hp : p ∉ S) (hq : q ∉ S) (hpq : p ≠ q) :
    (insert p (insert q S)).card = S.card + 2 := by
  rw [Finset.card_insert_of_notMem (by simp [hpq, hp]), Finset.card_insert_of_notMem hq]

variable {ι : Type*} [Fintype ι] {sq : ι → Square} {τ : ι → ℤˣ} {a : ι → ℤ} {lev : ι → ℕ}

open Classical in
/-- **A flip keeps layers.**  The square `t₀` of a higher level runs along the edge from `u` to
its successor and has its other vertices `p`, `q` off the curve; with the opposite sign it joins
the first level, and with a suitable weight the squares are layers over the flipped curve, with
one square more in the first level. -/
theorem IsLayers.flip (hl : IsLayers S next sq τ a lev) (hcv : IsCurve S next) (t₀ : ι)
    (h₀ : lev t₀ ≠ 0) (hu : u ∈ S) (hp : p ∉ S) (hq : q ∉ S) (hpq : p ≠ q)
    (hcircle : ∀ x y, (τ t₀ : ℤ) * (sq t₀).boundary x y =
      edgeChain u (next u) x y + edgeChain (next u) q x y + edgeChain q p x y +
        edgeChain p u x y) :
    (∃ w : ℤ, IsLayers (insert p (insert q S))
      (flipNext S next (fun v => (hcv.mem v).symm) u p q) sq (Function.update τ t₀ (-τ t₀))
      (Function.update a t₀ w) (Function.update lev t₀ 0)) ∧
    (Finset.univ.filter fun t => Function.update lev t₀ 0 t = 0).card =
      (Finset.univ.filter fun t => lev t = 0).card + 1 := by
  set lev' := Function.update lev t₀ 0 with hlev'
  set τ' := Function.update τ t₀ (-τ t₀) with hτ'
  have h : ∀ v, next v ∈ S ↔ v ∈ S := fun v => (hcv.mem v).symm
  have hu' : next u ≠ u := fun e => hcv.not_back u hu (by rw [e, e])
  have hu'' : next u ∈ S := (hcv.mem u).1 hu
  have hf : ∀ t, lev' t = 0 ↔ t = t₀ ∨ lev t = 0 := fun t => by
    rcases eq_or_ne t t₀ with rfl | ht
    · simp [hlev']
    · simp [hlev', ht]
  have hfilter : (Finset.univ.filter fun t => lev' t = 0) =
      insert t₀ (Finset.univ.filter fun t => lev t = 0) := by
    ext t
    simp [hf]
  have hnotmem : t₀ ∉ Finset.univ.filter fun t => lev t = 0 := by simp [h₀]
  have hsum : ∀ (b : ι → ℤ) x y, ∑ t ∈ Finset.univ.filter (fun t => lev' t = 0),
      b t * (sq t).boundary x y = b t₀ * (sq t₀).boundary x y +
        ∑ t ∈ Finset.univ.filter (fun t => lev t = 0), b t * (sq t).boundary x y := fun b x y => by
    rw [hfilter, Finset.sum_insert hnotmem]
  have hupd : ∀ {β : Type} (b : ι → β) (w : β) t, t ≠ t₀ → Function.update b t₀ w t = b t :=
    fun b w t ht => Function.update_of_ne ht _ _
  have hne : ∀ t ∈ Finset.univ.filter (fun t => lev t = 0), t ≠ t₀ := fun t ht e =>
    hnotmem (e ▸ ht)
  have hbd : ∀ x y, ∑ t ∈ Finset.univ.filter (fun t => lev' t = 0),
      (τ' t : ℤ) * (sq t).boundary x y =
        curveChain (insert p (insert q S)) (flipNext S next h u p q) x y := fun x y => by
    rw [hsum (fun t => (τ' t : ℤ)), Finset.sum_congr rfl (fun t ht => by
      rw [hτ', hupd τ _ t (hne t ht)]), hl.boundary, curveChain_flip h hu hp hq hpq, ← hcircle]
    simp only [hτ', Function.update_self, Units.val_neg, neg_mul]
    ring
  -- off the new curve the square has its old edge at most, and off it the old curve is the new one
  have hold : ∀ x y, curveChain (insert p (insert q S)) (flipNext S next h u p q) x y = 0 →
      (sq t₀).boundary x y ≠ 0 → (x = u ∧ y = next u) ∨ (x = next u ∧ y = u) := by
    intro x y hc hb
    have hb' : edgeChain u (next u) x y + edgeChain (next u) q x y + edgeChain q p x y +
        edgeChain p u x y ≠ 0 := hcircle x y ▸ mul_ne_zero (Units.ne_zero _) hb
    by_contra hxy
    rw [not_or] at hxy
    have k := fun x y hxy => curveChain_flip_ne_zero h hu hp hq hpq hu' (x := x) (y := y) hxy
    have h1 : ¬(x = u ∧ y = p) := fun e => (k x y (Or.inl e)).1 hc
    have h2 : ¬(x = p ∧ y = q) := fun e => (k x y (Or.inr (Or.inl e))).1 hc
    have h3 : ¬(x = q ∧ y = next u) := fun e => (k x y (Or.inr (Or.inr e))).1 hc
    have h4 : ¬(x = p ∧ y = u) := fun e => (k y x (Or.inl ⟨e.2, e.1⟩)).2 hc
    have h5 : ¬(x = q ∧ y = p) := fun e => (k y x (Or.inr (Or.inl ⟨e.2, e.1⟩))).2 hc
    have h6 : ¬(x = next u ∧ y = q) := fun e => (k y x (Or.inr (Or.inr ⟨e.2, e.1⟩))).2 hc
    simp [edgeChain, hxy.1, hxy.2, h1, h2, h3, h4, h5, h6] at hb'
  have hsame : ∀ x y, curveChain (insert p (insert q S)) (flipNext S next h u p q) x y = 0 →
      (sq t₀).boundary x y = 0 → curveChain S next x y = 0 := fun x y hc hb => by
    rw [curveChain_flip h hu hp hq hpq, ← hcircle, hb, mul_zero, sub_zero] at hc
    exact hc
  -- a higher level sees the same sums
  have hhigh : ∀ j, j ≠ 0 → ∀ x y,
      curveChain (insert p (insert q S)) (flipNext S next h u p q) x y = 0 →
        (∀ t, lev' t < j → (sq t).boundary x y = 0) →
          curveChain S next x y = 0 ∧ (∀ t, lev t < j → (sq t).boundary x y = 0) ∧
            ∀ b b' : ι → ℤ, (∀ t, t ≠ t₀ → b' t = b t) →
              ∑ t ∈ Finset.univ.filter (fun t => lev' t = j), b' t * (sq t).boundary x y =
                ∑ t ∈ Finset.univ.filter (fun t => lev t = j), b t * (sq t).boundary x y := by
    intro j hj x y hc hlow
    have hb : (sq t₀).boundary x y = 0 :=
      hlow t₀ (by rw [hlev', Function.update_self]; exact Nat.pos_of_ne_zero hj)
    refine ⟨hsame x y hc hb, fun t ht => ?_, fun b b' hbb => ?_⟩
    · rcases eq_or_ne t t₀ with rfl | htt
      · exact hb
      · exact hlow t (by rwa [hlev', hupd lev _ t htt])
    · rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun t _ => ?_
      rcases eq_or_ne t t₀ with rfl | htt
      · simp [hb]
      · rw [hlev', hupd lev _ t htt, hbb t htt]
  -- the weight of the flipped square
  set e : Vertex × Vertex := if u.level % 2 = 0 then (u, next u) else (next u, u) with he
  set rest := ∑ t ∈ Finset.univ.filter (fun t => lev t = 0), a t * (sq t).boundary e.1 e.2 with hr
  have hbe : (sq t₀).boundary e.1 e.2 * (sq t₀).boundary e.1 e.2 = 1 := by
    have hp' : next u ≠ p := fun e => hp (e ▸ hu'')
    have hq' : next u ≠ q := fun e => hq (e ▸ hu'')
    have hup : u ≠ p := fun e => hp (e ▸ hu)
    have huq : u ≠ q := fun e => hq (e ▸ hu)
    have := hcircle e.1 e.2
    rcases Int.units_eq_one_or (τ t₀) with ht | ht <;> rw [ht] at this <;>
      rw [he] at this ⊢ <;> split_ifs at this ⊢ <;>
      simp [edgeChain, hu', hu'.symm, hp', hq', hup, huq,
        neg_eq_iff_eq_neg] at this <;>
      simp [this]
  refine ⟨⟨(sq t₀).boundary e.1 e.2 * (|rest| + 1), hbd, fun j x y hc hlow => ?_,
    fun j x y hx hc hlow hex => ?_⟩, ?_⟩
  · rcases eq_or_ne j 0 with rfl | hj
    · rw [hbd, hc]
    · obtain ⟨hc', hlow', hs⟩ := hhigh j hj x y hc hlow
      rw [hs (fun t => (τ t : ℤ)) _ fun t ht => by rw [hτ', hupd τ _ t ht]]
      exact hl.balanced j x y hc' hlow'
  · rcases eq_or_ne j 0 with rfl | hj
    · rw [hsum, Function.update_self, Finset.sum_congr rfl fun t ht => by
        rw [hupd a _ t (hne t ht)]]
      by_cases hb : (sq t₀).boundary x y = 0
      · obtain ⟨t, ht, htb⟩ := hex
        have htt : t ≠ t₀ := fun e => htb (e ▸ hb)
        rw [hb, mul_zero, zero_add]
        exact hl.weights 0 x y hx (hsame x y hc hb) (fun t ht => absurd ht (Nat.not_lt_zero _))
          ⟨t, ((hf t).1 ht).resolve_left htt, htb⟩
      · have hxy : e = (x, y) := by
          have hlev := (hcv.adjacent u hu).level_emod
          rcases hold x y hc hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [he, if_pos hx]
          · rw [he, if_neg (by omega)]
        have hxy₁ : x = e.1 := by rw [hxy]
        have hxy₂ : y = e.2 := by rw [hxy]
        rw [hxy₁, hxy₂]
        have hrest := neg_abs_le rest
        linear_combination (exp := 1) hrest - (|rest| + 1) * hbe
    · obtain ⟨hc', hlow', hs⟩ := hhigh j hj x y hc hlow
      rw [hs a _ fun t ht => hupd a _ t ht]
      obtain ⟨t, ht, htb⟩ := hex
      have htt : t ≠ t₀ := fun e => hj (by rw [← ht, e, hlev', Function.update_self])
      exact hl.weights j x y hx hc' hlow' ⟨t, by rwa [hlev', hupd lev _ t htt] at ht, htb⟩
  · rw [hfilter, Finset.card_insert_of_notMem hnotmem]

end Grid.Cubical
