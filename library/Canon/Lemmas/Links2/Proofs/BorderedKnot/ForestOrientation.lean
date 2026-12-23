/-
Orientations of a finite forest in which every vertex receives one.
-/
import Canon.Lemmas.BorderedKnot.Regions.Graph

/-!
# Orientations of a forest

Let the edges of a finite forest be given to their ends, and let every vertex `v` hold `N v` further
items.  This can be done so that every vertex gets exactly one edge or item if and only if every
component of the forest holds exactly one item.

## Main results

* `Published2.Links.UpperKauffman.card_part_eq`: a component has one vertex more than edges.
* `Published2.Links.UpperKauffman.exists_orientation_iff`: the orientations.
-/

namespace Published2.Links.UpperKauffman

open BorderedKnot.Regions Module Finset

variable {E V C : Type*} [Fintype E] [Fintype V] [DecidableEq V] {tail head : E → V} {ψ : V → C}
  [DecidableEq C]

/-- A component of a finite forest has one vertex more than edges. -/
theorem card_part_eq (hψ : ∀ e, ψ (tail e) = ψ (head e))
    (hloc : ∀ g ∈ LinearMap.ker (coboundary tail head), ∀ v v', ψ v = ψ v' → g v = g v')
    (hac : ∀ y, divergence tail head y = 0 → y = 0) (v₀ : V) :
    Fintype.card {v // ψ v = ψ v₀} = Fintype.card {e // ψ (head e) = ψ v₀} + 1 := by
  refine le_antisymm (card_part_le hψ hloc _) ?_
  let t : {e // ψ (head e) = ψ v₀} → {v // ψ v = ψ v₀} := fun e => ⟨tail e, (hψ e).trans e.2⟩
  let h : {e // ψ (head e) = ψ v₀} → {v // ψ v = ψ v₀} := fun e => ⟨head e, e.2⟩
  have key := finrank_ker_divergence t h
  have h₁ : LinearMap.ker (divergence t h) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun y hy => ?_
    let y' : E → ℚ := fun e => if he : ψ (head e) = ψ v₀ then y ⟨e, he⟩ else 0
    have hy' : ∀ e : {e // ψ (head e) = ψ v₀}, y' e = y e := fun e => dif_pos e.2
    have hsum : ∀ (f : E → V) (f' : {e // ψ (head e) = ψ v₀} → {v // ψ v = ψ v₀}),
        (∀ e, (f' e : V) = f e) → ∀ v : {v // ψ v = ψ v₀},
        ∑ e, (if f e = v then y' e else 0) = ∑ e, if f' e = v then y e else 0 := by
      intro f f' hf v
      refine (Fintype.sum_of_injective (Subtype.val) Subtype.val_injective _ _
        (fun e he => ?_) fun e => ?_).symm
      · rw [show y' e = 0 from dif_neg fun h' => he ⟨⟨e, h'⟩, rfl⟩, ite_self]
      · rw [hy', ← hf]
        simp only [Subtype.ext_iff]
    have h0 : y' = 0 := by
      refine hac y' (funext fun v => ?_)
      rw [divergence_apply, Pi.zero_apply]
      by_cases hv : ψ v = ψ v₀
      · have := congrFun hy ⟨v, hv⟩
        rw [divergence_apply, Pi.zero_apply] at this
        rw [hsum tail t (fun _ => rfl) ⟨v, hv⟩, hsum head h (fun _ => rfl) ⟨v, hv⟩, this]
      · have hz : ∀ f : E → V, (∀ e, ψ (f e) = ψ (head e)) →
            ∑ e, (if f e = v then y' e else 0) = 0 := fun f hf => sum_eq_zero fun e _ => by
          split_ifs with he
          · exact dif_neg fun h' => hv (he ▸ (hf e).trans h')
          · rfl
        rw [hz tail hψ, hz head fun _ => rfl, sub_zero]
    funext e
    rw [← hy', h0]
    rfl
  have h₂ : 1 ≤ finrank ℚ (LinearMap.ker (coboundary t h)) := by
    refine Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨fun _ => 1, ?_⟩, fun h0 => ?_⟩
    · rw [LinearMap.mem_ker]
      funext e
      rw [coboundary_apply, sub_self]
      rfl
    · exact one_ne_zero (congrFun (congrArg Subtype.val h0) ⟨v₀, rfl⟩)
  rw [h₁, finrank_bot] at key
  omega

open Classical in
/-- In a finite forest the edges can be given to their ends so that every vertex `v` gets exactly
one edge or one of its own `N v` items, if and only if every component holds exactly one item. -/
theorem exists_orientation_iff (hψ : ∀ e, ψ (tail e) = ψ (head e))
    (hloc : ∀ g ∈ LinearMap.ker (coboundary tail head), ∀ v v', ψ v = ψ v' → g v = g v')
    (hac : ∀ y, divergence tail head y = 0 → y = 0) (N : V → ℕ) :
    (∃ toTail : E → Bool, ∀ v, (univ.filter fun e => tail e = v ∧ toTail e = true).card +
        (univ.filter fun e => head e = v ∧ toTail e = false).card + N v = 1) ↔
      ∀ v₀, ∑ v with ψ v = ψ v₀, N v = 1 := by
  constructor
  · rintro ⟨toTail, ht⟩ v₀
    have key := card_part_eq hψ hloc hac v₀
    rw [Fintype.card_subtype, Fintype.card_subtype] at key
    have hA : ∀ (f : E → V) (b : Bool), (∀ e, ψ (f e) = ψ (head e)) →
        ∑ v with ψ v = ψ v₀, (univ.filter fun e => f e = v ∧ toTail e = b).card =
          (univ.filter fun e => ψ (head e) = ψ v₀ ∧ toTail e = b).card := by
      intro f b hf
      rw [card_eq_sum_card_fiberwise (f := f) (t := univ.filter fun v => ψ v = ψ v₀)]
      · refine sum_congr rfl fun v hv => ?_
        rw [filter_filter]
        refine congrArg card (filter_congr fun e _ => ⟨?_, fun h => ⟨h.2, h.1.2⟩⟩)
        rintro ⟨rfl, h⟩
        exact ⟨⟨(hf e).symm.trans (mem_filter.1 hv).2, h⟩, rfl⟩
      · exact fun e he => mem_filter.2 ⟨mem_univ _, (hf e).trans (mem_filter.1 he).2.1⟩
    have hE : (univ.filter fun e => ψ (head e) = ψ v₀ ∧ toTail e = true).card +
        (univ.filter fun e => ψ (head e) = ψ v₀ ∧ toTail e = false).card =
          (univ.filter fun e => ψ (head e) = ψ v₀).card := by
      rw [← card_filter_add_card_filter_not (s := univ.filter fun e => ψ (head e) = ψ v₀)
        fun e => toTail e = true, filter_filter, filter_filter]
      simp only [Bool.not_eq_true]
    have h1 : ∑ v with ψ v = ψ v₀, 1 = (univ.filter fun v => ψ v = ψ v₀).card := by simp
    rw [← sum_congr rfl fun v _ => ht v, sum_add_distrib, sum_add_distrib, hA tail true hψ,
      hA head false fun _ => rfl] at h1
    omega
  · intro h
    have hle : ∀ v, N v ≤ 1 := fun v => (h v).symm ▸
      single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (mem_filter.2 ⟨mem_univ v, rfl⟩)
    have hreach : ∀ v, ∃ r, N r ≠ 0 ∧
        Relation.ReflTransGen (Joined tail head fun _ => True) r v := by
      intro v
      let R : V → Prop := fun v => ∃ r, N r ≠ 0 ∧
        Relation.ReflTransGen (Joined tail head fun _ => True) r v
      have hR : ∀ e, R (tail e) ↔ R (head e) := fun e =>
        ⟨fun ⟨r, h₁, h₂⟩ => ⟨r, h₁, h₂.tail ⟨e, trivial, Or.inl ⟨rfl, rfl⟩⟩⟩,
          fun ⟨r, h₁, h₂⟩ => ⟨r, h₁, h₂.tail ⟨e, trivial, Or.inr ⟨rfl, rfl⟩⟩⟩⟩
      obtain ⟨u, hu, hNu⟩ : ∃ u ∈ univ.filter fun u => ψ u = ψ v, N u ≠ 0 :=
        exists_ne_zero_of_sum_ne_zero ((h v).trans_ne one_ne_zero)
      have := hloc (fun v => if R v then 1 else 0) (by
        rw [LinearMap.mem_ker]
        funext e
        rw [coboundary_apply, Pi.zero_apply, sub_eq_zero]
        exact if_congr (hR e) rfl rfl) u v (mem_filter.1 hu).2
      by_contra hv
      rw [if_pos (show R u from ⟨u, hNu, .refl⟩), if_neg (show ¬R v from hv)] at this
      exact one_ne_zero this
    have hcard : (univ.filter fun _ : E => True).card + (univ.filter fun v => N v ≠ 0).card ≤
        Fintype.card V := by
      have hN : (univ.filter fun v => N v ≠ 0).card = ∑ r ∈ univ.image ψ, 1 := by
        rw [card_filter, ← sum_fiberwise_of_maps_to fun v _ => mem_image_of_mem ψ (mem_univ v)]
        refine sum_congr rfl fun r hr => ?_
        obtain ⟨v, -, rfl⟩ := mem_image.1 hr
        refine (sum_congr rfl fun u _ => ?_).trans (h v)
        have := hle u
        split_ifs <;> omega
      have hE : (univ.filter fun _ : E => True).card =
          ∑ r ∈ univ.image ψ, Fintype.card {e // ψ (head e) = r} := by
        simp only [Fintype.card_subtype]
        rw [filter_true, card_eq_sum_card_fiberwise (f := fun e => ψ (head e))
          fun e _ => mem_image_of_mem ψ (mem_univ _)]
      rw [hN, hE, ← sum_add_distrib, ← card_univ, card_eq_sum_card_image ψ]
      refine sum_le_sum fun r hr => ?_
      obtain ⟨v, -, rfl⟩ := mem_image.1 hr
      rw [← Fintype.card_subtype, card_part_eq hψ hloc hac v]
    obtain ⟨toTail, ht⟩ := exists_toRoots (tail := tail) (head := head) (fun _ => True)
      (fun v => N v ≠ 0) hreach (by convert hcard)
    refine ⟨toTail, fun v => ?_⟩
    have h₁ := ht v
    have h₂ := hle v
    simp only [true_and] at h₁
    rw [h₁]
    split_ifs with h₃ <;> omega

end Published2.Links.UpperKauffman
