/-
Maps on a sphere, given by the ends of edges around the vertices.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.List.Cycle

/-!
# Spherical nets

A connected map on a sphere is given by the cyclic orders of the ends of edges around its vertices.
Contracting an edge between two vertices gives such a map again.  In a map with one vertex the edges
do not cross.

## Main definitions

* `FurtherNotions.RTDefect.IsSpherical`: the cycles of ends around the vertices of a map on a sphere.

## Main results

* `FurtherNotions.RTDefect.IsSpherical.join`: contracting an edge.
* `FurtherNotions.RTDefect.IsSpherical.exists_swap_mem`: an edge between two parts.
* `FurtherNotions.RTDefect.IsSpherical.swap_mem_iff`: a loop separates the ends of edges.
-/

namespace FurtherNotions.RTDefect

variable {V : Type*}

/-- The cycles list the ends `(v, u)` of edges in their order around the vertices `v` of a connected
map on a sphere.  Here `p` and `q` are colours of the angles before and after the ends.  If the
colours change at both ends of an edge or at none, they come from a colouring of the faces by the
changes and one of the vertices. -/
structure IsSpherical (M : Multiset (Cycle (V × V))) : Prop where
  nodup : (M.bind Cycle.toMultiset).Nodup
  ne_nil : ∀ c ∈ M, c ≠ Cycle.nil
  swap_ne : ∀ c ∈ M, ∀ x ∈ c, x.swap ≠ x
  swap_mem : ∀ c ∈ M, ∀ x ∈ c, ∃ c' ∈ M, x.swap ∈ c'
  connected : ∀ s : Set (V × V), (∀ c ∈ M, ∀ x ∈ c, x ∈ s → x.swap ∈ s ∧ ∀ y ∈ c, y ∈ s) →
    ∀ c ∈ M, ∀ x ∈ c, x ∈ s → ∀ c' ∈ M, ∀ y ∈ c', y ∈ s
  exists_potential : ∀ p q : V × V → ZMod 2, (∀ c ∈ M, c.Chain fun x y => q x = p y) →
    (∀ c ∈ M, ∀ x ∈ c, p x + q x = p x.swap + q x.swap) →
    ∃ g : V × V → ZMod 2, ∀ c ∈ M, ∀ x ∈ c, (∀ y ∈ c, g x = g y) ∧ p x + q x.swap = g x + g x.swap

theorem mem_toMultiset {α : Type*} {c : Cycle α} {x : α} : x ∈ c.toMultiset ↔ x ∈ c :=
  Quotient.inductionOn' c fun _ => Iff.rfl

theorem chain_coe_iff {α : Type*} {r : α → α → Prop} {l : List α} : Cycle.Chain r (l : Cycle α) ↔
    l.IsChain r ∧ ∀ x ∈ l.getLast?, ∀ y ∈ l.head?, r x y := by
  cases l with
  | nil => simp
  | cons a l =>
    rw [Cycle.chain_coe_cons, ← List.cons_append, List.isChain_append]
    simp

namespace IsSpherical

variable {M M' : Multiset (Cycle (V × V))} {l l' l₁ l₂ : List (V × V)} {x : V × V}

/-- There is an edge between any two parts. -/
theorem exists_swap_mem (h : IsSpherical (M + M')) (hM : M ≠ 0) (hM' : M' ≠ 0) :
    ∃ c ∈ M, ∃ x ∈ c, ∃ c' ∈ M', x.swap ∈ c' := by
  by_contra! H
  have hd : ∀ c ∈ M, ∀ x ∈ c, ∀ c' ∈ M', x ∉ c' := fun c hc x hx c' hc' hx' => by
    have hn := h.nodup
    rw [Multiset.add_bind] at hn
    exact Multiset.disjoint_left.1 (Multiset.nodup_add.1 hn).2.2
      (Multiset.mem_bind.2 ⟨c, hc, mem_toMultiset.2 hx⟩)
      (Multiset.mem_bind.2 ⟨c', hc', mem_toMultiset.2 hx'⟩)
  have hne : ∀ c ∈ M + M', ∃ x, x ∈ c := fun c hc => by
    induction c using Quotient.inductionOn' with | h l =>
    exact List.exists_mem_of_ne_nil l fun hl => h.ne_nil _ hc (by rw [hl]; rfl)
  obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hM
  obtain ⟨c', hc'⟩ := Multiset.exists_mem_of_ne_zero hM'
  obtain ⟨x, hx⟩ := hne c (Multiset.mem_add.2 (.inl hc))
  obtain ⟨y, hy⟩ := hne c' (Multiset.mem_add.2 (.inr hc'))
  obtain ⟨d, hd', hyd⟩ := h.connected {z | ∃ c ∈ M, z ∈ c} (fun e he z hz ⟨e', he', hz'⟩ => by
    have heM : e ∈ M := (Multiset.mem_add.1 he).resolve_right fun heM => hd e' he' z hz' e heM hz
    obtain ⟨d, hdM, hzd⟩ := h.swap_mem e he z hz
    exact ⟨⟨d, (Multiset.mem_add.1 hdM).resolve_right fun hdM' => H e heM z hz d hdM' hzd, hzd⟩,
      fun y hy => ⟨e, heM, hy⟩⟩) c (Multiset.mem_add.2 (.inl hc)) x hx ⟨c, hc, hx⟩ c'
        (Multiset.mem_add.2 (.inr hc')) y hy
  exact hd d hd' y hyd c' hc' hy

/-- An edge between two vertices is contracted. -/
theorem join {a b c₀ : Cycle (V × V)} (h : IsSpherical (a ::ₘ b ::ₘ M))
    (ha₀ : a = (l ++ [x] : List (V × V))) (hb₀ : b = (x.swap :: l' : List (V × V)))
    (hc₀ : c₀ = ((l ++ [x]) ++ (x.swap :: l') : List (V × V))) : IsSpherical (c₀ ::ₘ M) := by
  classical
  have hcard : c₀.toMultiset = a.toMultiset + b.toMultiset := by rw [ha₀, hb₀, hc₀]; rfl
  have hab {z : V × V} : z ∈ c₀ ↔ z ∈ a ∨ z ∈ b := by
    rw [← mem_toMultiset, hcard, Multiset.mem_add, mem_toMultiset, mem_toMultiset]
  have hn := h.nodup
  rw [Multiset.cons_bind, Multiset.cons_bind, ← add_assoc] at hn
  have up : ∀ c ∈ a ::ₘ b ::ₘ M, ∃ c' ∈ c₀ ::ₘ M, ∀ z ∈ c, z ∈ c' := fun c hc => by
    simp only [Multiset.mem_cons] at hc ⊢
    rcases hc with rfl | rfl | hc
    · exact ⟨_, .inl rfl, fun z hz => hab.2 (.inl hz)⟩
    · exact ⟨_, .inl rfl, fun z hz => hab.2 (.inr hz)⟩
    · exact ⟨_, .inr hc, fun z hz => hz⟩
  have down : ∀ c ∈ c₀ ::ₘ M, ∀ z ∈ c, ∃ c' ∈ a ::ₘ b ::ₘ M, z ∈ c' := fun c hc z hz => by
    simp only [Multiset.mem_cons] at hc ⊢
    rcases hc with rfl | hc
    · exact (hab.1 hz).elim (fun hz => ⟨_, .inl rfl, hz⟩) fun hz => ⟨_, .inr (.inl rfl), hz⟩
    · exact ⟨_, .inr (.inr hc), hz⟩
  refine ⟨?_, fun c hc => ?_, fun c hc z hz => ?_, fun c hc z hz => ?_,
    fun s hs c hc z hz hzs c' hc' y hy => ?_, fun p q hpq hpq' => ?_⟩
  · rwa [Multiset.cons_bind, hcard]
  · rcases Multiset.mem_cons.1 hc with rfl | hc
    · simp [hc₀]
    · exact h.ne_nil c (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hc))
  · obtain ⟨d, hd, hzd⟩ := down c hc z hz
    exact h.swap_ne d hd z hzd
  · obtain ⟨d, hd, hzd⟩ := down c hc z hz
    obtain ⟨e, he, hze⟩ := h.swap_mem d hd z hzd
    obtain ⟨f, hf, hef⟩ := up e he
    exact ⟨f, hf, hef _ hze⟩
  · obtain ⟨d, hd, hzd⟩ := down c hc z hz
    obtain ⟨d', hd', hyd'⟩ := down c' hc' y hy
    refine h.connected s (fun e he w hw hws => ?_) d hd z hzd hzs d' hd' y hyd'
    obtain ⟨f, hf, hef⟩ := up e he
    exact ⟨(hs f hf w (hef w hw) hws).1, fun v hv => (hs f hf w (hef w hw) hws).2 v (hef v hv)⟩
  · subst ha₀ hb₀ hc₀
    have hn' : ((l ++ [x]) ++ (x.swap :: l')).Nodup := (Multiset.nodup_add.1 hn).1
    have hd := List.disjoint_of_nodup_append hn'
    have hxl : x ∉ l := by
      have := hn'.of_append_left
      rw [List.nodup_append_comm] at this
      exact (List.nodup_cons.1 this).1
    have hxb : x ∉ x.swap :: l' := hd (by simp)
    have hxa : x.swap ∉ l ++ [x] := fun hx => hd hx (by simp)
    have hxl' : x.swap ∉ l' := (List.nodup_cons.1 hn'.of_append_right).1
    obtain ⟨hc, hc'⟩ := chain_coe_iff.1 (hpq _ (Multiset.mem_cons_self _ _))
    obtain ⟨ha, hb, hab⟩ := List.isChain_append.1 hc
    obtain ⟨w, t, ht⟩ := List.exists_cons_of_ne_nil (l := l ++ [x]) (by simp)
    have hw : ∀ z ∈ (x.swap :: l').getLast?, q z = p w := fun z hz =>
      hc' z (by rwa [List.getLast?_append_of_ne_nil _ (by simp)]) w (by rw [ht]; rfl)
    have hx : q x = p x.swap := hab x (by simp) _ (by simp)
    have hM {z} (hz : z ∈ (l ++ [x]) ++ (x.swap :: l')) : ∀ c ∈ M, z ∉ c := fun c hc hzc =>
      Multiset.disjoint_left.1 (Multiset.nodup_add.1 hn).2.2 hz
        (Multiset.mem_bind.2 ⟨c, hc, mem_toMultiset.2 hzc⟩)
    have hswap {z : V × V} : z.swap = x ↔ z = x.swap := by
      rw [← Prod.swap_inj, Prod.swap_swap]
    let k := q x + p w
    let p' (z : V × V) : ZMod 2 := p z + if z = x.swap then k else 0
    let q' (z : V × V) : ZMod 2 := q z + if z = x then k else 0
    have hq {z} (hz : z ≠ x) : q' z = q z := by simp [q', hz]
    have hp {z} (hz : z ≠ x.swap) : p' z = p z := by simp [p', hz]
    have key : ∀ a b : ZMod 2, a + (a + b) = b := by decide
    have h₁ : ∀ c ∈ ((l ++ [x] : List (V × V)) : Cycle (V × V)) ::ₘ
        (x.swap :: l' : List (V × V)) ::ₘ M, c.Chain fun z w => q' z = p' w := fun c hc => by
      simp only [Multiset.mem_cons] at hc
      rcases hc with rfl | rfl | hc
      · refine chain_coe_iff.2 ⟨List.isChain_append.2 ⟨(List.isChain_append.1 ha).1.imp_of_mem_imp
          fun z y hz hy h => ?_, .singleton _, fun z hz y hy => ?_⟩, fun z hz y hy => ?_⟩
        · rw [hq (ne_of_mem_of_not_mem hz hxl), h,
            hp (ne_of_mem_of_not_mem (List.mem_append_left _ hy) hxa)]
        · rw [hq (ne_of_mem_of_not_mem (List.mem_of_getLast? hz) hxl),
            (List.isChain_append.1 ha).2.2 z hz y hy,
            hp (ne_of_mem_of_not_mem (List.mem_append_right _ (List.mem_of_head? hy)) hxa)]
        · obtain rfl : x = z := by simpa using hz
          obtain rfl : w = y := by simpa [ht] using hy
          rw [hp (ne_of_mem_of_not_mem (ht ▸ List.mem_cons_self) hxa)]
          simpa [q'] using key (q x) (p w)
      · refine chain_coe_iff.2 ⟨hb.imp_of_mem_tail_imp fun z y hz hy h => ?_, fun z hz y hy => ?_⟩
        · rw [hq (ne_of_mem_of_not_mem hz hxb), h, hp (ne_of_mem_of_not_mem hy hxl')]
        · obtain rfl : x.swap = y := by simpa using hy
          rw [hq (ne_of_mem_of_not_mem (List.mem_of_getLast? hz) hxb), hw z hz]
          simpa [p', ← hx] using (key (q x) (p w)).symm
      · induction c using Quotient.inductionOn' with | h L =>
        have hL : ∀ z ∈ L, z ≠ x ∧ z ≠ x.swap := fun z hz => ⟨fun e => hM (by simp) _ hc (e ▸ hz),
          fun e => hM (by simp) _ hc (e ▸ hz)⟩
        obtain ⟨h, h'⟩ := chain_coe_iff.1 (hpq _ (Multiset.mem_cons_of_mem hc))
        refine chain_coe_iff.2 ⟨h.imp_of_mem_imp fun z y hz hy h => ?_, fun z hz y hy => ?_⟩
        · rw [hq (hL z hz).1, h, hp (hL y hy).2]
        · rw [hq (hL z (List.mem_of_getLast? hz)).1, h' z hz y hy,
            hp (hL y (List.mem_of_head? hy)).2]
    have h₂ : ∀ c ∈ ((l ++ [x] : List (V × V)) : Cycle (V × V)) ::ₘ
        (x.swap :: l' : List (V × V)) ::ₘ M, ∀ z ∈ c, p' z + q' z = p' z.swap + q' z.swap :=
      fun c hc z hz => by
      obtain ⟨d, hd, hcd⟩ := up c hc
      have h := hpq' d hd z (hcd z hz)
      simp only [p', q', Prod.swap_inj, hswap]
      rw [add_add_add_comm, h, add_comm (ite _ _ _), add_add_add_comm]
    obtain ⟨g, hg⟩ := h.exists_potential p' q' h₁ h₂
    have hg' : ∀ c ∈ (((l ++ [x]) ++ (x.swap :: l') : List (V × V)) : Cycle (V × V)) ::ₘ M, ∀ z ∈ c,
        p z + q z.swap = g z + g z.swap := fun c hc z hz => by
      obtain ⟨d, hd, hzd⟩ := down c hc z hz
      rw [← (hg d hd z hzd).2]
      simp only [p', q', hswap]
      rw [add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]
    have hgx : g x.swap = g x := by
      have h := hg' _ (Multiset.mem_cons_self _ _) x.swap (List.mem_append_right _ (by simp))
      rw [Prod.swap_swap, ← hx, CharTwo.add_self_eq_zero] at h
      exact CharTwo.add_eq_zero.1 h.symm
    have hg'' : ∀ z ∈ (l ++ [x]) ++ (x.swap :: l'), g z = g x := fun z hz => by
      rcases List.mem_append.1 hz with hz | hz
      · exact (hg _ (Multiset.mem_cons_self _ _) z hz).1 x (List.mem_append_right _ (by simp))
      · exact ((hg _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) z hz).1 x.swap
          List.mem_cons_self).trans hgx
    refine ⟨g, fun c hc z hz => ⟨fun y hy => ?_, hg' c hc z hz⟩⟩
    rcases Multiset.mem_cons.1 hc with rfl | hc
    · exact (hg'' z hz).trans (hg'' y hy).symm
    · exact (hg c (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hc)) z hz).1 y hy

/-- If there is only one vertex, the ends of edges between those of a loop belong together. -/
theorem swap_mem_between (h : IsSpherical {((l ++ ((x :: l₁) ++ (x.swap :: l₂)) : List (V × V)) :
    Cycle (V × V))}) {y : V × V} (hy : y ∈ l₁) : y.swap ∈ l₁ := by
  classical
  have hn := h.nodup
  rw [Multiset.singleton_bind] at hn
  have hd : l.Disjoint ((x :: l₁) ++ (x.swap :: l₂)) := List.disjoint_of_nodup_append hn
  have hd' : (x :: l₁).Disjoint (x.swap :: l₂) :=
    List.disjoint_of_nodup_append (List.Nodup.of_append_right hn)
  have hx : x ∉ l₁ := (List.nodup_cons.1 (List.Nodup.of_append_right hn).of_append_left).1
  have hx' : x.swap ∉ l₂ := (List.nodup_cons.1 (List.Nodup.of_append_right hn).of_append_right).1
  let χ (z : V × V) : ZMod 2 := if z ∈ l₁ then 1 else 0
  let e (z : V × V) : ZMod 2 := if z = x then 1 else 0
  have hχ {z} (hz : z ∈ l₁) : χ z = 1 := if_pos hz
  have hχ' {z} (hz : z ∉ l₁) : χ z = 0 := if_neg hz
  have he {z} (hz : z ≠ x) : e z = 0 := if_neg hz
  have hex : e x = 1 := if_pos rfl
  have hswap {z : V × V} : z.swap = x ↔ z = x.swap := by rw [← Prod.swap_inj, Prod.swap_swap]
  have chain {L : List (V × V)} {a : ZMod 2} (h : ∀ z ∈ L, χ z + e z = a)
      (h' : ∀ z ∈ L.tail, χ z + e z.swap = a) : L.IsChain fun z w => χ z + e z = χ w + e w.swap :=
    L.isChain_isInfix.imp_of_mem_tail_imp fun z w hz hw _ => (h z hz).trans (h' w hw).symm
  have zero {z} (hz : z ∉ l₁) (hz' : z ≠ x) : χ z + e z = 0 := by rw [hχ' hz, he hz', add_zero]
  have zero' {z} (hz : z ∉ l₁) (hz' : z ≠ x.swap) : χ z + e z.swap = 0 := by
    rw [hχ' hz, he (mt hswap.1 hz'), add_zero]
  have hl : ∀ z ∈ l, χ z + e z = 0 := fun z hz =>
    zero (fun h => hd hz (by simp [h])) fun h => hd hz (by simp [h])
  have hl' : ∀ z ∈ l, χ z + e z.swap = 0 := fun z hz =>
    zero' (fun h => hd hz (by simp [h])) fun h => hd hz (by simp [h])
  have h₁ : ∀ z ∈ x :: l₁, χ z + e z = 1 := List.forall_mem_cons.2
    ⟨by rw [hχ' hx, hex, zero_add], fun z hz => by
      rw [hχ hz, he (ne_of_mem_of_not_mem hz hx), add_zero]⟩
  have h₁' : ∀ z ∈ l₁, χ z + e z.swap = 1 := fun z hz => by
    rw [hχ hz, he fun h => hd' (List.mem_cons_of_mem _ hz) (by simp [hswap.1 h]), add_zero]
  have h₂ : ∀ z ∈ x.swap :: l₂, χ z + e z = 0 := fun z hz =>
    zero (fun h => hd' (List.mem_cons_of_mem _ h) hz) fun h => hd' List.mem_cons_self (h ▸ hz)
  have h₂' : ∀ z ∈ l₂, χ z + e z.swap = 0 := fun z hz =>
    zero' (fun h => hd' (List.mem_cons_of_mem _ h) (List.mem_cons_of_mem _ hz))
      fun h => hx' (h ▸ hz)
  have hxx : χ x + e x.swap = 0 :=
    zero' hx fun h => hd' List.mem_cons_self (List.mem_cons.2 (.inl h))
  have hc : Cycle.Chain (fun z w => χ z + e z = χ w + e w.swap)
      ((l ++ ((x :: l₁) ++ (x.swap :: l₂)) : List (V × V)) : Cycle (V × V)) := by
    refine chain_coe_iff.2 ⟨List.isChain_append.2
      ⟨chain hl fun z hz => hl' z (List.mem_of_mem_tail hz),
        List.isChain_append.2 ⟨chain h₁ h₁', chain h₂ h₂', fun z hz w hw => ?_⟩,
        fun z hz w hw => ?_⟩, fun z hz w hw => ?_⟩
    · obtain rfl : x.swap = w := by simpa using hw
      rw [h₁ z (List.mem_of_getLast? hz), Prod.swap_swap, hex,
        hχ' fun h => hd' (List.mem_cons_of_mem _ h) List.mem_cons_self, zero_add]
    · obtain rfl : x = w := by simpa using hw
      rw [hl z (List.mem_of_getLast? hz), hxx]
    · rw [List.getLast?_append_of_ne_nil _ (by simp),
        List.getLast?_append_of_ne_nil _ (by simp)] at hz
      rw [h₂ z (List.mem_of_getLast? hz)]
      cases l with
      | nil =>
        obtain rfl : x = w := by simpa using hw
        exact hxx.symm
      | cons a l => exact (hl' w (by simp at hw; simp [hw])).symm
  obtain ⟨g, hg⟩ := h.exists_potential (fun z => χ z + e z.swap) (fun z => χ z + e z)
    (fun c hc' => by rwa [Multiset.mem_singleton.1 hc']) fun c _ z _ => by
      rw [Prod.swap_swap, add_add_add_comm, add_add_add_comm (χ z.swap), CharTwo.add_self_eq_zero,
        CharTwo.add_self_eq_zero, add_comm (e z)]
  have hyK : y ∈ ((l ++ ((x :: l₁) ++ (x.swap :: l₂)) : List (V × V)) : Cycle (V × V)) :=
    List.mem_append_right _ (List.mem_append_left _ (List.mem_cons_of_mem _ hy))
  obtain ⟨c, hc, hyc⟩ := h.swap_mem _ (Multiset.mem_singleton_self _) y hyK
  rw [Multiset.mem_singleton.1 hc] at hyc
  obtain ⟨h, h'⟩ := hg _ (Multiset.mem_singleton_self _) y hyK
  by_contra H
  rw [h _ hyc, CharTwo.add_self_eq_zero, add_add_add_comm, CharTwo.add_self_eq_zero, add_zero,
    hχ hy, hχ' H, add_zero] at h'
  exact one_ne_zero h'

end IsSpherical

end FurtherNotions.RTDefect
