/-
The boundary of a set of vertices of a triangulated sphere.
-/
import Canon.Lemmas.Geometry.CirclePattern.Euler

/-!
# The boundary edges of a set of vertices

A triangle with one vertex in `M` has one outer side, away from `M`. The edges that are the outer
side of exactly one such triangle form the boundary of `M`; an even number of them is at each
vertex. When it is short it is a cycle of three or four edges, and a family of triangles away from
`M` that fills it is all that misses `M`.

## Main results

* `CirclePattern.IsSphereTriangulation.card_crossing_eq`: crossing triangles through boundary
  edges.
* `CirclePattern.IsSphereTriangulation.even_card_boundary`: even degrees.
* `CirclePattern.exists_cycle_of_even`: short boundaries are cycles.
* `CirclePattern.IsSphereTriangulation.eq_of_fill`: fillings.
-/

open Finset

namespace CirclePattern

variable {V : Type*} [DecidableEq V]

/-- The sides of a triangle away from `M`. -/
def outerSides (M : Finset V) (t : V × V × V) : Finset (Sym2 V) :=
  {e ∈ sides t | ∀ x ∈ M, x ∉ e}

/-- The edges that are the outer side of exactly one triangle with one vertex in `M`. -/
def boundary (T : Finset (V × V × V)) (M : Finset V) : Finset (Sym2 V) :=
  {e ∈ edgeSet T | #{t ∈ withNumIn T M 1 | e ∈ outerSides M t} = 1}

/-- Membership in the outer sides. -/
theorem mem_outerSides {M : Finset V} {t : V × V × V} {e : Sym2 V} :
    e ∈ outerSides M t ↔ e ∈ sides t ∧ ∀ x ∈ M, x ∉ e := by
  simp [outerSides]

/-- A side lies in an edge set with at most four elements and even degrees only as part of a
cycle of three or four edges. -/
theorem exists_cycle_of_even {B : Finset (Sym2 V)} (hB : B.Nonempty) (h4 : B.card ≤ 4)
    (hdiag : ∀ e ∈ B, ¬e.IsDiag) (heven : ∀ a, Even #{e ∈ B | a ∈ e}) :
    (∃ a b c, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ B = {s(a, b), s(b, c), s(c, a)}) ∨
      ∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        B = {s(a, b), s(b, c), s(c, d), s(d, a)} := by
  have next' : ∀ a b, s(a, b) ∈ B → ∃ c, c ≠ a ∧ c ≠ b ∧ s(b, c) ∈ B := by
    intro a b hab
    have h1 : s(a, b) ∈ {e ∈ B | b ∈ e} := by simp [hab]
    have h2 : 1 < #{e ∈ B | b ∈ e} := by
      have := card_pos.2 ⟨_, h1⟩
      obtain ⟨k, hk⟩ := heven b
      omega
    obtain ⟨e, he, hne⟩ := exists_mem_ne h2 s(a, b)
    obtain ⟨heB, hbe⟩ := mem_filter.1 he
    obtain ⟨c, rfl⟩ := Sym2.mem_iff_exists.1 hbe
    refine ⟨c, fun h => hne (by rw [h, Sym2.eq_swap]), fun h => hdiag _ heB ?_, heB⟩
    simp [h]
  obtain ⟨e, he⟩ := hB
  induction e using Sym2.ind with
  | _ a b =>
  have hab : a ≠ b := fun h => hdiag _ he (by simp [h])
  obtain ⟨c, hca, hcb, hbc⟩ := next' a b he
  obtain ⟨d, hdb, hda, had⟩ := next' b a (by rwa [Sym2.eq_swap])
  rcases eq_or_ne d c with rfl | hdc
  · refine Or.inl ⟨a, b, d, hab, hcb.symm, hca, ?_⟩
    have hsub : ({s(a, b), s(b, d), s(d, a)} : Finset _) ⊆ B := by
      simp [insert_subset_iff, he, hbc, Sym2.eq_swap (a := d), had]
    refine (eq_of_subset_of_card_le hsub ?_).symm
    have h3 : #({s(a, b), s(b, d), s(d, a)} : Finset _) = 3 :=
      card_eq_three.2 ⟨_, _, _, by rw [Ne, Sym2.eq_iff]; grind, by rw [Ne, Sym2.eq_iff]; grind,
        by rw [Ne, Sym2.eq_iff]; grind, rfl⟩
    rw [h3]
    by_contra hlt
    obtain ⟨f, hf, hfn⟩ := exists_mem_notMem_of_card_lt_card
      (s := ({s(a, b), s(b, d), s(d, a)} : Finset _)) (t := B) (by omega)
    have hBeq : insert f ({s(a, b), s(b, d), s(d, a)} : Finset _) = B :=
      eq_of_subset_of_card_le (insert_subset hf hsub) (by
        rw [card_insert_of_notMem hfn, h3]; omega)
    induction f using Sym2.ind with
    | _ x y =>
    have hxy : x ≠ y := fun h => hdiag _ hf (by simp [h])
    have mem' : ∀ z ∈ s(x, y), z = a ∨ z = b ∨ z = d := by
      intro z hz
      by_contra hno
      push Not at hno
      have hzf : {e ∈ B | z ∈ e} = {s(x, y)} := by
        rw [← hBeq]
        simp [filter_insert, filter_singleton, hz, hno]
      have := heven z
      rw [hzf, card_singleton] at this
      exact Nat.not_even_one this
    have hx := mem' x (Sym2.mem_mk_left _ _)
    have hy := mem' y (Sym2.mem_mk_right _ _)
    simp only [mem_insert, mem_singleton, Sym2.eq_iff] at hfn
    grind
  · refine Or.inr ⟨a, b, c, d, hab, hca.symm, hda.symm, hcb.symm, hdb.symm, hdc.symm, ?_⟩
    have hcd : s(c, d) ∈ B := by
      obtain ⟨x, hxb, hxc, hcx⟩ := next' b c hbc
      obtain ⟨y, hya, hyd, hdy⟩ := next' a d had
      have hsub : ({s(a, b), s(b, c), s(a, d), s(c, x), s(d, y)} : Finset _) ⊆ B := by
        simp [insert_subset_iff, *]
      by_contra hcd
      have hxd : x ≠ d := fun h => hcd (h ▸ hcx)
      have hyc : y ≠ c := fun h => hcd (Sym2.eq_swap (a := c) ▸ h ▸ hdy)
      have : #({s(a, b), s(b, c), s(a, d), s(c, x), s(d, y)} : Finset _) = 5 := by
        repeat rw [card_insert_of_notMem (by
          simp only [mem_insert, mem_singleton, Sym2.eq_iff]; grind)]
        simp
      have := card_le_card hsub
      omega
    have hsub : ({s(a, b), s(b, c), s(c, d), s(d, a)} : Finset _) ⊆ B := by
      simp [insert_subset_iff, he, hbc, hcd, Sym2.eq_swap (a := d), had]
    refine (eq_of_subset_of_card_le hsub ?_).symm
    repeat rw [card_insert_of_notMem (by
      simp only [mem_insert, mem_singleton, Sym2.eq_iff]; grind)]
    simpa using h4

/-- The sides of a triangle without vertices in `M` avoid `M`. -/
theorem notMem_of_numIn_eq_zero {M : Finset V} {t : V × V × V} {e : Sym2 V}
    (h : numIn M t = 0) (he : e ∈ sides t) : ∀ x ∈ M, x ∉ e := by
  intro x hx hxe
  induction e using Sym2.ind with
  | _ u v =>
    obtain ⟨hu, hv⟩ := mem_vertices_of_mem_sides he
    simp only [numIn, card_eq_zero, filter_eq_empty_iff] at h
    rcases Sym2.mem_iff.1 hxe with rfl | rfl <;> [exact h hu hx; exact h hv hx]

namespace IsSphereTriangulation

variable [Fintype V] {T : Finset (V × V × V)} (h : IsSphereTriangulation T) {M : Finset V}
include h

/-- The vertices of a triangle are three. -/
theorem card_vertices {t : V × V × V} (ht : t ∈ T) : #(vertices t) = 3 := by
  obtain ⟨n1, n2, n3⟩ := h.distinct t ht
  exact card_eq_three.2 ⟨_, _, _, n1, n2, n3, rfl⟩

/-- Triangles with at most one vertex in `M`. -/
theorem card_filter_two_le_compl (M : Finset V) :
    #{t ∈ T | 2 ≤ numIn Mᶜ t} = #(withNumIn T M 0) + #(withNumIn T M 1) := by
  rw [withNumIn, withNumIn, ← card_union_of_disjoint (by simp only [disjoint_filter]; omega),
    ← filter_or]
  refine congrArg card (filter_congr fun t ht => ?_)
  have := h.numIn_add_compl (M := M) ht
  omega

/-- Twice the characteristic is even. -/
theorem even_twoChi (M : Finset V) : Even (twoChi T M) := by
  have h2 := h.sum_sides_inter_sym2 M
  simp only [twoChi, h.card_filter_two_le]
  exact Int.even_iff.2 (by omega)

/-- A side with both ends outside `M` only meets triangles with at most one vertex in `M`. -/
theorem numIn_le_one {t : V × V × V} {e : Sym2 V} (ht : t ∈ T) (he : e ∈ sides t)
    (hM : ∀ x ∈ M, x ∉ e) : numIn M t ≤ 1 := by
  obtain ⟨n1, n2, n3⟩ := h.distinct t ht
  simp only [sides, mem_insert, mem_singleton] at he
  simp only [numIn, vertices]
  rcases he with rfl | rfl | rfl <;> simp only [Sym2.mem_iff] at hM <;>
    by_cases a : t.1 ∈ M <;> by_cases b : t.2.1 ∈ M <;> by_cases c : t.2.2 ∈ M <;>
    simp [filter_insert, filter_singleton, a, b, c, n1, n2, n3] <;> grind

/-- A triangle with one vertex `m` in `M` has one outer side; it contains the other two. -/
theorem card_outerSides {t : V × V × V} (ht : t ∈ withNumIn T M 1) :
    #(outerSides M t) = 1 ∧ ∀ a ∈ vertices t, a ∉ M → ∀ e ∈ outerSides M t, a ∈ e := by
  obtain ⟨htT, h1⟩ := mem_filter.1 ht
  obtain ⟨n1, n2, n3⟩ := h.distinct t htT
  have huniq : ∀ e, e ∈ outerSides M t ↔ ∃ u v, u ∈ vertices t ∧ v ∈ vertices t ∧ u ≠ v ∧
      u ∉ M ∧ v ∉ M ∧ e = s(u, v) := by
    intro e
    rw [mem_outerSides]
    refine ⟨?_, ?_⟩
    · rintro ⟨he, hx⟩
      induction e using Sym2.ind with
      | _ u v =>
      obtain ⟨hu, hv⟩ := mem_vertices_of_mem_sides he
      refine ⟨u, v, hu, hv, ?_, fun hc => hx u hc (Sym2.mem_mk_left _ _),
        fun hc => hx v hc (Sym2.mem_mk_right _ _), rfl⟩
      simp only [sides, mem_insert, mem_singleton, Sym2.eq_iff] at he
      grind
    · rintro ⟨u, v, hu, hv, huv, huM, hvM, rfl⟩
      exact ⟨mem_sides_of_mem_vertices hu hv huv, fun x hx hxe => by
        rcases Sym2.mem_iff.1 hxe with rfl | rfl <;> contradiction⟩
  have htwo : #{a ∈ vertices t | a ∉ M} = 2 := by
    have := card_filter_add_card_filter_not (s := vertices t) (fun a => a ∈ M)
    rw [h.card_vertices htT, ← numIn, h1] at this
    omega
  obtain ⟨p, q, hpq, hset⟩ := card_eq_two.1 htwo
  have hout : ∀ a, a ∈ vertices t ∧ a ∉ M ↔ a = p ∨ a = q := fun a => by
    simpa using congrArg (a ∈ ·) hset
  have heq : outerSides M t = {s(p, q)} := by
    ext e
    rw [huniq, mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, v, hu, hv, huv, huM, hvM, rfl⟩
      rw [Sym2.eq_iff]
      have := (hout u).1 ⟨hu, huM⟩
      have := (hout v).1 ⟨hv, hvM⟩
      grind
    · rintro rfl
      exact ⟨p, q, ((hout p).2 (Or.inl rfl)).1, ((hout q).2 (Or.inr rfl)).1, hpq,
        ((hout p).2 (Or.inl rfl)).2, ((hout q).2 (Or.inr rfl)).2, rfl⟩
  refine ⟨by rw [heq, card_singleton], fun a ha haM e he => ?_⟩
  rw [heq, mem_singleton] at he
  rw [he, Sym2.mem_iff]
  exact (hout a).1 ⟨ha, haM⟩

/-- Crossing triangles counted by their outer sides: once on the boundary, twice elsewhere. -/
theorem card_crossing_eq (p : Sym2 V → Prop) [DecidablePred p] :
    ∃ k, #{t ∈ withNumIn T M 1 | ∀ e ∈ outerSides M t, p e} =
      #{e ∈ boundary T M | p e} + 2 * k ∧
      ((∀ t ∈ withNumIn T M 1, ∀ e ∈ outerSides M t, p e → e ∈ boundary T M) ∨ 0 < k) := by
  let m : Sym2 V → ℕ := fun e => #{t ∈ withNumIn T M 1 | e ∈ outerSides M t}
  let X : Finset (Sym2 V) := {e ∈ edgeSet T | p e ∧ m e ≠ 0}
  have hle : ∀ e ∈ edgeSet T, m e ≤ 2 := fun e he => by
    obtain ⟨t, ht, hte⟩ := mem_biUnion.1 he
    exact (card_le_card fun s hs => mem_filter.2 ⟨(mem_filter.1 (mem_filter.1 hs).1).1,
      (mem_outerSides.1 (mem_filter.1 hs).2).1⟩).trans_eq (h.card_side t ht e hte)
  have hleft : #{t ∈ withNumIn T M 1 | ∀ e ∈ outerSides M t, p e} = ∑ e ∈ X, m e := by
    simp only [m, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun t ht => ?_
    obtain ⟨e, he⟩ := card_eq_one.1 (h.card_outerSides ht).1
    simp only [he, mem_singleton, forall_eq, sum_ite_eq']
    refine if_congr ⟨fun hp => mem_filter.2 ⟨?_, hp, ?_⟩, fun hx => (mem_filter.1 hx).2.1⟩ rfl rfl
    · exact mem_biUnion.2 ⟨t, (mem_filter.1 ht).1,
        (mem_outerSides.1 (he ▸ mem_singleton_self e : e ∈ outerSides M t)).1⟩
    · exact (card_pos.2 ⟨t, mem_filter.2 ⟨ht, he ▸ mem_singleton_self e⟩⟩).ne'
  refine ⟨#{e ∈ X | m e = 2}, ?_, ?_⟩
  · have hone : {e ∈ boundary T M | p e} = {e ∈ X | m e = 1} := by
      ext e
      simp only [boundary, X, m, mem_filter]
      grind
    rw [hleft, hone, card_filter, card_filter, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun e he => ?_
    obtain ⟨he, -, hne⟩ := mem_filter.1 he
    have := hle e he
    rcases (by omega : m e = 1 ∨ m e = 2) with h1 | h1 <;> simp [h1]
  · refine or_iff_not_imp_right.2 fun hk t ht e he hp => ?_
    have hpos : m e ≠ 0 := (card_pos.2 ⟨t, mem_filter.2 ⟨ht, he⟩⟩).ne'
    have heE : e ∈ edgeSet T := mem_biUnion.2 ⟨t, (mem_filter.1 ht).1, (mem_outerSides.1 he).1⟩
    refine mem_filter.2 ⟨heE, ?_⟩
    by_contra h1
    have := hle e heE
    exact hk (card_pos.2 ⟨e, mem_filter.2 ⟨mem_filter.2 ⟨heE, hp, hpos⟩, by
      change m e ≠ 1 at h1; omega⟩⟩)

/-- An even number of boundary edges is at each vertex. -/
theorem even_card_boundary (a : V) : Even #{e ∈ boundary T M | a ∈ e} := by
  by_cases ha : a ∈ M
  · suffices {e ∈ boundary T M | a ∈ e} = ∅ by rw [this]; simp
    refine filter_eq_empty_iff.2 fun e he hae => ?_
    obtain ⟨t, ht⟩ := card_pos.1 (by rw [(mem_filter.1 he).2]; omega :
      0 < #{t ∈ withNumIn T M 1 | e ∈ outerSides M t})
    exact (mem_outerSides.1 (mem_filter.1 ht).2).2 a ha hae
  obtain ⟨k, hk, -⟩ := h.card_crossing_eq (M := M) (fun e => a ∈ e)
  have heq : {t ∈ withNumIn T M 1 | ∀ e ∈ outerSides M t, a ∈ e} =
      {t ∈ withNumIn T M 1 | a ∈ vertices t} := by
    refine filter_congr fun t ht => ⟨fun hall => ?_, fun hat e he =>
      (h.card_outerSides ht).2 a hat ha e he⟩
    obtain ⟨e, he⟩ := card_pos.1 (by rw [(h.card_outerSides ht).1]; omega)
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 (hall e he)
    exact (mem_vertices_of_mem_sides (mem_outerSides.1 he).1).1
  have heven := h.even_card_one_at ha
  rw [← heq, hk] at heven
  exact (Nat.even_add.1 heven).2 (even_two_mul k)

/-- A proper set with a triangle that misses it has a boundary. -/
theorem boundary_nonempty (hM : M.Nonempty) (h0 : (withNumIn T M 0).Nonempty) :
    (boundary T M).Nonempty := by
  by_contra hno
  have hT : withNumIn T M 0 = T := h.eq_of_closed _ (filter_subset _ _) h0
    fun t ht s hs e he hes => mem_filter.2 ⟨hs, by
      have hx := notMem_of_numIn_eq_zero (mem_filter.1 ht).2 he
      have := h.numIn_le_one hs hes hx
      by_contra hs0
      have hs1 : s ∈ withNumIn T M 1 := mem_filter.2 ⟨hs, by omega⟩
      refine hno ⟨e, mem_filter.2 ⟨mem_biUnion.2 ⟨s, hs, hes⟩, ?_⟩⟩
      refine card_eq_one.2 ⟨s, eq_singleton_iff_unique_mem.2
        ⟨mem_filter.2 ⟨hs1, mem_outerSides.2 ⟨hes, hx⟩⟩, fun r hr => ?_⟩⟩
      obtain ⟨hr, hre⟩ := mem_filter.1 hr
      have ht0 := (mem_filter.1 ht).2
      have hs1' := (mem_filter.1 hs1).2
      rcases h.eq_or_eq (mem_filter.1 ht).1 hs (mem_filter.1 hr).1 (by rintro rfl; omega) he hes
          (mem_outerSides.1 hre).1 with rfl | rfl
      · have := (mem_filter.1 hr).2
        omega
      · rfl⟩
  obtain ⟨m, hm⟩ := hM
  obtain ⟨r, hr, hmr⟩ := h.exists_mem m
  have h0r := (mem_filter.1 (hT.symm ▸ hr : r ∈ withNumIn T M 0)).2
  simp only [numIn, card_eq_zero, filter_eq_empty_iff] at h0r
  exact h0r hmr hm

/-- Triangles away from `M` that fill its boundary are all that miss it. -/
theorem eq_of_fill (hB : (boundary T M).Nonempty)
    (hall : ∀ t ∈ withNumIn T M 1, ∀ e ∈ outerSides M t, e ∈ boundary T M)
    {F : Finset (V × V × V)} (hFT : F ⊆ T) (hFM : ∀ t ∈ F, Disjoint (vertices t) M)
    (hside : ∀ t ∈ F, ∀ e ∈ sides t, e ∈ boundary T M ∨ ∃ s ∈ F, s ≠ t ∧ e ∈ sides s)
    (hfill : ∀ e ∈ boundary T M, ∃ t ∈ F, e ∈ sides t) : withNumIn T M 0 = F := by
  have hF0 : F ⊆ withNumIn T M 0 := fun t ht => mem_filter.2 ⟨hFT ht,
    card_eq_zero.2 (filter_eq_empty_iff.2 fun v hv => disjoint_left.1 (hFM t ht) hv)⟩
  refine Subset.antisymm (fun t ht => ?_) hF0
  by_contra htF
  obtain ⟨e₀, he₀⟩ := hB
  obtain ⟨c, hc⟩ := card_pos.1 (by rw [(mem_filter.1 he₀).2]; omega :
    0 < #{t ∈ withNumIn T M 1 | e₀ ∈ outerSides M t})
  have hR := h.eq_of_closed (withNumIn T M 0 \ F) (sdiff_subset.trans (filter_subset _ _))
    ⟨t, mem_sdiff.2 ⟨ht, htF⟩⟩ fun r hr s hs e he hes => by
      obtain ⟨hr0, hrF⟩ := mem_sdiff.1 hr
      obtain ⟨hrT, hrn⟩ := mem_filter.1 hr0
      have hx := notMem_of_numIn_eq_zero hrn he
      have hs1 := h.numIn_le_one hs hes hx
      have key : e ∈ boundary T M → False := fun heB => by
        obtain ⟨f, hf, hfe⟩ := hfill e heB
        obtain ⟨d, hd⟩ := card_pos.1 (by rw [(mem_filter.1 heB).2]; omega :
          0 < #{t ∈ withNumIn T M 1 | e ∈ outerSides M t})
        obtain ⟨hd, hde⟩ := mem_filter.1 hd
        have hd1 := (mem_filter.1 hd).2
        have hf0 := (mem_filter.1 (hF0 hf)).2
        rcases h.eq_or_eq hrT (mem_filter.1 hd).1 (hFT hf) (by rintro rfl; omega) he
            (mem_outerSides.1 hde).1 hfe with rfl | rfl
        · exact hrF hf
        · omega
      refine mem_sdiff.2 ⟨mem_filter.2 ⟨hs, ?_⟩, fun hsF => ?_⟩
      · by_contra h0
        exact key (hall s (mem_filter.2 ⟨hs, by omega⟩) e (mem_outerSides.2 ⟨hes, hx⟩))
      · rcases hside s hsF e hes with heB | ⟨s', hs', hne', hs'e⟩
        · exact key heB
        · rcases h.eq_or_eq (hFT hsF) (hFT hs') hrT hne'.symm hes hs'e he with rfl | rfl
          · exact hrF hsF
          · exact hrF hs'
  have hc1 := (mem_filter.1 (mem_filter.1 hc).1).2
  have hcR : c ∈ withNumIn T M 0 \ F := hR.symm ▸ (mem_filter.1 (mem_filter.1 hc).1).1
  have := (mem_filter.1 (mem_sdiff.1 hcR).1).2
  omega

end IsSphereTriangulation

end CirclePattern
