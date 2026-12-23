/-
A single path whose interior row of square three splits it into two grown paths.
-/
import Canon.Lemmas.Knot.SliceRibbon.Lisca.ShapesOne

/-!
# Splitting at an interior row of square three

Let a single path have no row undoing a growth, and let an interior row `s` of square three share
a column with just one row `t` of square at least three.  If deleting `s` and that column leaves
two grown paths, the two further units of `s` lie in their outer columns, which leaves the strings
`(k + 2, 2, 3, 2ᵏ, 4)` and `(k + 3, 2, 3, 3, 2ᵏ, 3)`.

## Main results

* `Knot.SliceRibbon.Lisca.isShapeMinusOne_of_split`: the two strings.
-/

open Finset

namespace Knot.SliceRibbon.Lisca

variable {v : ℕ → ℕ → ℤ} {R C P : Finset ℕ} {g f i s t : ℕ} {X Y : List ℕ}

/-- One of the first entries of a grown pair is `2`. -/
theorem GrowPair.head_two {X Y : List ℤ} (h : GrowPair X Y) :
    X.head? = some 2 ∨ Y.head? = some 2 := by
  cases h <;> simp

/-- An end of a path of two grown ones is first or last. -/
theorem IsGrown.eq_head_or_last (hG : IsGrown v R C g f X Y P) {x : ℕ} (hx : x ∈ X)
    (he : IsEnd v R C x) : X.head? = some x ∨ X.getLast? = some x := by
  obtain ⟨L, M, rfl⟩ := List.append_of_mem hx
  rcases eq_or_ne L [] with rfl | hL
  · exact .inl rfl
  rcases eq_or_ne M [] with rfl | hM
  · exact .inr (by simp)
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 (mt List.getLast?_eq_none_iff.1 hL)
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (mt List.head?_eq_none_iff.1 hM)
  have hch := List.isChain_append.1 hG.chain_left
  have hax := hch.2.2 a ha x rfl
  have hxb := (List.isChain_cons.1 hch.2.1).1 b hb
  exact absurd (he.adj_unique hax.symm hxb)
    ((List.nodup_append.1 (List.nodup_append.1 hG.nodup).1).2.2 a (List.mem_of_getLast? ha) b
      (List.mem_cons_of_mem _ (List.mem_of_head? hb)))

/-- Four different numbers do not fit among three. -/
theorem not_four_among_three {a b c d x y z : ℕ} (ha : a = x ∨ a = y ∨ a = z)
    (hb : b = x ∨ b = y ∨ b = z) (hc : c = x ∨ c = y ∨ c = z) (hd : d = x ∨ d = y ∨ d = z)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    False := by
  have hsub : ({a, b, c, d} : Finset ℕ) ⊆ {x, y, z} := by
    simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton]
    exact ⟨ha, hb, hc, hd⟩
  have h3 := (card_le_card hsub).trans card_le_three
  rw [card_insert_of_notMem (by simp [hab, hac, had]),
    card_insert_of_notMem (by simp [hbc, hbd]), card_pair hcd] at h3
  omega

/-- An interior row of square three, its pair column `i` towards `t`, its two neighbours `e₁` and
`e₂`, and its two other columns `c₁` and `c₂`, with no row undoing a growth. -/
structure SplitData (v : ℕ → ℕ → ℤ) (R C : Finset ℕ) (i s t e₁ e₂ c₁ c₂ : ℕ) : Prop where
  /-- A configuration. -/
  config : IsConfig v R C
  /-- What is left is irreducible. -/
  irreducible : Irreducible v (R.erase s) (C.erase i)
  /-- The column `i`. -/
  pair : IsPairCol v R C i s t
  /-- The split row has square three. -/
  three : ip v C s s = 3
  /-- The other row of the column has square at least three. -/
  three' : 3 ≤ ip v C t t
  /-- The first neighbour. -/
  adj₁ : Adj v R C s e₁
  /-- The second neighbour. -/
  adj₂ : Adj v R C s e₂
  /-- They differ. -/
  adj_ne : e₁ ≠ e₂
  /-- The first further column. -/
  col₁ : c₁ ∈ C.erase i
  /-- The second further column. -/
  col₂ : c₂ ∈ C.erase i
  /-- They differ. -/
  col_ne : c₁ ≠ c₂
  /-- The first entry is a unit. -/
  sq₁ : v s c₁ * v s c₁ = 1
  /-- The second entry is a unit. -/
  sq₂ : v s c₂ * v s c₂ = 1
  /-- There is no further entry. -/
  eq_zero : ∀ l ∈ C.erase i, l ≠ c₁ → l ≠ c₂ → v s l = 0
  /-- The rows lie on one path. -/
  exists_isStd : ∃ Z, IsStd v R C Z
  /-- No row undoes a growth. -/
  no_grow : ¬ ∃ i s t, IsGrow v R C i s t

namespace SplitData

variable {e₁ e₂ c₁ c₂ : ℕ} (hd : SplitData v R C i s t e₁ e₂ c₁ c₂)
include hd

/-- What is left is a configuration. -/
theorem config' : IsConfig v (R.erase s) (C.erase i) :=
  hd.pair.isConfig_drop hd.config hd.three'

/-- The two further columns can be exchanged. -/
theorem swap : SplitData v R C i s t e₁ e₂ c₂ c₁ :=
  { hd with
    col₁ := hd.col₂, col₂ := hd.col₁, col_ne := hd.col_ne.symm, sq₁ := hd.sq₂, sq₂ := hd.sq₁
    eq_zero := fun l hl a b => hd.eq_zero l hl b a }

/-- The products of the split row with the others through the two columns. -/
theorem dot_eq {y : ℕ} :
    v s c₁ * v y c₁ + v s c₂ * v y c₂ = ip v C s y - v s i * v y i := by
  rw [← ip_erase hd.pair.mem, ip, sum_eq_add c₁ c₂ hd.col_ne
    (fun l hl hne => by rw [hd.eq_zero l hl hne.1 hne.2, zero_mul])
    (fun hh => absurd hd.col₁ hh) (fun hh => absurd hd.col₂ hh)]

/-- A row other than the neighbours and `t` has no product. -/
theorem dot_zero {y : ℕ} (hy : y ∈ R.erase s) (h1 : y ≠ e₁) (h2 : y ≠ e₂) (ht : y ≠ t) :
    v s c₁ * v y c₁ + v s c₂ * v y c₂ = 0 := by
  obtain ⟨hys, hyR⟩ := mem_erase.1 hy
  rw [hd.dot_eq, hd.config.ip_eq_zero_of_not_adj hd.pair.left_mem hyR hys.symm fun ha =>
    (hd.adj₁.eq_or_eq hd.adj₂ ha hd.adj_ne).elim h1 h2, hd.pair.eq_zero y hyR hys ht]
  ring

/-- A neighbour other than `t` has product `-1`. -/
theorem dot_adj {y : ℕ} (ha : Adj v R C s y) (ht : y ≠ t) :
    v s c₁ * v y c₁ + v s c₂ * v y c₂ = -1 := by
  rw [hd.dot_eq, ha.spec.2.2.2.1, hd.pair.eq_zero y ha.spec.2.1 ha.spec.2.2.1.symm ht]
  ring

/-- The product with `t` is a unit when it is no neighbour, and `-2` when it is one. -/
theorem dot_right :
    (¬ Adj v R C s t → (v s c₁ * v t c₁ + v s c₂ * v t c₂) ^ 2 = 1) ∧
    (Adj v R C s t → v s c₁ * v t c₁ + v s c₂ * v t c₂ = -2) := by
  constructor
  · intro hn
    rw [hd.dot_eq, hd.config.ip_eq_zero_of_not_adj hd.pair.left_mem hd.pair.right_mem hd.pair.ne hn]
    rcases mul_self_eq_one_iff.1 hd.pair.left_sq with a | a <;>
      rcases mul_self_eq_one_iff.1 hd.pair.right_sq with b | b <;> simp [a, b]
  · intro ha
    have hne := hd.config.col_neighbours hd.pair.mem ha fun r hr a b => hd.pair.eq_zero r hr a b
    rw [hd.dot_eq, ha.spec.2.2.2.1]
    rcases mul_self_eq_one_iff.1 hd.pair.left_sq with a | a <;>
      rcases mul_self_eq_one_iff.1 hd.pair.right_sq with b | b <;>
      simp_all

/-- An end of square two of a column with two entries, away from the neighbours, is `t` if `s`
does not meet that column. -/
theorem outer_two {k a b : ℕ} (hp : IsPairCol v (R.erase s) (C.erase i) k a b)
    (hk : v s k = 0) (hend : IsEnd v (R.erase s) (C.erase i) a)
    (hn : ¬ Adj v (R.erase s) (C.erase i) a b) (ha2 : ip v (C.erase i) a a = 2)
    (hb3 : 3 ≤ ip v (C.erase i) b b) : a = e₁ ∨ a = e₂ ∨ a = t := by
  by_contra hcon
  push Not at hcon
  obtain ⟨has, haR⟩ := mem_erase.1 hp.left_mem
  obtain ⟨hbs, hbR⟩ := mem_erase.1 hp.right_mem
  obtain ⟨hki, hkC⟩ := mem_erase.1 hp.mem
  refine hd.no_grow ⟨k, a, b,
    { mem := hkC, left_mem := haR, right_mem := hbR, ne := hp.ne,
      left_sq := hp.left_sq, right_sq := hp.right_sq, eq_zero := fun r hr x y => ?_,
      left_two := ?_, right_three := ?_, isEnd := ?_, not_adj := ?_ }⟩
  · by_cases hrs : r = s
    · exact hrs ▸ hk
    · exact hp.eq_zero r (mem_erase.2 ⟨hrs, hr⟩) x y
  · rw [hd.pair.ip_self_drop hp.left_mem, if_neg hcon.2.2] at ha2
    linarith
  · rw [hd.pair.ip_self_drop hp.right_mem] at hb3
    split_ifs at hb3 <;> linarith
  · have hns : ∀ y, Adj v R C a y → y ≠ s := fun y hy e =>
      (hd.adj₁.eq_or_eq hd.adj₂ (e ▸ hy).symm hd.adj_ne).elim hcon.1 hcon.2.1
    exact isEnd_of_adj_unique haR fun x y hx hy => hend.adj_unique
      (hd.pair.adj_drop_iff.2 ⟨hx, has, hns x hx⟩) (hd.pair.adj_drop_iff.2 ⟨hy, has, hns y hy⟩)
  · exact fun ha => hn (hd.pair.adj_drop_iff.2 ⟨ha, has, hbs⟩)

/-- The two neighbours lie in different paths. -/
theorem mem_left_or (hG : IsGrown v (R.erase s) (C.erase i) g f X Y P) :
    (e₁ ∈ X ∧ e₂ ∈ Y) ∨ (e₁ ∈ Y ∧ e₂ ∈ X) := by
  have hR := (hG.eq_of_irreducible hd.config' hd.irreducible).1
  have hmem : ∀ {e}, Adj v R C s e → e ∈ X ∨ e ∈ Y := fun {e} he => by
    have he' : e ∈ R.erase s := mem_erase.2 ⟨he.spec.2.2.1.symm, he.spec.2.1⟩
    rw [← hR, List.mem_toFinset, List.mem_append] at he'
    exact he'
  have same : ∀ {g f X Y}, IsGrown v (R.erase s) (C.erase i) g f X Y P → e₁ ∈ X → e₂ ∈ X →
      False := fun {g f X Y} hG h1 h2 => by
    have := lt_iff_lt_of_isChain hG.chain_left (s := s) (fun hm =>
      (mem_erase.1 (hG.mem_rows s (List.mem_append_left _ hm))).1 rfl) e₁ h1 e₂ h2
    have := hd.adj_ne
    rcases hd.adj₁ with ⟨a, -⟩ | ⟨a, -⟩ <;> rcases hd.adj₂ with ⟨b, -⟩ | ⟨b, -⟩ <;> omega
  rcases hmem hd.adj₁ with h1 | h1 <;> rcases hmem hd.adj₂ with h2 | h2
  exacts [(same hG h1 h2).elim, .inl ⟨h1, h2⟩, .inr ⟨h1, h2⟩, (same hG.symm h1 h2).elim]

/-- The split does not leave two single rows. -/
theorem right_three_of_left_two {u u' : ℕ} {X Y : List ℕ}
    (hG : IsGrown v (R.erase s) (C.erase i) g f (u :: X) (u' :: Y) P)
    (hu : ip v (C.erase i) u u = 2) : 3 ≤ ip v (C.erase i) u' u' := by
  by_contra hlt
  have hu' : ip v (C.erase i) u' u' = 2 := by
    have := hd.config'.two_le u' (hG.mem_rows u' (by simp))
    omega
  have hg := hG.grow
  rw [wts_cons u, wts_cons u', hu, hu'] at hg
  obtain ⟨hX, hY⟩ := hg.eq_base
  obtain rfl : X = [] := by simpa [wts] using hX
  obtain rfl : Y = [] := by simpa [wts] using hY
  have hp := hG.near u rfl u' rfl
  have hq := hG.far u rfl u' rfl
  obtain ⟨hR, hP, -⟩ := hG.eq_of_irreducible hd.config' hd.irreducible
  have hcols : ∀ l ∈ C.erase i, l = g ∨ l = f := fun l hl => by
    have hsub : ({g, f} : Finset ℕ) ⊆ P := by simp [insert_subset_iff, hG.near_mem, hG.far_mem]
    have := eq_of_subset_of_card_le hsub (by rw [hG.card_eq, card_pair hG.ne]; rfl)
    rw [← hP, ← this] at hl
    simpa using hl
  have heven : ∀ y, y = u ∨ y = u' → Even (v s c₁ * v y c₁ + v s c₂ * v y c₂) := fun y hy => by
    have unit : ∀ c ∈ C.erase i, v y c * v y c = 1 := fun c hc => by
      rcases hcols c hc with rfl | rfl <;> rcases hy with rfl | rfl
      exacts [hp.left_sq, hp.right_sq, hq.left_sq, hq.right_sq]
    rcases mul_self_eq_one_iff.1 hd.sq₁ with a | a <;>
      rcases mul_self_eq_one_iff.1 hd.sq₂ with b | b <;>
      rcases mul_self_eq_one_iff.1 (unit c₁ hd.col₁) with c | c <;>
      rcases mul_self_eq_one_iff.1 (unit c₂ hd.col₂) with d | d <;>
      rw [a, b, c, d] <;> decide
  have odd : ∀ {e}, Adj v R C s e → e ≠ t → False := fun {e} he het => by
    have he' : e ∈ R.erase s := mem_erase.2 ⟨he.spec.2.2.1.symm, he.spec.2.1⟩
    rw [← hR, List.mem_toFinset] at he'
    have := heven e (by simpa using he')
    rw [hd.dot_adj he het] at this
    exact absurd this (by decide)
  by_cases h1 : e₁ = t
  · exact odd hd.adj₂ fun h2 => hd.adj_ne (h1.trans h2.symm)
  · exact odd hd.adj₁ h1

/-- Four rows `u, x, s, t` of squares `2, 2, 3, 4`. -/
theorem shape_four_rows {u e : ℕ}
    (hG : IsGrown v (R.erase s) (C.erase i) c₁ f [u, e] [t] P)
    (hu : ip v (C.erase i) u u = 2) (hx2 : ip v (C.erase i) e e = 2) (he : Adj v R C s e)
    (hu'adj : Adj v R C s t) (huj : v u c₂ * v u c₂ = 1) (hu'j : v t c₂ * v t c₂ = 1)
    (hsf : v s f = 0) : IsShapeMinusOne v R C := by
  obtain ⟨hR, hP, -⟩ := hG.eq_of_irreducible hd.config' hd.irreducible
  have hp := hG.near u rfl t rfl
  have hfar := hG.far e rfl t rfl
  have hux : Adj v (R.erase s) (C.erase i) u e := (List.isChain_cons.1 hG.chain_left).1 e rfl
  have hxR := hfar.left_mem
  have hxu' := hfar.ne
  have hu'R := hp.right_mem
  have hfC := hfar.mem
  have hfg := hG.ne.symm
  have hfj : f ≠ c₂ := fun e' => by
    rcases hfar.eq_or_eq hp.left_mem (e' ▸ fun x => by simp [x] at huj) with a | a
    exacts [hux.spec.2.2.1 a, hp.ne a]
  have huu : ip v C u u = 2 := by
    rw [← hu, hd.pair.ip_self_drop hp.left_mem, if_neg hp.ne, sub_zero]
  have hy4 : ip v C t t = 4 := by
    have hg := hG.grow
    rw [wts_cons u, wts_cons e, wts_nil, hu, hx2] at hg
    have := hg.eq_replicate_three
    simp only [wts_cons, wts_nil, show ((2 : ℤ) - 2).toNat = 0 from rfl, List.replicate_zero,
      List.nil_append, List.cons.injEq, and_true] at this
    rw [hd.pair.ip_self_drop hu'R, if_pos rfl] at this
    linarith
  have hee : ip v C e e = 2 := by
    rw [← hx2, hd.pair.ip_self_drop hxR, if_neg hxu', sub_zero]
  have hus := (mem_erase.1 hp.left_mem).1
  have hstd : IsStd v R C [u, e, s, t] := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨(hd.pair.adj_drop_iff.1 hux).1, he.symm, hu'adj⟩
    · have := hux.spec.2.2.1
      have := hp.ne
      have := hd.pair.ne
      have := he.spec.2.2.1
      simp
      omega
    · rw [← insert_erase hd.pair.left_mem, ← hR]
      ext w
      simp
      tauto
  have hcols : ∀ k ∈ C, k = i ∨ k = c₁ ∨ k = c₂ ∨ k = f := fun k hk => by
    refine or_iff_not_imp_left.2 fun hki => ?_
    have hk' : k ∈ C.erase i := mem_erase.2 ⟨hki, hk⟩
    have hsub : ({c₁, c₂, f} : Finset ℕ) ⊆ C.erase i := by
      simp [insert_subset_iff, hd.col₁, hd.col₂, hfC]
    have hcard : (C.erase i).card = 3 := by
      rw [← hP, hG.card_eq]
      rfl
    have h3 : ({c₁, c₂, f} : Finset ℕ).card = 3 := by
      rw [card_insert_of_notMem (by simp [hd.col_ne, hfg.symm]), card_pair hfj.symm]
    have := eq_of_subset_of_card_le hsub (by omega)
    rw [← this] at hk'
    simpa using hk'
  obtain ⟨hfi, hfC0⟩ := mem_erase.1 hfC
  refine .inr (.inl ⟨u, e, s, t, [], [], i, f,
    { isStd := hstd
      twos := by simp
      weight := by rw [hd.three]; rfl
      pairLast := by rintro _ ⟨⟩; exact hd.pair
      pairOther := ⟨hfC0, mem_of_mem_erase hfar.left_mem, mem_of_mem_erase hfar.right_mem,
        hfar.ne, hfar.left_sq, hfar.right_sq, fun r hr a b => by
          by_cases hrs : r = s
          · exact hrs ▸ hsf
          · exact hfar.eq_zero r (mem_erase.2 ⟨hrs, hr⟩) a b⟩
      only := fun k a b hk => ?_ }, by rw [huu]; rfl, hee, hy4, by simp⟩)
  have hsk : ∀ c, v s c * v s c = 1 → v u c * v u c = 1 → v t c * v t c = 1 → k ≠ c := by
    rintro c h1' h2' h3' rfl
    have a1 := hk.eq_or_eq hd.pair.left_mem fun x => by simp [x] at h1'
    have a2 := hk.eq_or_eq (mem_of_mem_erase hp.left_mem) fun x => by simp [x] at h2'
    have a3 := hk.eq_or_eq (mem_of_mem_erase hu'R) fun x => by simp [x] at h3'
    have := hp.ne
    have := hd.pair.ne
    omega
  rcases hcols k hk.mem with e' | e' | e' | e'
  · exact .inl e'
  · exact absurd e' (hsk c₁ hd.sq₁ hp.left_sq hp.right_sq)
  · exact absurd e' (hsk c₂ hd.sq₂ huj hu'j)
  · exact .inr e'

/-- The string `(2, 2, 3, 4)`, when the further units of `s` are the two columns of an end of
square two. -/
theorem shape_both {u u' : ℕ} {X Y : List ℕ}
    (hG : IsGrown v (R.erase s) (C.erase i) g f (u :: X) (u' :: Y) P)
    (hu : ip v (C.erase i) u u = 2) (h1 : c₁ = g) (h2 : v u c₂ ≠ 0) :
    IsShapeMinusOne v R C := by
  subst h1
  have hu'3 := hd.right_three_of_left_two hG hu
  have h' := hd.config'
  obtain ⟨hR, hP, -⟩ := hG.eq_of_irreducible h' hd.irreducible
  have hnd := List.nodup_append.1 hG.nodup
  have hp := hG.near u rfl u' rfl
  have hnadj : ¬ Adj v (R.erase s) (C.erase i) u u' := fun ha =>
    hG.not_samePath List.mem_cons_self List.mem_cons_self ha.spec.2.2.2.2
  obtain ⟨j, hj, hjg, huj, hu'j, hsum, h0, hnb, hzero⟩ := hp.exists_other h' hu hnadj
  obtain rfl : c₂ = j := by_contra fun e => h2 (h0 c₂ hd.col₂ hd.col_ne.symm e)
  have hu'R := hG.mem_rows u' (by simp)
  obtain ⟨X', x, rfl⟩ : ∃ X' x, X = x :: X' := by
    rcases X with _ | ⟨x, X'⟩
    · have hg := hG.grow
      rw [wts_cons u, hu, wts_nil] at hg
      have := hg.eq_replicate
      simp only [wts_cons, show ((2 : ℤ) - 1).toNat = 1 from rfl, List.replicate_one,
        List.cons.injEq] at this
      omega
    · exact ⟨X', x, rfl⟩
  have hux : Adj v (R.erase s) (C.erase i) u x := (List.isChain_cons.1 hG.chain_left).1 x rfl
  obtain ⟨hxu', hxj⟩ := hnb x hux
  have hxR := hux.spec.2.1
  have hxg : v x c₁ = 0 := hp.eq_zero x hxR hux.spec.2.2.1.symm hxu'
  have hxdot : (v s c₁ * v x c₁ + v s c₂ * v x c₂) ^ 2 = 1 := by
    rw [hxg, mul_zero, zero_add]
    rcases mul_self_eq_one_iff.1 hd.sq₂ with a | a <;>
      rcases mul_self_eq_one_iff.1 huj with b | b <;> rw [a] <;> rw [b] at hxj <;>
      nlinarith [hxj]
  -- the product with `u'` is even
  have hmem3 : ∀ e, Adj v R C s e ∨ e = t → e ∈ R.erase s →
      v s c₁ * v e c₁ + v s c₂ * v e c₂ ≠ 0 → e = u ∨ e = u' ∨ e = x := fun e _ he hne => by
    by_contra hcon
    push Not at hcon
    refine hne ?_
    rw [hp.eq_zero e he hcon.1 hcon.2.1, hzero e he hcon.1 hcon.2.1 fun ha => ?_]
    · ring
    · exact hcon.2.2 ((hG.isEnd_head).adj_unique ha hux)
  have he₁ : e₁ ∈ R.erase s := mem_erase.2 ⟨hd.adj₁.spec.2.2.1.symm, hd.adj₁.spec.2.1⟩
  have he₂ : e₂ ∈ R.erase s := mem_erase.2 ⟨hd.adj₂.spec.2.2.1.symm, hd.adj₂.spec.2.1⟩
  have hne0 : ∀ e, Adj v R C s e → v s c₁ * v e c₁ + v s c₂ * v e c₂ ≠ 0 := fun e he => by
    by_cases het : e = t
    · subst het; rw [hd.dot_right.2 he]; norm_num
    · rw [hd.dot_adj he het]; norm_num
  have hE₁ := hmem3 e₁ (.inl hd.adj₁) he₁ (hne0 e₁ hd.adj₁)
  have hE₂ := hmem3 e₂ (.inl hd.adj₂) he₂ (hne0 e₂ hd.adj₂)
  -- one of them is `u'`
  obtain ⟨hu'adj, e, he, heu⟩ : Adj v R C s u' ∧ ∃ e, Adj v R C s e ∧ (e = u ∨ e = x) := by
    have notboth : ∀ {a b}, (a = u ∨ a = x) → (b = u ∨ b = x) → a ∈ u :: x :: X' ∧
        b ∈ u :: x :: X' := fun ha hb => by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
    rcases hd.mem_left_or hG with ⟨hX, hY⟩ | ⟨hY, hX⟩
    · have hu2 : e₂ = u' := by
        rcases hE₂ with e | e | e
        · exact absurd (e ▸ hY) fun hm => hnd.2.2 u List.mem_cons_self u hm rfl
        · exact e
        · exact absurd (e ▸ hY) fun hm => hnd.2.2 x (by simp) x hm rfl
      refine ⟨hu2 ▸ hd.adj₂, e₁, hd.adj₁, ?_⟩
      rcases hE₁ with e | e | e
      exacts [.inl e, absurd (e ▸ hX) fun hm => hnd.2.2 u' hm u' List.mem_cons_self rfl, .inr e]
    · have hu1 : e₁ = u' := by
        rcases hE₁ with e | e | e
        · exact absurd (e ▸ hY) fun hm => hnd.2.2 u List.mem_cons_self u hm rfl
        · exact e
        · exact absurd (e ▸ hY) fun hm => hnd.2.2 x (by simp) x hm rfl
      refine ⟨hu1 ▸ hd.adj₁, e₂, hd.adj₂, ?_⟩
      rcases hE₂ with e | e | e
      exacts [.inl e, absurd (e ▸ hX) fun hm => hnd.2.2 u' hm u' List.mem_cons_self rfl, .inr e]
  have evenU : ∀ y, v y c₁ * v y c₁ = 1 → v y c₂ * v y c₂ = 1 →
      Even (v s c₁ * v y c₁ + v s c₂ * v y c₂) := fun y a b => by
    rcases mul_self_eq_one_iff.1 hd.sq₁ with p | p <;>
      rcases mul_self_eq_one_iff.1 hd.sq₂ with q | q <;>
      rcases mul_self_eq_one_iff.1 a with c | c <;> rcases mul_self_eq_one_iff.1 b with d | d <;>
      rw [p, q, c, d] <;> decide
  obtain rfl : u' = t := by
    by_contra hne
    have := evenU u' hp.right_sq hu'j
    rw [hd.dot_adj hu'adj hne] at this
    exact absurd this (by decide)
  obtain rfl : e = x := by
    refine heu.resolve_left fun e' => ?_
    subst e'
    have := evenU e hp.left_sq huj
    rw [hd.dot_adj he hp.ne] at this
    exact absurd this (by decide)
  -- `e` is the other end of its path
  have hX' : X' = [] := by
    by_contra hne
    obtain ⟨z, X'', rfl⟩ := List.exists_cons_of_ne_nil hne
    have hez := (List.isChain_cons.1 (List.isChain_cons.1 hG.chain_left).2).1 z rfl
    have := (hd.pair.isEnd_drop_of_adj he).adj_unique hez hux.symm
    subst this
    exact (List.nodup_cons.1 hnd.1).1 (by simp)
  subst hX'
  have hfg : f ≠ c₁ := hG.ne.symm
  have hfj : f ≠ c₂ := fun e' => by
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1
      (mt List.getLast?_eq_none_iff.1 (List.cons_ne_nil u' Y))
    have hfar := hG.far e rfl y hy
    rcases hfar.eq_or_eq hp.left_mem (e' ▸ fun x => by simp [x] at huj) with a | a
    · exact hux.spec.2.2.1 a
    · exact hnd.2.2 u List.mem_cons_self y (List.mem_of_getLast? hy) a
  have hfC : f ∈ C.erase i := hG.subset hG.far_mem
  have hsf : v s f = 0 := hd.eq_zero f hfC hfg hfj
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1
    (mt List.getLast?_eq_none_iff.1 (List.cons_ne_nil u' Y))
  have hfar := hG.far e rfl y hy
  obtain ⟨lY, hlY⟩ : ∃ l, (u' :: Y).reverse = y :: l :=
    List.head?_eq_some_iff.1 (by rwa [List.head?_reverse])
  have hrev := hG.reverse
  have hrX : [u, e].reverse = e :: [u] := rfl
  rw [hlY, hrX] at hrev
  have hx2 : ip v (C.erase i) e e = 2 := by
    by_contra hne
    have hy2 : ip v (C.erase i) y y = 2 := by
      have := hrev.grow.head_two
      simpa [hne] using this
    have hx3 : 3 ≤ ip v (C.erase i) e e := by have := h'.two_le e hxR; omega
    have hnye : ¬ Adj v (R.erase s) (C.erase i) y e := fun ha =>
      hG.not_samePath (List.mem_cons_of_mem _ List.mem_cons_self) (List.mem_of_getLast? hy)
        ha.spec.2.2.2.2.symm
    have hyu : y ≠ u' := fun c => by rw [c] at hy2; omega
    rcases hd.outer_two hfar.symm hsf hrev.symm.isEnd_head hnye hy2 hx3 with a | a | a
    · rcases hd.adj₁.eq_or_eq hu'adj he (a ▸ hyu) with b | b
      · exact hfar.ne (b.trans a.symm)
      · exact hxu' b
    · rcases hd.adj₂.eq_or_eq hu'adj he (a ▸ hyu) with b | b
      · exact hfar.ne (b.trans a.symm)
      · exact hxu' b
    · rw [a] at hy2; omega
  have hY : Y = [] := by
    have hg := hG.grow
    rw [wts_cons u, wts_cons e, wts_nil, hu, hx2] at hg
    have := congrArg List.length hg.eq_replicate_three
    simpa [wts] using this
  subst hY
  exact hd.shape_four_rows hG hu hx2 he hu'adj huj hu'j hsf

/-- At an end of square two with column `g`: its other column, and the split row meets one of
the two. -/
theorem exists_col {u u' : ℕ} {X Y : List ℕ}
    (hG : IsGrown v (R.erase s) (C.erase i) g f (u :: X) (u' :: Y) P)
    (hu : ip v (C.erase i) u u = 2) :
    ∃ j ∈ C.erase i, j ≠ g ∧ j ≠ f ∧ v u j * v u j = 1 ∧ v u' j * v u' j = 1 ∧
      (∀ l ∈ C.erase i, l ≠ g → l ≠ j → v u l = 0) ∧
      (∀ r, Adj v (R.erase s) (C.erase i) u r → r ≠ u' ∧ v r j * v r j = 1) ∧
      (∀ r ∈ R.erase s, r ≠ u → r ≠ u' → ¬ Adj v (R.erase s) (C.erase i) u r → v r j = 0) ∧
      (v s g ≠ 0 ∨ v s j ≠ 0) := by
  have h' := hd.config'
  have hp := hG.near u rfl u' rfl
  have hu'3 := hd.right_three_of_left_two hG hu
  have hnadj : ¬ Adj v (R.erase s) (C.erase i) u u' := fun ha =>
    hG.not_samePath List.mem_cons_self List.mem_cons_self ha.spec.2.2.2.2
  obtain ⟨j, hj, hjg, huj, hu'j, -, h0, hnb, hzero⟩ := hp.exists_other h' hu hnadj
  have hnb' : ∀ r, Adj v (R.erase s) (C.erase i) u r → r ≠ u' ∧ v r j * v r j = 1 := fun r hr => by
    obtain ⟨hru, hm⟩ := hnb r hr
    refine ⟨hru, ?_⟩
    calc v r j * v r j = (v u j * v u j) * (v r j * v r j) := by rw [huj, one_mul]
      _ = (v u j * v r j) * (v u j * v r j) := by ring
      _ = 1 := by rw [hm]; ring
  obtain ⟨x, X', rfl⟩ : ∃ x X', X = x :: X' := by
    rcases X with _ | ⟨x, X'⟩
    · have hg := hG.grow
      rw [wts_cons u, hu, wts_nil] at hg
      have := hg.eq_replicate
      simp only [wts_cons, show ((2 : ℤ) - 1).toNat = 1 from rfl, List.replicate_one,
        List.cons.injEq] at this
      omega
    · exact ⟨x, X', rfl⟩
  have hux : Adj v (R.erase s) (C.erase i) u x := (List.isChain_cons.1 hG.chain_left).1 x rfl
  have hjf : j ≠ f := fun e => by
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1
      (mt List.getLast?_eq_none_iff.1 (List.cons_ne_nil u (x :: X')))
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1
      (mt List.getLast?_eq_none_iff.1 (List.cons_ne_nil u' Y))
    have hfar := hG.far a ha b hb
    have h1 := hfar.eq_or_eq hp.left_mem (e ▸ fun c => by simp [c] at huj)
    have hnd := List.nodup_append.1 hG.nodup
    rcases h1 with h1 | h1
    · rw [List.getLast?_cons_cons] at ha
      exact (List.nodup_cons.1 hnd.1).1 (h1 ▸ List.mem_of_getLast? ha)
    · exact hnd.2.2 u List.mem_cons_self b (List.mem_of_getLast? hb) h1
  refine ⟨j, hj, hjg, hjf, huj, hu'j, h0, hnb', hzero, ?_⟩
  by_contra hcon
  push Not at hcon
  have hdot : v s c₁ * v u c₁ + v s c₂ * v u c₂ = 0 := by
    have : ∀ c ∈ C.erase i, v s c * v u c = 0 := fun c hc => by
      by_cases e1 : c = g
      · rw [e1, hcon.1, zero_mul]
      by_cases e2 : c = j
      · rw [e2, hcon.2, zero_mul]
      rw [h0 c hc e1 e2, mul_zero]
    rw [this c₁ hd.col₁, this c₂ hd.col₂, add_zero]
  rcases hd.outer_two hp hcon.1 hG.isEnd_head hnadj hu hu'3 with e | e | e
  · by_cases het : u = t
    · rw [het] at hdot
      rw [hd.dot_right.2 (het ▸ e ▸ hd.adj₁)] at hdot
      norm_num at hdot
    · rw [hd.dot_adj (e ▸ hd.adj₁) het] at hdot
      norm_num at hdot
  · by_cases het : u = t
    · rw [het] at hdot
      rw [hd.dot_right.2 (het ▸ e ▸ hd.adj₂)] at hdot
      norm_num at hdot
    · rw [hd.dot_adj (e ▸ hd.adj₂) het] at hdot
      norm_num at hdot
  · rw [e] at hdot
    by_cases ha : Adj v R C s t
    · rw [hd.dot_right.2 ha] at hdot; norm_num at hdot
    · have := hd.dot_right.1 ha
      rw [hdot] at this
      norm_num at this

/-- A row with a single unit product is `t` or a neighbour, and is not both. -/
theorem unit_dot {y : ℕ} (hy : y ∈ R.erase s)
    (h : (v s c₁ * v y c₁ + v s c₂ * v y c₂) ^ 2 = 1) :
    (y = e₁ ∨ y = e₂ ∨ y = t) ∧ (y = t → ¬ Adj v R C s t) := by
  refine ⟨?_, fun e ha => ?_⟩
  · by_contra hcon
    push Not at hcon
    rw [hd.dot_zero hy hcon.1 hcon.2.1 hcon.2.2] at h
    norm_num at h
  · rw [e, hd.dot_right.2 ha] at h
    norm_num at h

/-- A row of nonzero product is `t` or a neighbour. -/
theorem mem_of_dot {y : ℕ} (hy : y ∈ R.erase s)
    (h : v s c₁ * v y c₁ + v s c₂ * v y c₂ ≠ 0) : y = e₁ ∨ y = e₂ ∨ y = t := by
  by_contra hcon
  push Not at hcon
  exact h (hd.dot_zero hy hcon.1 hcon.2.1 hcon.2.2)

/-- Of three rows with a product, two in one path: the one in the other path is a neighbour, and
of the two one is a neighbour and the other is `t`. -/
theorem three_rows {a b c : ℕ} (hG : IsGrown v (R.erase s) (C.erase i) g f X Y P) (ha : a ∈ X)
    (hb : b ∈ X) (hc : c ∈ Y) (hab : a ≠ b) (ma : a = e₁ ∨ a = e₂ ∨ a = t)
    (mb : b = e₁ ∨ b = e₂ ∨ b = t) (mc : c = e₁ ∨ c = e₂ ∨ c = t) :
    Adj v R C s c ∧ ((Adj v R C s a ∧ t = b) ∨ (Adj v R C s b ∧ t = a)) := by
  have hd' := (List.nodup_append.1 hG.nodup).2.2
  have h1 := hd' a ha c hc
  have h2 := hd' b hb c hc
  rcases hd.mem_left_or hG with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · have h3 := hd' a ha e₂ hy
    have h4 := hd' b hb e₂ hy
    have h5 := hd' e₁ hx c hc
    have h6 : c = e₂ ∧ ((a = e₁ ∧ t = b) ∨ (b = e₁ ∧ t = a)) := by omega
    obtain ⟨e, ⟨e', e''⟩ | ⟨e', e''⟩⟩ := h6
    exacts [⟨e ▸ hd.adj₂, .inl ⟨e' ▸ hd.adj₁, e''⟩⟩, ⟨e ▸ hd.adj₂, .inr ⟨e' ▸ hd.adj₁, e''⟩⟩]
  · have h3 := hd' a ha e₁ hy
    have h4 := hd' b hb e₁ hy
    have h5 := hd' e₂ hx c hc
    have h6 : c = e₁ ∧ ((a = e₂ ∧ t = b) ∨ (b = e₂ ∧ t = a)) := by omega
    obtain ⟨e, ⟨e', e''⟩ | ⟨e', e''⟩⟩ := h6
    exacts [⟨e ▸ hd.adj₁, .inl ⟨e' ▸ hd.adj₂, e''⟩⟩, ⟨e ▸ hd.adj₁, .inr ⟨e' ▸ hd.adj₂, e''⟩⟩]

/-- Only `i` and the untouched outer column have two entries. -/
theorem only_two {u u' k a b : ℕ} {X Y : List ℕ}
    (hG : IsGrown v (R.erase s) (C.erase i) c₁ f (u :: X) (u' :: Y) P)
    (hk : IsPairCol v R C k a b) : k = i ∨ k = f := by
  have hP := (hG.eq_of_irreducible hd.config' hd.irreducible).2.1
  have hp := hG.near u rfl u' rfl
  have hsX : ∀ z ∈ u :: X, z ≠ s := fun z hz =>
    (mem_erase.1 (hG.mem_rows z (List.mem_append_left _ hz))).1
  refine or_iff_not_imp_left.2 fun hki => by_contra fun hkf => ?_
  have hk' : k ∈ C.erase i := mem_erase.2 ⟨hki, hk.mem⟩
  by_cases hk1 : k = c₁
  · subst hk1
    have a1 := hk.eq_or_eq hd.pair.left_mem fun x => by simpa [x] using hd.sq₁
    have a2 := hk.eq_or_eq (mem_of_mem_erase hp.left_mem) fun x => by simpa [x] using hp.left_sq
    have a3 := hk.eq_or_eq (mem_of_mem_erase hp.right_mem) fun x => by
      simpa [x] using hp.right_sq
    have := hsX u List.mem_cons_self
    have := (mem_erase.1 hp.right_mem).1
    have := hp.ne
    omega
  obtain ⟨hcard, -⟩ := hG.other k (hP.symm ▸ hk') hk1 hkf
  have hsub : supp v (R.erase s) k ⊆ {a, b} := fun x hx => by
    obtain ⟨hx, hne⟩ := mem_supp.1 hx
    rcases hk.eq_or_eq (mem_of_mem_erase hx) hne with rfl | rfl <;> simp
  have := card_le_card hsub
  have := card_le_two (a := a) (b := b)
  omega

/-- The rows `u', w, s, M, t` of squares `k + 2, 2, 3, 2ᵏ, 4`. -/
theorem string_one {u u' w w' : ℕ} {X M' : List ℕ}
    (hG : IsGrown v (R.erase s) (C.erase i) c₁ f (u :: X) [u', w] P)
    (hM' : u :: X = M' ++ [w']) (hsw : Adj v R C s w) (hsu : Adj v R C s u) (ht : t = w')
    (hpf : IsPairCol v R C f w w') (honly : ∀ k a b, IsPairCol v R C k a b → k = i ∨ k = f)
    (hA : ip v C u' u' = M'.length + 2) (hB : ip v C w w = 2)
    (hw'3 : ip v (C.erase i) w' w' = 3) (hMtwo : ∀ z ∈ M', z ≠ t → ip v C z z = 2) :
    IsShapeMinusOne v R C := by
  obtain ⟨hR, -, -⟩ := hG.eq_of_irreducible hd.config' hd.irreducible
  have hnd := List.nodup_append.1 hG.nodup
  have hp := hG.near u rfl u' rfl
  have hfar := hG.far w' (by rw [hM']; simp) w (by rfl)
  have huu' : u ≠ u' := hp.ne
  have huw : u ≠ w := hnd.2.2 u List.mem_cons_self w (by simp)
  have hu'w : u' ≠ w := by
    have := hnd.2.1
    simp at this
    exact this
  have hrowsX : ∀ z ∈ u :: X, z ∈ R.erase s := fun z hz =>
    hG.mem_rows z (List.mem_append_left _ hz)
  have hsX : ∀ z ∈ u :: X, z ≠ s := fun z hz => (mem_erase.1 (hrowsX z hz)).1
  have hu's := (mem_erase.1 hp.right_mem).1
  have hws := (mem_erase.1 hfar.right_mem).1
  have hchX : (u :: X).IsChain (Adj v R C) :=
    hG.chain_left.imp fun _ _ ha => (hd.pair.adj_drop_iff.1 ha).1
  have hu'wadj : Adj v R C u' w :=
    (hd.pair.adj_drop_iff.1 ((List.isChain_cons.1 hG.chain_right).1 w rfl)).1
  have hnd4 : u' ∉ u :: X ∧ w ∉ u :: X :=
    ⟨fun hm => hnd.2.2 u' hm u' (by simp) rfl, fun hm => hnd.2.2 w hm w (by simp) rfl⟩
  have hrowsall : R = insert s (u :: X ++ [u', w]).toFinset := by
    rw [hR, insert_erase hd.pair.left_mem]
  have hM'w : w' ∉ M' := fun hm =>
    (List.nodup_append.1 (hM' ▸ hnd.1 : (M' ++ [w']).Nodup)).2.2 w' hm w'
      (List.mem_singleton_self w') rfl
  subst ht
  refine .inl ⟨u', w, s, t, M', [], f, i,
    { isStd := ?_
      twos := by simp
      weight := by rw [hB]; rfl
      pairLast := fun z hz => ?_
      pairOther := hd.pair
      only := fun k a b hk => (honly k a b hk).symm }, ?_, hd.three, ?_,
    fun z hz => hMtwo z hz fun e => hM'w (e ▸ hz)⟩
  · rw [List.append_nil, ← hM']
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.singleton_append, List.isChain_cons_cons]
      exact ⟨hu'wadj, hsw.symm, hsu, hchX⟩
    · simp only [List.singleton_append, List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨hu'w, hu's, huu'.symm, fun hm => hnd4.1 (List.mem_cons_of_mem _ hm)⟩,
        ⟨hws, huw.symm, fun hm => hnd4.2 (List.mem_cons_of_mem _ hm)⟩,
        ⟨(hsX u List.mem_cons_self).symm, fun hm => hsX s (List.mem_cons_of_mem _ hm) rfl⟩,
        List.nodup_cons.1 hnd.1⟩
    · rw [hrowsall]
      ext z
      simp
      tauto
  · rw [List.append_nil, ← List.cons_append, ← List.cons_append, List.getLast?_concat,
      Option.mem_some_iff] at hz
    exact hz ▸ hpf
  · exact hA
  · rw [hd.pair.ip_self_drop hfar.left_mem, if_pos rfl] at hw'3
    omega

/-- The rows `u', w, s, w', M, t` of squares `k + 3, 2, 3, 3, 2ᵏ, 3`. -/
theorem string_two {u u' w w' : ℕ} {X M' : List ℕ}
    (hG : IsGrown v (R.erase s) (C.erase i) c₁ f (u :: X) [u', w] P)
    (hM' : u :: X = M' ++ [w']) (hsw : Adj v R C s w) (hsw' : Adj v R C s w') (ht : t = u)
    (huw' : u ≠ w') (hu : ip v (C.erase i) u u = 2)
    (hpf : IsPairCol v R C f w w') (honly : ∀ k a b, IsPairCol v R C k a b → k = i ∨ k = f)
    (hA : ip v C u' u' = M'.length + 2) (hB : ip v C w w = 2)
    (hw'3 : ip v (C.erase i) w' w' = 3) (hMtwo : ∀ z ∈ M', z ≠ t → ip v C z z = 2) :
    IsShapeMinusOne v R C := by
  obtain ⟨hR, -, -⟩ := hG.eq_of_irreducible hd.config' hd.irreducible
  have hnd := List.nodup_append.1 hG.nodup
  have hp := hG.near u rfl u' rfl
  have hfar := hG.far w' (by rw [hM']; simp) w (by rfl)
  have huu' : u ≠ u' := hp.ne
  have huw : u ≠ w := hnd.2.2 u List.mem_cons_self w (by simp)
  have hu'w : u' ≠ w := by
    have := hnd.2.1
    simp at this
    exact this
  have hrowsX : ∀ z ∈ u :: X, z ∈ R.erase s := fun z hz =>
    hG.mem_rows z (List.mem_append_left _ hz)
  have hsX : ∀ z ∈ u :: X, z ≠ s := fun z hz => (mem_erase.1 (hrowsX z hz)).1
  have hu's := (mem_erase.1 hp.right_mem).1
  have hws := (mem_erase.1 hfar.right_mem).1
  have hchX : (u :: X).IsChain (Adj v R C) :=
    hG.chain_left.imp fun _ _ ha => (hd.pair.adj_drop_iff.1 ha).1
  have hu'wadj : Adj v R C u' w :=
    (hd.pair.adj_drop_iff.1 ((List.isChain_cons.1 hG.chain_right).1 w rfl)).1
  have hnd4 : u' ∉ u :: X ∧ w ∉ u :: X :=
    ⟨fun hm => hnd.2.2 u' hm u' (by simp) rfl, fun hm => hnd.2.2 w hm w (by simp) rfl⟩
  have hrowsall : R = insert s (u :: X ++ [u', w]).toFinset := by
    rw [hR, insert_erase hd.pair.left_mem]
  have huX : u ∉ X := (List.nodup_cons.1 hnd.1).1
  subst ht
  obtain ⟨M, rfl⟩ : ∃ M, M' = t :: M := by
    rcases M' with _ | ⟨a, M⟩
    · simp only [List.nil_append, List.cons.injEq] at hM'
      exact absurd hM'.1 huw'
    · rw [List.cons_append, List.cons.injEq] at hM'
      exact ⟨M, by rw [hM'.1]⟩
  have hM'' : X = M ++ [w'] := by simpa using hM'
  have htM : t ∉ M := fun hm => huX (hM'' ▸ List.mem_append_left _ hm)
  refine .inr (.inr ⟨u', w, s, w', t, M.reverse, [], i, f,
    { isStd := ?_
      twos := by simp
      weight := by rw [hd.three]; rfl
      pairLast := fun z hz => ?_
      pairOther := hpf
      only := honly }, ?_, hB, ?_, ?_,
    fun z hz => hMtwo z (List.mem_cons_of_mem _ (List.mem_reverse.1 hz))
      fun e => htM (e ▸ List.mem_reverse.1 hz)⟩)
  · have hrev : (t :: X).reverse = w' :: (M.reverse ++ [t]) := by simp [hM'']
    rw [List.append_nil, ← hrev]
    refine ⟨?_, ?_, ?_⟩
    · rw [hrev]
      simp only [List.cons_append, List.nil_append, List.isChain_cons_cons]
      refine ⟨hu'wadj, hsw.symm, hsw', ?_⟩
      rw [← hrev]
      exact List.isChain_reverse.2 (hchX.imp fun _ _ ha => ha.symm)
    · simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
        List.mem_reverse, not_or, List.nodup_reverse]
      exact ⟨⟨hu'w, hu's, huu'.symm, fun hm => hnd4.1 (List.mem_cons_of_mem _ hm)⟩,
        ⟨hws, huw.symm, fun hm => hnd4.2 (List.mem_cons_of_mem _ hm)⟩,
        ⟨(hsX t List.mem_cons_self).symm, fun hm => hsX s (List.mem_cons_of_mem _ hm) rfl⟩,
        List.nodup_cons.1 hnd.1⟩
    · rw [hrowsall]
      ext z
      simp
      tauto
  · rw [List.append_nil, ← List.cons_append, ← List.cons_append, List.getLast?_concat,
      Option.mem_some_iff] at hz
    exact hz ▸ hd.pair
  · rw [hA, List.length_reverse, List.length_cons]
    push_cast
    ring
  · rw [hd.pair.ip_self_drop hfar.left_mem, if_neg huw'.symm, sub_zero] at hw'3
    exact hw'3
  · rw [hd.pair.ip_self_drop hp.left_mem, if_pos rfl] at hu
    omega


/-- The strings `(k + 2, 2, 3, 2ᵏ, 4)` and `(k + 3, 2, 3, 3, 2ᵏ, 3)`: the second path is `u', w`
with `w` of square two. -/
theorem shape_mixed {u u' w w' : ℕ} {X : List ℕ}
    (hG : IsGrown v (R.erase s) (C.erase i) g f (u :: X) [u', w] P)
    (hX : (u :: X).getLast? = some w') (hu : ip v (C.erase i) u u = 2)
    (hw : ip v (C.erase i) w w = 2) (h1 : c₁ = g) (hf : v s f = 0)
    (hwc : v w c₂ * v w c₂ = 1)
    (hw'c : v w' c₂ * v w' c₂ = 1)
    (hc₂ : ∀ r ∈ R.erase s, r ≠ w → r ≠ w' → r ≠ u' → v r c₂ = 0) :
    IsShapeMinusOne v R C := by
  subst h1
  have h' := hd.config'
  obtain ⟨hR, hP, -⟩ := hG.eq_of_irreducible h' hd.irreducible
  have hnd := List.nodup_append.1 hG.nodup
  have hp := hG.near u rfl u' rfl
  have hfar := hG.far w' hX w (by rfl)
  have huX : u ∉ X := (List.nodup_cons.1 hnd.1).1
  have hXne : X ≠ [] := by
    rintro rfl
    have hg := hG.grow
    rw [wts_cons u, wts_nil, hu] at hg
    have := congrArg List.length hg.eq_replicate
    simp [wts] at this
  have huw' : u ≠ w' := fun e => by
    obtain ⟨x, X', rfl⟩ := List.exists_cons_of_ne_nil hXne
    rw [List.getLast?_cons_cons] at hX
    exact huX (e ▸ List.mem_of_getLast? hX)
  have huu' : u ≠ u' := hp.ne
  have huw : u ≠ w := hnd.2.2 u List.mem_cons_self w (by simp)
  have hu'w : u' ≠ w := by
    have := hnd.2.1
    simp at this
    exact this
  have hu'w' : w' ≠ u' := hnd.2.2 w' (List.mem_of_getLast? hX) u' (by simp)
  have hw'w : w' ≠ w := hfar.ne
  have unit : ∀ {a b : ℤ}, a * a = 1 → b * b = 1 → (a * b) ^ 2 = 1 := fun {a b} ha hb => by
    rcases mul_self_eq_one_iff.1 ha with rfl | rfl <;>
      rcases mul_self_eq_one_iff.1 hb with rfl | rfl <;> norm_num
  have hdu : (v s c₁ * v u c₁ + v s c₂ * v u c₂) ^ 2 = 1 := by
    rw [hc₂ u hp.left_mem huw huw' huu', mul_zero, add_zero]
    exact unit hd.sq₁ hp.left_sq
  have hdw : (v s c₁ * v w c₁ + v s c₂ * v w c₂) ^ 2 = 1 := by
    rw [hp.eq_zero w hfar.right_mem huw.symm hu'w.symm, mul_zero, zero_add]
    exact unit hd.sq₂ hwc
  have hdw' : (v s c₁ * v w' c₁ + v s c₂ * v w' c₂) ^ 2 = 1 := by
    rw [hp.eq_zero w' hfar.left_mem huw'.symm hu'w', mul_zero, zero_add]
    exact unit hd.sq₂ hw'c
  obtain ⟨mu, ntu⟩ := hd.unit_dot hp.left_mem hdu
  obtain ⟨mw, ntw⟩ := hd.unit_dot hfar.right_mem hdw
  obtain ⟨mw', ntw'⟩ := hd.unit_dot hfar.left_mem hdw'
  have hadjne : ∀ {y}, Adj v R C s y → (y = t → ¬ Adj v R C s t) → y ≠ t := fun ha hn e =>
    hn e (e ▸ ha)
  obtain ⟨hsw, hrest⟩ : Adj v R C s w ∧
      ((Adj v R C s u ∧ t = w') ∨ (Adj v R C s w' ∧ t = u)) := by
    exact hd.three_rows hG List.mem_cons_self (List.mem_of_getLast? hX) (by simp) huw' mu mw' mw
  -- the weights
  have hrep : wts v (C.erase i) (u :: X) =
      List.replicate (ip v (C.erase i) u' u' - 2).toNat 2 ++ [3] := by
    have hg := hG.grow.symm
    rw [wts_cons u', wts_cons w, wts_nil, hw] at hg
    exact hg.eq_replicate_three
  obtain ⟨M', hM'⟩ : ∃ M', u :: X = M' ++ [w'] := List.getLast?_eq_some_iff.1 hX
  have hrep2 := hrep
  rw [hM', wts_append] at hrep2
  obtain ⟨hMrep, hw'3⟩ := List.append_inj' hrep2 rfl
  simp only [wts_cons, wts_nil, List.cons.injEq, and_true] at hw'3
  have hMlen := congrArg List.length hMrep
  simp only [wts, List.length_map, List.length_replicate] at hMlen
  have hu'2 := h'.two_le u' hp.right_mem
  have hrowsX : ∀ z ∈ u :: X, z ∈ R.erase s := fun z hz =>
    hG.mem_rows z (List.mem_append_left _ hz)
  have hMtwo : ∀ z ∈ M', z ≠ t → ip v C z z = 2 := fun z hz hzt => by
    have hm : ip v (C.erase i) z z ∈ wts v (C.erase i) M' := List.mem_map_of_mem hz
    rw [hMrep] at hm
    have := List.eq_of_mem_replicate hm
    rwa [hd.pair.ip_self_drop (hrowsX z (by rw [hM']; simp [hz])), if_neg hzt, sub_zero] at this
  have hsX : ∀ z ∈ u :: X, z ≠ s := fun z hz => (mem_erase.1 (hrowsX z hz)).1
  have hpf : IsPairCol v R C f w w' :=
    ⟨(mem_erase.1 hfar.mem).2, mem_of_mem_erase hfar.right_mem, mem_of_mem_erase hfar.left_mem,
      hfar.ne.symm, hfar.right_sq, hfar.left_sq, fun r hr a b => by
        by_cases hrs : r = s
        · exact hrs ▸ hf
        · exact hfar.eq_zero r (mem_erase.2 ⟨hrs, hr⟩) b a⟩
  have honly : ∀ k a b, IsPairCol v R C k a b → k = i ∨ k = f := fun k a b hk =>
    hd.only_two hG hk
  have hA : ip v C u' u' = ip v (C.erase i) u' u' := by
    rw [hd.pair.ip_self_drop hp.right_mem, if_neg ?_, sub_zero]
    rcases hrest with ⟨-, e⟩ | ⟨-, e⟩
    exacts [fun h => hu'w' (h.trans e).symm, fun h => huu' (h.trans e).symm]
  have hB : ip v C w w = 2 := by
    rw [← hw, hd.pair.ip_self_drop hfar.right_mem, if_neg ?_, sub_zero]
    rcases hrest with ⟨-, e⟩ | ⟨-, e⟩
    exacts [fun h => hw'w (h.trans e).symm, fun h => huw (h.trans e).symm]
  have hlen : ip v C u' u' = (M'.length : ℤ) + 2 := by rw [hA]; omega
  rcases hrest with ⟨hsu, ht⟩ | ⟨hsw', ht⟩
  · exact hd.string_one hG hM' hsw hsu ht hpf honly hlen hB hw'3 hMtwo
  · exact hd.string_two hG hM' hsw hsw' ht huw' hu hpf honly hlen hB hw'3 hMtwo

/-- The ends of square two are not in one path when `s` meets one column of each. -/
theorem not_same_path {g f j j' u u' w w' : ℕ} {X Y : List ℕ}
    (hG : IsGrown v (R.erase s) (C.erase i) g f (u :: X) (u' :: Y) P)
    (ha : (u :: X).getLast? = some w) (hb : (u' :: Y).getLast? = some w')
    (huj : v u' j * v u' j = 1) (hw'j : v w' j' * v w' j' = 1)
    (hzu : ∀ r ∈ R.erase s, r ≠ u → r ≠ u' → ¬ Adj v (R.erase s) (C.erase i) u r → v r j = 0)
    (hzw : ∀ r ∈ R.erase s, r ≠ w → r ≠ w' → ¬ Adj v (R.erase s) (C.erase i) w r → v r j' = 0)
    (hwu : w ≠ u) (hwu' : w ≠ u') (huw' : u ≠ w')
    (hc : c₁ = g ∨ c₁ = j) (hd' : c₂ = f ∨ c₂ = j')
    (hdu : (v s c₁ * v u c₁ + v s c₂ * v u c₂) ^ 2 = 1)
    (hdw : (v s c₁ * v w c₁ + v s c₂ * v w c₂) ^ 2 = 1) : False := by
  have hnd := List.nodup_append.1 hG.nodup
  have hp := hG.near u rfl u' rfl
  have hpw := hG.far w ha w' hb
  obtain ⟨mu, ntu⟩ := hd.unit_dot hp.left_mem hdu
  obtain ⟨mw, ntw⟩ := hd.unit_dot hpw.left_mem hdw
  have hu'c : v u' c₁ * v u' c₁ = 1 := by rcases hc with rfl | rfl; exacts [hp.right_sq, huj]
  have hw'd : v w' c₂ * v w' c₂ = 1 := by rcases hd' with rfl | rfl; exacts [hpw.right_sq, hw'j]
  have hwX : w ∈ u :: X := List.mem_of_getLast? ha
  have hw'Y : w' ∈ u' :: Y := List.mem_of_getLast? hb
  obtain ⟨e, e', hse, hse', heX, he'Y, hE₁, hE₂⟩ : ∃ e e', Adj v R C s e ∧ Adj v R C s e' ∧
      e ∈ u :: X ∧ e' ∈ u' :: Y ∧ (e₁ = e ∨ e₁ = e') ∧ (e₂ = e ∨ e₂ = e') := by
    rcases hd.mem_left_or hG with ⟨x, y⟩ | ⟨x, y⟩
    · exact ⟨e₁, e₂, hd.adj₁, hd.adj₂, x, y, .inl rfl, .inr rfl⟩
    · exact ⟨e₂, e₁, hd.adj₂, hd.adj₁, y, x, .inr rfl, .inl rfl⟩
  have mem3 : ∀ {y}, (y = e₁ ∨ y = e₂ ∨ y = t) → y = e ∨ y = e' ∨ y = t := fun hy => by omega
  have hne' : u ≠ e' := hnd.2.2 u List.mem_cons_self e' he'Y
  have hwe' : w ≠ e' := hnd.2.2 w hwX e' he'Y
  have huX' := mem3 mu
  have hwX' := mem3 mw
  have ht : t = u ∨ t = w := by omega
  have hnt : ¬ Adj v R C s t := by
    rcases ht with h | h
    exacts [ntu h.symm, ntw h.symm]
  have htX : t ∈ u :: X := by rcases ht with h | h <;> rw [h]; exacts [List.mem_cons_self, hwX]
  have he't : e' ≠ t := fun h => hnt (h ▸ hse')
  have hnone : ∀ y ∈ u' :: Y, v s c₁ * v y c₁ + v s c₂ * v y c₂ ≠ 0 → y = e' := fun y hy hne => by
    have := mem3 (hd.mem_of_dot (hG.mem_rows y (List.mem_append_right _ hy)) hne)
    have := hnd.2.2 e heX y hy
    have := hnd.2.2 t htX y hy
    omega
  have hnotc₂ : w' ≠ u' → v u' c₂ = 0 := fun hne => by
    rcases hd' with rfl | rfl
    · exact hpw.eq_zero u' hp.right_mem hwu'.symm hne.symm
    · refine hzw u' hp.right_mem hwu'.symm hne.symm fun hh => ?_
      exact hG.not_samePath hwX List.mem_cons_self hh.spec.2.2.2.2
  have hnotc₁ : w' ≠ u' → v w' c₁ = 0 := fun hne => by
    rcases hc with rfl | rfl
    · exact hp.eq_zero w' hpw.right_mem huw'.symm hne
    · refine hzu w' hpw.right_mem huw'.symm hne fun hh => ?_
      exact hG.not_samePath List.mem_cons_self hw'Y hh.spec.2.2.2.2
  by_cases hsame : w' = u'
  · -- a single row on the other side
    subst hsame
    have hY0 : Y = [] := by
      by_contra hne
      obtain ⟨y, l, rfl⟩ := List.exists_cons_of_ne_nil hne
      rw [List.getLast?_cons_cons] at hb
      exact (List.nodup_cons.1 hnd.2.1).1 (List.mem_of_getLast? hb)
    subst hY0
    obtain rfl : e' = w' := List.mem_singleton.1 he'Y
    have := hd.dot_adj hse' he't
    rcases mul_self_eq_one_iff.1 hd.sq₁ with p | p <;>
      rcases mul_self_eq_one_iff.1 hd.sq₂ with q | q <;>
      rcases mul_self_eq_one_iff.1 hu'c with r | r <;>
      rcases mul_self_eq_one_iff.1 hw'd with r' | r' <;> rw [p, q, r, r'] at this <;>
      norm_num at this
  · have a1 := hnone u' List.mem_cons_self (by
      rw [hnotc₂ hsame, mul_zero, add_zero]
      exact mul_ne_zero (fun x => by simpa [x] using hd.sq₁) fun x => by simp [x] at hu'c)
    have a2 := hnone w' hw'Y (by
      rw [hnotc₁ hsame, mul_zero, zero_add]
      exact mul_ne_zero (fun x => by simpa [x] using hd.sq₂) fun x => by simp [x] at hw'd)
    exact hsame (a2.trans a1.symm)

/-- The case of `col_ne_second` in which the first path is `u, x` with `x` last. -/
theorem col_ne_second_of_pair {g f u u' x w e e' : ℕ} {X' : List ℕ}
    (hG : IsGrown v (R.erase s) (C.erase i) g f (u :: x :: X') [u', w] P)
    (ha : (u :: x :: X').getLast? = some x) (hxc : v x c₁ * v x c₁ = 1)
    (hw'j : v x c₂ * v x c₂ = 1) (hzero : v s c₁ * v u' c₁ + v s c₂ * v u' c₂ = 0)
    (hse : Adj v R C s e) (hse' : Adj v R C s e') (heX : e ∈ u :: x :: X') (he'Y : e' ∈ [u', w])
    (hE : (e₁ = e ∧ e₂ = e') ∨ (e₁ = e' ∧ e₂ = e)) (mu : u = e₁ ∨ u = e₂ ∨ u = t)
    (mw : w = e₁ ∨ w = e₂ ∨ w = t) (ntu : u = t → ¬ Adj v R C s t)
    (ntw : w = t → ¬ Adj v R C s t) : False := by
  have hnd := List.nodup_append.1 hG.nodup
  have hux : Adj v (R.erase s) (C.erase i) u x := (List.isChain_cons.1 hG.chain_left).1 x rfl
  have hxu : u ≠ x := hux.spec.2.2.1
  have := hnd.2.2 u List.mem_cons_self e' he'Y
  have := hnd.2.2 e heX w (by simp)
  have := hnd.2.2 u List.mem_cons_self w (by simp)
  have := hnd.2.2 x (by simp) w (by simp)
  have heven : Even (v s c₁ * v x c₁ + v s c₂ * v x c₂) := by
    rcases mul_self_eq_one_iff.1 hd.sq₁ with p | p <;>
      rcases mul_self_eq_one_iff.1 hd.sq₂ with q | q <;>
      rcases mul_self_eq_one_iff.1 hxc with r | r <;>
      rcases mul_self_eq_one_iff.1 hw'j with r' | r' <;> rw [p, q, r, r'] <;> decide
  have hodd : ∀ {y}, Adj v R C s y → y = x → y = t := fun {y} hy hyx => by
    by_contra hyt
    rw [← hyx, hd.dot_adj hy hyt] at heven
    exact absurd heven (by decide)
  have htu' : t ≠ u' := fun h => by
    subst h
    by_cases hh : Adj v R C s t
    · rw [hd.dot_right.2 hh] at hzero; norm_num at hzero
    · have := hd.dot_right.1 hh
      rw [hzero] at this; norm_num at this
  have he'w : e' = w := by
    rcases (by simpa using he'Y : e' = u' ∨ e' = w) with h | h
    · subst h
      by_cases he't : e' = t
      · exact absurd he't.symm htu'
      · rw [hd.dot_adj hse' he't] at hzero; norm_num at hzero
    · exact h
  have heux : e = u ∨ e = x := by
    have : e ∈ [u, x] := by
      have hX' : X' = [] := by
        by_contra hne
        obtain ⟨y, l, rfl⟩ := List.exists_cons_of_ne_nil hne
        rw [List.getLast?_cons_cons, List.getLast?_cons_cons] at ha
        exact (List.nodup_cons.1 (List.nodup_cons.1 hnd.1).2).1 (List.mem_of_getLast? ha)
      simpa [hX'] using heX
    simpa using this
  have hwt : w ≠ t := fun h => ntw h (h ▸ he'w ▸ hse')
  rcases heux with h | h
  · -- `t` is neither `u` nor `w`
    have hut : u ≠ t := fun h' => ntu h' (h' ▸ h ▸ hse)
    have htdot : v s c₁ * v t c₁ + v s c₂ * v t c₂ ≠ 0 := by
      by_cases hh : Adj v R C s t
      · rw [hd.dot_right.2 hh]; norm_num
      · intro h0
        have := hd.dot_right.1 hh
        rw [h0] at this; norm_num at this
    have htR : t ∈ R.erase s := hd.pair.right_mem_drop
    rcases List.mem_append.1 ((List.mem_toFinset.1
      ((hG.eq_of_irreducible hd.config' hd.irreducible).1.symm ▸ htR))) with hm | hm
    · rcases List.mem_cons.1 hm with c | hm
      · exact hut c.symm
      have htx : t = x := by
        have hX' : X' = [] := by
          by_contra hne
          obtain ⟨y, l, rfl⟩ := List.exists_cons_of_ne_nil hne
          rw [List.getLast?_cons_cons, List.getLast?_cons_cons] at ha
          exact (List.nodup_cons.1 (List.nodup_cons.1 hnd.1).2).1 (List.mem_of_getLast? ha)
        simpa [hX'] using hm
      subst htx
      by_cases hh : Adj v R C s t
      · rcases hd.adj₁.eq_or_eq hd.adj₂ hh hd.adj_ne with c | c <;> omega
      · have h2 := hd.dot_right.1 hh
        obtain ⟨k, hk⟩ := heven
        rw [hk] at h2
        have h4 : (4 : ℤ) ∣ 1 := ⟨k * k, by rw [← h2]; ring⟩
        norm_num at h4
    · rcases (by simpa using hm : t = u' ∨ t = w) with c | c
      exacts [htu' c, hwt c.symm]
  · have hxt := hodd hse h
    rw [hxt] at h
    omega

/-- The row `s` does not meet the second column of `u` when `u', w` is a whole path. -/
theorem col_ne_second {g f u u' w w' : ℕ} {X : List ℕ}
    (hG : IsGrown v (R.erase s) (C.erase i) g f (u :: X) [u', w] P)
    (ha : (u :: X).getLast? = some w') (hu : ip v (C.erase i) u u = 2)
    (hw'3 : 3 ≤ ip v (C.erase i) w' w')
    (hnbu : ∀ r, Adj v (R.erase s) (C.erase i) u r → r ≠ u' ∧ v r c₁ * v r c₁ = 1)
    (huc : v u c₁ * v u c₁ = 1)
    (hwd : v w c₂ * v w c₂ = 1) (hw'j : v w' c₂ * v w' c₂ = 1)
    (hud : v u c₂ = 0) (hwc : v w c₁ = 0)
    (hc₂0 : ∀ r ∈ R.erase s, r ≠ w → r ≠ w' → r ≠ u' → v r c₂ = 0)
    (hzero : v s c₁ * v u' c₁ + v s c₂ * v u' c₂ = 0) : False := by
  have hnd := List.nodup_append.1 hG.nodup
  have hp := hG.near u rfl u' rfl
  have hfar := hG.far w' ha w rfl
  have hwY : w ∈ [u', w] := by simp
  have hu'w' : u' ≠ w' := fun h => hnd.2.2 w' (List.mem_of_getLast? ha) u' (by simp) h.symm
  have huw : u ≠ w := hnd.2.2 u List.mem_cons_self w hwY
  have huw' : u ≠ w' := fun e => by rw [← e] at hw'3; omega
  obtain ⟨x, X', rfl⟩ : ∃ x X', X = x :: X' := by
    rcases X with _ | ⟨x, X'⟩
    · exact absurd (Option.some.inj ha) huw'
    · exact ⟨x, X', rfl⟩
  have hux : Adj v (R.erase s) (C.erase i) u x := (List.isChain_cons.1 hG.chain_left).1 x rfl
  obtain ⟨hxu', hxc⟩ := hnbu x hux
  have hxR := hux.spec.2.1
  have hxu : u ≠ x := hux.spec.2.2.1
  have hxw : x ≠ w := hnd.2.2 x (by simp) w hwY
  have unit : ∀ {a b : ℤ}, a * a = 1 → b * b = 1 → (a * b) ^ 2 = 1 := fun {a b} ha hb => by
    rcases mul_self_eq_one_iff.1 ha with rfl | rfl <;>
      rcases mul_self_eq_one_iff.1 hb with rfl | rfl <;> norm_num
  obtain ⟨mu, ntu⟩ := hd.unit_dot hp.left_mem (by
    rw [hud, mul_zero, add_zero]; exact unit hd.sq₁ huc)
  obtain ⟨mw, ntw⟩ := hd.unit_dot hfar.right_mem (by
    rw [hwc, mul_zero, zero_add]; exact unit hd.sq₂ hwd)
  obtain ⟨e, e', hse, hse', heX, he'Y, hE⟩ : ∃ e e', Adj v R C s e ∧ Adj v R C s e' ∧
      e ∈ u :: x :: X' ∧ e' ∈ [u', w] ∧
      ((e₁ = e ∧ e₂ = e') ∨ (e₁ = e' ∧ e₂ = e)) := by
    rcases hd.mem_left_or hG with ⟨p, q⟩ | ⟨p, q⟩
    · exact ⟨e₁, e₂, hd.adj₁, hd.adj₂, p, q, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨e₂, e₁, hd.adj₂, hd.adj₁, q, p, .inr ⟨rfl, rfl⟩⟩
  have := hnd.2.2 u List.mem_cons_self e' he'Y
  have := hnd.2.2 e heX w (by simp)
  by_cases hxw' : x = w'
  · subst hxw'
    exact hd.col_ne_second_of_pair hG ha hxc hw'j hzero hse hse' heX he'Y hE mu mw ntu ntw
  · have hxd : v x c₂ = 0 := hc₂0 x hxR hxw hxw' hxu'
    obtain ⟨mx, ntx⟩ := hd.unit_dot hxR (by
      rw [hxd, mul_zero, add_zero]; exact unit hd.sq₁ hxc)
    have hw'nz : v w' c₁ = 0 → False := fun hz => by
      have m := hd.mem_of_dot hfar.left_mem (by
        rw [hz, mul_zero, zero_add]
        exact mul_ne_zero (fun p => by simpa [p] using hd.sq₂) fun p => by simp [p] at hw'j)
      exact not_four_among_three mu mx mw m hxu huw huw' hxw hxw' hfar.ne.symm
    by_cases hz : v w' c₁ = 0
    · exact hw'nz hz
    · -- `w'` would be the neighbour of `u`
      obtain ⟨j₂, -, -, -, -, -, h0, hnb, hzu⟩ := hp.exists_other hd.config' hu fun hh =>
        hG.not_samePath List.mem_cons_self List.mem_cons_self hh.spec.2.2.2.2
      obtain rfl : c₁ = j₂ := by
        by_contra hne
        by_cases hg : c₁ = g
        · exact (hp.eq_or_eq hfar.left_mem (hg ▸ hz)).elim huw'.symm hu'w'.symm
        · simp [h0 c₁ hd.col₁ hg hne] at huc
      exact hxw' (hG.isEnd_head.adj_unique hux
        (by_contra fun hno => hz (hzu w' hfar.left_mem huw'.symm hu'w'.symm hno)))

/-- When the product with `u'` vanishes one of the two strings is left. -/
theorem shape_cancel {g f j j' u u' w w' : ℕ} {X Y : List ℕ}
    (hG : IsGrown v (R.erase s) (C.erase i) g f (u :: X) (u' :: Y) P)
    (ha : (u :: X).getLast? = some w') (hb : (u' :: Y).getLast? = some w)
    (hu : ip v (C.erase i) u u = 2) (hw2 : ip v (C.erase i) w w = 2)
    (hu'3 : 3 ≤ ip v (C.erase i) u' u') (hw'3 : 3 ≤ ip v (C.erase i) w' w')
    (huj : v u j * v u j = 1) (hu'j : v u' j * v u' j = 1)
    (hnbu : ∀ r, Adj v (R.erase s) (C.erase i) u r → r ≠ u' ∧ v r j * v r j = 1)
    (hw'j : v w' j' * v w' j' = 1) (hwj : v w j' * v w j' = 1)
    (hzw : ∀ r ∈ R.erase s, r ≠ w → r ≠ w' → ¬ Adj v (R.erase s) (C.erase i) w r → v r j' = 0)
    (hc : c₁ = g ∨ c₁ = j) (hd' : c₂ = f ∨ c₂ = j') (hsf : c₂ ≠ f → v s f = 0)
    (hud : v u c₂ = 0) (hwc : v w c₁ = 0)
    (hzero : v s c₁ * v u' c₁ + v s c₂ * v u' c₂ = 0) : IsShapeMinusOne v R C := by
  have hnd := List.nodup_append.1 hG.nodup
  have hp := hG.near u rfl u' rfl
  have hfar := hG.far w' ha w hb
  have hwY : w ∈ u' :: Y := List.mem_of_getLast? hb
  have hw'X : w' ∈ u :: X := List.mem_of_getLast? ha
  have hu'w' : u' ≠ w' := fun h => hnd.2.2 w' hw'X u' List.mem_cons_self h.symm
  have hwu' : w ≠ u' := fun e => by rw [e] at hw2; omega
  have huw : u ≠ w := hnd.2.2 u List.mem_cons_self w hwY
  have huw' : u ≠ w' := fun e => by rw [← e] at hw'3; omega
  have hu'c : v u' c₁ * v u' c₁ = 1 := by rcases hc with rfl | rfl; exacts [hp.right_sq, hu'j]
  have huc : v u c₁ * v u c₁ = 1 := by rcases hc with rfl | rfl; exacts [hp.left_sq, huj]
  have hu'd : v u' c₂ ≠ 0 := fun h3 => by
    rw [h3, mul_zero, add_zero] at hzero
    rcases mul_eq_zero.1 hzero with x | x
    · simpa [x] using hd.sq₁
    · simp [x] at hu'c
  have hc₂ : c₂ = j' := hd'.resolve_left fun h =>
    hu'd (h ▸ hfar.eq_zero u' hp.right_mem hu'w' hwu'.symm)
  have hc₂f : c₂ ≠ f := fun h =>
    hu'd (h ▸ hfar.eq_zero u' hp.right_mem hu'w' hwu'.symm)
  subst hc₂
  have hadj : Adj v (R.erase s) (C.erase i) w u' := by
    by_contra hno
    exact hu'd (hzw u' hp.right_mem hwu'.symm hu'w' hno)
  have hwd : v w c₂ * v w c₂ = 1 := hwj
  obtain ⟨Y', rfl⟩ : ∃ Y', Y = w :: Y' := by
    have hwY' : w ∈ Y := (List.mem_cons.1 hwY).resolve_left hwu'
    exact List.head?_eq_some_iff.1
      (hadj.symm.eq_head hG.chain_right (List.nodup_cons.1 hnd.2.1).1 hwY')
  obtain rfl : Y' = [] := by
    by_contra hne
    obtain ⟨y, l, rfl⟩ := List.exists_cons_of_ne_nil hne
    rw [List.getLast?_cons_cons, List.getLast?_cons_cons] at hb
    exact (List.nodup_cons.1 (List.nodup_cons.1 hnd.2.1).2).1 (List.mem_of_getLast? hb)
  have hc₂0 : ∀ r ∈ R.erase s, r ≠ w → r ≠ w' → r ≠ u' → v r c₂ = 0 := fun r hr x y z =>
    hzw r hr x y fun hh => z (by
      have hend : IsEnd v (R.erase s) (C.erase i) w := by
        have := hG.reverse.symm
        rw [show [u', w].reverse = w :: [u'] from rfl] at this
        exact this.isEnd_head
      exact hend.adj_unique hh hadj)
  rcases hc with rfl | rfl
  · exact hd.shape_mixed hG ha hu hw2 rfl (hsf hc₂f) hwj hw'j hc₂0
  exact (hd.col_ne_second hG ha hu hw'3 hnbu huc hwd hw'j hud hwc hc₂0 hzero).elim

/-- One column of each pair: one of the two strings is left. -/
theorem shape_one_each {g f j j' u u' a b w w' : ℕ} {X Y lX lY lW lW' : List ℕ}
    (hG : IsGrown v (R.erase s) (C.erase i) g f (u :: X) (u' :: Y) P)
    (ha : (u :: X).getLast? = some a) (hb : (u' :: Y).getLast? = some b)
    (hlX : (u :: X).reverse = a :: lX) (hlY : (u' :: Y).reverse = b :: lY)
    (hrev : IsGrown v (R.erase s) (C.erase i) f g (a :: lX) (b :: lY) P)
    (hW : IsGrown v (R.erase s) (C.erase i) f g (w :: lW) (w' :: lW') P)
    (hww : (w = a ∧ w' = b) ∨ (w = b ∧ w' = a))
    (hu : ip v (C.erase i) u u = 2) (hw2 : ip v (C.erase i) w w = 2) (hwu : w ≠ u)
    (hu'3 : 3 ≤ ip v (C.erase i) u' u') (hw'3 : 3 ≤ ip v (C.erase i) w' w')
    (huj : v u j * v u j = 1) (hu'j : v u' j * v u' j = 1)
    (h0u : ∀ l ∈ C.erase i, l ≠ g → l ≠ j → v u l = 0)
    (hnbu : ∀ r, Adj v (R.erase s) (C.erase i) u r → r ≠ u' ∧ v r j * v r j = 1)
    (hzu : ∀ r ∈ R.erase s, r ≠ u → r ≠ u' → ¬ Adj v (R.erase s) (C.erase i) u r → v r j = 0)
    (hwj : v w j' * v w j' = 1) (hw'j : v w' j' * v w' j' = 1)
    (h0w : ∀ l ∈ C.erase i, l ≠ f → l ≠ j' → v w l = 0)
    (hnbw : ∀ r, Adj v (R.erase s) (C.erase i) w r → r ≠ w' ∧ v r j' * v r j' = 1)
    (hzw : ∀ r ∈ R.erase s, r ≠ w → r ≠ w' → ¬ Adj v (R.erase s) (C.erase i) w r → v r j' = 0)
    (hjf : j ≠ f) (hj'g : j' ≠ g) (hjj : j = j' → v s j = 0)
    (hc : c₁ = g ∨ c₁ = j) (hd' : c₂ = f ∨ c₂ = j') (hcne : v s c₁ ≠ 0) (hdne : v s c₂ ≠ 0)
    (hsc : ∀ c', (c' = g ∨ c' = j) → c' ≠ c₁ → v s c' = 0)
    (hsd : ∀ d', (d' = f ∨ d' = j') → d' ≠ c₂ → v s d' = 0) : IsShapeMinusOne v R C := by
  have hnd := List.nodup_append.1 hG.nodup
  have hp := hG.near u rfl u' rfl
  have hpw := hW.near w rfl w' rfl
  have hgne := hG.ne
  have unit : ∀ {a b : ℤ}, a * a = 1 → b * b = 1 → (a * b) ^ 2 = 1 := fun {a b} ha hb => by
    rcases mul_self_eq_one_iff.1 ha with rfl | rfl <;>
      rcases mul_self_eq_one_iff.1 hb with rfl | rfl <;> norm_num
  have hu'c : v u' c₁ * v u' c₁ = 1 := by rcases hc with rfl | rfl; exacts [hp.right_sq, hu'j]
  have huc : v u c₁ * v u c₁ = 1 := by rcases hc with rfl | rfl; exacts [hp.left_sq, huj]
  have hwd : v w c₂ * v w c₂ = 1 := by rcases hd' with rfl | rfl; exacts [hpw.left_sq, hwj]
  have hw'd : v w' c₂ * v w' c₂ = 1 := by rcases hd' with rfl | rfl; exacts [hpw.right_sq, hw'j]
  have hud : v u c₂ = 0 := h0u c₂ hd.col₂
    (by rcases hd' with rfl | rfl; exacts [hgne.symm, hj'g])
    (by rcases hd' with rfl | rfl; exacts [hjf.symm, fun e => hdne (e ▸ hjj e.symm)])
  have hwc : v w c₁ = 0 := h0w c₁ hd.col₁
    (by rcases hc with rfl | rfl; exacts [hgne, hjf])
    (by rcases hc with rfl | rfl; exacts [hj'g.symm, fun e => hcne (hjj e)])
  have hdu : (v s c₁ * v u c₁ + v s c₂ * v u c₂) ^ 2 = 1 := by
    rw [hud, mul_zero, add_zero]; exact unit hd.sq₁ huc
  have hdw : (v s c₁ * v w c₁ + v s c₂ * v w c₂) ^ 2 = 1 := by
    rw [hwc, mul_zero, zero_add]; exact unit hd.sq₂ hwd
  obtain ⟨mu, ntu⟩ := hd.unit_dot hp.left_mem hdu
  obtain ⟨mw, ntw⟩ := hd.unit_dot hpw.left_mem hdw
  have hwu' : w ≠ u' := fun e => by rw [e] at hw2; omega
  have huw' : u ≠ w' := fun e => by rw [← e] at hw'3; omega
  rcases hww with ⟨hwa, hw'b⟩ | ⟨hwb, hw'a⟩
  · exfalso
    subst hwa hw'b
    exact hd.not_same_path hG ha hb hu'j hw'j hzu hzw hwu hwu' huw' hc hd' hdu hdw
  · -- the two ends of square two in different paths
    subst hwb hw'a
    have hwY : w ∈ u' :: Y := List.mem_of_getLast? hb
    have hw'X : w' ∈ u :: X := List.mem_of_getLast? ha
    have hu'w' : u' ≠ w' := fun h => hnd.2.2 w' hw'X u' List.mem_cons_self h.symm
    have huw : u ≠ w := hnd.2.2 u List.mem_cons_self w hwY
    have hzero : v s c₁ * v u' c₁ + v s c₂ * v u' c₂ = 0 ∨
        v s c₁ * v w' c₁ + v s c₂ * v w' c₂ = 0 := by
      by_contra hcon
      push Not at hcon
      exact not_four_among_three mu (hd.mem_of_dot hp.right_mem hcon.1) mw
        (hd.mem_of_dot hpw.right_mem hcon.2) hp.ne huw huw' hwu'.symm hu'w' hpw.ne
    -- if the dot with `u'` vanishes, the second path is `u', w`
    rcases hzero with hz | hz
    · exact hd.shape_cancel hG ha hb hu hw2 hu'3 hw'3 huj hu'j hnbu hw'j hwj hzw hc hd'
        (fun h => hsd f (.inl rfl) h.symm) hud hwc hz
    · refine hd.swap.shape_cancel (g := f) (f := g) (j := j') (j' := j) hrev.symm ?_ ?_ hw2 hu
        hw'3 hu'3 hwj hw'j hnbw hu'j huj hzu hd' hc (fun h => hsc g (.inl rfl) h.symm) hwc hud
        (by linarith)
      · rw [← hlY, List.getLast?_reverse]; rfl
      · rw [← hlX, List.getLast?_reverse]; rfl

/-- A common second column of the two ends of square two is not met by `s`. -/
theorem shared_col {g f j j' u u' a b w w' : ℕ} {X Y lW lW' : List ℕ}
    (hG : IsGrown v (R.erase s) (C.erase i) g f (u :: X) (u' :: Y) P)
    (ha : (u :: X).getLast? = some a) (hb : (u' :: Y).getLast? = some b)
    (hW : IsGrown v (R.erase s) (C.erase i) f g (w :: lW) (w' :: lW') P)
    (hww : (w = a ∧ w' = b) ∨ (w = b ∧ w' = a))
    (hw2 : ip v (C.erase i) w w = 2) (hwu : w ≠ u) (hu : ip v (C.erase i) u u = 2)
    (hu'3 : 3 ≤ ip v (C.erase i) u' u') (hw'3 : 3 ≤ ip v (C.erase i) w' w')
    (hj : j ∈ C.erase i) (hjg : j ≠ g) (hjf : j ≠ f)
    (hzu : ∀ r ∈ R.erase s, r ≠ u → r ≠ u' → ¬ Adj v (R.erase s) (C.erase i) u r → v r j = 0)
    (hwj : v w j' * v w j' = 1) (hw'j : v w' j' * v w' j' = 1)
    (hboth : ¬(v s g ≠ 0 ∧ v s j ≠ 0)) (hboth' : ¬(v s f ≠ 0 ∧ v s j' ≠ 0)) (e : j = j') :
    v s j = 0 := by
  have hP := (hG.eq_of_irreducible hd.config' hd.irreducible).2.1
  have hnd := List.nodup_append.1 hG.nodup
  have hpw := hW.near w rfl w' rfl
  subst e
  by_contra hsj
  have hwu' : w ≠ u' := fun e => by rw [e] at hw2; omega
  have hadj : Adj v (R.erase s) (C.erase i) u w := by
    by_contra hno
    simp [hzu w hpw.left_mem hwu hwu' hno] at hwj
  have hw'u : w' = u' := by
    by_contra hne
    have hw'ne : w' ≠ u := fun e => by rw [e] at hw'3; omega
    have hno : ¬ Adj v (R.erase s) (C.erase i) u w' := fun hh => by
      have := hG.isEnd_head.adj_unique hh hadj
      exact hpw.ne this.symm
    simp [hzu w' hpw.right_mem hw'ne hne hno] at hw'j
  subst hw'u
  have hsub : ({g, f, j} : Finset ℕ) = P := by
    refine eq_of_subset_of_card_le ?_ ?_
    · simp [insert_subset_iff, hG.near_mem, hG.far_mem, hP ▸ hj]
    · rw [hG.card_eq, card_insert_of_notMem (by simp [hG.ne, hjg.symm]), card_pair hjf.symm]
      -- the paths are `u, w` and `w'`
      have hwX : w ∈ u :: X := by
        rcases hww with ⟨e, -⟩ | ⟨e, e'⟩
        · exact e ▸ List.mem_of_getLast? ha
        · exact absurd (hnd.2.2 a (List.mem_of_getLast? ha) w' List.mem_cons_self)
            (not_not.2 e'.symm)
      have hX2 : X.length = 1 := by
        have hhead := hadj.eq_head hG.chain_left (List.nodup_cons.1 hnd.1).1
          ((List.mem_cons.1 hwX).resolve_left hwu)
        obtain ⟨l, rfl⟩ := List.head?_eq_some_iff.1 hhead
        rcases hww with ⟨e, -⟩ | ⟨-, e'⟩
        · rw [List.getLast?_cons_cons] at ha
          have hl : l = [] := by
            by_contra hne
            obtain ⟨x, l', rfl⟩ := List.exists_cons_of_ne_nil hne
            rw [List.getLast?_cons_cons] at ha
            exact (List.nodup_cons.1 (List.nodup_cons.1 hnd.1).2).1
              (e ▸ List.mem_of_getLast? ha)
          simp [hl]
        · exact absurd (hnd.2.2 a (List.mem_of_getLast? ha) w' List.mem_cons_self)
            (not_not.2 e'.symm)
      have hY0 : Y = [] := by
        by_contra hne
        obtain ⟨y, l, rfl⟩ := List.exists_cons_of_ne_nil hne
        rw [List.getLast?_cons_cons] at hb
        rcases hww with ⟨-, e'⟩ | ⟨-, e'⟩
        · exact (List.nodup_cons.1 hnd.2.1).1 (e' ▸ List.mem_of_getLast? hb)
        · exact hnd.2.2 a (List.mem_of_getLast? ha) w' List.mem_cons_self e'.symm
      simp [hX2, hY0]
  have hin : ∀ c ∈ C.erase i, c = g ∨ c = f ∨ c = j := fun c hc => by
    rw [← hP, ← hsub] at hc
    simpa using hc
  have h1 := hin c₁ hd.col₁
  have h2 := hin c₂ hd.col₂
  have hne := hd.col_ne
  have n1 : v s c₁ ≠ 0 := fun c => by simpa [c] using hd.sq₁
  have n2 : v s c₂ ≠ 0 := fun c => by simpa [c] using hd.sq₂
  have hsg : v s g = 0 := not_not.1 fun x => hboth ⟨x, hsj⟩
  have hsf : v s f = 0 := not_not.1 fun x => hboth' ⟨x, hsj⟩
  rcases h1 with e | e | e
  · exact n1 (e ▸ hsg)
  · exact n1 (e ▸ hsf)
  rcases h2 with e' | e' | e'
  · exact n2 (e' ▸ hsg)
  · exact n2 (e' ▸ hsf)
  exact hne (e.trans e'.symm)

/-- The split leaves one of the two strings, given the columns of the two ends of square two. -/
theorem shape_of_cols {u u' : ℕ} {X Y : List ℕ}
    (hG : IsGrown v (R.erase s) (C.erase i) g f (u :: X) (u' :: Y) P)
    (hu : ip v (C.erase i) u u = 2) : IsShapeMinusOne v R C := by
  have h' := hd.config'
  have hnd := List.nodup_append.1 hG.nodup
  obtain ⟨hR, hP, -⟩ := hG.eq_of_irreducible h' hd.irreducible
  have hp := hG.near u rfl u' rfl
  have hu'3 := hd.right_three_of_left_two hG hu
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1
    (mt List.getLast?_eq_none_iff.1 (List.cons_ne_nil u X))
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1
    (mt List.getLast?_eq_none_iff.1 (List.cons_ne_nil u' Y))
  have hfar := hG.far a ha b hb
  obtain ⟨lX, hlX⟩ : ∃ l, (u :: X).reverse = a :: l :=
    List.head?_eq_some_iff.1 (by rwa [List.head?_reverse])
  obtain ⟨lY, hlY⟩ : ∃ l, (u' :: Y).reverse = b :: l :=
    List.head?_eq_some_iff.1 (by rwa [List.head?_reverse])
  have hrev := hG.reverse
  rw [hlX, hlY] at hrev
  obtain ⟨j, hj, hjg, hjf, huj, hu'j, h0u, hnbu, hzu, htu⟩ := hd.exists_col hG hu
  have col_cases : ∀ c ∈ C.erase i, v s c ≠ 0 → c = c₁ ∨ c = c₂ := fun c hc hne => by
    by_contra hcon
    push Not at hcon
    exact hne (hd.eq_zero c hc hcon.1 hcon.2)
  -- both columns at `u`
  by_cases hboth : v s g ≠ 0 ∧ v s j ≠ 0
  · rcases col_cases g hp.mem hboth.1 with e | e
    · refine hd.shape_both hG hu e.symm ?_
      rcases col_cases j hj hboth.2 with e' | e'
      · exact absurd (e'.trans e.symm) hjg
      · exact e' ▸ fun c => by simp [c] at huj
    · refine hd.swap.shape_both hG hu e.symm ?_
      rcases col_cases j hj hboth.2 with e' | e'
      · exact e' ▸ fun c => by simp [c] at huj
      · exact absurd (e'.trans e.symm) hjg
  -- the columns at the far end of square two
  obtain ⟨w, w', lW, lW', hW, hw2⟩ : ∃ w w' lW lW',
      (IsGrown v (R.erase s) (C.erase i) f g (w :: lW) (w' :: lW') P ∧
        ((w = a ∧ w' = b) ∨ (w = b ∧ w' = a))) ∧ ip v (C.erase i) w w = 2 := by
    have hh := hrev.grow.head_two
    rw [wts_cons a, wts_cons b, List.head?_cons, List.head?_cons, Option.some.injEq,
      Option.some.injEq] at hh
    rcases hh with hh | hh
    · exact ⟨a, b, lX, lY, ⟨hrev, .inl ⟨rfl, rfl⟩⟩, hh⟩
    · exact ⟨b, a, lY, lX, ⟨hrev.symm, .inr ⟨rfl, rfl⟩⟩, hh⟩
  obtain ⟨hW, hww⟩ := hW
  obtain ⟨j', hj', hj'f, hj'g, hwj, hw'j, h0w, hnbw, hzw, htw⟩ := hd.exists_col hW hw2
  have hpw := hW.near w rfl w' rfl
  by_cases hboth' : v s f ≠ 0 ∧ v s j' ≠ 0
  · rcases col_cases f hfar.mem hboth'.1 with e | e
    · refine hd.shape_both hW hw2 e.symm ?_
      rcases col_cases j' hj' hboth'.2 with e' | e'
      · exact absurd (e'.trans e.symm) hj'f
      · exact e' ▸ fun c => by simp [c] at hwj
    · refine hd.swap.shape_both hW hw2 e.symm ?_
      rcases col_cases j' hj' hboth'.2 with e' | e'
      · exact e' ▸ fun c => by simp [c] at hwj
      · exact absurd (e'.trans e.symm) hj'f
  have hw'3 := hd.right_three_of_left_two hW hw2
  have hwu : w ≠ u := fun e => by
    have := h0u f hfar.mem hG.ne.symm hjf.symm
    rw [← e] at this
    simpa [this] using hpw.left_sq
  have hjj : j = j' → v s j = 0 := hd.shared_col hG ha hb hW hww hw2 hwu hu hu'3 hw'3 hj hjg hjf
    hzu hwj hw'j hboth hboth'
  -- one column of each pair
  obtain ⟨c, hc, hcne, hsc⟩ : ∃ c, (c = g ∨ c = j) ∧ v s c ≠ 0 ∧
      ∀ c', (c' = g ∨ c' = j) → c' ≠ c → v s c' = 0 := by
    rcases htu with hh | hh
    · exact ⟨g, .inl rfl, hh, fun c' hc' hne =>
        (hc'.resolve_left hne) ▸ not_not.1 fun x => hboth ⟨hh, x⟩⟩
    · exact ⟨j, .inr rfl, hh, fun c' hc' hne =>
        (hc'.resolve_right hne) ▸ not_not.1 fun x => hboth ⟨x, hh⟩⟩
  obtain ⟨d, hd', hdne, hsd⟩ : ∃ d, (d = f ∨ d = j') ∧ v s d ≠ 0 ∧
      ∀ d', (d' = f ∨ d' = j') → d' ≠ d → v s d' = 0 := by
    rcases htw with hh | hh
    · exact ⟨f, .inl rfl, hh, fun c' hc' hne =>
        (hc'.resolve_left hne) ▸ not_not.1 fun x => hboth' ⟨hh, x⟩⟩
    · exact ⟨j', .inr rfl, hh, fun c' hc' hne =>
        (hc'.resolve_right hne) ▸ not_not.1 fun x => hboth' ⟨x, hh⟩⟩
  have hgne := hG.ne
  have hcd : c ≠ d := by
    rcases hc with rfl | rfl <;> rcases hd' with rfl | rfl
    exacts [hgne, hj'g.symm, hjf, fun e => hcne (hjj e)]
  have hcC : c ∈ C.erase i := by rcases hc with rfl | rfl; exacts [hp.mem, hj]
  have hdC : d ∈ C.erase i := by rcases hd' with rfl | rfl; exacts [hfar.mem, hj']
  suffices key : ∀ {c₁ c₂}, SplitData v R C i s t e₁ e₂ c₁ c₂ → c₁ = c → c₂ = d →
      IsShapeMinusOne v R C by
    rcases col_cases c hcC hcne with e | e <;> rcases col_cases d hdC hdne with e' | e'
    · exact absurd (e.trans e'.symm) hcd
    · exact key hd e.symm e'.symm
    · exact key hd.swap e.symm e'.symm
    · exact absurd (e.trans e'.symm) hcd
  clear hd col_cases
  intro c₁ c₂ hd e1 e2
  subst e1 e2
  exact hd.shape_one_each hG ha hb hlX hlY hrev hW hww hu hw2 hwu hu'3 hw'3 huj hu'j h0u hnbu
    hzu hwj hw'j h0w hnbw hzw hjf hj'g hjj hc hd' hcne hdne hsc hsd

end SplitData

/-- **Splitting at an interior row.**  The configuration has one of the shapes of excess `-1`. -/
theorem isShapeMinusOne_of_split {e₁ e₂ c₁ c₂ : ℕ} (hd : SplitData v R C i s t e₁ e₂ c₁ c₂)
    (hG : IsGrown v (R.erase s) (C.erase i) g f X Y P) : IsShapeMinusOne v R C := by
  obtain ⟨u, X', rfl⟩ := List.exists_cons_of_ne_nil hG.left_ne_nil
  obtain ⟨u', Y', rfl⟩ := List.exists_cons_of_ne_nil hG.right_ne_nil
  have h := hG.grow.head_two
  simp only [wts_cons, List.head?_cons, Option.some.injEq] at h
  rcases h with h | h
  exacts [hd.shape_of_cols hG h, hd.shape_of_cols hG.symm h]

end Knot.SliceRibbon.Lisca
