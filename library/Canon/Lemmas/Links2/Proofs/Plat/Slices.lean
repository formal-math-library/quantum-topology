/-
Plat forms of words of slices and of diagrams given by rows.
-/
import Canon.Bridge.Proofs.Braid.Pure
import Canon.Lemmas.Links2.Proofs.SlicedTangle.RowIsotopy
import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.NormalForm
import Canon.Published2.Plat

/-!
# Plat forms of words of slices

The proofs draw tangles as words of slices with directed ends. There a plat form is a word of minima
on the left of the lower ends, a braid, and maxima on the right of the upper ends, and a braid is
absorbed by a row of minima when it does not change this row. The official plat presentations and
the Hilden subgroup are formed with diagrams without directions.

## Main definitions

* `minima`, `maxima`: the slices of minima, or of maxima, side by side.
* `platRows`: an official diagram in plat form.

## Main results

* `isPlatPresentation_iff`, `hasPlatForm_iff`: plat forms of words of slices are official plat
  presentations.
* `absorbedBelow_iff`: the braids that a row of minima absorbs are those of the Hilden subgroup.
-/

namespace Published2.Links.Plat

open Canon (TangleEnd UnorientedSlice BraidWord)
open Canon.SlicedTangle
open Canon.UnorientedWord
open Diagram Diagram.Sliced UnorientedLifts RowIsotopy Published2.Plat

variable {s t u : List (TangleEnd Unit)} {v : Oriented} {N : ℕ}

/-! ### Braids -/

/-- The slice of one letter without its directions. -/
theorem forget_crossingAt (o : Bool) : ∀ (s : List (TangleEnd Unit)) {i : ℕ}, i + 2 ≤ s.length →
    forget (crossingAt s i o) = [⟨i, .crossing o, s.length - 2 - i⟩]
  | a :: b :: r, 0, _ => rfl
  | a :: b :: r, i + 1, h => by
    have h₁ := forget_crossingAt o (b :: r) (i := i) (by simpa using h)
    have h₂ : forget (crossingAt (a :: b :: r) (i + 1) o) =
        (forget (crossingAt (b :: r) i o)).map (·.whisker 1 0) := by
      simp [crossingAt, Slice.forgetDirections, Slice.whisker, UnorientedSlice.whisker,
        Function.comp_def, Nat.add_comm]
    rw [h₂, h₁]
    simp [UnorientedSlice.whisker, Nat.add_comm]
    omega

/-- **The rows of the slices of a braid word** are the official rows of the word. -/
theorem rows_braidSlices (hs : s.length = N) : ∀ w : BraidWord N,
    rows (forget (braidSlices s w)) = braidRows w
  | [] => rfl
  | (i, o) :: w => by
    have hi := i.2
    have h := forget_crossingAt o (braidEnds s w) (i := i) (by simp; omega)
    rw [length_braidEnds, hs] at h
    simp only [braidSlices, forget, List.map_append, rows_append] at h ⊢
    rw [h]
    rw [show rows (List.map _ (braidSlices s w)) = braidRows w from rows_braidSlices hs w]
    rfl

/-- Directions on the slices of a braid word are those of its lower ends. -/
theorem eq_braidSlices (hs : s.length = N) : ∀ {w : BraidWord N} {v : Oriented}
    {t : List (TangleEnd Unit)}, forget v = forget (braidSlices s w) → IsPath s v t →
      v = braidSlices s w ∧ t = braidEnds s w
  | [], v, t, hv, hp => by
    obtain rfl : v = [] := List.map_eq_nil_iff.1 hv
    exact ⟨rfl, hp.symm⟩
  | (i, o) :: w, v, t, hv, hp => by
    obtain ⟨v₁, v₂, rfl, h₁, h₂⟩ := List.map_eq_append_iff.1
      (hv.trans (List.map_append (l₁ := braidSlices s w)))
    obtain ⟨u, p₁, p₂⟩ := isPath_append_iff.1 hp
    obtain ⟨rfl, rfl⟩ := eq_braidSlices hs h₁ p₁
    have hi := i.2
    have h := forget_crossingAt o (braidEnds s w) (i := i) (by simp; omega)
    obtain ⟨x, rfl, hx⟩ := List.map_eq_singleton_iff.1 (h₂.trans h)
    obtain ⟨P, M, Q, e, hP, hM, -⟩ := exists_cut (s := braidEnds s w) (l := i) (m := 2)
      (r := N - 2 - i) (by simp; omega)
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hM
    obtain ⟨hsrc, rfl⟩ : x.src = braidEnds s w ∧ x.tgt = t := p₂
    obtain rfl := eq_crossing hx (hsrc.trans e) hP
    have h₃ := crossingAt_append_left (Coupon := NoCoupon Unit) P ([a, b] ++ Q) 0 o
    have h₄ := swapAt_append_left P ([a, b] ++ Q) 0
    rw [← e, Nat.add_zero, hP] at h₃ h₄
    simp only [braidSlices, braidEnds, h₃, h₄]
    simp [crossingAt, swapAt, Slice.whisker, Slice.tgt, Generator.tgt]

/-! ### Minima and maxima -/

/-- The slices of `k` minima side by side on the left of `b` strands. -/
def minima (b : ℕ) : ℕ → List UnorientedSlice
  | 0 => []
  | k + 1 => minima b k ++ [⟨0, .cup, 2 * k + b⟩]

/-- The slices of `k` maxima side by side on the right of `t` strands. -/
def maxima : ℕ → ℕ → List UnorientedSlice
  | _, 0 => []
  | t, k + 1 => maxima (t + 2) k ++ [⟨t, .cap, 0⟩]

/-- The minima under pairs of ends without their directions. -/
theorem forget_pairCups (s : List (TangleEnd Unit)) : ∀ ds : List (TangleEnd Unit),
    forget ((pairCups ds).map (Slice.whisker · [] s)) = minima s.length ds.length
  | [] => rfl
  | a :: r => by
    have := forget_pairCups s r
    simp only [pairCups, minima, List.map_append, List.length_cons, forget] at this ⊢
    rw [this]
    simp [Slice.forgetDirections, Slice.whisker, Generator.forgetDirections]

/-- The maxima over pairs of ends without their directions. -/
theorem forget_pairCaps : ∀ (es t : List (TangleEnd Unit)),
    forget ((pairCaps es).map (Slice.whisker · t [])) = maxima t.length es.length
  | [], _ => rfl
  | a :: r, t => by
    have := forget_pairCaps r (t ++ [a.flip, a])
    simp only [pairCaps, maxima, List.map_append, List.length_cons, forget, List.map_map,
      Function.comp_def, Slice.whisker_whisker, List.append_nil, List.length_append,
      List.length_nil] at this ⊢
    rw [this]
    simp [Slice.forgetDirections, Slice.whisker, Generator.forgetDirections]

/-- Directions on minima. -/
theorem exists_eq_pairCups : ∀ {k : ℕ} {v : Oriented} {u : List (TangleEnd Unit)},
    forget v = minima s.length k → IsPath s v u →
      ∃ ds, ds.length = k ∧ v = (pairCups ds).map (Slice.whisker · [] s) ∧ u = pairEnds ds ++ s
  | 0, v, u, hv, hp => by
    obtain rfl : v = [] := List.map_eq_nil_iff.1 hv
    exact ⟨[], rfl, rfl, hp.symm⟩
  | k + 1, v, u, hv, hp => by
    obtain ⟨v₁, v₂, rfl, h₁, h₂⟩ := List.map_eq_append_iff.1 hv
    obtain ⟨r, p₁, p₂⟩ := isPath_append_iff.1 hp
    obtain ⟨ds, hd, rfl, rfl⟩ := exists_eq_pairCups h₁ p₁
    obtain ⟨x, rfl, hx⟩ := List.map_eq_singleton_iff.1 h₂
    obtain ⟨hsrc, rfl⟩ : x.src = pairEnds ds ++ s ∧ x.tgt = u := p₂
    obtain ⟨a, rfl⟩ := eq_cup (P := []) (Q := pairEnds ds ++ s) hx hsrc
    refine ⟨a.flip :: ds, by simp [hd], ?_, ?_⟩
    · simp [pairCups, Slice.whisker]
    · simp [pairEnds, Slice.tgt, Generator.tgt]

/-- Directions on maxima. -/
theorem exists_eq_pairCaps : ∀ {k : ℕ} {v : Oriented} {u t : List (TangleEnd Unit)},
    forget v = maxima t.length k → IsPath u v t →
      ∃ es, es.length = k ∧ v = (pairCaps es).map (Slice.whisker · t []) ∧ u = t ++ pairEnds es
  | 0, v, u, t, hv, hp => by
    obtain rfl : v = [] := List.map_eq_nil_iff.1 hv
    exact ⟨[], rfl, rfl, by simpa [pairEnds] using (show u = t from hp)⟩
  | k + 1, v, u, t, hv, hp => by
    obtain ⟨v₁, v₂, rfl, h₁, h₂⟩ := List.map_eq_append_iff.1 hv
    obtain ⟨r, p₁, p₂⟩ := isPath_append_iff.1 hp
    obtain ⟨x, rfl, hx⟩ := List.map_eq_singleton_iff.1 h₂
    obtain ⟨hsrc, htgt⟩ : x.src = r ∧ x.tgt = t := p₂
    obtain ⟨P, g, Q⟩ := x
    cases g with
    | coupon box => exact box.elim
    | crossing a b o => simp [Slice.forgetDirections, Generator.forgetDirections] at hx
    | cup a => simp [Slice.forgetDirections, Generator.forgetDirections] at hx
    | cap a =>
      simp only [Slice.forgetDirections, UnorientedSlice.mk.injEq, List.length_eq_zero_iff] at hx
      obtain ⟨-, -, rfl⟩ := hx
      obtain rfl : P = t := by simpa [Slice.tgt, Generator.tgt] using htgt
      obtain rfl : P ++ [a, a.flip] = r := by simpa [Slice.src, Generator.src] using hsrc
      obtain ⟨es, he, rfl, rfl⟩ := exists_eq_pairCaps (t := P ++ [a, a.flip]) (by simpa using h₁) p₁
      refine ⟨a.flip :: es, by simp [he], ?_, ?_⟩
      · simp [pairCaps, Slice.whisker, Function.comp_def]
      · simp [pairEnds]

/-- The number of ends of equal pieces side by side. -/
theorem simpleEnds_replicate (k : ℕ) (x : Elementary) (c : Bool) :
    simpleEnds (List.replicate k x) c = k * x.ends c := by
  simp [simpleEnds]

/-- The official row of minima, cut into slices. -/
theorem regularEq_minima (b : ℕ) : ∀ k, RegularEq b (2 * k + b) (rows (minima b k))
    [List.replicate k .min ++ List.replicate b .id]
  | 0 => by simpa [minima, rows] using (regularEq_strands b).symm
  | k + 1 => by
    have h := (regularEq_minima b k).prepend (t := 2 * (k + 1) + b)
      (a := [pad 0 (2 * k + b) (.replicate 1 .min)])
      (isSliced_row (by simp only [ends_pad, simpleEnds_replicate, Elementary.ends]; simp)
        (by simp only [ends_pad, simpleEnds_replicate, Elementary.ends]; simp; omega))
    have h' := (regularEq_split 0 0 (.replicate 1 .min)
      (List.replicate k .min ++ List.replicate b .id)).symm
    simp only [simpleEnds_append_row, simpleEnds_replicate, Elementary.ends, pad_zero_zero,
      ← List.append_assoc, ← List.replicate_add] at h'
    rw [minima, rows_append]
    refine h.trans (Eq.mp ?_ h')
    congr 1 <;> simp [pad] <;> ring_nf

/-- The official row of maxima, cut into slices. -/
theorem regularEq_maxima : ∀ t k, RegularEq (t + 2 * k) t (rows (maxima t k))
    [List.replicate t .id ++ List.replicate k .max]
  | t, 0 => by simpa [maxima, rows] using (regularEq_strands t).symm
  | t, k + 1 => by
    have h := (regularEq_maxima (t + 2) k).prepend (t := t)
      (a := [pad t 0 (.replicate 1 .max)])
      (isSliced_row (by simp only [ends_pad, simpleEnds_replicate, Elementary.ends])
        (by simp only [ends_pad, simpleEnds_replicate, Elementary.ends]; simp))
    have h' := (regularEq_split 0 0 (List.replicate t .id ++ .replicate 1 .max)
      (.replicate k .max)).symm
    simp only [simpleEnds_append_row, simpleEnds_replicate, Elementary.ends, pad_zero_zero,
      List.append_assoc, ← List.replicate_add] at h'
    rw [maxima, rows_append]
    rw [show t + 2 * (k + 1) = t + 2 + 2 * k by ring]
    refine h.trans (Eq.mp ?_ h')
    congr 1 <;> simp [pad] <;> ring_nf

/-! ### Plat forms -/

/-- The official diagram in plat form with `k` minima on the left of `b` strands, a braid word, and
`l` maxima on the right of `t` strands. -/
def platRows (b t k l : ℕ) (w : BraidWord N) : List (List Elementary) :=
  (List.replicate t .id ++ List.replicate l .max) ::
    (braidRows w ++ [List.replicate k .min ++ List.replicate b .id])

theorem isSliced_braidRows (w : BraidWord N) : IsSliced (braidRows w) N N := by
  have hs : (List.replicate N ((), true) : List (TangleEnd Unit)).length = N := by simp
  have h := isSliced_rows (isPath_forget (isPath_braidSlices (s := .replicate N ((), true)) w))
  rwa [rows_braidSlices hs, length_braidEnds, hs] at h

/-- The official diagram, cut into slices. -/
theorem same_platRows {b t k l : ℕ} (w : BraidWord N) (hb : 2 * k + b = N) (ht : t + 2 * l = N) :
    Same b t (rows (maxima t l) ++ (braidRows w ++ rows (minima b k))) (platRows b t k l w) := by
  have h₁ := (hb ▸ regularEq_minima b k).prepend (isSliced_braidRows w)
  have h₂ := ht ▸ regularEq_maxima t l
  exact .of_regular ((h₁.prepend h₂.left).trans (h₂.append h₁.right))

theorem isSliced_platRows {b t k l : ℕ} (w : BraidWord N) (hb : 2 * k + b = N)
    (ht : t + 2 * l = N) : IsSliced (platRows b t k l w) b t :=
  (same_platRows w hb ht).2.1

/-- **Plat presentations with a given braid.** The official diagram in plat form with the braid
word `w`, with `k` minima on the left of the lower ends and `l` maxima on the right of the upper
ends, is a plat presentation of the diagram of a word `v` of slices if and only if the minima and
the maxima have directions for which `v` is isotopic to the minima, the slices of `w` and the
maxima. -/
theorem isPlatPresentation_iff (hv : IsPath s v t) {k l : ℕ} (w : BraidWord N)
    (hb : 2 * k + s.length = N) (ht : t.length + 2 * l = N) :
    IsPlatPresentation ⟨platRows s.length t.length k l w, isSliced_platRows w hb ht⟩
        ⟨rows (forget v), isSliced_rows (isPath_forget hv)⟩ ↔
      ∃ ds es : List (TangleEnd Unit), ds.length = k ∧ es.length = l ∧
        braidEnds (pairEnds ds ++ s) w = t ++ pairEnds es ∧
        PlainIsotopic s t v ((pairCups ds).map (Slice.whisker · [] s) ++
          (braidSlices (pairEnds ds ++ s) w ++ (pairCaps es).map (Slice.whisker · t []))) := by
  have hw (ds : List (TangleEnd Unit)) (hd : ds.length = k) :
      rows (forget (braidSlices (pairEnds ds ++ s) w)) = braidRows w :=
    rows_braidSlices (by simp [hd, hb]) w
  constructor
  · intro h
    obtain ⟨_, _, e⟩ := (same_platRows w hb ht).trans ⟨_, _, h.2⟩
    have hA : rows (minima s.length k ++ (wordSlices (braidRows w) ++ maxima t.length l)) =
        rows (maxima t.length l) ++ (braidRows w ++ rows (minima s.length k)) := by
      rw [rows_append, rows_append, ← hw (.replicate k ((), true)) (by simp), wordSlices_rows,
        List.append_assoc]
    simp only [← hA] at e
    have e' := (liftsFrom_of_isIsotopic e).2
    rw [wordSlices_rows, wordSlices_rows] at e'
    obtain ⟨v', hv', i⟩ := e' s t v rfl hv rfl
    obtain ⟨v₁, v', rfl, h₁, h'⟩ := List.map_eq_append_iff.1 hv'
    obtain ⟨v₂, v₃, rfl, h₂, h₃⟩ := List.map_eq_append_iff.1 h'
    obtain ⟨u, p₁, p₂⟩ := isPath_append_iff.1 i.2.1
    obtain ⟨u', p₂, p₃⟩ := isPath_append_iff.1 p₂
    obtain ⟨ds, hd, rfl, rfl⟩ := exists_eq_pairCups h₁ p₁
    obtain ⟨es, he, rfl, rfl⟩ := exists_eq_pairCaps h₃ p₃
    rw [← hw ds hd, wordSlices_rows] at h₂
    obtain ⟨rfl, e⟩ := eq_braidSlices (N := N) (by simp [hd, hb]) h₂ p₂
    exact ⟨ds, es, hd, he, e.symm, i⟩
  · rintro ⟨ds, es, hd, he, -, i⟩
    refine ⟨⟨N, w, _, _, ?_, ?_, rfl⟩, ?_⟩
    · simp +contextual [or_imp]
    · simp +contextual [or_imp]
    have e := same_of_plainIsotopic i
    simp only [forget, List.map_append, rows_append] at e
    have h₁ := forget_pairCups s ds
    have h₂ := forget_pairCaps es t
    have h₃ := hw ds hd
    simp only [forget] at h₁ h₂ h₃
    rw [h₁, h₂, h₃, hd, he, List.append_assoc] at e
    exact (e.trans (same_platRows w hb ht)).symm.2.2

/-- **Plat forms of words of slices are plat presentations**, with the minima on the left of the
lower ends and the maxima on the right of the upper ends. -/
theorem hasPlatForm_iff (hv : IsPath s v t) : HasPlatForm s t v ↔
    ∃ (k l N : ℕ) (w : BraidWord N) (hb : 2 * k + s.length = N) (ht : t.length + 2 * l = N),
      IsPlatPresentation ⟨platRows s.length t.length k l w, isSliced_platRows w hb ht⟩
        ⟨rows (forget v), isSliced_rows (isPath_forget hv)⟩ := by
  constructor
  · rintro ⟨ds, es, g, ⟨N, w, hN, he, i⟩, e⟩
    have hb : 2 * ds.length + s.length = N := by simpa using hN
    have ht : t.length + 2 * es.length = N := by
      simpa [hb] using (congrArg List.length he).symm
    have hs := (isPath_pairCups ds).whisker [] s
    have ht' := (isPath_pairCaps es).whisker t []
    simp only [List.nil_append, List.append_nil] at hs ht'
    exact ⟨ds.length, es.length, N, w, hb, ht, (isPlatPresentation_iff hv w hb ht).2
      ⟨ds, es, rfl, rfl, he, e.trans (.append (.refl hs) (i.symm.append (.refl ht')))⟩⟩
  · rintro ⟨k, l, N, w, hb, ht, h⟩
    obtain ⟨ds, es, rfl, rfl, he, i⟩ := (isPlatPresentation_iff hv w hb ht).1 h
    exact ⟨ds, es, _, ⟨N, w, by simp [hb], he, .refl (he ▸ isPath_braidSlices _ w)⟩, i⟩

/-! ### Braids that the minima absorb -/

theorem pairEnds_injective : Function.Injective pairEnds
  | [], [], _ => rfl
  | a :: r, b :: r', h => by
    simp only [pairEnds, List.cons.injEq] at h
    rw [h.2.1, pairEnds_injective h.2.2]

/-- The minima with a braid above them are an official half plat. -/
theorem same_halfPlat {as : List (TangleEnd Unit)} {n : ℕ} (ha : as.length = n)
    (w : BraidWord (2 * n)) :
    Same 0 (2 * n) (rows (forget (pairCups as ++ braidSlices (pairEnds as) w))) (halfPlat w).1 := by
  have h := (regularEq_minima 0 n).prepend (isSliced_braidRows w)
  have h₁ := forget_pairCups [] as
  have h₂ := rows_braidSlices (s := pairEnds as) (by simp [ha]) w
  simp only [forget, map_whisker_nil] at h₁ h₂
  rw [forget, List.map_append, rows_append, h₂, h₁, ha]
  exact .of_regular (by simpa [halfPlat] using h)

/-- **The braids that the minima absorb are those of the Hilden subgroup.** -/
theorem absorbedBelow_iff {as bs : List (TangleEnd Unit)} {n : ℕ} (ha : as.length = n) :
    AbsorbedBelow as bs v ↔ ∃ w : BraidWord (2 * n), braidEnds (pairEnds as) w = pairEnds bs ∧
      PlainIsotopic (pairEnds as) (pairEnds bs) (braidSlices (pairEnds as) w) v ∧
      Braid.BraidGroup.mk (2 * n) (FreeGroup.mk w) ∈ hildenSubgroup n := by
  have hs : (pairEnds as).length = 2 * n := by simp [ha]
  constructor
  · rintro ⟨⟨N, w, hN, hw, i⟩, e⟩
    obtain rfl : 2 * n = N := hs.symm.trans hN
    have hb : bs.length = n := by
      have := congrArg List.length hw
      simp only [length_braidEnds, hs, length_pairEnds] at this
      omega
    have e := same_of_plainIsotopic (((PlainIsotopic.refl (isPath_pairCups as)).append i).trans e)
    have h₁ := same_halfPlat ha w
    have h₂ := same_halfPlat hb []
    simp only [braidSlices, List.append_nil, length_pairEnds, hb, List.length_nil] at e h₂
    exact ⟨w, hw, i, w, rfl, ((h₁.symm.trans e).trans h₂).2.2⟩
  · rintro ⟨w, hw, i, w', e, h⟩
    have e : Canon.BraidGroup.ofWord w' = Canon.BraidGroup.ofWord w := by
      rw [← Braid.groupEquiv_mk, e, Braid.groupEquiv_mk]
    have j := (wordIsotopic_braidSlices (Coupon := NoCoupon Unit) hs e).plain
    rw [braidEnds_congr hs e, hw] at j
    have k := (PlainIsotopic.refl (isPath_pairCups as)).append (j.trans i)
    have h₀ := same_halfPlat ha []
    have hm := forget_pairCups [] as
    simp only [braidSlices, List.append_nil, map_whisker_nil, ha, List.length_nil] at h₀ hm
    obtain ⟨_, _, h⟩ := ((same_halfPlat ha w').trans ⟨_, _, h⟩).trans h₀.symm
    have h := (liftsFrom_of_isIsotopic h).1
    simp only [wordSlices_rows] at h
    obtain ⟨v', hv', h⟩ := h [] _ _ rfl k.1 rfl
    obtain ⟨ds, -, rfl, hd⟩ := exists_eq_pairCups (s := []) (hv'.trans hm) h.2.1
    obtain rfl : bs = ds := pairEnds_injective (by simpa using hd)
    exact ⟨⟨_, w, hs, hw, i⟩, k.symm.trans (by simpa using h)⟩

end Published2.Links.Plat
