import Canon.Jacobi.TangleSpace
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.List.Sort
import Mathlib.Data.List.TakeWhile
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Hom.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Legs as points on the components of a skeleton

A Jacobi diagram on a skeleton attaches its legs at distinct points of the components; a
presentation `Jacobi.TangleDiagram` lists them along each component. The lemmas here say that
the two descriptions agree. On an oriented interval, read as a piece of `ℝ`, placements at
distinct points up to increasing homeomorphisms of the line correspond to lists. On an oriented
circle, read as `[0, 1)` with the ends glued, the lists read off from all possible cuts are
exactly the rotations of one of them.

## Main results

* `Jacobi.TangleDiagram.exists_position`: every presentation comes from attaching points.
* `Jacobi.TangleDiagram.existsUnique_legs`: attaching points determine one presentation.
* `Jacobi.TangleDiagram.pairwise_position_iff`: two placements give the same list exactly when
  an increasing homeomorphism of the line carries one to the other.
* `Jacobi.TangleDiagram.sameLegs_circle_iff_exists_cut`: on a circle, lists placed alike are
  the lists read off from the cuts.
-/

namespace Jacobi

namespace TangleDiagram

open List

variable {α : Type*}

/-- An increasing bijection of the line which fixes everything from `m` on and sends `x < m` to
`y < m`. -/
private theorem exists_orderIso_fix_Ici {m x y : ℝ} (hx : x < m) (hy : y < m) :
    ∃ g : ℝ ≃o ℝ, (∀ z, m ≤ z → g z = z) ∧ g x = y := by
  have hc : 0 < (m - y) / (m - x) := div_pos (by linarith) (by linarith)
  set c := (m - y) / (m - x) with hc_def
  let f : ℝ → ℝ := fun z => if m ≤ z then z else m + (z - m) * c
  have hlt : ∀ z, ¬ m ≤ z → m + (z - m) * c < m := fun z hz => by
    have : (z - m) * c < 0 := mul_neg_of_neg_of_pos (by linarith [not_le.1 hz]) hc
    linarith
  have hmono : StrictMono f := by
    intro a b hab
    by_cases ha : m ≤ a
    · simp only [f, if_pos ha, if_pos (ha.trans hab.le)]
      exact hab
    · by_cases hb : m ≤ b
      · simp only [f, if_neg ha, if_pos hb]
        linarith [hlt a ha]
      · simp only [f, if_neg ha, if_neg hb]
        have : (a - m) * c < (b - m) * c := mul_lt_mul_of_pos_right (by linarith) hc
        linarith
  have hsurj : Function.Surjective f := by
    intro w
    by_cases hw : m ≤ w
    · exact ⟨w, if_pos hw⟩
    · refine ⟨m + (w - m) / c, ?_⟩
      have : (w - m) / c < 0 := div_neg_of_neg_of_pos (by linarith [not_le.1 hw]) hc
      have hn : ¬ m ≤ m + (w - m) / c := by linarith
      simp only [f, if_neg hn]
      field_simp
      ring
  refine ⟨hmono.orderIsoOfSurjective f hsurj, fun z hz => if_pos hz, ?_⟩
  show f x = y
  have hne : m - x ≠ 0 := by linarith
  simp only [f, if_neg (not_le.2 hx), hc_def]
  field_simp
  ring

/-- Two increasing lists of reals of one length are carried into each other by an increasing
bijection, hence a homeomorphism, of the line. -/
theorem exists_orderIso_map_eq :
    ∀ {u v : List ℝ}, u.Pairwise (· < ·) → v.Pairwise (· < ·) → u.length = v.length →
      ∃ g : ℝ ≃o ℝ, u.map g = v
  | [], [], _, _, _ => ⟨OrderIso.refl ℝ, rfl⟩
  | [a], [b], _, _, _ => ⟨OrderIso.addRight (b - a), by simp⟩
  | a :: a' :: u, b :: b' :: v, hu, hv, hl => by
    rw [List.pairwise_cons] at hu hv
    obtain ⟨g, hg⟩ := exists_orderIso_map_eq hu.2 hv.2 (by simpa using hl)
    rw [List.map_cons, List.cons.injEq] at hg
    have hga : g a < b' := hg.1 ▸ g.strictMono (hu.1 a' (by simp))
    obtain ⟨k, hk, hkb⟩ := exists_orderIso_fix_Ici hga (hv.1 b' (by simp))
    have hge : ∀ z ∈ b' :: v, b' ≤ z := by
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact le_rfl
      · exact ((List.pairwise_cons.1 hv.2).1 z hz).le
    refine ⟨g.trans k, ?_⟩
    have hrest : (a' :: u).map (g.trans k) = b' :: v := by
      calc (a' :: u).map (g.trans k) = ((a' :: u).map g).map k := by
            rw [List.map_map]; rfl
        _ = (b' :: v).map k := by rw [List.map_cons, hg.1, hg.2]
        _ = b' :: v := by
            rw [List.map_congr_left (g := id) fun z hz => hk z (hge z hz), List.map_id]
    rw [List.map_cons, hrest, OrderIso.trans_apply, hkb]
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | [_], _ :: _ :: _, _, _, h => by simp at h
  | _ :: _ :: _, [_], _, _, h => by simp at h

/-- Let the list `l` be met in its order at the points `p`. It is met in the same order at the
points `q` exactly when an increasing homeomorphism of the line carries `p` to `q`. -/
theorem pairwise_position_iff {l : List α} {p q : α → ℝ}
    (hl : l.Pairwise fun a b => p a < p b) :
    (l.Pairwise fun a b => q a < q b) ↔ ∃ g : ℝ ≃o ℝ, ∀ a ∈ l, q a = g (p a) := by
  constructor
  · intro hq
    obtain ⟨g, hg⟩ := exists_orderIso_map_eq (List.pairwise_map.2 hl) (List.pairwise_map.2 hq)
      (by simp)
    refine ⟨g, fun a ha => ?_⟩
    rw [List.map_map] at hg
    exact (List.map_inj_left.1 hg a ha).symm
  · rintro ⟨g, hg⟩
    refine hl.imp_of_mem fun ha hb hab => ?_
    rw [hg _ ha, hg _ hb]
    exact g.strictMono hab

/-- One finite set of legs at distinct points of an interval is listed along it in one way
only. -/
theorem eq_of_pairwise_position {l l' : List α} {p : α → ℝ}
    (h : l.Pairwise fun a b => p a < p b) (h' : l'.Pairwise fun a b => p a < p b)
    (hp : l.Perm l') : l = l' :=
  hp.eq_of_pairwise (fun _ _ _ _ hab hba => absurd hba (lt_asymm hab)) h h'

variable {S : Type}

/-- Every presentation comes from a diagram with attaching points: its legs sit at points of the
open unit interval that increase along the list of each site. -/
theorem exists_position (D : TangleDiagram S) :
    ∃ p : D.L → ℝ, (∀ l, p l ∈ Set.Ioo 0 1) ∧ ∀ s, (D.legs s).Pairwise fun a b => p a < p b := by
  choose site hsite using D.legs_cover
  have hs : ∀ {s l}, l ∈ D.legs s → site l = s := fun {s l} hl => by
    by_contra h
    exact D.legs_disjoint _ _ h (hsite l) hl
  refine ⟨fun l => (((D.legs (site l)).idxOf l : ℝ) + 1) / ((D.legs (site l)).length + 1),
    fun l => ⟨by positivity, ?_⟩, fun s => ?_⟩
  · rw [div_lt_one (by positivity)]
    have : (D.legs (site l)).idxOf l < (D.legs (site l)).length :=
      List.idxOf_lt_length_iff.2 (hsite l)
    exact_mod_cast Nat.succ_lt_succ this
  · refine List.pairwise_iff_getElem.2 fun i j hi hj hij => ?_
    beta_reduce
    rw [hs (List.getElem_mem hi), hs (List.getElem_mem hj), (D.legs_nodup s).idxOf_getElem i hi,
      (D.legs_nodup s).idxOf_getElem j hj]
    gcongr

/-- Attaching points determine one presentation: if each leg has a component and a point, with
different legs at different points, there is exactly one way to list on each component the legs
attached to it in the order of their points. -/
theorem existsUnique_legs {L : Type*} [Fintype L] (site : L → S) (p : L → ℝ)
    (hp : Function.Injective fun l => (site l, p l)) :
    ∃! legs : S → List L, ∀ s, ((legs s).Pairwise fun a b => p a < p b) ∧
      ∀ l, l ∈ legs s ↔ site l = s := by
  classical
  have key : ∀ s, ∃ ls : List L, (ls.Pairwise fun a b => p a < p b) ∧
      ∀ l, l ∈ ls ↔ site l = s := by
    intro s
    have hinj : Function.Injective fun l : {l // site l = s} => p l.1 := fun a b hab =>
      Subtype.ext (hp (Prod.ext (a.2.trans b.2.symm) hab))
    let : LinearOrder {l // site l = s} := LinearOrder.lift' _ hinj
    refine ⟨((Finset.univ : Finset {l // site l = s}).sort).map Subtype.val, ?_, fun l => ?_⟩
    · exact List.pairwise_map.2 (Finset.sortedLT_sort _).pairwise
    · simp
  choose legs h₁ h₂ using key
  refine ⟨legs, fun s => ⟨h₁ s, h₂ s⟩, fun ls hls => funext fun s => ?_⟩
  refine eq_of_pairwise_position (hls s).1 (h₁ s) ((List.perm_ext_iff_of_nodup ?_ ?_).2 ?_)
  · exact (hls s).1.imp fun hab => fun h => absurd (h ▸ hab) (lt_irrefl _)
  · exact (h₁ s).imp fun hab => fun h => absurd (h ▸ hab) (lt_irrefl _)
  · exact fun l => ((hls s).2 l).trans (h₂ s l).symm

/-- The distance from the cut `c` to the point `x`, measured forwards on the circle of length
one. -/
private theorem fract_sub_of_le {x c : ℝ} (hx : x < 1) (hc : 0 ≤ c) (h : c ≤ x) :
    Int.fract (x - c) = x - c :=
  Int.fract_eq_self.2 ⟨sub_nonneg.2 h, by linarith⟩

private theorem fract_sub_of_lt {x c : ℝ} (hx : 0 ≤ x) (hc : c < 1) (h : x < c) :
    Int.fract (x - c) = x - c + 1 := by
  rw [← Int.fract_add_one, Int.fract_eq_self]
  exact ⟨by linarith, by linarith⟩

/-- Let the legs of a circle, met at the points `p` of `[0, 1)` from the cut at `0`, be the list
`l`. The lists that place them in the same way on the circle are exactly the lists read off
from the cuts `c` in `[0, 1)`: the legs in the order of their distance from `c` forwards along
the circle. -/
theorem sameLegs_circle_iff_exists_cut {l l' : List α} {p : α → ℝ}
    (hl : l.Pairwise fun a b => p a < p b) (hp : ∀ a ∈ l, p a ∈ Set.Ico (0 : ℝ) 1) :
    SiteKind.circle.SameLegs l l' ↔ ∃ c ∈ Set.Ico (0 : ℝ) 1, l'.Perm l ∧
      l'.Pairwise fun a b => Int.fract (p a - c) < Int.fract (p b - c) := by
  show l.IsRotated l' ↔ _
  have cut : ∀ u w : List α, l = u ++ w → ∀ c ∈ Set.Ico (0 : ℝ) 1, (∀ a ∈ u, p a < c) →
      (∀ a ∈ w, c ≤ p a) →
      (w ++ u).Pairwise fun a b => Int.fract (p a - c) < Int.fract (p b - c) := by
    rintro u w rfl c hc hu hw
    rw [List.pairwise_append] at hl
    have eu : ∀ a ∈ u, Int.fract (p a - c) = p a - c + 1 := fun a ha =>
      fract_sub_of_lt (hp a (List.mem_append_left _ ha)).1 hc.2 (hu a ha)
    have ew : ∀ a ∈ w, Int.fract (p a - c) = p a - c := fun a ha =>
      fract_sub_of_le (hp a (List.mem_append_right _ ha)).2 hc.1 (hw a ha)
    refine List.pairwise_append.2 ⟨hl.2.1.imp_of_mem fun ha hb hab => ?_,
      hl.1.imp_of_mem fun ha hb hab => ?_, fun a ha b hb => ?_⟩
    · rw [ew _ ha, ew _ hb]; linarith
    · rw [eu _ ha, eu _ hb]; linarith
    · rw [ew a ha, eu b hb]
      linarith [(hp a (List.mem_append_right _ ha)).2, (hp b (List.mem_append_left _ hb)).1]
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := h
    have hn : l.rotate n = l.drop (n % l.length) ++ l.take (n % l.length) :=
      List.rotate_eq_drop_append_take_mod
    set k := n % l.length
    have hperm : (l.rotate n).Perm l := List.rotate_perm l n
    rcases hw : l.drop k with _ | ⟨a, w⟩
    · refine ⟨0, ⟨le_rfl, zero_lt_one⟩, hperm, ?_⟩
      have ht : l.take k = l := by
        have := List.take_append_drop k l
        rwa [hw, List.append_nil] at this
      rw [hn, hw, ht, List.nil_append]
      simpa using cut [] l rfl 0 ⟨le_rfl, zero_lt_one⟩ (by simp) fun a ha => (hp a ha).1
    · have hdec : l = l.take k ++ a :: w := by rw [← hw, List.take_append_drop]
      have hl' := hl
      rw [hdec, List.pairwise_append, List.pairwise_cons] at hl'
      refine ⟨p a, hp a (by rw [hdec]; simp), hperm, ?_⟩
      rw [hn, hw]
      refine cut _ _ hdec _ (hp a (by rw [hdec]; simp)) (fun b hb => hl'.2.2 b hb a (by simp)) ?_
      intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact le_rfl
      · exact (hl'.2.1.1 b hb).le
  · rintro ⟨c, hc, hperm, hl'⟩
    obtain ⟨u, w, rfl, hu, hw⟩ : ∃ u w : List α, l = u ++ w ∧ (∀ a ∈ u, p a < c) ∧
        ∀ a ∈ w, c ≤ p a := by
      refine ⟨l.takeWhile fun a => p a < c, l.dropWhile fun a => p a < c,
        List.takeWhile_append_dropWhile.symm, fun a ha => by
          simpa using List.mem_takeWhile_imp ha, fun a ha => ?_⟩
      rcases hd : l.dropWhile (fun a => p a < c) with _ | ⟨b, w⟩
      · simp [hd] at ha
      · have hb : c ≤ p b := by
          have := List.head?_dropWhile_not (fun a => decide (p a < c)) l
          rw [hd] at this
          simpa using this
        rw [hd] at ha
        have hsub : (b :: w).Pairwise fun a b => p a < p b :=
          hl.sublist (hd ▸ (List.dropWhile_suffix _).sublist)
        rcases List.mem_cons.1 ha with rfl | ha
        · exact hb
        · exact hb.trans ((List.pairwise_cons.1 hsub).1 a ha).le
    have := (cut u w rfl c hc hu hw)
    obtain rfl : l' = w ++ u :=
      (hperm.trans List.perm_append_comm).eq_of_pairwise
        (fun _ _ _ _ hab hba => absurd hba (lt_asymm hab)) hl' this
    exact List.isRotated_append

end TangleDiagram

end Jacobi
