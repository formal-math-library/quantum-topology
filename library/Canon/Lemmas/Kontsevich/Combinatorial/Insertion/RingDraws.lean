/-
A drawn diagram with a ring put in draws the link with a meridian.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramBase
import Canon.Lemmas.Kontsevich.Combinatorial.GroupLike
import Canon.Lemmas.Kontsevich.Combinatorial.Insertion.Composite
import Canon.Lemmas.Kontsevich.Combinatorial.Insertion.RingOld
import Canon.Lemmas.Kontsevich.Combinatorial.Insertion.RingPicture

/-!
# The picture of a diagram with a ring put in

A diagram with a ring put in at a point of the component `i` draws, when the diagram does, a
closed tangle whose link is the link of the diagram with a meridian of `i` added.

## Main results

* `Kontsevich.ParenthesizedDiagram.IsRingInsertion.exists_draws`.
-/

open Set TangleB Autonomous.WordCat
open scoped Manifold ContDiff Topology Real
open Kontsevich.Level.Shape (ringShape ringDirs passPlace midPlace)

noncomputable section

namespace Kontsevich.ParenthesizedDiagram

variable {k : ℕ}

/-- The slab of a level depends only on the directions on its two sides. -/
theorem slab_congr {k' : ℕ} {D : ParenthesizedDiagram k} {D' : ParenthesizedDiagram k'}
    {r r' : ℕ} (h0 : D'.dirs.getD r' [] = D.dirs.getD r [])
    (h1 : D'.dirs.getD (r' + 1) [] = D.dirs.getD (r + 1) []) (l : Level.Shape) :
    D'.slab r' l = D.slab r l := by
  cases l <;> simp only [slab, signs, isUp, h0, h1]

/-- The parameters of the cuts from the top of a ring to its bottom: outside at the first and
the last, and between the turns and the crossings otherwise. -/
def ringSigma (b q ρ : ℝ) (m : ℕ) : ℝ :=
  [-ρ, -((2 * b + q) / 3), -((b + 2 * q) / 3), 0, (b + 2 * q) / 3, (2 * b + q) / 3, ρ].getD m 0

/-- The parameters of the cuts increase and stay in the band, the inner five inside the ring,
with only the middle one between the crossings. -/
theorem ringSigma_spec {b q ρ : ℝ} (hq : 0 < q) (hqb : q < b) (hbρ : b < ρ) :
    (∀ m < 6, ringSigma b q ρ m < ringSigma b q ρ (m + 1)) ∧
      (∀ m ≤ 6, |ringSigma b q ρ m| ≤ ρ) ∧
      ∀ m, 1 ≤ m → m ≤ 5 → |ringSigma b q ρ m| < b ∧
        (|ringSigma b q ρ m| < q ↔ m = 3) ∧ |ringSigma b q ρ m| ≠ q := by
  have e : ∀ x : ℝ, 0 < x → |x| = x := fun x hx => abs_of_pos hx
  have e1 := e ((2 * b + q) / 3) (by linarith)
  have e2 := e ((b + 2 * q) / 3) (by linarith)
  have e3 := e ρ (by linarith)
  refine ⟨fun m hm => ?_, fun m hm => ?_, fun m h1 h2 => ?_⟩ <;> interval_cases m <;>
    simp only [ringSigma, List.getD_cons_zero, List.getD_cons_succ, abs_neg, abs_zero, e1, e2, e3]
  all_goals
    first
      | linarith
      | refine ⟨by linarith, ⟨fun hlt => ?_, fun he => ?_⟩, fun he => ?_⟩ <;>
          first | trivial | linarith

/-- The directions on a cut of a ring, as signs. -/
theorem map_not_ringDirs (s : List Bool) (p : ℕ) :
    (ringDirs s p).map not =
      (s.map not).take p ++ [true, true, false] ++ (s.map not).drop (p + 1) := by
  simp [ringDirs, List.map_take, List.map_drop]

namespace IsRingInsertion

variable {D : ParenthesizedDiagram k} {D' : ParenthesizedDiagram (k + 1)} {j p : ℕ}
  {t : FreeMagma Unit} (h : D.IsRingInsertion j t p D')
include h

/-- The directions of a diagram with a ring put in. -/
theorem getD_dirs (r : ℕ) : D'.dirs.getD r [] =
    if r ≤ j then D.dirs.getD r []
    else if r ≤ j + 5 then ringDirs (D.dirs.getD j []) p
    else D.dirs.getD (r - 6) [] := by
  rw [h.dirs_eq]; exact h.site.getD_insertDirs r

/-- The number of levels of a diagram with a ring put in. -/
theorem length_levels : D'.levels.length = D.levels.length + 6 := by
  rw [h.levels_eq, h.site.length_insertLevels]

/-- The signs at the cut of the site. -/
theorem signs_site : D.signs j = (D.signs j).take p ++ true :: (D.signs j).drop (p + 1) := by
  have hp : p < (D.signs j).length := by
    rw [signs, List.length_map, h.site.length_dirs_cut]; exact h.site.lt_leaves
  have hp' : p < (D.dirs.getD j []).length := by simpa [signs] using hp
  have hd : (D.signs j)[p] = true := by
    have := h.site.down
    rw [isUp, List.getD_eq_getElem _ _ hp'] at this
    simp only [signs, List.getElem_map, this, Bool.not_false]
  conv_lhs => rw [← List.take_append_drop p (D.signs j), List.drop_eq_getElem_cons hp, hd]

/-- The signs at a cut of the ring. -/
theorem signs_ring {r : ℕ} (h1 : j < r) (h2 : r ≤ j + 5) :
    D'.signs r = (D.signs j).take p ++ [true, true, false] ++ (D.signs j).drop (p + 1) := by
  rw [signs, h.getD_dirs, if_neg (by omega), if_pos h2, map_not_ringDirs, signs]

/-- The direction at a point of a cut of the ring. -/
theorem isUp_ring {r e : ℕ} (h1 : j < r) (h2 : r ≤ j + 5) (he : e < 2) :
    D'.isUp (r, p + e) = false := by
  have hp : p < (D.dirs.getD j []).length := by
    rw [h.site.length_dirs_cut]; exact h.site.lt_leaves
  have hl : ((D.dirs.getD j []).take p).length = p := by
    rw [List.length_take]; omega
  simp only [isUp, h.getD_dirs, if_neg (show ¬r ≤ j by omega), if_pos h2]
  rw [ringDirs, List.append_assoc, List.getD_append_right _ _ _ _ (by omega), hl,
    show p + e - p = e by omega]
  interval_cases e <;> simp

/-- The slabs of the six levels of the ring. -/
theorem slab_ring (a : Fin 6) :
    (D'.slab (j + a) (ringShape t p h.site.lt_leaves a)).toList =
      ![[(⟨(D.signs j).take p ++ [true], .cap false, (D.signs j).drop (p + 1)⟩ :
          Slab TangleB.RibbonCat.sig)], [],
        [⟨(D.signs j).take p, .box (true, true, true), false :: (D.signs j).drop (p + 1)⟩],
        [⟨(D.signs j).take p, .box (true, true, true), false :: (D.signs j).drop (p + 1)⟩], [],
        [⟨(D.signs j).take p ++ [true], .cup true, (D.signs j).drop (p + 1)⟩]] a := by
  have hs := h.signs_site
  have hl : ((D.signs j).take p).length = p := by
    rw [List.length_take, signs, List.length_map, h.site.length_dirs_cut]
    have := h.site.lt_leaves; omega
  have htake : (D.signs j).take (p + 1) = (D.signs j).take p ++ [true] := by
    conv_lhs => rw [hs, List.take_append, hl]
    simp [List.take_take]
  have e0 : D'.signs j = D.signs j := by rw [signs, h.getD_dirs, if_pos le_rfl, signs]
  have e6 : D'.signs (j + 6) = D.signs j := by
    rw [signs, h.getD_dirs, if_neg (by omega), if_neg (by omega), show j + 6 - 6 = j by omega,
      signs]
  have hup : ∀ m, 1 ≤ m → m ≤ 5 → D'.isUp (j + m, p + 1) = false ∧
      D'.isUp (j + m, p) = false := fun m h1 h2 =>
    ⟨h.isUp_ring (e := 1) (by omega) (by omega) one_lt_two,
      by simpa using h.isUp_ring (r := j + m) (e := 0) (by omega) (by omega) two_pos⟩
  have hmid : ∀ m, 1 ≤ m → m ≤ 5 →
      (D'.signs (j + m)).take p = (D.signs j).take p ∧
        (D'.signs (j + m)).drop (p + 2) = false :: (D.signs j).drop (p + 1) := fun m h1 h2 => by
    rw [h.signs_ring (by omega) (by omega), List.append_assoc]
    refine ⟨List.take_left' hl, ?_⟩
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), hl, show p + 2 - p = 2 by omega]
    rfl
  fin_cases a <;> simp only [ringShape, slab, Option.toList] <;>
    norm_num [add_assoc]
  · rw [e0, htake, (hup 1 le_rfl (by norm_num)).1]
    simp
  · rw [(hmid 2 (by norm_num) (by norm_num)).1, (hmid 2 (by norm_num) (by norm_num)).2,
      (hup 3 (by norm_num) (by norm_num)).1, (hup 3 (by norm_num) (by norm_num)).2]
    simp
  · rw [(hmid 3 (by norm_num) (by norm_num)).1, (hmid 3 (by norm_num) (by norm_num)).2,
      (hup 4 (by norm_num) (by norm_num)).1, (hup 4 (by norm_num) (by norm_num)).2]
    simp
  · rw [e6, htake, (hup 5 (by norm_num) le_rfl).1]
    simp

/-- **A ring put in draws a meridian.** -/
theorem exists_draws {i : Fin k} (hi : (j, p) ∈ D.walk i) {T : TangleB 0 k} (hT : D.Draws T) :
    ∃ (T' : TangleB 0 (k + 1)) (M : Link3 k) (M' : Link3 (k + 1)), D'.Draws T' ∧
      (circleLink3 T).IsotopicB M ∧ Knot.Link.HasMeridian M i M' ∧
      M'.IsotopicB (circleLink3 T') := by
  obtain ⟨z, hz, hbox, hlev⟩ := hT
  have hj := h.site.lt_length
  have hj1 := h.site.one_le
  have hs := h.signs_site
  have hlen : ((D.signs j).take p).length = p := by
    rw [List.length_take, signs, List.length_map, h.site.length_dirs_cut]
    have := h.site.lt_leaves; omega
  obtain ⟨hl, -, hpl⟩ := hlev ⟨j, hj⟩
  obtain ⟨P, ⟨τ₀, rfl⟩, hPz, hPn⟩ := hpl i p hi
  dsimp only at hl hPz hPn
  rw [← hPz, hs] at hl
  rw [← hPz] at hPn
  have hdown : z (j + 1) < z j := hz j hj
  have hup : z j < z (j - 1) := by
    simpa [Nat.sub_add_cancel hj1] using hz (j - 1) (show j - 1 < _ by omega)
  obtain ⟨T', a, b, c, ρ, u, v, hP, hlo, hhi, hpers, M, M', hM, hmer, hM'⟩ :=
    Insertion.exists_ringPicture T hl (hPn.trans hlen.symm) (hPz ▸ hdown) (hPz ▸ hup)
  refine ⟨T', M, M', ?_, hM, hmer, hM'⟩
  obtain ⟨hq0, hqb⟩ := hP.crossParam_mem
  set q := Insertion.crossParam a b c
  obtain ⟨hσlt, hσρ, hσin⟩ := ringSigma_spec hq0 hqb hP.b_lt
  set σ := ringSigma b q ρ
  have hρ0 : 0 < ρ := hP.b_pos.trans hP.b_lt
  set H : ℝ → ℝ := fun s => (T.circle i (τ₀ + s)).2.2 with hH
  have hσ0 : σ 0 = -ρ := rfl
  have hσ6 : σ 6 = ρ := rfl
  have hneg : H (-ρ) = (T.circle i (τ₀ - ρ)).2.2 := by simp [hH, sub_eq_add_neg]
  have hband : ∀ s, |s| ≤ ρ → H s ∈ Icc (H ρ) (H (-ρ)) := fun s hs' => by
    rw [hneg]; exact hP.height_mem hs'
  have hj0 : z j ∈ Icc (H ρ) (H (-ρ)) := by
    have := hband 0 (by simpa using hρ0.le)
    simpa [hH, hPz] using this
  have hlo' : z (j + 1) < H ρ := hlo
  have hhi' : H (-ρ) < z (j - 1) := hneg ▸ hhi
  have hmono : ∀ {r r'}, r ≤ r' → r' ≤ D.levels.length → z r' ≤ z r := by
    intro r r' hrr
    induction r', hrr using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ m _ ih => exact fun hm => (hz m (show m < _ by omega)).le.trans (ih (by omega))
  set z' : ℕ → ℝ := fun r => if r < j then z r else if r ≤ j + 6 then H (σ (r - j)) else z (r - 6)
    with hz'
  have zlt : ∀ {r}, r < j → z' r = z r := fun hr => by simp [hz', hr]
  have zring : ∀ m, m ≤ 6 → z' (j + m) = H (σ m) := fun m hm => by simp [hz', hm]
  have zge : ∀ {r}, j < r → z' (r + 6) = z r := fun {r} hr => by
    simp [hz', show ¬ r + 6 < j by omega, show ¬ r ≤ j by omega]
  have houtlt : ∀ {r}, r < j → H (-ρ) ≤ z r := fun hr =>
    hhi'.le.trans (hmono (show _ ≤ j - 1 by omega) (by omega))
  have houtgt : ∀ {r}, j < r → r ≤ D.levels.length → z r ≤ H ρ := fun hr hr' =>
    (hmono hr hr').trans hlo'.le
  have notmem : ∀ {r}, r ≠ j → r ≤ D.levels.length →
      z r ∉ Ioo (T.circle i (τ₀ + ρ)).2.2 (T.circle i (τ₀ - ρ)).2.2 := fun {r} hne hr hmem => by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hneg ▸ houtlt hlt; linarith [hmem.2]
    · have h2 : z r ≤ (T.circle i (τ₀ + ρ)).2.2 := houtgt hgt hr
      linarith [hmem.1]
  have hN := h.length_levels
  refine ⟨z', fun r hr => ?_, fun P hP' => ?_, fun ⟨r, hr⟩ => ?_⟩
  · rw [mem_Iio, hN] at hr
    rcases (show r + 1 < j ∨ r + 1 = j ∨ (∃ m < 6, r = j + m) ∨ r = j + 6 ∨
        ∃ r₀, j < r₀ ∧ r = r₀ + 6 from by
      by_cases h1 : r + 1 < j
      · exact Or.inl h1
      by_cases h2 : r + 1 = j
      · exact Or.inr (Or.inl h2)
      by_cases h3 : r < j + 6
      · exact Or.inr (Or.inr (Or.inl ⟨r - j, by omega, by omega⟩))
      by_cases h4 : r = j + 6
      · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨r - 6, by omega, by omega⟩))))
      with h1 | h1 | ⟨m, hm, rfl⟩ | rfl | ⟨r₀, h1, rfl⟩
    · rw [zlt h1, zlt (by omega)]; exact hz r (show r < _ by omega)
    · rw [show z' r = z r from zlt (by omega), h1, show z' j = H (σ 0) from zring 0 (by norm_num),
        hσ0, show r = j - 1 by omega]
      exact hhi'
    · rw [zring m hm.le, add_assoc, zring (m + 1) hm]
      exact hP.strictAntiOn_height (abs_le.1 (hσρ m hm.le)) (abs_le.1 (hσρ (m + 1) hm)) (hσlt m hm)
    · rw [zring 6 le_rfl, hσ6, show j + 6 + 1 = (j + 1) + 6 by omega, zge (by omega)]
      exact hlo'
    · rw [zge h1, show r₀ + 6 + 1 = (r₀ + 1) + 6 by omega, zge (by omega)]
      exact hz r₀ (show r₀ < _ by omega)
  · rw [hN, zge hj, zlt hj1]
    rcases hP.carrier_height hP' with hP' | hP'
    · exact hbox P hP'
    · exact ⟨(houtgt hj le_rfl).trans_lt hP'.1, hP'.2.trans_le (hneg ▸ houtlt hj1)⟩
  · have hr' : r < D.levels.length + 6 := hN ▸ hr
    rw [show ((⟨r, hr⟩ : Fin D'.levels.length) : ℕ) = r from rfl,
      show D'.levels[(⟨r, hr⟩ : Fin D'.levels.length)] = (D.insertLevels j t p h.site.lt_leaves)[r]'(
        by rw [h.site.length_insertLevels]; exact hr') from List.getElem_of_eq h.levels_eq _]
    refine ⟨?_, ?_, ?_⟩
    -- the regular levels
    · rcases (show r < j ∨ (∃ m ≤ 6, r = j + m) ∨ ∃ r₀, j < r₀ ∧ r = r₀ + 6 from by
        by_cases h1 : r < j
        · exact Or.inl h1
        by_cases h2 : r ≤ j + 6
        · exact Or.inr (Or.inl ⟨r - j, by omega, by omega⟩)
        exact Or.inr (Or.inr ⟨r - 6, by omega, by omega⟩))
        with h1 | ⟨m, hm, rfl⟩ | ⟨r₀, h1, rfl⟩
      · rw [zlt h1, hP.width_eq, signs, h.getD_dirs, if_pos h1.le, ← signs]
        exact hP.isLevelWord_old (notmem h1.ne (by omega)) (hlev ⟨r, by omega⟩).1
      · rw [zring m hm]
        by_cases hout : m = 0 ∨ m = 6
        · have habs : |σ m| = ρ := by
            rcases hout with rfl | rfl
            · rw [hσ0, abs_neg, abs_of_pos hρ0]
            · rw [hσ6, abs_of_pos hρ0]
          have := hP.isLevelWord_out habs.le (habs ▸ hP.b_lt)
          rw [← hs] at this
          rcases hout with rfl | rfl
          · rw [signs, h.getD_dirs, if_pos (Nat.add_zero j).le, ← signs]; exact this
          · rw [signs, h.getD_dirs, if_neg (by omega), if_neg (by omega),
              show j + 6 - 6 = j by omega, ← signs]
            exact this
        · obtain ⟨hb', -, hq'⟩ := hσin m (by omega) (by omega)
          rw [h.signs_ring (by omega) (by omega)]
          exact hP.isLevelWord_in hb' hq'
      · rw [zge h1, hP.width_eq, signs, h.getD_dirs, if_neg (by omega), if_neg (by omega),
          Nat.add_sub_cancel, ← signs]
        exact hP.isLevelWord_old (notmem h1.ne' (by omega)) (hlev ⟨r₀, by omega⟩).1
    -- the windows
    · rcases (show r < j ∨ (∃ a : Fin 6, r = j + a) ∨ ∃ r₀, j ≤ r₀ ∧ r = r₀ + 6 from by
        by_cases h1 : r < j
        · exact Or.inl h1
        by_cases h2 : r < j + 6
        · exact Or.inr (Or.inl ⟨⟨r - j, by omega⟩, by simp; omega⟩)
        exact Or.inr (Or.inr ⟨r - 6, by omega, by omega⟩))
        with h1 | ⟨e, rfl⟩ | ⟨r₀, h1, rfl⟩
      · rw [h.site.getElem_insertLevels_lt h1,
          slab_congr (D := D) (r := r) (by rw [h.getD_dirs, if_pos h1.le])
            (by rw [h.getD_dirs, if_pos (show r + 1 ≤ j by omega)]), zlt h1]
        have hw := (hlev ⟨r, by omega⟩).2.1
        by_cases h2 : r + 1 < j
        · rw [zlt h2]
          exact hP.isWordIn_old (Or.inr (hneg ▸ houtlt h2)) hw
        · obtain rfl : r + 1 = j := by omega
          rw [show z' (r + 1) = H (σ 0) from zring 0 (by norm_num), hσ0, hneg]
          exact hP.isWordIn_above (hneg ▸ hj0) (hneg ▸ houtlt h1) hw
      · rw [h.site.getElem_insertLevels_ring e, h.slab_ring e, zring e e.isLt.le, add_assoc,
          zring ((e : ℕ) + 1) e.isLt]
        fin_cases e <;> simp [σ, ringSigma, hH]
        · exact hP.isWordIn_cap (r := (2 * b + q) / 3) (by linarith) (by linarith)
        · exact hP.isWordIn_nil (by linarith) (Or.inr ⟨by linarith, by linarith⟩)
        · simpa using hP.isWordIn_cross (s₁ := -((b + 2 * q) / 3)) (s₂ := 0) (by linarith)
            (by linarith) (Or.inr ⟨by linarith, by linarith, le_rfl⟩)
        · simpa using hP.isWordIn_cross (s₁ := 0) (s₂ := (b + 2 * q) / 3) (by linarith)
            (by linarith) (Or.inl ⟨le_rfl, by linarith, by linarith⟩)
        · exact hP.isWordIn_nil (by linarith) (Or.inl ⟨by linarith, by linarith⟩)
        · exact hP.isWordIn_cup (by linarith) (by linarith)
      · rw [h.site.getElem_insertLevels_ge h1 (by omega),
          slab_congr (D := D) (r := r₀)
            (by rw [h.getD_dirs, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel])
            (by rw [h.getD_dirs, if_neg (by omega), if_neg (by omega),
              show r₀ + 6 + 1 - 6 = r₀ + 1 by omega]),
          show r₀ + 6 + 1 = (r₀ + 1) + 6 by omega, zge (by omega)]
        have hw := (hlev ⟨r₀, by omega⟩).2.1
        rcases eq_or_lt_of_le h1 with rfl | h2
        · rw [zring 6 le_rfl, hσ6]
          exact hP.isWordIn_below (hneg ▸ hj0) hlo'.le hw
        · rw [zge h2]
          exact hP.isWordIn_old (Or.inl (houtgt h2 (by omega))) hw
    -- the components
    · intro d n hd
      rw [h.walk_eq, insertWalk] at hd
      induction d using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last, mem_map_ringPath] at hd
        dsimp only at hd
        obtain ⟨m, rfl, h1, h5⟩ : ∃ m, r = j + m ∧ 1 ≤ m ∧ m ≤ 5 :=
          ⟨r - j, by rcases hd with hd | hd | hd <;> omega⟩
        obtain ⟨hb', hq3, hq'⟩ := hσin m h1 h5
        rw [zring m (by omega)]
        refine hP.exists_place_ring hb' hq' ?_
        rw [hlen]
        split_ifs with hlt
        · have := hq3.1 hlt
          rcases hd with hd | hd | hd <;> omega
        · have : m ≠ 3 := fun e => hlt (hq3.2 e)
          rcases hd with hd | hd | hd <;> omega
      | cast d =>
        rw [Fin.snoc_castSucc, List.mem_flatMap] at hd
        obtain ⟨x, hx, hd⟩ := hd
        have hx1 : x.1 < D.levels.length :=
          (D.mem_cutPoints.1 (D.mem_cutPoints_of_mem_walk hx)).1
        have hold := (hlev ⟨x.1, hx1⟩).2.2 d x.2 hx
        rcases mem_insertPoint.1 hd with ⟨hne, e⟩ | ⟨hxj, m, hm, e⟩
        · have e1 := congrArg Prod.fst e
          have e2 := congrArg Prod.snd e
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · simp only [shiftCut, if_pos hlt] at e1 e2
            subst e1 e2
            rw [zlt hlt]
            exact hP.exists_place_old (notmem hne (by omega)) hold
          · simp only [shiftCut, if_neg (show ¬x.1 < j by omega)] at e1 e2
            subst e1 e2
            rw [zge hgt]
            exact hP.exists_place_old (notmem hne (by omega)) hold
        · have e1 := congrArg Prod.fst e
          have e2 := congrArg Prod.snd e
          dsimp only at e1 e2
          subst e1 e2
          rw [zring m (by omega)]
          have hsρ := hσρ m (by omega)
          have hold' : ∃ P ∈ range (T.circle d), P.2.2 = (T.circle i τ₀).2.2 ∧
              {Q ∈ T.carrier | Q.2.2 = (T.circle i τ₀).2.2 ∧ Q.1 < P.1}.ncard = x.2 := by
            rw [hPz]; simpa only [hxj] using hold
          by_cases hout : m = 0 ∨ m = 6
          · have habs : |σ m| = ρ := by
              rcases hout with rfl | rfl
              · rw [hσ0, abs_neg, abs_of_pos hρ0]
              · rw [hσ6, abs_of_pos hρ0]
            have hbρ := hP.b_lt
            have := hP.exists_place hsρ (by rw [habs]; exact hbρ.ne')
              (by rw [habs]; exact (hqb.trans hbρ).ne') (hpers _ hsρ d x.2 hold')
            rw [habs, if_neg (not_lt.2 (hqb.trans hbρ).le), if_pos hbρ, hlen] at this
            convert this using 5
            rcases hout with rfl | rfl <;> simp [passPlace, Insertion.IsRingPicture.shiftPlace]
          · obtain ⟨hb', hq3, hq'⟩ := hσin m (by omega) (by omega)
            have := hP.exists_place hsρ hb'.ne hq' (hpers _ hsρ d x.2 hold')
            rw [if_neg (not_lt.2 hb'.le), hlen] at this
            convert this using 5
            simp only [show |σ m| < Insertion.crossParam a b c ↔ m = 3 from hq3]
            obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
            have hm4 : m ≤ 4 := by omega
            rw [show passPlace p (m + 1) x.2 = midPlace p m x.2 by interval_cases m <;> rfl]
            simp only [midPlace, Insertion.IsRingPicture.shiftPlace]
            split_ifs <;> omega

end IsRingInsertion

end Kontsevich.ParenthesizedDiagram
