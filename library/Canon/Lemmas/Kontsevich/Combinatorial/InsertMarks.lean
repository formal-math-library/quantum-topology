/-
Marks below the maxima and above the minima of the diagram of a closed tangle.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.TwistedSlabs
import Canon.Lemmas.Tangle.MarkMove
import Canon.Lemmas.Tangle.MarkSum
import Canon.Lemmas.Tangle.MorseWordStandard
import Canon.Lemmas.Tangle.MorseWordStatics

/-!
# Marks at the extrema of a diagram

A window of the diagram of a closed tangle that reads one maximum, a cut below it and the
component through the left leg at the cut give a mark on this component with which the two
windows read the maximum with curls on its left leg; the same holds above a minimum.  So a word
with curls at its extrema is read on the diagram itself, and the sums of the multiplicities of the
marks on the components are known up to one for each extremum.

## Main definitions

* `Kontsevich.Plat.IsPointAt`: a component passes a height at a place counted from the left.
* `Kontsevich.Plat.capShare`: the share of a component in the curls below an extremum.

## Main statements

* `TangleB.IsWordIn.rewindow`: windows that contain the same part of the diagram read the same
  word.
* `Kontsevich.Plat.exists_marks_twistedSlab`: one slab.
-/

open Set Filter Topology Autonomous.WordCat TangleB

namespace TangleB

variable {a c : ℕ}

/-- The heights of the items of a window are heights of the tangle. -/
theorem IsItemAt.exists_jet {T : TangleB a c} {x₀ x₁ z : ℝ} {M : List (Mark a c)}
    {ws : List (Slab RibbonCat.sig)} (h : T.IsItemAt x₀ x₁ M z ws) :
    ∃ p ∈ T.carrier, p.2.2 = z := by
  rcases h with ⟨-, s, ⟨-, x, -, -, hnode, -, -⟩, -⟩ | ⟨m, -, ⟨-, hd, hz, -⟩, -⟩
  · obtain ⟨j, hj, hjq⟩ : ∃ j ∈ T.jets, proj j.1 = (x, z) := by
      cases hg : s.gen with
      | box g =>
        rw [hg] at hnode
        obtain ⟨j, hj, j', -, hjq, -⟩ := hnode
        exact ⟨j, hj, hjq⟩
      | cup s =>
        rw [hg] at hnode
        obtain ⟨κ, t, ht, hjq, -⟩ := hnode
        exact ⟨_, T.comp_mem_jets κ ht, hjq⟩
      | cap s =>
        rw [hg] at hnode
        obtain ⟨κ, t, ht, hjq, -⟩ := hnode
        exact ⟨_, T.comp_mem_jets κ ht, hjq⟩
    refine ⟨j.1, ?_, congrArg Prod.snd hjq⟩
    rw [carrier_eq_image_jets]
    exact ⟨j, hj, rfl⟩
  · refine ⟨T.comp m.comp m.param, ?_, hz⟩
    rw [carrier_eq_image_jets]
    exact ⟨_, T.comp_mem_jets m.comp hd, rfl⟩

/-- Two windows between which there is no point of the tangle read the same word, when no mark
lies between them. -/
theorem IsWordIn.rewindow {T : TangleB a c} {lo hi lo' hi' : ℝ} {M : List (Mark a c)}
    {w : List (Slab RibbonCat.sig)} (h : T.IsWordIn 0 T.width lo hi M w)
    (hin : ∀ p ∈ T.carrier, lo < p.2.2 → p.2.2 < hi → lo' < p.2.2 ∧ p.2.2 < hi')
    (hout : ∀ p ∈ T.carrier, lo' ≤ p.2.2 → p.2.2 ≤ hi' → lo ≤ p.2.2 ∧ p.2.2 ≤ hi)
    (hM : ∀ m ∈ M, lo' ≤ m.height T → m.height T ≤ hi' → lo ≤ m.height T ∧ m.height T ≤ hi) :
    T.IsWordIn 0 T.width lo' hi' M w := by
  obtain ⟨zs, ws, hs, hr, hf, rfl, ho⟩ := h
  refine ⟨zs, ws, hs, fun z hz => ?_, hf, rfl, fun z hz hn => ?_⟩
  · obtain ⟨wz, -, hitem⟩ := exists_of_forall₂_of_mem hf hz
    obtain ⟨p, hp, rfl⟩ := hitem.exists_jet
    exact hin p hp (hr _ hz).1 (hr _ hz).2
  · by_cases hz' : z ∈ Icc lo hi
    · exact ho z hz' hn
    · refine ⟨T.exists_isLevelWord_of_alone fun j hj hjz => absurd ?_ hz',
        fun m hm hmz => hz' ?_⟩
      · have hp : j.1 ∈ T.carrier := by
          rw [carrier_eq_image_jets]
          exact ⟨j, hj, rfl⟩
        exact hjz ▸ hout j.1 hp (hjz ▸ hz.1) (hjz ▸ hz.2)
      · exact hmz ▸ hM m hm (hmz ▸ hz.1) (hmz ▸ hz.2)

end TangleB

namespace Kontsevich

namespace Plat

variable {k : ℕ} {T : TangleB 0 k}

/-- The component `c` of the closed tangle `T` passes the height `z` at the place `i`, the points
of the height counted from `0` at the left. -/
def IsPointAt (T : TangleB 0 k) (z : ℝ) (c : Fin k) (i : ℕ) : Prop :=
  ∃ p ∈ range (T.circle c), p.2.2 = z ∧ {q ∈ T.carrier | q.2.2 = z ∧ q.1 < p.1}.ncard = i

/-- A point counted from the left carries marks, whose curls are read between the signs on its
left and on its right. -/
theorem IsPointAt.exists_isMarkAt {z : ℝ} {c : Fin k} {i : ℕ} (hp : IsPointAt T z c i)
    {l : List Bool} (hl : T.IsLevelWord 0 T.width z l) :
    ∃ t, ∀ m : ℤ, ∃ L R s, l = L ++ s :: R ∧ L.length = i ∧
      T.IsMarkAt 0 T.width z ⟨Sum.inr c, t, m⟩ (twistSlabs m s L R) := by
  obtain ⟨p, ⟨t, rfl⟩, hpz, hcard⟩ := hp
  have hjet : (T.circle c t, deriv (T.circle c) t) ∈ T.jets := Or.inr ⟨c, t, rfl⟩
  have hj : (T.circle c t, deriv (T.circle c) t) ∈ T.levelJets 0 T.width z :=
    ⟨hjet, hpz, (T.fst_mem_Ioo_of_mem_jets hjet).1, (T.fst_mem_Ioo_of_mem_jets hjet).2⟩
  obtain ⟨hclear, hstrand⟩ := hl
  obtain ⟨L, R, rfl, hL, hR⟩ := hstrand.split_of_mem hj
  obtain ⟨js, hjs, hpw, hreg, -⟩ := hstrand
  refine ⟨t, fun m => ⟨L, R, _, rfl, ?_, hclear, mem_univ _, hpz,
    (T.fst_mem_Ioo_of_mem_jets hjet).1, (T.fst_mem_Ioo_of_mem_jets hjet).2,
    hreg _ ((hjs _).2 hj), fun j' hj' hproj => ?_, L, R, hL, hR, rfl⟩⟩
  · obtain ⟨js₁, hm₁, hp₁, -, rfl⟩ := hL
    rw [← hcard, jetSigns, List.length_map]
    have hset : {q ∈ T.carrier | q.2.2 = z ∧ q.1 < (T.circle c t).1} =
        {q | q ∈ js₁.map Prod.fst} := by
      ext q
      simp only [mem_ofPred_eq, List.mem_map, carrier_eq_image_jets, mem_image]
      constructor
      · rintro ⟨⟨j, hj', rfl⟩, h1, h2⟩
        exact ⟨j, (hm₁ j).2 ⟨hj', h1, (T.fst_mem_Ioo_of_mem_jets hj').1, h2⟩, rfl⟩
      · rintro ⟨j, hj', rfl⟩
        obtain ⟨h1, h2, -, h3⟩ := (hm₁ j).1 hj'
        exact ⟨⟨j, h1, rfl⟩, h2, h3⟩
    rw [hset, ← List.coe_toFinset, ncard_coe_finset,
      List.toFinset_card_of_nodup, List.length_map]
    exact List.pairwise_map.2 (hp₁.imp fun hlt e => hlt.ne (congrArg Prod.fst e))
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hproj
    have hmem : j' ∈ js := (hjs j').2 ⟨hj', h2.trans hpz, (T.fst_mem_Ioo_of_mem_jets hj').1,
      (T.fst_mem_Ioo_of_mem_jets hj').2⟩
    by_contra hne
    exact fst_ne_of_pairwise_fst_lt hpw hmem ((hjs _).2 hj)
      (fun e => hne (congrArg Prod.fst e)) h1

/-- The share of the component `κ` in `n` curls below an extremum whose left leg below it is on
the component `c`: `n` below a maximum if `κ` is `c`, and `0` otherwise. -/
def capShare (n : ℤ) (c κ : Fin k) : Gen RibbonCat.sig → ℤ
  | .cap _ => if κ = c then n else 0
  | _ => 0

/-- A maximum with its curls is read with one mark on the cut below it. -/
theorem exists_mark_cap {lo ζ hi : ℝ} {L R : List Bool} {s : Bool} {M : List (Mark 0 k)}
    {u : List (Slab RibbonCat.sig)} (hlo : lo < ζ) (hhi : ζ < hi)
    (h₀ : T.IsWordIn 0 T.width lo ζ M u) (h₁ : T.IsWordIn 0 T.width ζ hi [] [⟨L, .cap s, R⟩])
    (hM : ∀ m ∈ M, m.height T < ζ) {l : List Bool} (hl : T.IsLevelWord 0 T.width ζ l)
    {c : Fin k} (hc : IsPointAt T ζ c L.length) (n : ℤ) :
    ∃ m : Mark 0 k, m.comp = Sum.inr c ∧ m.mult = (if s then n else n - 1) ∧
      m.height T = ζ ∧ T.IsWordIn 0 T.width lo hi (m :: M) (u ++ twistedSlab n ⟨L, .cap s, R⟩) := by
  obtain ⟨p, hp, hpz, -⟩ := id hc
  have hbox := T.circle_mem_openBox c (Classical.choose hp)
  rw [Classical.choose_spec hp] at hbox
  have hζ0 : 0 < ζ := hpz ▸ hbox.2.2.2.2.1
  have hζH : ζ < T.height := hpz ▸ hbox.2.2.2.2.2
  -- the word of the cut is the source of the maximum
  have hlword : l = L ++ ((!s) :: s :: R) := by
    have hclamp : T.IsWordIn 0 T.width ζ (min hi T.height) [] [⟨L, .cap s, R⟩] := by
      refine h₁.rewindow (fun q hq h1 h2 => ⟨h1, lt_min h2 ?_⟩)
        (fun q _ h1 h2 => ⟨h1, h2.trans (min_le_left _ _)⟩) fun _ hm => absurd hm List.not_mem_nil
      rw [carrier_eq_image_jets] at hq
      obtain ⟨j, (⟨i, -⟩ | ⟨i, t, rfl⟩), rfl⟩ := hq
      · exact i.elim0
      · exact (T.circle_mem_openBox i t).2.2.2.2.2
    obtain ⟨zs, ws, -, hr, -, -, ho⟩ := id hclamp
    obtain ⟨⟨l', hl'⟩, -⟩ := ho (min hi T.height) ⟨le_min hhi.le hζH.le, le_rfl⟩
      fun hmem => lt_irrefl _ (hr _ hmem).2
    have hpath := hclamp.isPath (le_min hhi.le hζH.le) hζ0.le (min_le_right _ _) hl hl'
    have := hpath.1
    simpa [Slab.src, Gen.dom] using this
  obtain ⟨t, ht⟩ := hc.exists_isMarkAt hl
  obtain ⟨L', R', s', hsplit, hlen, hmark⟩ := ht (if s then n else n - 1)
  obtain ⟨rfl, hrest⟩ := List.append_inj (hlword.symm.trans hsplit) hlen.symm
  obtain ⟨rfl, rfl⟩ := List.cons.inj hrest
  refine ⟨_, rfl, rfl, hmark.2.2.1, ?_⟩
  have hz := hmark.2.2.1
  exact IsWordIn.insert_mark (by rw [hz]; exact hlo) (by rw [hz]; exact hhi) (by rw [hz]; exact h₀)
    (by rw [hz]; exact (IsWordIn.congr_marks fun m hm hmem =>
      absurd hmem.1 (not_le.2 (hM m hm))).2 h₁) (by rw [hz]; exact hmark)

/-- A minimum with its curls is read with one mark above it. -/
theorem exists_mark_cup {lo ζ hi : ℝ} {L R : List Bool} {s : Bool} {M : List (Mark 0 k)}
    {u : List (Slab RibbonCat.sig)} (hlo : lo ≤ ζ)
    (h₀ : T.IsWordIn 0 T.width lo ζ M u) (h₁ : T.IsWordIn 0 T.width ζ hi [] [⟨L, .cup s, R⟩])
    (hM : ∀ m ∈ M, m.height T < ζ) :
    ∃ m : Mark 0 k, m.mult = (if s then -1 else 0) ∧ ζ < m.height T ∧ m.height T < hi ∧
      T.IsWordIn 0 T.width lo hi (m :: M) (u ++ twistedSlab 0 ⟨L, .cup s, R⟩) := by
  obtain ⟨zs, ws, -, hr, hf, hflat, ho⟩ := id h₁
  cases hf with
  | nil => simp at hflat
  | @cons z wz zs' ws' hitem hrest =>
    obtain ⟨slab, hlay, rfl⟩ := isItemAt_nil_iff.1 hitem
    obtain ⟨p, hp, hpz⟩ := hitem.exists_jet
    have hzbox : 0 < z ∧ z < T.height := by
      rw [carrier_eq_image_jets] at hp
      obtain ⟨j, (⟨i, -⟩ | ⟨i, t, rfl⟩), rfl⟩ := hp
      · exact i.elim0
      · exact ⟨hpz ▸ (T.circle_mem_openBox i t).2.2.2.2.1,
          hpz ▸ (T.circle_mem_openBox i t).2.2.2.2.2⟩
    rw [List.flatten_cons, List.singleton_append] at hflat
    obtain ⟨rfl, hnil⟩ := List.cons.inj hflat
    have hzs' : zs' = [] := by
      cases hrest with
      | nil => rfl
      | cons hi' _ =>
        obtain ⟨_, -, rfl⟩ := isItemAt_nil_iff.1 hi'
        simp at hnil
    subst hzs'
    obtain ⟨l₁, l₂, hpath, hev⟩ := hitem.exists_eventually_nhds hzbox
    have hz := hr z List.mem_cons_self
    obtain ⟨y, hy1, hy2, hy3⟩ : ∃ y, z < y ∧ y < hi ∧ T.IsLevelWord 0 T.width y l₂ := by
      have h1 : ∀ᶠ y in 𝓝[>] z, y < hi :=
        (eventually_lt_nhds hz.2).filter_mono nhdsWithin_le_nhds
      have h2 : ∀ᶠ y in 𝓝[>] z, z < y := self_mem_nhdsWithin
      obtain ⟨y, hy1, hy2, hy3⟩ :=
        (h1.and (h2.and (hev.filter_mono nhdsWithin_le_nhds))).exists
      exact ⟨y, hy2, hy1, hy3.2 hy2⟩
    have hl₂ : l₂ = L ++ (s :: (!s) :: R) := by
      simpa [Slab.tgt, Gen.cod] using hpath.2.symm
    obtain ⟨js, hjs, hpw, hreg, hsigns⟩ := hy3.2
    have hlen : L.length < js.length := by
      have := congrArg List.length (hl₂.symm.trans hsigns)
      simp only [jetSigns, List.length_map, List.length_append, List.length_cons] at this
      omega
    -- the component of the left leg
    obtain ⟨hjT, hjy, -, hjw⟩ := (hjs _).1 (List.getElem_mem hlen)
    obtain ⟨κ, t, hκ⟩ : ∃ κ t, js[L.length] = (T.circle κ t, deriv (T.circle κ) t) := by
      rcases hjT with ⟨i, -⟩ | ⟨i, t, e⟩
      · exact i.elim0
      · exact ⟨i, t, e⟩
    have hc : IsPointAt T y κ L.length := by
      refine ⟨T.circle κ t, ⟨t, rfl⟩, ?_, ?_⟩
      · rw [hκ] at hjy
        exact hjy
      · have hset : {q ∈ T.carrier | q.2.2 = y ∧ q.1 < (T.circle κ t).1} =
            {q | q ∈ (js.take L.length).map Prod.fst} := by
          have hx : (T.circle κ t).1 = js[L.length].1.1 := by rw [hκ]
          ext q
          simp only [mem_ofPred_eq, List.mem_map, carrier_eq_image_jets, mem_image, hx]
          rw [List.pairwise_iff_getElem] at hpw
          constructor
          · rintro ⟨⟨j, hj', rfl⟩, h1, h2⟩
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hjs j).2
              ⟨hj', h1, (T.fst_mem_Ioo_of_mem_jets hj').1, h2.trans hjw⟩)
            refine ⟨_, List.mem_take_iff_getElem.2 ⟨i, lt_min ?_ hi, rfl⟩, rfl⟩
            by_contra hle
            rcases (not_lt.1 hle).eq_or_lt with e | hlt
            · simp [← e] at h2
            · exact lt_asymm h2 (hpw _ _ hlen hi hlt)
          · rintro ⟨j, hj', rfl⟩
            obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.1 hj'
            have hi' : i < L.length := lt_of_lt_of_le hi (min_le_left _ _)
            obtain ⟨h1, h2, -, -⟩ := (hjs _).1 (List.getElem_mem (hi'.trans hlen))
            exact ⟨⟨_, h1, rfl⟩, h2, hpw _ _ (hi'.trans hlen) hlen hi'⟩
        rw [hset, ← List.coe_toFinset, ncard_coe_finset, List.toFinset_card_of_nodup,
          List.length_map, List.length_take, min_eq_left hlen.le]
        exact List.pairwise_map.2 ((hpw.sublist (List.take_sublist _ _)).imp
          fun hlt e => hlt.ne (congrArg Prod.fst e))
    obtain ⟨t', ht'⟩ := hc.exists_isMarkAt hy3
    obtain ⟨L', R', s', hsplit, hlen', hmark⟩ := ht' (if s then -1 else 0)
    obtain ⟨rfl, hrest'⟩ := List.append_inj (hl₂.symm.trans hsplit) hlen'.symm
    obtain ⟨rfl, rfl⟩ := List.cons.inj hrest'
    have hlow : T.IsWordIn 0 T.width ζ y [] [⟨L, .cup s, R⟩] := by
      refine ⟨[z], [[_]], List.pairwise_singleton _ _, fun z' hz' => ?_,
        List.Forall₂.cons hitem .nil, rfl, fun z' hz' hn => ho z' ⟨hz'.1, hz'.2.trans hy2.le⟩ hn⟩
      rw [List.mem_singleton.1 hz']
      exact ⟨hz.1, hy1⟩
    have hupp : T.IsWordIn 0 T.width y hi [] [] := by
      refine ⟨[], [], List.Pairwise.nil, fun z' hz' => absurd hz' List.not_mem_nil, .nil, rfl,
        fun z' hz' _ => ho z' ⟨(hz.1.trans hy1).le.trans hz'.1, hz'.2⟩ fun hmem => ?_⟩
      rw [List.mem_singleton.1 hmem] at hz'
      exact absurd hy1 (not_lt.2 hz'.1)
    have hmz := hmark.2.2.1
    refine ⟨_, rfl, by rw [hmz]; exact hz.1.trans hy1, by rw [hmz]; exact hy2, ?_⟩
    have hboth := h₀.append hlo (hz.1.trans hy1).le ((IsWordIn.congr_marks fun m hm hmem =>
      absurd hmem.1 (not_le.2 (hM m hm))).2 hlow)
    have hupp' := (IsWordIn.congr_marks fun m hm hmem =>
      absurd hmem.1 (not_le.2 ((hM m hm).trans (hz.1.trans hy1)))).2 hupp
    rw [← hmz] at hboth hupp' hmark hy1 hy2
    have hres := hboth.insert_mark (hlo.trans_lt (hz.1.trans hy1)) hy2 hupp' hmark
    simpa [twistedSlab] using hres

/-- **One slab with curls.** Below a window with one slab let a window read with marks; then the
two read the lower word and the slab with curls, with at most one further mark: below a maximum
on the component `c` of its left leg, so that the sums of the multiplicities change by the
curls prescribed there and at most one more. -/
theorem exists_marks_twistedSlab {lo ζ hi : ℝ} (sl : Slab RibbonCat.sig) {M : List (Mark 0 k)}
    {u : List (Slab RibbonCat.sig)} (hlo : lo < ζ) (hhi : ζ < hi)
    (h₀ : T.IsWordIn 0 T.width lo ζ M u) (h₁ : T.IsWordIn 0 T.width ζ hi [] [sl])
    (hM : ∀ m ∈ M, m.height T < ζ) (hnd : M.Nodup) {l : List Bool}
    (hl : T.IsLevelWord 0 T.width ζ l) {c : Fin k}
    (hc : ∀ s, sl.gen = .cap s → IsPointAt T ζ c sl.left.length) (n : ℤ) :
    ∃ M' : List (Mark 0 k), M'.Nodup ∧ (∀ m ∈ M', m.height T < hi) ∧
      T.IsWordIn 0 T.width lo hi M' (u ++ twistedSlab n sl) ∧
      ∀ κ, |markSum M' (Sum.inr κ) - markSum M (Sum.inr κ) - capShare n c κ sl.gen| ≤ 1 := by
  obtain ⟨L, g, R⟩ := sl
  cases g with
  | box g =>
    exact ⟨M, hnd, fun m hm => (hM m hm).trans hhi,
      h₀.append hlo.le hhi.le ((IsWordIn.congr_marks fun m hm hmem =>
        absurd hmem.1 (not_le.2 (hM m hm))).2 h₁), fun κ => by simp [capShare]⟩
  | cap s =>
    obtain ⟨m, hcomp, hmult, hh, hw⟩ :=
      exists_mark_cap hlo hhi h₀ h₁ hM hl (hc s rfl) n
    refine ⟨m :: M, List.nodup_cons.2 ⟨fun hm => lt_irrefl _ (hh ▸ hM m hm), hnd⟩,
      fun m' hm' => ?_, hw, fun κ => ?_⟩
    · rcases List.mem_cons.1 hm' with rfl | hm'
      · exact hh ▸ hhi
      · exact (hM m' hm').trans hhi
    · rw [markSum_cons, hcomp, hmult]
      simp only [Sum.inr.injEq, capShare]
      rcases eq_or_ne c κ with rfl | hne
      · cases s <;> simp
      · simp [hne, hne.symm]
  | cup s =>
    obtain ⟨m, hmult, hh, hh', hw⟩ := exists_mark_cup hlo.le h₀ h₁ hM
    refine ⟨m :: M, List.nodup_cons.2 ⟨fun hm => lt_asymm hh (hM m hm), hnd⟩,
      fun m' hm' => ?_, by simpa [twistedSlab] using hw, fun κ => ?_⟩
    · rcases List.mem_cons.1 hm' with rfl | hm'
      · exact hh'
      · exact (hM m' hm').trans hhi
    · rw [markSum_cons, hmult]
      simp only [capShare]
      split_ifs <;> simp

end Plat

end Kontsevich
