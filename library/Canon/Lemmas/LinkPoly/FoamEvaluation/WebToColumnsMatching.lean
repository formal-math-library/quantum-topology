/-
Matching the pieces of two webs with the same events.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.WebToColumnsLevels
import Mathlib.Data.List.Nodup

/-!
# Matching the pieces

Two webs cut at levels with the same events have the same pieces: the `k`-th strand of each slab
goes to the `k`-th one.  This keeps thicknesses and directions, and the points of every level with
their order.

## Main results

* `GlFoam.PlaneWeb.exists_cut_matching`: the matching of pieces and of points.
-/

namespace GlFoam

namespace PlaneWeb

variable {Γ : PlaneWeb} {ε : ℝ} {Lev : List ℝ} {K : List (Option SliceEvent)}
  {L : ℕ → List (Fin Γ.numEdges)}

/-- The segments of a slab are those that reach both of its levels. -/
theorem IsCutting.mem_crossing_slab (hL : Γ.IsCutting ε Lev) {i : ℕ} (hi : i + 1 < Lev.length)
    (e : Fin Γ.numEdges) :
    e ∈ Γ.crossing ε (slabHeight Lev (i + 1)) ↔
      Γ.InRange ε (Lev.getD i 0) e ∧ Γ.InRange ε (Lev.getD (i + 1) 0) e := by
  obtain ⟨a, ha, hat⟩ := exists_index_of_mem (hL.cover _ (tail_mem_points e))
  obtain ⟨b, hb, hbh⟩ := exists_index_of_mem (hL.cover _ (head_mem_points e))
  have mono : ∀ {u v : ℕ}, v < Lev.length → u ≤ v → Lev.getD u 0 ≤ Lev.getD v 0 :=
    fun {u v} hv huv => by
      rcases eq_or_lt_of_le huv with rfl | hlt
      exacts [le_rfl, (hL.level_lt hlt hv).le]
  have hbelow : ∀ {u : ℕ}, u < Lev.length → (Lev.getD u 0 < slabHeight Lev (i + 1) ↔ u ≤ i) := by
    intro u hu
    refine ⟨fun hlt => le_of_not_gt fun hc => ?_, fun hle => (hL.slabHeight_bounds hi.le hu).1 (by
      omega)⟩
    exact hlt.not_gt ((hL.slabHeight_bounds hi.le hu).2 hc)
  have habove : ∀ {u : ℕ}, u < Lev.length →
      (slabHeight Lev (i + 1) < Lev.getD u 0 ↔ i + 1 ≤ u) := by
    intro u hu
    refine ⟨fun hlt => le_of_not_gt fun hc => ?_, fun hle => (hL.slabHeight_bounds hi.le hu).2 hle⟩
    exact hlt.not_gt ((hL.slabHeight_bounds hi.le hu).1 hc)
  rw [mem_crossing]
  simp only [InRange, ← hat, ← hbh]
  rw [hbelow ha, hbelow hb, habove ha, habove hb]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨Set.mem_uIcc_of_le (mono (by omega) h1) (mono hb (by omega)),
        Set.mem_uIcc_of_le (mono hi (by omega)) (mono hb h2)⟩
    · exact ⟨Set.mem_uIcc_of_ge (mono (by omega) h1) (mono ha (by omega)),
        Set.mem_uIcc_of_ge (mono hi (by omega)) (mono ha h2)⟩
  · rintro ⟨h1, h2⟩
    have hlt := hL.level_lt (Nat.lt_succ_self i) hi
    rcases Set.mem_uIcc.1 h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rcases Set.mem_uIcc.1 h2 with ⟨h5, h6⟩ | ⟨h5, h6⟩
      · refine Or.inl ⟨le_of_not_gt fun hc => ?_, le_of_not_gt fun hc => ?_⟩
        · linarith [hL.level_lt hc ha]
        · linarith [hL.level_lt hc hi]
      · exfalso; linarith
    · rcases Set.mem_uIcc.1 h2 with ⟨h5, h6⟩ | ⟨h5, h6⟩
      · exfalso; linarith
      · refine Or.inr ⟨le_of_not_gt fun hc => ?_, le_of_not_gt fun hc => ?_⟩
        · linarith [hL.level_lt hc hb]
        · linarith [hL.level_lt hc hi]

/-- The strand of a piece. -/
theorem IsLadderLists.exists_strand (hL : Γ.IsCutting ε Lev) (hl : Γ.IsLadderLists ε Lev K L)
    (x : Γ.CutPiece ε Lev) : ∃ k : ℕ, (L (x.1.2 + 1))[k]? = some x.1.1 := by
  have hi : (x.1.2 : ℕ) + 1 < Lev.length := by omega
  exact List.mem_iff_getElem?.1
    (((hl.levelList _ hi.le).2 _).2 ((hL.mem_crossing_slab hi _).2 x.2))

/-- A strand has one place in its slab. -/
theorem IsLadderLists.strand_unique (hl : Γ.IsLadderLists ε Lev K L) {i k k' : ℕ}
    {e : Fin Γ.numEdges} (hi : i ≤ Lev.length) (hk : (L i)[k]? = some e)
    (hk' : (L i)[k']? = some e) : k = k' := by
  obtain ⟨hk1, hk2⟩ := List.getElem?_eq_some_iff.1 hk
  obtain ⟨hk1', hk2'⟩ := List.getElem?_eq_some_iff.1 hk'
  have hnd : (L i).Nodup := (hl.levelList i hi).1.imp (S := (· ≠ ·)) fun {a b} hlt (he : a = b) =>
    (lt_irrefl _) (he ▸ hlt)
  exact hnd.getElem_inj_iff.1 (hk2.trans hk2'.symm)

/-- A segment runs up exactly when its signed thickness is positive. -/
theorem level_lt_iff_signedThickness_pos (e : Fin Γ.numEdges) :
    level ε (Γ.tail e) < level ε (Γ.head e) ↔ 0 < Γ.signedThickness ε e := by
  have := Γ.thickness_pos e
  unfold signedThickness
  split_ifs with h
  · simp [h]; omega
  · simp [h]

/-- The thickness is the size of the signed thickness. -/
theorem natAbs_signedThickness (e : Fin Γ.numEdges) :
    (Γ.signedThickness ε e).natAbs = Γ.thickness e := by
  unfold signedThickness
  split_ifs <;> simp

open Classical in
/-- Two webs cut at levels with the same events: a bijection of the pieces and a map of the points
that keep thicknesses, ends, levels and the order on each level. -/
theorem exists_cut_matching {Γ' : PlaneWeb} {ε' : ℝ} {Lev' : List ℝ}
    (h : Γ.IsSweep ε) (h' : Γ'.IsSweep ε') (hL : Γ.IsLeveling ε Lev K)
    (hL' : Γ'.IsLeveling ε' Lev' K) :
    ∃ (σ : Fin (Γ.cut ε Lev h hL.toIsCutting).numEdges ≃
        Fin (Γ'.cut ε' Lev' h' hL'.toIsCutting).numEdges) (f : ℝ × ℝ → ℝ × ℝ),
      (∀ e, (Γ'.cut ε' Lev' h' hL'.toIsCutting).tail (σ e) =
        f ((Γ.cut ε Lev h hL.toIsCutting).tail e)) ∧
      (∀ e, (Γ'.cut ε' Lev' h' hL'.toIsCutting).head (σ e) =
        f ((Γ.cut ε Lev h hL.toIsCutting).head e)) ∧
      (∀ e, (Γ'.cut ε' Lev' h' hL'.toIsCutting).thickness (σ e) =
        (Γ.cut ε Lev h hL.toIsCutting).thickness e) ∧
      (∀ p ∈ (Γ.cut ε Lev h hL.toIsCutting).points,
        ∀ q ∈ (Γ.cut ε Lev h hL.toIsCutting).points,
        (level ε p < level ε q ↔ level ε' (f p) < level ε' (f q)) ∧
          (level ε p = level ε q → (p.1 < q.1 ↔ (f p).1 < (f q).1))) := by
  obtain ⟨L, hl⟩ := hL.exists_ladderLists h
  obtain ⟨L', hl'⟩ := hL'.exists_ladderLists h'
  have hlen : Lev'.length = Lev.length := hL'.length_eq.trans hL.length_eq.symm
  have hwt : ∀ i ≤ Lev.length, (L' i).map (Γ'.signedThickness ε') =
      (L i).map (Γ.signedThickness ε) := fun i hi =>
    (hl'.weights i (hi.trans hlen.ge)).trans (hl.weights i hi).symm
  -- corresponding pieces: same slab and same place in it
  let R : Γ.CutPiece ε Lev → Γ'.CutPiece ε' Lev' → Prop := fun x y =>
    (y.1.2 : ℕ) = x.1.2 ∧ ∃ k : ℕ, (L (x.1.2 + 1))[k]? = some x.1.1 ∧
      (L' (x.1.2 + 1))[k]? = some y.1.1
  have htot : ∀ x, ∃ y, R x y := fun x => by
    obtain ⟨k, hk⟩ := hl.exists_strand hL.toIsCutting x
    have hi : (x.1.2 : ℕ) + 1 < Lev.length := by omega
    have hklt := (List.getElem?_eq_some_iff.1 hk).1
    have hk' : k < (L' (x.1.2 + 1)).length := by
      have := congrArg List.length (hwt _ hi.le)
      simp only [List.length_map] at this
      omega
    refine ⟨⟨((L' (x.1.2 + 1))[k], ⟨x.1.2, by omega⟩), ?_⟩, rfl, k, hk,
      List.getElem?_eq_getElem hk'⟩
    exact (hL'.mem_crossing_slab (by omega) _).1
      (((hl'.levelList _ (by omega)).2 _).1 (List.getElem_mem hk'))
  have hsurj : ∀ y, ∃ x, R x y := fun y => by
    obtain ⟨k, hk⟩ := hl'.exists_strand hL'.toIsCutting y
    have hi : (y.1.2 : ℕ) + 1 < Lev.length := by omega
    have hklt := (List.getElem?_eq_some_iff.1 hk).1
    have hk' : k < (L (y.1.2 + 1)).length := by
      have := congrArg List.length (hwt _ hi.le)
      simp only [List.length_map] at this
      omega
    refine ⟨⟨((L (y.1.2 + 1))[k], ⟨y.1.2, by omega⟩), ?_⟩, rfl, k,
      List.getElem?_eq_getElem hk', hk⟩
    exact (hL.mem_crossing_slab (by omega) _).1
      (((hl.levelList _ (by omega)).2 _).1 (List.getElem_mem hk'))
  choose g hg using htot
  have huniq : ∀ {x x' y y'}, R x y → R x' y' → (x = x' ↔ y = y') := by
    rintro ⟨⟨e, i⟩, _⟩ ⟨⟨e', i'⟩, _⟩ ⟨⟨d, j⟩, _⟩ ⟨⟨d', j'⟩, _⟩ ⟨hij, k, hk, hk2⟩
      ⟨hij', k', hk', hk2'⟩
    simp only at hij hij' hk hk' hk2 hk2'
    simp only [Subtype.mk.injEq, Prod.mk.injEq]
    constructor <;> rintro ⟨rfl, rfl⟩
    · obtain rfl := hl.strand_unique (by omega) hk hk'
      exact ⟨Option.some_inj.1 (hk2.symm.trans hk2'), Fin.ext (by omega)⟩
    · obtain rfl : i = i' := Fin.ext (by omega)
      obtain rfl := hl'.strand_unique (by omega) hk2 hk2'
      exact ⟨Option.some_inj.1 (hk.symm.trans hk'), rfl⟩
  have hbij : Function.Bijective g := by
    refine ⟨fun x x' he => (huniq (hg x) (hg x')).2 he, fun y => ?_⟩
    obtain ⟨x, hx⟩ := hsurj y
    exact ⟨x, (huniq (hg x) hx).1 rfl⟩
  have hw : ∀ x, Γ'.signedThickness ε' (g x).1.1 = Γ.signedThickness ε x.1.1 := fun x => by
    obtain ⟨-, k, hk, hk'⟩ := hg x
    have := congrArg (fun l : List ℤ => l[k]?)
      (hwt ((x.1.2 : ℕ) + 1) (by omega : (x.1.2 : ℕ) + 1 ≤ Lev.length))
    simpa [hk, hk'] using this
  -- the point at the upper or lower end of a piece, and its image
  let node : Γ.CutPiece ε Lev × Bool → ℝ × ℝ := fun n =>
    Γ.pointAt ε (Lev.getD (n.1.1.2 + cond n.2 1 0) 0) n.1.1.1
  let image : Γ.CutPiece ε Lev × Bool → ℝ × ℝ := fun n =>
    Γ'.pointAt ε' (Lev'.getD (n.1.1.2 + cond n.2 1 0) 0) (g n.1).1.1
  have hidx : ∀ n : Γ.CutPiece ε Lev × Bool, (n.1.1.2 : ℕ) + cond n.2 1 0 < Lev.length := by
    rintro ⟨x, b⟩
    cases b <;> simp <;> omega
  have hcmp : ∀ n m : Γ.CutPiece ε Lev × Bool,
      (n.1.1.2 : ℕ) + cond n.2 1 0 = m.1.1.2 + cond m.2 1 0 →
      ((node n).1 < (node m).1 ↔ (image n).1 < (image m).1) := by
    rintro ⟨x, b⟩ ⟨x', b'⟩ hj
    obtain ⟨-, k, hk, hk2⟩ := hg x
    obtain ⟨-, k', hk', hk2'⟩ := hg x'
    have hlt : (x.1.2 : ℕ) + cond b 1 0 < Lev.length := hidx ⟨x, b⟩
    have hs : (x.1.2 : ℕ) + 1 = (x.1.2 + cond b 1 0) + cond (!b) 1 0 := by cases b <;> simp
    have hs' : (x'.1.2 : ℕ) + 1 = (x.1.2 + cond b 1 0) + cond (!b') 1 0 := by
      simp only at hj
      cases b' <;> simp <;> simp at hj <;> omega
    rw [hs] at hk hk2
    rw [hs'] at hk' hk2'
    show Γ.abscissa ε _ _ < Γ.abscissa ε _ _ ↔ Γ'.abscissa ε' _ _ < Γ'.abscissa ε' _ _
    simp only at hj ⊢
    rw [← hj, hl.order _ hlt (!b) (!b') k k' _ _ hk hk',
      hl'.order _ (by omega) (!b) (!b') k k' _ _ hk2 hk2']
  have hlev : ∀ n m : Γ.CutPiece ε Lev × Bool,
      (level ε (node n) < level ε (node m) ↔ level ε' (image n) < level ε' (image m)) ∧
        (level ε (node n) = level ε (node m) ↔
          (n.1.1.2 : ℕ) + cond n.2 1 0 = m.1.1.2 + cond m.2 1 0) := by
    intro n m
    have hn := hidx n
    have hm := hidx m
    simp only [node, image, level_pointAt]
    refine ⟨?_, fun he => hL.index_eq hn hm he, fun he => by rw [he]⟩
    rcases lt_trichotomy ((n.1.1.2 : ℕ) + cond n.2 1 0) (m.1.1.2 + cond m.2 1 0) with hh | hh | hh
    · exact iff_of_true (hL.level_lt hh hm) (hL'.level_lt hh (by omega))
    · rw [hh]; simp
    · exact iff_of_false (hL.level_lt hh hn).not_gt (hL'.level_lt hh (by omega)).not_gt
  have hwell : ∀ n m, node n = node m → image n = image m := by
    intro n m he
    have hj := (hlev n m).2.1 (by rw [he])
    have hx : (image n).1 = (image m).1 := by
      refine le_antisymm (le_of_not_gt fun hlt => ?_) (le_of_not_gt fun hlt => ?_)
      · exact absurd ((hcmp m n hj.symm).2 hlt) (by rw [he]; exact lt_irrefl _)
      · exact absurd ((hcmp n m hj).2 hlt) (by rw [he]; exact lt_irrefl _)
    simp only [image, pointAt] at hx ⊢
    rw [hj] at hx ⊢
    rw [hx]
  let f : ℝ × ℝ → ℝ × ℝ := fun q => if hq : ∃ n, node n = q then image hq.choose else q
  have hf : ∀ n, f (node n) = image n := fun n => by
    have hq : ∃ m, node m = node n := ⟨n, rfl⟩
    simp only [f, dif_pos hq]
    exact hwell _ _ hq.choose_spec
  let σ : Fin (Γ.cutSize ε Lev) ≃ Fin (Γ'.cutSize ε' Lev') :=
    (Γ.cutPiece ε Lev).trans ((Equiv.ofBijective g hbij).trans (Γ'.cutPiece ε' Lev').symm)
  have hσ : ∀ e, Γ'.cutPiece ε' Lev' (σ e) = g (Γ.cutPiece ε Lev e) := fun e => by
    simp [σ]
  have hend : ∀ x, Γ'.pieceStart ε' (g x) = f (Γ.pieceStart ε x) ∧
      Γ'.pieceFinish ε' (g x) = f (Γ.pieceFinish ε x) := by
    intro x
    have hup : level ε' (Γ'.tail (g x).1.1) < level ε' (Γ'.head (g x).1.1) ↔
        level ε (Γ.tail x.1.1) < level ε (Γ.head x.1.1) := by
      rw [level_lt_iff_signedThickness_pos, level_lt_iff_signedThickness_pos, hw]
    have h0 : f (Γ.pointAt ε (Lev.getD x.1.2 0) x.1.1) = image (x, false) := hf (x, false)
    have h1 : f (Γ.pointAt ε (Lev.getD (x.1.2 + 1) 0) x.1.1) = image (x, true) := hf (x, true)
    simp only [image, cond_false, cond_true, add_zero] at h0 h1
    unfold pieceStart pieceFinish
    by_cases hu : level ε (Γ.tail x.1.1) < level ε (Γ.head x.1.1)
    · rw [if_pos hu, if_pos (hup.2 hu), if_pos hu, if_pos (hup.2 hu), h0, h1, (hg x).1]
      exact ⟨rfl, rfl⟩
    · rw [if_neg hu, if_neg (mt hup.1 hu), if_neg hu, if_neg (mt hup.1 hu), h0, h1, (hg x).1]
      exact ⟨rfl, rfl⟩
  refine ⟨σ, f, fun e => ?_, fun e => ?_, fun e => ?_, fun p hp q hq => ?_⟩
  · exact (congrArg (Γ'.pieceStart ε') (hσ e)).trans (hend _).1
  · exact (congrArg (Γ'.pieceFinish ε') (hσ e)).trans (hend _).2
  · refine (congrArg (fun y => Γ'.thickness y.1.1) (hσ e)).trans ?_
    show _ = Γ.thickness (Γ.cutPiece ε Lev e).1.1
    rw [← natAbs_signedThickness (ε := ε'), hw, natAbs_signedThickness]
  · have hnode : ∀ p ∈ (Γ.cut ε Lev h hL.toIsCutting).points, ∃ n, node n = p := by
      intro p hp
      obtain ⟨e, he⟩ := mem_points_iff.1 hp
      rcases he with he | he <;> subst he
      · show ∃ n, node n = Γ.pieceStart ε (Γ.cutPiece ε Lev e)
        unfold pieceStart
        split_ifs
        exacts [⟨(_, false), rfl⟩, ⟨(_, true), rfl⟩]
      · show ∃ n, node n = Γ.pieceFinish ε (Γ.cutPiece ε Lev e)
        unfold pieceFinish
        split_ifs
        exacts [⟨(_, true), rfl⟩, ⟨(_, false), rfl⟩]
    obtain ⟨n, rfl⟩ := hnode p hp
    obtain ⟨m, rfl⟩ := hnode q hq
    rw [hf, hf]
    exact ⟨(hlev n m).1, fun he => hcmp n m ((hlev n m).2.1 he)⟩

/-- No end point of a web cut at levels lies strictly between the levels of one piece. -/
theorem cut_consecutive (h : Γ.IsSweep ε) (hL : Γ.IsCutting ε Lev)
    (e : Fin (Γ.cut ε Lev h hL).numEdges) {p : ℝ × ℝ} (hp : p ∈ (Γ.cut ε Lev h hL).points) :
    ¬(level ε ((Γ.cut ε Lev h hL).tail e) < level ε p ∧
        level ε p < level ε ((Γ.cut ε Lev h hL).head e) ∨
      level ε ((Γ.cut ε Lev h hL).head e) < level ε p ∧
        level ε p < level ε ((Γ.cut ε Lev h hL).tail e)) := by
  classical
  have hmem : ∀ i : ℕ, i < Lev.length → Lev.getD i 0 ∈ Lev := fun i hi => by
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  obtain ⟨e', he'⟩ := mem_points_iff.1 hp
  have hlev : level ε p ∈ Lev := by
    rcases he' with he' | he' <;> subst he'
    · show level ε (Γ.pieceStart ε (Γ.cutPiece ε Lev e')) ∈ Lev
      unfold pieceStart
      split_ifs <;> rw [level_pointAt] <;> exact hmem _ (by omega)
    · show level ε (Γ.pieceFinish ε (Γ.cutPiece ε Lev e')) ∈ Lev
      unfold pieceFinish
      split_ifs <;> rw [level_pointAt] <;> exact hmem _ (by omega)
  have key : ¬(Lev.getD (Γ.cutPiece ε Lev e).1.2 0 < level ε p ∧
      level ε p < Lev.getD ((Γ.cutPiece ε Lev e).1.2 + 1) 0) := fun hh => by
    rcases hL.eq_of_mem_Icc (i := (Γ.cutPiece ε Lev e).1.2) (by omega) hlev
      (Set.mem_uIcc_of_le hh.1.le hh.2.le) with h' | h' <;> linarith [hh.1, hh.2]
  have hlt := hL.level_lt (Nat.lt_succ_self ((Γ.cutPiece ε Lev e).1.2 : ℕ)) (by omega)
  show ¬(level ε (Γ.pieceStart ε _) < _ ∧ _ < level ε (Γ.pieceFinish ε _) ∨
    level ε (Γ.pieceFinish ε _) < _ ∧ _ < level ε (Γ.pieceStart ε _))
  unfold pieceStart pieceFinish
  split_ifs <;> simp only [level_pointAt] <;> rintro (h' | h') <;>
    first | exact key h' | linarith [h'.1, h'.2]

end PlaneWeb

end GlFoam
