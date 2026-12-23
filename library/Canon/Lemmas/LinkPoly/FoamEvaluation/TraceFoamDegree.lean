/-
Colourings and their degrees under moves of webs that respect levels.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.FoamWeightsWeb
import Canon.Lemmas.LinkPoly.FoamEvaluation.WebToColumnsSweepOrder
import Canon.LinkPoly.MOYEvaluation
import Mathlib.Tactic.Linarith

/-!
# Colourings of webs moved along levels

The passages of the angle `0` of a closed curve are as many as those of the angle of a tilted
horizontal, and these depend only on which of two neighbours on one level is further left.  So a
move of the end points that respects the levels and their orders keeps the colourings, their
degrees and the evaluation.

* `GlFoam.PlaneWeb.bichromeRotation_eq_tiltRotation`: the tilted count of the passages.
* `GlFoam.IsLevelMove`: such a move.
* `GlFoam.IsLevelMove.isColouring_iff`, `GlFoam.IsLevelMove.colouringDegree_eq`: what it keeps.
-/

namespace GlFoam

open PlaneWeb

open Classical in
/-- The signed passages of the direction of a line at which the height `y - ε x` is constant, when
turning from `u` to `v` by less than a half turn. -/
noncomputable def tiltPassage (ε : ℝ) (u v : ℝ × ℝ) : ℤ :=
  if level ε u < 0 ∧ 0 < level ε v ∧ 0 < planeCross u v then 1
  else if 0 < level ε u ∧ level ε v < 0 ∧ planeCross u v < 0 then -1
  else 0

open Classical in
/-- The sign of the wedge between the angle `0` and the tilted one that holds a direction. -/
noncomputable def tiltWedge (ε : ℝ) (u : ℝ × ℝ) : ℤ :=
  (if 0 < u.1 ∧ ¬ PointsDown u ∧ level ε u < 0 then 1 else 0) -
    if 0 < u.1 ∧ PointsDown u ∧ 0 < level ε u then 1 else 0

/-- The passages of the two angles differ by the change of the wedge. -/
theorem passage_eq_tiltPassage {ε : ℝ} {u v : ℝ × ℝ} (hu : level ε u ≠ 0) (hv : level ε v ≠ 0)
    (hcr : planeCross u v = 0 → (0 < level ε u ↔ 0 < level ε v)) :
    passage u v = tiltPassage ε u v + tiltWedge ε v - tiltWedge ε u := by
  obtain ⟨a, b⟩ := u
  obtain ⟨c, d⟩ := v
  simp only [level, planeCross] at hu hv hcr
  unfold passage tiltPassage tiltWedge PointsDown planeCross level
  simp only []
  by_cases hDu : b < 0 ∨ b = 0 ∧ a < 0 <;> by_cases hDv : d < 0 ∨ d = 0 ∧ c < 0 <;>
    rcases lt_or_gt_of_ne hu with h1 | h1 <;> rcases lt_or_gt_of_ne hv with h2 | h2 <;>
    simp only [hDu, hDv, h1, h2, h1.not_gt, h2.not_gt, not_true_eq_false, not_false_eq_true,
      false_and, true_and, and_false, and_true, if_false, sub_self, add_zero, zero_add, sub_zero,
      zero_sub]
  all_goals
    try simp only [not_or, not_and, not_lt] at hDu hDv
    try split_ifs
  all_goals first
    | rfl
    | omega
    | (simp; done)
    | (exfalso; linarith [(hcr (by linarith)).1 (by linarith)])
    | (exfalso; linarith [(hcr (by linarith)).2 (by linarith)])
    | ((try rcases hDu with hb | ⟨hb, hb'⟩) <;> (try rcases hDv with hd | ⟨hd, hd'⟩) <;>
        rcases lt_trichotomy a 0 with ha | ha | ha <;>
        rcases lt_trichotomy c 0 with hc | hc | hc <;>
        (try subst_vars) <;>
        first
        | (exfalso; linarith)
        | (exfalso; nlinarith)
        | (exfalso
           have hd : 0 < d := hDv.1.lt_of_ne fun e => absurd (hDv.2 e.symm) (not_le.2 hc)
           nlinarith [mul_pos ha hd, mul_nonneg hDu.1 (neg_pos.2 hc).le])
        | (exfalso
           have hb : 0 < b := hDu.1.lt_of_ne fun e => absurd (hDu.2 e.symm) (not_le.2 ha)
           nlinarith [mul_pos hc hb, mul_nonneg hDv.1 (neg_pos.2 ha).le]))

namespace PlaneWeb

variable {N : ℕ} {Γ : PlaneWeb} {γ : Fin Γ.numEdges → Finset (Fin N)} {i j : Fin N}

/-- The passages between the curves of two colours counted at a tilted angle. -/
noncomputable def tiltRotation (Γ : PlaneWeb) (ε : ℝ) (c : Fin Γ.numEdges → Finset (Fin N))
    (i j : Fin N) : ℤ := by
  classical
  exact ∑ e, ∑ e',
    if e ≠ e' ∧ Γ.IsBichrome c i j e ∧ Γ.IsBichrome c i j e' ∧
        Γ.bichromeTarget c i e = Γ.bichromeSource c i e'
    then tiltPassage ε (Γ.bichromeTarget c i e - Γ.bichromeSource c i e)
      (Γ.bichromeTarget c i e' - Γ.bichromeSource c i e')
    else 0

/-- Of the curves of two colours one segment comes into and one leaves every end of theirs. -/
theorem IsColouring.bichrome_pair (h : Γ.IsColouring γ) {p : ℝ × ℝ} {e : Fin Γ.numEdges}
    (he : Γ.IsBichrome γ i j e) (hp : e ∈ Γ.segmentsThrough p) :
    ∃ e', e' ≠ e ∧ Γ.IsBichrome γ i j e' ∧
      (Γ.bichromeTarget γ i e = p → Γ.bichromeSource γ i e' = p) ∧
      (Γ.bichromeSource γ i e = p → Γ.bichromeTarget γ i e' = p) ∧
      ∀ x ∈ Γ.segmentsThrough p, Γ.IsBichrome γ i j x → x = e ∨ x = e' := by
  rcases card_segmentsThrough hp with hc | hc
  · obtain ⟨x, hA, hne, hor, -⟩ := exists_opposite hp hc
    have hx : γ x = γ e := h.eq_of_card_two hp hc x (by simp [hA])
    have h₁ := Γ.tail_ne_head e
    have h₂ := Γ.tail_ne_head x
    refine ⟨x, hne.symm, by simpa [IsBichrome, hx] using he, ?_, ?_, fun y hy _ => ?_⟩
    all_goals try
      simp only [bichromeTarget, bichromeSource, hx]
      intro hp'
      rcases hor with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> split_ifs at hp' ⊢ <;>
        first
          | assumption
          | exact absurd (ha.trans hp'.symm) h₁
          | exact absurd (hp'.trans ha.symm) h₁
    simpa [hA] using hy
  · obtain ⟨a, b, c, hA, hab, hbc, hac, hor, -⟩ := exists_split hc
    obtain ⟨hi, hi'⟩ := h.mem_thick_iff hA hbc hor i
    obtain ⟨hj, hj'⟩ := h.mem_thick_iff hA hbc hor j
    have ha' := Γ.tail_ne_head a
    have hb' := Γ.tail_ne_head b
    have hc' := Γ.tail_ne_head c
    have ha'' := ha'.symm
    have hb'' := hb'.symm
    have hc'' := hc'.symm
    have hba := hab.symm
    have hcb := hbc.symm
    have hca := hac.symm
    rw [hA] at hp ⊢
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp ⊢
    unfold IsBichrome bichromeTarget bichromeSource at *
    by_cases ib : i ∈ γ b <;> by_cases ic : i ∈ γ c <;> by_cases jb : j ∈ γ b <;>
      by_cases jc : j ∈ γ c <;> rcases hp with h' | h' | h' <;> rw [h'] at he ⊢ <;> clear h'
    all_goals first
      | (exfalso; simp_all; done)
      | (rcases hor with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ <;>
          first
            | (refine ⟨a, ?_⟩; simp_all; done)
            | (refine ⟨b, ?_⟩; simp_all; done)
            | (refine ⟨c, ?_⟩; simp_all))

/-- The segment that a curve of two colours reaches next. -/
theorem IsColouring.exists_next (h : Γ.IsColouring γ) {e : Fin Γ.numEdges}
    (he : Γ.IsBichrome γ i j e) :
    ∃! e', e ≠ e' ∧ Γ.IsBichrome γ i j e' ∧
      Γ.bichromeTarget γ i e = Γ.bichromeSource γ i e' := by
  obtain ⟨e', hne, hb, h₁, -, huni⟩ := h.bichrome_pair (p := Γ.bichromeTarget γ i e) he
    (mem_segmentsThrough.2 (by unfold bichromeTarget; split_ifs <;> simp))
  refine ⟨e', ⟨hne.symm, hb, (h₁ rfl).symm⟩, fun x hx => ?_⟩
  exact (huni x (mem_segmentsThrough.2 (by
    rw [hx.2.2]; unfold bichromeSource; split_ifs <;> simp)) hx.2.1).resolve_left hx.1.symm

/-- The segment that a curve of two colours comes from. -/
theorem IsColouring.exists_previous (h : Γ.IsColouring γ) {e' : Fin Γ.numEdges}
    (he : Γ.IsBichrome γ i j e') :
    ∃! e, e ≠ e' ∧ Γ.IsBichrome γ i j e ∧
      Γ.bichromeTarget γ i e = Γ.bichromeSource γ i e' := by
  obtain ⟨e, hne, hb, -, h₂, huni⟩ := h.bichrome_pair (p := Γ.bichromeSource γ i e') he
    (mem_segmentsThrough.2 (by unfold bichromeSource; split_ifs <;> simp))
  refine ⟨e, ⟨hne, hb, h₂ rfl⟩, fun x hx => ?_⟩
  exact (huni x (mem_segmentsThrough.2 (by
    rw [← hx.2.2]; unfold bichromeTarget; split_ifs <;> simp)) hx.2.1).resolve_left hx.1

/-- Where a curve of two colours leaves and enters a segment differ by its direction. -/
theorem bichrome_vector (γ : Fin Γ.numEdges → Finset (Fin N)) (i : Fin N) (e : Fin Γ.numEdges) :
    Γ.bichromeTarget γ i e - Γ.bichromeSource γ i e = Γ.head e - Γ.tail e ∨
      Γ.bichromeTarget γ i e - Γ.bichromeSource γ i e = Γ.tail e - Γ.head e := by
  by_cases h : i ∈ γ e <;> simp [bichromeTarget, bichromeSource, h]

/-- Two consecutive segments of a curve are not opposite. -/
theorem not_opposite {e e' : Fin Γ.numEdges} (hne : e ≠ e')
    (hp : Γ.bichromeTarget γ i e = Γ.bichromeSource γ i e') {t : ℝ} (ht : 0 < t) :
    Γ.bichromeTarget γ i e' - Γ.bichromeSource γ i e' ≠
      -(t • (Γ.bichromeTarget γ i e - Γ.bichromeSource γ i e)) := by
  intro hv
  refine middle_not_ray (p := Γ.bichromeTarget γ i e) (e := e) (e' := e')
    (mem_segmentsThrough.2 ?_) (mem_segmentsThrough.2 ?_) hne t ht ?_
  · unfold bichromeTarget; split_ifs <;> simp
  · rw [hp]; unfold bichromeSource; split_ifs <;> simp
  · have m₁ : (1 / 2 : ℝ) • (Γ.tail e + Γ.head e) - Γ.bichromeTarget γ i e =
        -((1 / 2 : ℝ) • (Γ.bichromeTarget γ i e - Γ.bichromeSource γ i e)) := by
      unfold bichromeTarget bichromeSource; split_ifs <;> module
    have m₂ : (1 / 2 : ℝ) • (Γ.tail e' + Γ.head e') - Γ.bichromeSource γ i e' =
        (1 / 2 : ℝ) • (Γ.bichromeTarget γ i e' - Γ.bichromeSource γ i e') := by
      unfold bichromeTarget bichromeSource; split_ifs <;> module
    rw [m₁, hp, m₂, hv, hp]
    module

/-- **The rotation number can be read at a tilted angle** at which no segment is level. -/
theorem bichromeRotation_eq_tiltRotation (h : Γ.IsColouring γ) {ε : ℝ}
    (hε : ∀ e, level ε (Γ.tail e) ≠ level ε (Γ.head e)) :
    Γ.bichromeRotation γ i j = Γ.tiltRotation ε γ i j := by
  classical
  set v := fun e => Γ.bichromeTarget γ i e - Γ.bichromeSource γ i e with hv
  set P : Fin Γ.numEdges → Fin Γ.numEdges → Prop := fun e e' =>
    e ≠ e' ∧ Γ.IsBichrome γ i j e ∧ Γ.IsBichrome γ i j e' ∧
      Γ.bichromeTarget γ i e = Γ.bichromeSource γ i e' with hP
  have hlev : ∀ e, level ε (v e) ≠ 0 := fun e h0 => by
    rcases bichrome_vector γ i e with hd | hd <;>
      simp only [hv, hd, level, Prod.fst_sub, Prod.snd_sub] at h0 <;>
      exact hε e (by unfold level; linarith)
  have hpass : ∀ e e', P e e' →
      passage (v e) (v e') =
        tiltPassage ε (v e) (v e') + tiltWedge ε (v e') - tiltWedge ε (v e) := by
    intro e e' ⟨hne, _, _, hj⟩
    refine passage_eq_tiltPassage (hlev e) (hlev e') fun hcr => ?_
    obtain ⟨t, ht⟩ : ∃ t : ℝ, v e' = t • v e := by
      refine ⟨level ε (v e') / level ε (v e), ?_⟩
      simp only [planeCross] at hcr
      have h0 := hlev e
      simp only [level] at h0 ⊢
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      · rw [div_mul_eq_mul_div, eq_div_iff h0]; linear_combination -1 * hcr
      · rw [div_mul_eq_mul_div, eq_div_iff h0]; linear_combination (-ε) * hcr
    have ht0 : 0 < t := by
      rcases lt_trichotomy 0 t with h1 | h1 | h1
      · exact h1
      · exact absurd (by rw [ht, ← h1, zero_smul]; simp [level]) (hlev e')
      · exact absurd (show v e' = -((-t) • v e) by rw [ht]; module)
          (not_opposite hne hj (neg_pos.2 h1))
    rw [ht, show level ε (t • v e) = t * level ε (v e) by
      simp only [level, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring,
      mul_pos_iff_of_pos_left ht0]
  have hin : ∀ e, (∑ e', if P e' e then tiltWedge ε (v e) else 0) =
      if Γ.IsBichrome γ i j e then tiltWedge ε (v e) else 0 := fun e => by
    by_cases he : Γ.IsBichrome γ i j e
    · obtain ⟨x, hx, hu⟩ := h.exists_previous he
      rw [Finset.sum_eq_single x (fun y _ hy => if_neg fun hPy =>
        hy (hu y ⟨hPy.1, hPy.2.1, hPy.2.2.2⟩)) (fun hn => absurd (Finset.mem_univ x) hn),
        if_pos ⟨hx.1, hx.2.1, he, hx.2.2⟩, if_pos he]
    · rw [if_neg he, Finset.sum_eq_zero fun y _ => if_neg fun hPy => he hPy.2.2.1]
  have hout : ∀ e, (∑ e', if P e e' then tiltWedge ε (v e) else 0) =
      if Γ.IsBichrome γ i j e then tiltWedge ε (v e) else 0 := fun e => by
    by_cases he : Γ.IsBichrome γ i j e
    · obtain ⟨x, hx, hu⟩ := h.exists_next he
      rw [Finset.sum_eq_single x (fun y _ hy => if_neg fun hPy =>
        hy (hu y ⟨hPy.1, hPy.2.2.1, hPy.2.2.2⟩)) (fun hn => absurd (Finset.mem_univ x) hn),
        if_pos ⟨hx.1, he, hx.2.1, hx.2.2⟩, if_pos he]
    · rw [if_neg he, Finset.sum_eq_zero fun y _ => if_neg fun hPy => he hPy.2.1]
  have hw : (∑ e, ∑ e', if P e e' then tiltWedge ε (v e') else 0) =
      ∑ e, ∑ e', if P e e' then tiltWedge ε (v e) else 0 := by
    rw [Finset.sum_comm]
    simp only [hin, hout]
  have key : Γ.bichromeRotation γ i j = Γ.tiltRotation ε γ i j +
      ((∑ e, ∑ e', if P e e' then tiltWedge ε (v e') else 0) -
        ∑ e, ∑ e', if P e e' then tiltWedge ε (v e) else 0) := by
    simp only [bichromeRotation, tiltRotation, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
    by_cases hPe : P e e'
    · rw [if_pos hPe, if_pos hPe, if_pos hPe, if_pos hPe, ← add_sub_assoc]
      exact hpass e e' hPe
    · rw [if_neg hPe, if_neg hPe, if_neg hPe, if_neg hPe]
      simp
  rw [key, hw, sub_self, add_zero]

end PlaneWeb

/-- A map of the end points of a web that keeps segments and thicknesses, and respects the levels
and their orders, no end point lying between the levels of the ends of a segment. -/
structure IsLevelMove (Γ Γ' : PlaneWeb) (σ : Fin Γ.numEdges ≃ Fin Γ'.numEdges)
    (f : ℝ × ℝ → ℝ × ℝ) (ε : ℝ) : Prop where
  /-- The tails go to the tails. -/
  tail_eq : ∀ e, Γ'.tail (σ e) = f (Γ.tail e)
  /-- The heads go to the heads. -/
  head_eq : ∀ e, Γ'.head (σ e) = f (Γ.head e)
  /-- The thicknesses are kept. -/
  thickness_eq : ∀ e, Γ'.thickness (σ e) = Γ.thickness e
  /-- No segment is level. -/
  level_ne : ∀ e, level ε (Γ.tail e) ≠ level ε (Γ.head e)
  /-- Segments join neighbouring levels. -/
  consecutive : ∀ e, ∀ p ∈ Γ.points,
    ¬(level ε (Γ.tail e) < level ε p ∧ level ε p < level ε (Γ.head e) ∨
      level ε (Γ.head e) < level ε p ∧ level ε p < level ε (Γ.tail e))
  /-- Levels and their orders are kept. -/
  order : ∀ p ∈ Γ.points, ∀ q ∈ Γ.points,
    (level ε p < level ε q ↔ level ε (f p) < level ε (f q)) ∧
      (level ε p = level ε q → (p.1 < q.1 ↔ (f p).1 < (f q).1))

namespace IsLevelMove

variable {Γ Γ' : PlaneWeb} {σ : Fin Γ.numEdges ≃ Fin Γ'.numEdges} {f : ℝ × ℝ → ℝ × ℝ} {ε : ℝ}
  (h : IsLevelMove Γ Γ' σ f ε) {N : ℕ}

include h

/-- A move is injective on the end points. -/
theorem injOn {p q : ℝ × ℝ} (hp : p ∈ Γ.points) (hq : q ∈ Γ.points) (he : f p = f q) : p = q := by
  obtain ⟨h₁, h₂⟩ := h.order p hp q hq
  obtain ⟨h₃, h₄⟩ := h.order q hq p hp
  rw [he] at h₁ h₂ h₃ h₄
  have hl : level ε p = level ε q :=
    le_antisymm (not_lt.1 fun hlt => lt_irrefl _ (h₃.1 hlt))
      (not_lt.1 fun hlt => lt_irrefl _ (h₁.1 hlt))
  have hx : p.1 = q.1 :=
    le_antisymm (not_lt.1 fun hlt => lt_irrefl _ ((h₄ hl.symm).1 hlt))
      (not_lt.1 fun hlt => lt_irrefl _ ((h₂ hl).1 hlt))
  refine Prod.ext hx ?_
  simp only [level, hx] at hl
  linarith

/-- A move keeps colourings. -/
theorem isColouring_iff (γ : Fin Γ'.numEdges → Finset (Fin N)) :
    Γ'.IsColouring γ ↔ Γ.IsColouring fun e => γ (σ e) := by
  have hh : ∀ e e', Γ'.head (σ e) = Γ'.head (σ e') ↔ Γ.head e = Γ.head e' := fun e e' => by
    rw [h.head_eq, h.head_eq]
    exact ⟨h.injOn (Γ.head_mem_points e) (Γ.head_mem_points e'), congrArg f⟩
  have ht : ∀ e e', Γ'.tail (σ e) = Γ'.tail (σ e') ↔ Γ.tail e = Γ.tail e' := fun e e' => by
    rw [h.tail_eq, h.tail_eq]
    exact ⟨h.injOn (Γ.tail_mem_points e) (Γ.tail_mem_points e'), congrArg f⟩
  constructor <;> rintro ⟨hc, hd, hd', hi⟩
  · refine ⟨fun e => (hc (σ e)).trans (h.thickness_eq e),
      fun e e' hne he => hd _ _ (σ.injective.ne hne) ((hh e e').2 he),
      fun e e' hne he => hd' _ _ (σ.injective.ne hne) ((ht e e').2 he), fun p i => ?_⟩
    constructor <;> rintro ⟨e, rfl, hie⟩
    · obtain ⟨x, hx, hix⟩ := (hi _ i).1 ⟨σ e, rfl, hie⟩
      obtain ⟨x, rfl⟩ := σ.surjective x
      rw [h.tail_eq, h.head_eq] at hx
      exact ⟨x, h.injOn (Γ.tail_mem_points x) (Γ.head_mem_points e) hx, hix⟩
    · obtain ⟨x, hx, hix⟩ := (hi _ i).2 ⟨σ e, rfl, hie⟩
      obtain ⟨x, rfl⟩ := σ.surjective x
      rw [h.tail_eq, h.head_eq] at hx
      exact ⟨x, h.injOn (Γ.head_mem_points x) (Γ.tail_mem_points e) hx, hix⟩
  · refine ⟨fun x => ?_, fun x x' hne he => ?_, fun x x' hne he => ?_, fun p i => ?_⟩
    · obtain ⟨e, rfl⟩ := σ.surjective x
      exact (hc e).trans (h.thickness_eq e).symm
    · obtain ⟨e, rfl⟩ := σ.surjective x
      obtain ⟨e', rfl⟩ := σ.surjective x'
      exact hd e e' (fun he' => hne (congrArg σ he')) ((hh e e').1 he)
    · obtain ⟨e, rfl⟩ := σ.surjective x
      obtain ⟨e', rfl⟩ := σ.surjective x'
      exact hd' e e' (fun he' => hne (congrArg σ he')) ((ht e e').1 he)
    · constructor <;> rintro ⟨x, rfl, hix⟩ <;> obtain ⟨e, rfl⟩ := σ.surjective x
      · obtain ⟨y, hy, hiy⟩ := (hi _ i).1 ⟨e, rfl, hix⟩
        exact ⟨σ y, by rw [h.tail_eq, h.head_eq, hy], hiy⟩
      · obtain ⟨y, hy, hiy⟩ := (hi _ i).2 ⟨e, rfl, hix⟩
        exact ⟨σ y, by rw [h.tail_eq, h.head_eq, hy], hiy⟩

/-- The tilted passages between two segments that share a point are kept. -/
theorem tiltPassage_eq {p₀ p p₁ : ℝ × ℝ} {e e' : Fin Γ.numEdges}
    (he : (Γ.tail e = p₀ ∧ Γ.head e = p) ∨ (Γ.head e = p₀ ∧ Γ.tail e = p))
    (he' : (Γ.tail e' = p ∧ Γ.head e' = p₁) ∨ (Γ.head e' = p ∧ Γ.tail e' = p₁)) :
    tiltPassage ε (f p - f p₀) (f p₁ - f p) = tiltPassage ε (p - p₀) (p₁ - p) := by
  have hlev : ∀ a b : ℝ × ℝ, level ε (a - b) = level ε a - level ε b := fun a b => by
    simp only [level, Prod.fst_sub, Prod.snd_sub]; ring
  have hcross : ∀ a b c : ℝ × ℝ, level ε a = level ε c →
      planeCross (b - a) (c - b) = (level ε c - level ε b) * (c.1 - a.1) := fun a b c hac => by
    simp only [planeCross, level, Prod.fst_sub, Prod.snd_sub] at *
    linear_combination (c.1 - b.1) * hac
  have hm : p₀ ∈ Γ.points ∧ p ∈ Γ.points ∧ p₁ ∈ Γ.points := by
    have a := Γ.tail_mem_points e
    have b := Γ.head_mem_points e
    have c := Γ.tail_mem_points e'
    have d := Γ.head_mem_points e'
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases he' with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp_all
  obtain ⟨h₀, hp, h₁⟩ := hm
  have hgap : ∀ q ∈ Γ.points, ∀ x y, (x = p₀ ∧ y = p ∨ x = p₁ ∧ y = p) →
      ¬(level ε x < level ε q ∧ level ε q < level ε y ∨
        level ε y < level ε q ∧ level ε q < level ε x) := by
    intro q hq x y hxy
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have := h.consecutive e q hq
      rcases he with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩ <;> rw [e₀, e₁] at this <;> tauto
    · have := h.consecutive e' q hq
      rcases he' with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩ <;> rw [e₀, e₁] at this <;> tauto
  have hsame : (level ε p < level ε p₀ ∧ level ε p < level ε p₁ ∨
      level ε p₀ < level ε p ∧ level ε p₁ < level ε p) → level ε p₀ = level ε p₁ := by
    intro hs
    rcases lt_trichotomy (level ε p₀) (level ε p₁) with hl | hl | hl
    · rcases hs with hs | hs
      · exact absurd (Or.inr ⟨hs.1, hl⟩) (hgap p₀ h₀ p₁ p (Or.inr ⟨rfl, rfl⟩))
      · exact absurd (Or.inl ⟨hl, hs.2⟩) (hgap p₁ h₁ p₀ p (Or.inl ⟨rfl, rfl⟩))
    · exact hl
    · rcases hs with hs | hs
      · exact absurd (Or.inr ⟨hs.2, hl⟩) (hgap p₁ h₁ p₀ p (Or.inl ⟨rfl, rfl⟩))
      · exact absurd (Or.inl ⟨hl, hs.1⟩) (hgap p₀ h₀ p₁ p (Or.inr ⟨rfl, rfl⟩))
  have val : ∀ a b c : ℝ × ℝ,
      ((level ε b < level ε a ∧ level ε b < level ε c ∨
        level ε a < level ε b ∧ level ε c < level ε b) → level ε a = level ε c) →
      tiltPassage ε (b - a) (c - b) =
        if level ε b < level ε a ∧ level ε b < level ε c ∧ a.1 < c.1 then 1
        else if level ε a < level ε b ∧ level ε c < level ε b ∧ a.1 < c.1 then -1 else 0 := by
    classical
    intro a b c hs
    unfold tiltPassage
    rw [hlev, hlev]
    refine if_congr ?_ rfl (if_congr ?_ rfl rfl)
    · refine ⟨fun ⟨x, y, z⟩ => ?_, fun ⟨x, y, z⟩ => ?_⟩
      · have hl := hs (Or.inl ⟨by linarith, by linarith⟩)
        rw [hcross a b c hl] at z
        exact ⟨by linarith, by linarith, by nlinarith⟩
      · refine ⟨by linarith, by linarith, ?_⟩
        rw [hcross a b c (hs (Or.inl ⟨x, y⟩))]
        exact mul_pos (by linarith) (by linarith)
    · refine ⟨fun ⟨x, y, z⟩ => ?_, fun ⟨x, y, z⟩ => ?_⟩
      · have hl := hs (Or.inr ⟨by linarith, by linarith⟩)
        rw [hcross a b c hl] at z
        exact ⟨by linarith, by linarith, by nlinarith⟩
      · refine ⟨by linarith, by linarith, ?_⟩
        rw [hcross a b c (hs (Or.inr ⟨x, y⟩))]
        exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
  have o₀ := (h.order p hp p₀ h₀).1
  have o₀' := (h.order p₀ h₀ p hp).1
  have o₁ := (h.order p hp p₁ h₁).1
  have o₁' := (h.order p₁ h₁ p hp).1
  have o := h.order p₀ h₀ p₁ h₁
  have o' := (h.order p₁ h₁ p₀ h₀).1
  rw [val _ _ _ (fun hs => ?_), val _ _ _ hsame]
  · refine if_congr ?_ rfl (if_congr ?_ rfl rfl)
    · rw [← o₀, ← o₁]
      exact and_congr_right fun x => and_congr_right fun y =>
        (o.2 (hsame (Or.inl ⟨x, y⟩))).symm
    · rw [← o₀', ← o₁']
      exact and_congr_right fun x => and_congr_right fun y =>
        (o.2 (hsame (Or.inr ⟨x, y⟩))).symm
  · rw [← o₀, ← o₁, ← o₀', ← o₁'] at hs
    have hl := hsame hs
    exact le_antisymm (not_lt.1 fun hlt => hl.not_gt (o'.2 hlt))
      (not_lt.1 fun hlt => hl.not_lt (o.1.2 hlt))

/-- A move keeps the rotation numbers of two colours. -/
theorem bichromeRotation_eq {γ : Fin Γ'.numEdges → Finset (Fin N)} (hγ : Γ'.IsColouring γ)
    (i j : Fin N) : Γ'.bichromeRotation γ i j = Γ.bichromeRotation (fun e => γ (σ e)) i j := by
  classical
  have hne : ∀ x, level ε (Γ'.tail x) ≠ level ε (Γ'.head x) := by
    intro x
    obtain ⟨e, rfl⟩ := σ.surjective x
    rw [h.tail_eq, h.head_eq]
    have ht := Γ.tail_mem_points e
    have hh := Γ.head_mem_points e
    rcases lt_or_gt_of_ne (h.level_ne e) with hl | hl
    · exact ((h.order _ ht _ hh).1.1 hl).ne
    · exact ((h.order _ hh _ ht).1.1 hl).ne'
  have hs : ∀ e, Γ'.bichromeSource γ i (σ e) = f (Γ.bichromeSource (fun e => γ (σ e)) i e) :=
    fun e => by simp only [bichromeSource, apply_ite f, h.tail_eq, h.head_eq]
  have ht : ∀ e, Γ'.bichromeTarget γ i (σ e) = f (Γ.bichromeTarget (fun e => γ (σ e)) i e) :=
    fun e => by simp only [bichromeTarget, apply_ite f, h.tail_eq, h.head_eq]
  have hsm : ∀ e, Γ.bichromeSource (fun e => γ (σ e)) i e ∈ Γ.points := fun e => by
    unfold bichromeSource; split_ifs
    exacts [(Γ.tail_mem_points e), (Γ.head_mem_points e)]
  have htm : ∀ e, Γ.bichromeTarget (fun e => γ (σ e)) i e ∈ Γ.points := fun e => by
    unfold bichromeTarget; split_ifs
    exacts [(Γ.head_mem_points e), (Γ.tail_mem_points e)]
  rw [bichromeRotation_eq_tiltRotation hγ hne,
    bichromeRotation_eq_tiltRotation ((h.isColouring_iff γ).1 hγ) h.level_ne]
  unfold tiltRotation
  rw [← σ.sum_comp]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← σ.sum_comp]
  refine Finset.sum_congr rfl fun e' _ => ?_
  rw [hs, ht, hs, ht]
  set S := Γ.bichromeSource (fun e => γ (σ e)) i with hS
  set T := Γ.bichromeTarget (fun e => γ (σ e)) i with hT
  by_cases hc : e ≠ e' ∧ Γ.IsBichrome (fun e => γ (σ e)) i j e ∧
      Γ.IsBichrome (fun e => γ (σ e)) i j e' ∧ T e = S e'
  · rw [if_pos hc, if_pos ⟨σ.injective.ne hc.1, hc.2.1, hc.2.2.1, congrArg f hc.2.2.2⟩, hc.2.2.2]
    refine h.tiltPassage_eq (e := e) (e' := e') ?_ ?_
    · rw [← hc.2.2.2, hS, hT]
      unfold bichromeSource bichromeTarget
      split_ifs <;> simp
    · rw [hS, hT]
      unfold bichromeSource bichromeTarget
      split_ifs <;> simp
  · rw [if_neg hc, if_neg]
    rintro ⟨a, b, c, d⟩
    exact hc ⟨fun he => a (congrArg σ he), b, c, h.injOn (htm e) (hsm e') d⟩

/-- A move keeps the degrees of colourings. -/
theorem colouringDegree_eq {γ : Fin Γ'.numEdges → Finset (Fin N)} (hγ : Γ'.IsColouring γ) :
    Γ'.colouringDegree γ = Γ.colouringDegree fun e => γ (σ e) :=
  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [h.bichromeRotation_eq hγ]

end IsLevelMove

end GlFoam
