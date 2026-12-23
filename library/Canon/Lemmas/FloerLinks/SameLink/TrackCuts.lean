/-
The cuts along which a motion is tracked.
-/
import Canon.Lemmas.FloerLinks.SameLink.GermMotion
import Canon.Lemmas.FloerLinks.SameLink.Repaired

/-!
# Tracking cuts

For every motion that keeps the over segments straight there are radii and cuts of a diagram so
fine that every stage, repaired at the crossings, and every time between two stages satisfy the
hypotheses of a repair, the cuts holding given parameters away from the crossings.

## Main results

* `FloerLinks.SameLink.exists_repairData`: the statement.
-/

open Set Filter Topology AffineMap GlFoam FoamCat

noncomputable section

namespace FloerLinks.SameLink

variable {D : DrawnDiagram}

open Classical in
/-- The given parameters `B` without those near the crossings, the ends, and the marks. -/
def trackSet (D : DrawnDiagram) (B : Fin D.numEdges → Finset ℝ) (ρ η : ℝ) (e : Fin D.numEdges) :
    Finset ℝ :=
  {0, 1} ∪ (B e).filter (fun y => y ∈ Icc (0 : ℝ) 1 ∧
      (∀ c, e = D.overEdge c → ρ ≤ |y - overParam D c|) ∧
      ∀ c, e = D.underEdge c → ρ ≤ |y - underParam D c|) ∪
    Finset.univ.biUnion fun c =>
      (if e = D.overEdge c then {overParam D c - ρ, overParam D c + ρ} else ∅) ∪
      if e = D.underEdge c then {underParam D c - ρ, underParam D c - η, underParam D c + η,
        underParam D c + ρ} else ∅

/-- The tracking cuts are cuts with marks. -/
theorem isTrackCuts_trackSet (B : Fin D.numEdges → Finset ℝ) {ρ η : ℝ} (hη : 0 < η) (hηρ : η < ρ)
    (hρ : ∀ c, ρ < overParam D c ∧ overParam D c + ρ < 1 ∧ ρ < underParam D c ∧
      underParam D c + ρ < 1) : IsTrackCuts D (trackSet D B ρ η) ρ η := by
  classical
  have hou : ∀ c d, D.overEdge c ≠ D.underEdge d := fun c d h =>
    Sum.inl_ne_inr (D.crossing_injective (a₁ := .inl c) (a₂ := .inr d) h)
  have hoo : ∀ {c d}, D.overEdge c = D.overEdge d → c = d := fun {c d} h =>
    Sum.inl_injective (D.crossing_injective (a₁ := .inl c) (a₂ := .inl d) h)
  have huu : ∀ {c d}, D.underEdge c = D.underEdge d → c = d := fun {c d} h =>
    Sum.inr_injective (D.crossing_injective (a₁ := .inr c) (a₂ := .inr d) h)
  have hmem : ∀ {e y}, y ∈ trackSet D B ρ η e ↔ (y = 0 ∨ y = 1) ∨
      (y ∈ B e ∧ y ∈ Icc (0 : ℝ) 1 ∧ (∀ c, e = D.overEdge c → ρ ≤ |y - overParam D c|) ∧
        ∀ c, e = D.underEdge c → ρ ≤ |y - underParam D c|) ∨
      ∃ c, (e = D.overEdge c ∧ (y = overParam D c - ρ ∨ y = overParam D c + ρ)) ∨
        (e = D.underEdge c ∧ (y = underParam D c - ρ ∨ y = underParam D c - η ∨
          y = underParam D c + η ∨ y = underParam D c + ρ)) := by
    intro e y
    simp only [trackSet, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, or_assoc]
    refine or_congr_right (or_congr_right (or_congr_right (exists_congr fun c => ?_)))
    by_cases h₁ : e = D.overEdge c <;> by_cases h₂ : e = D.underEdge c <;>
      simp [h₁, h₂, hou c c, (hou c c).symm]
  have hover : ∀ c, ∀ y ∈ trackSet D B ρ η (D.overEdge c),
      y ≤ overParam D c - ρ ∨ overParam D c + ρ ≤ y := by
    intro c y hy
    obtain ⟨h₁, h₂, -, -⟩ := hρ c
    rcases hmem.1 hy with (rfl | rfl) | ⟨-, -, h, -⟩ | ⟨d, ⟨e, h⟩ | ⟨e, -⟩⟩
    · left; linarith
    · right; linarith
    · rcases le_abs.1 (h c rfl) with h | h
      exacts [Or.inr (by linarith), Or.inl (by linarith)]
    · obtain rfl := hoo e
      exact h.imp (fun h => h.le) fun h => h.ge
    · exact absurd e (hou c d)
  have hunder : ∀ c, ∀ y ∈ trackSet D B ρ η (D.underEdge c), y ≤ underParam D c - ρ ∨
      y = underParam D c - η ∨ y = underParam D c + η ∨ underParam D c + ρ ≤ y := by
    intro c y hy
    obtain ⟨-, -, h₁, h₂⟩ := hρ c
    rcases hmem.1 hy with (rfl | rfl) | ⟨-, -, -, h⟩ | ⟨d, ⟨e, -⟩ | ⟨e, h⟩⟩
    · left; linarith
    · right; right; right; linarith
    · rcases le_abs.1 (h c rfl) with h | h
      exacts [Or.inr (Or.inr (Or.inr (by linarith))), Or.inl (by linarith)]
    · exact absurd e.symm (hou d c)
    · obtain rfl := huu e
      exact h.imp (fun h => h.le) (Or.imp id (Or.imp id fun h => h.ge))
  refine ⟨⟨fun e => hmem.2 (Or.inl (Or.inl rfl)), fun e => hmem.2 (Or.inl (Or.inr rfl)),
    fun e y hy => ?_, fun c h => ?_, fun c h => ?_⟩,
    fun c => ⟨hmem.2 (Or.inr (Or.inr ⟨c, Or.inl ⟨rfl, Or.inl rfl⟩⟩)),
      hmem.2 (Or.inr (Or.inr ⟨c, Or.inl ⟨rfl, Or.inr rfl⟩⟩))⟩, hover,
    fun c => ⟨hmem.2 (Or.inr (Or.inr ⟨c, Or.inr ⟨rfl, Or.inl rfl⟩⟩)),
      hmem.2 (Or.inr (Or.inr ⟨c, Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr rfl))⟩⟩))⟩,
    fun c => ⟨hmem.2 (Or.inr (Or.inr ⟨c, Or.inr ⟨rfl, Or.inr (Or.inl rfl)⟩⟩)),
      hmem.2 (Or.inr (Or.inr ⟨c, Or.inr ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩⟩))⟩, hunder⟩
  · rcases hmem.1 hy with (rfl | rfl) | ⟨-, h, -⟩ | ⟨c, h⟩
    · exact left_mem_Icc.2 zero_le_one
    · exact right_mem_Icc.2 zero_le_one
    · exact h
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := hρ c
      rcases h with ⟨-, rfl | rfl⟩ | ⟨-, rfl | rfl | rfl | rfl⟩ <;>
        constructor <;> linarith
  · rcases hover c _ h with h | h <;> linarith
  · rcases hunder c _ h with h | h | h | h <;> linarith

/-- A segment's point as the parameter of a line. -/
theorem affine_point {F : ℝ × ℝ → ℝ × ℝ} {e : Fin D.numEdges} {B : Finset ℝ}
    (hB : IsAffineOffBreaks (fun a => F (lineMap (D.tail e) (D.head e) a)) B) {x y : ℝ}
    (hxy : x ≤ y) (hb : ∀ z ∈ B, z ≤ x ∨ y ≤ z) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    F (point D e (lineMap x y t)) = lineMap (F (point D e x)) (F (point D e y)) t :=
  hB x y hxy hb t ht

/-- **Tracking cuts.**  Radii and cuts that serve all stages and all times between them, holding
the given parameters off the crossings, the repairs within a given distance. -/
theorem exists_repairData (D : DrawnDiagram) {l : List (ℝ × ℝ → ℝ × ℝ)} (hl : ∀ d ∈ l, IsPush d)
    (hstr : ∀ j c s s', CrossesAt D c s s' → IsStraightAt (motion (l.take j))
      (D.tail (D.overEdge c)) (D.head (D.overEdge c)) s)
    (M : Fin D.numEdges → Finset ℝ)
    (hMo : ∀ c, overParam D c ∉ M (D.overEdge c))
    (hMu : ∀ c, underParam D c ∉ M (D.underEdge c)) {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∃ (ρ η r R : ℝ) (S : Fin D.numEdges → Finset ℝ) (v p m : ℕ → Fin D.numCrossings → ℝ × ℝ),
      R ≤ R₀ ∧ (∀ c, ρ < overParam D c ∧ overParam D c + ρ < 1 ∧
        ρ < underParam D c ∧ underParam D c + ρ < 1) ∧
      (∀ e, ∀ y ∈ M e, y ∈ Icc (0 : ℝ) 1 → y ∈ S e ∧
        (∀ c, e = D.overEdge c → ρ < |y - overParam D c|) ∧
        ∀ c, e = D.underEdge c → ρ < |y - underParam D c|) ∧
      (∀ j ≤ l.length, ∀ t ∈ Icc (0 : ℝ) 1, RepairData D S (stageMap l j t) r R ρ η
        ((1 - t) • v j + t • v (j + 1)) ((1 - t) • p j + t • p (j + 1))
        ((1 - t) • m j + t • m (j + 1))) ∧
      ∀ c, v 0 c = D.head (D.overEdge c) - D.tail (D.overEdge c) ∧
        p 0 c = D.head (D.underEdge c) - D.tail (D.underEdge c) ∧
        m 0 c = D.head (D.underEdge c) - D.tail (D.underEdge c) := by
  classical
  obtain ⟨r, hr, R₁, hR₁, v, p, m, hin, hgerm₁, hinit⟩ := exists_germs_motion D hl hstr
  set R := min R₁ R₀ with hRdef
  have hR : 0 < R := lt_min hR₁ hR₀
  have hgerm := fun j hj t ht => { hgerm₁ j hj t ht with
    R_pos := hR
    far := fun c e a ha h => (min_le_left R₁ R₀).trans ((hgerm₁ j hj t ht).far c e a ha h) }
  choose Sb hSb using fun (j : ℕ) (e : Fin D.numEdges) =>
    isPLOnLines_motion (isPush_of_mem_take hl j) (D.tail e) (D.head e)
  set B : Fin D.numEdges → Finset ℝ := fun e =>
    M e ∪ (Finset.range (l.length + 2)).biUnion fun j => Sb j e with hBdef
  -- the bounds on the vectors
  obtain ⟨C, hC⟩ : ∃ C, ∀ i : Fin (l.length + 2) × Fin D.numCrossings,
      ‖v i.1 i.2‖ + ‖p i.1 i.2‖ + ‖m i.1 i.2‖ ≤ C := Finite.exists_le _
  have hdet : ∀ i : Fin (l.length + 1) × Fin D.numCrossings, ∃ ε > 0, ∀ t ∈ Icc (0 : ℝ) 1,
      ε * |det2 (((1 - t) • v i.1 + t • v (i.1 + 1)) i.2)
          (((1 - t) • p i.1 + t • p (i.1 + 1)) i.2 + ((1 - t) • m i.1 + t • m (i.1 + 1)) i.2)| <
        2 * |det2 (((1 - t) • v i.1 + t • v (i.1 + 1)) i.2)
          (((1 - t) • p i.1 + t • p (i.1 + 1)) i.2)| ∧
      ε * |det2 (((1 - t) • v i.1 + t • v (i.1 + 1)) i.2)
          (((1 - t) • p i.1 + t • p (i.1 + 1)) i.2 + ((1 - t) • m i.1 + t • m (i.1 + 1)) i.2)| <
        2 * |det2 (((1 - t) • v i.1 + t • v (i.1 + 1)) i.2)
          (((1 - t) • m i.1 + t • m (i.1 + 1)) i.2)| := by
    rintro ⟨j, c⟩
    set P : ℝ → ℝ := fun t => |det2 (((1 - t) • v j + t • v (j + 1)) c)
      (((1 - t) • p j + t • p (j + 1)) c)|
    set Q : ℝ → ℝ := fun t => |det2 (((1 - t) • v j + t • v (j + 1)) c)
      (((1 - t) • m j + t • m (j + 1)) c)|
    set W : ℝ → ℝ := fun t => |det2 (((1 - t) • v j + t • v (j + 1)) c)
      (((1 - t) • p j + t • p (j + 1)) c + ((1 - t) • m j + t • m (j + 1)) c)| with hW
    have hcP : Continuous P := by simp only [P, det2, Pi.add_apply, Pi.smul_apply]; fun_prop
    have hcQ : Continuous Q := by simp only [Q, det2, Pi.add_apply, Pi.smul_apply]; fun_prop
    have hcW : Continuous W := by simp only [W, det2, Pi.add_apply, Pi.smul_apply]; fun_prop
    have hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < min (P t) (Q t) := fun t ht => by
      have h := (hgerm j (by omega) t ht).sides c
      exact lt_min (abs_pos.2 (left_ne_zero_of_mul h.ne')) (abs_pos.2 (right_ne_zero_of_mul h.ne'))
    obtain ⟨a, ha, haP⟩ :=
      isCompact_Icc.exists_forall_le' (hcP.min hcQ).continuousOn (a := 0) hpos
    obtain ⟨b, hb⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hcW.continuousOn
    have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb 0 (left_mem_Icc.2 zero_le_one))
    refine ⟨a / (b + 1), div_pos ha (by linarith), fun t ht => ?_⟩
    have hWb : W t ≤ b := (le_abs_self _).trans (hb t ht)
    have h1 : a / (b + 1) * W t < 2 * a := by
      have hW0 : 0 ≤ W t := abs_nonneg _
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith
    have h2 := (le_min_iff.1 (haP t ht))
    exact ⟨h1.trans_le (by linarith [h2.1]), h1.trans_le (by linarith [h2.2])⟩
  choose εf hεf hεle using hdet
  obtain ⟨ε, hε, hεmin⟩ := exists_pos_forall_le hεf
  -- the outer radius avoids the given parameters
  obtain ⟨δ, hδ, hδM⟩ := exists_pos_forall_le
    (ι := (e : Fin D.numEdges) × ↥(M e) × Fin D.numCrossings)
    (f := fun i => min (if i.1 = D.overEdge i.2.2 then |i.2.1.1 - overParam D i.2.2| else 1)
      (if i.1 = D.underEdge i.2.2 then |i.2.1.1 - underParam D i.2.2| else 1)) fun i => by
      obtain ⟨e, ⟨y, hy⟩, c⟩ := i
      refine lt_min ?_ ?_ <;> dsimp only <;> split_ifs with he
      · exact abs_pos.2 (sub_ne_zero.2 fun h => hMo c (h ▸ he ▸ hy))
      · exact one_pos
      · exact abs_pos.2 (sub_ne_zero.2 fun h => hMu c (h ▸ he ▸ hy))
      · exact one_pos
  set ρ := min (min r (δ / 2)) (R / (2 * (|C| + 1))) with hρdef
  have hρ : 0 < ρ := lt_min (lt_min hr (half_pos hδ)) (div_pos hR (by positivity))
  have hρr : ρ ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hρδ : ρ < δ :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ)
  set η := min (ρ / 2) (ρ * ε) with hηdef
  have hη : 0 < η := lt_min (half_pos hρ) (mul_pos hρ hε)
  have hηρ : η < ρ := (min_le_left _ _).trans_lt (half_lt_self hρ)
  have hin' : ∀ c, ρ < overParam D c ∧ overParam D c + ρ < 1 ∧
      ρ < underParam D c ∧ underParam D c + ρ < 1 := fun c => by
    obtain ⟨a, b, c, d⟩ := hin c
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hS := isTrackCuts_trackSet (D := D) B hη hηρ hin'
  refine ⟨ρ, η, r, R, trackSet D B ρ η, v, p, m, min_le_right _ _, hin', fun e y hy hyI => ?_,
    fun j hj t ht => ⟨hgerm j hj t ht, ⟨hη, hηρ, hρr, fun c => ?_, fun c => ?_⟩, hS, ?_⟩, hinit⟩
  · have h₁ : ∀ c, e = D.overEdge c → ρ < |y - overParam D c| := fun c hc => by
      have h := (le_min_iff.1 (hδM ⟨e, ⟨y, hy⟩, c⟩)).1
      rw [if_pos hc] at h
      exact hρδ.trans_le h
    have h₂ : ∀ c, e = D.underEdge c → ρ < |y - underParam D c| := fun c hc => by
      have h := (le_min_iff.1 (hδM ⟨e, ⟨y, hy⟩, c⟩)).2
      rw [if_pos hc] at h
      exact hρδ.trans_le h
    exact ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2
      ⟨Finset.mem_union_left _ hy, hyI, fun c hc => (h₁ c hc).le, fun c hc => (h₂ c hc).le⟩)),
      h₁, h₂⟩
  · have hn : ∀ w : ℕ → Fin D.numCrossings → ℝ × ℝ,
        ‖((1 - t) • w j + t • w (j + 1)) c‖ ≤ (1 - t) * ‖w j c‖ + t * ‖w (j + 1) c‖ := fun w => by
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [Pi.smul_apply, Pi.smul_apply, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t), abs_of_nonneg ht.1]
    have h₁ := hC (⟨j, by omega⟩, c)
    have h₂ := hC (⟨j + 1, by omega⟩, c)
    simp only at h₁ h₂
    have hsum : ‖((1 - t) • v j + t • v (j + 1)) c‖ + ‖((1 - t) • p j + t • p (j + 1)) c‖ +
        ‖((1 - t) • m j + t • m (j + 1)) c‖ ≤ |C| := by
      have := hn v
      have := hn p
      have := hn m
      have h₁' := mul_le_mul_of_nonneg_left h₁ (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t)
      have h₂' := mul_le_mul_of_nonneg_left h₂ ht.1
      linarith [le_abs_self C]
    refine (mul_le_mul_of_nonneg_left hsum hρ.le).trans_lt ?_
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg C)).trans_lt ?_
    have hC0 := abs_nonneg C
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  · obtain ⟨k₁, k₂⟩ := hεle (⟨j, by omega⟩, c) t ht
    have hle : η ≤ ρ * εf (⟨j, by omega⟩, c) :=
      (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (hεmin _) hρ.le)
    constructor
    · refine (mul_le_mul_of_nonneg_right hle (abs_nonneg _)).trans_lt ?_
      rw [mul_assoc, mul_comm (2 : ℝ) ρ, mul_assoc]
      exact mul_lt_mul_of_pos_left k₁ hρ
    · refine (mul_le_mul_of_nonneg_right hle (abs_nonneg _)).trans_lt ?_
      rw [mul_assoc, mul_comm (2 : ℝ) ρ, mul_assoc]
      exact mul_lt_mul_of_pos_left k₂ hρ
  · intro q hq u hu
    have hcuts := hS.toIsCuts
    obtain ⟨hm, h0, -, hm', hl', h1, hb⟩ := hcuts.piece_spec q
    by_cases hov : ∃ c, parent q = D.overEdge c ∧
        overParam D c ∈ Icc (start q) (stop q)
    · obtain ⟨c, he, hc⟩ := hov
      have hI : Icc (start q) (stop q) ⊆ Icc (overParam D c - ρ) (overParam D c + ρ) := by
        obtain ⟨k₁, k₂⟩ := hS.over_marks c
        have hb₁ := (hb _ (he ▸ k₁))
        have hb₂ := (hb _ (he ▸ k₂))
        exact Icc_subset_Icc (hb₁.resolve_right (by linarith [hc.2]))
          (hb₂.resolve_left (by linarith [hc.1]))
      have hF : ∀ a ∈ Icc (start q) (stop q), stageMap l j t (point D (parent q) a) =
          stageMap l j t (crossPt D c) +
            (a - overParam D c) • (((1 - t) • v j + t • v (j + 1)) c) := fun a ha => by
        rw [he]
        obtain ⟨a₁, a₂⟩ := hI ha
        exact (hgerm j hj t ht).over_eq c a (abs_le.2 ⟨by linarith, by linarith⟩)
      have hu' : lineMap (start q) (stop q) u ∈ Icc (start q) (stop q) := by
        rw [← segment_eq_Icc hl'.le, segment_eq_image_lineMap]
        exact mem_image_of_mem _ hu
      rw [hF _ hu', hF _ (left_mem_Icc.2 hl'.le), hF _ (right_mem_Icc.2 hl'.le)]
      simp only [lineMap_apply_module, smul_eq_mul]
      module
    have hfree : ∀ z ∈ B (parent q), z ≤ start q ∨ stop q ≤ z := by
      intro z hz
      by_contra hcon
      rw [not_or, not_le, not_le] at hcon
      have hzI : z ∈ Icc (0 : ℝ) 1 := ⟨h0.trans hcon.1.le, hcon.2.le.trans h1⟩
      by_cases hkeep : (∀ c, parent q = D.overEdge c → ρ ≤ |z - overParam D c|) ∧
          ∀ c, parent q = D.underEdge c → ρ ≤ |z - underParam D c|
      · rcases hb z (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨hz, hzI, hkeep⟩))) with h | h <;> linarith
      rcases not_and_or.1 hkeep with h | h <;> simp only [not_forall, not_le] at h <;>
        obtain ⟨c, he, hlt⟩ := h <;> rw [abs_lt] at hlt
      · refine hov ⟨c, he, ?_⟩
        have g₁ := hS.over_between c _ (he ▸ hm)
        have g₂ := hS.over_between c _ (he ▸ hm')
        constructor
        · linarith [g₁.resolve_right (by linarith)]
        · linarith [g₂.resolve_left (by linarith)]
      · rcases hq c he with h | h <;> linarith
    have hsub : ∀ i ≤ l.length + 1, ∀ z ∈ Sb i (parent q), z ≤ start q ∨ stop q ≤ z :=
      fun i hi z hz => hfree z (Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 (by omega), hz⟩))
    simp only [stageMap]
    rw [affine_point (hSb j (parent q)) hl'.le (hsub j (by omega)) hu,
      affine_point (hSb (j + 1) (parent q)) hl'.le (hsub (j + 1) (by omega)) hu]
    simp only [lineMap_apply_module]
    module

end FloerLinks.SameLink
