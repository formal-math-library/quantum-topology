/-
Walls over the segments of a web moved in two ways that respect levels.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.StripFan
import Canon.Lemmas.LinkPoly.FoamEvaluation.MembraneWalls

/-!
# Layers of slanted walls

If the points of a web are moved in two ways that keep the levels and the order on every level, the
walls from the segments moved one way to those moved the other way meet in common corners, and so
do two such layers above one another.

* `GlFoam.IsLevelMove.strip_inter`: two walls of one layer.
* `GlFoam.IsLevelMove.strip_inter_next`: walls of two layers above one another.
* `GlFoam.IsLevelMove.stripCentre_inj`: different segments have different centres.
-/

namespace GlFoam

namespace PlaneWeb

/-- The wall over a moved segment, from its head at the lower height. -/
noncomputable def stripOver (Γ : PlaneWeb) (g g' : ℝ × ℝ → ℝ × ℝ) (z z' : ℝ) (e : Fin Γ.numEdges) :
    Fin 4 → Fin 3 → (ℝ × ℝ) × ℝ :=
  stripFan (g (Γ.head e)) (g (Γ.tail e)) (g' (Γ.head e)) (g' (Γ.tail e)) z z'

/-- The wall over a segment has the triangles of the one with the lower end first. -/
theorem range_stripOver_low (Γ : PlaneWeb) (g g' : ℝ × ℝ → ℝ × ℝ) (ε z z' : ℝ)
    (e : Fin Γ.numEdges) (q : Fin 4) : ∃ r,
    Set.range (Γ.stripOver g g' z z' e q) = Set.range (stripFan (g (Γ.lowEnd ε e))
      (g (Γ.highEnd ε e)) (g' (Γ.lowEnd ε e)) (g' (Γ.highEnd ε e)) z z' r) := by
  rcases Γ.low_high_cases ε e with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
  · exact ⟨_, by rw [e₁, e₂]; exact range_stripFan_swap _ _ _ _ _ _ q⟩
  · exact ⟨q, by rw [e₁, e₂]; rfl⟩

end PlaneWeb

namespace IsLevelMove

open PlaneWeb (level lowEnd highEnd low_high_cases ext_level)

variable {Γ Γ₁ Γ₂ : PlaneWeb} {σ₁ : Fin Γ.numEdges ≃ Fin Γ₁.numEdges}
  {σ₂ : Fin Γ.numEdges ≃ Fin Γ₂.numEdges} {g g' : ℝ × ℝ → ℝ × ℝ} {ε : ℝ}
  (h : IsLevelMove Γ Γ₁ σ₁ g ε) (h' : IsLevelMove Γ Γ₂ σ₂ g' ε) {z z' : ℝ}
include h

/-- Moved segments coincide or meet in common ends. -/
theorem meet (e e' : Fin Γ.numEdges) :
    ({g (Γ.head e), g (Γ.tail e)} : Set (ℝ × ℝ)) = {g (Γ.head e'), g (Γ.tail e')} ∨
      segment ℝ (g (Γ.head e)) (g (Γ.tail e)) ∩ segment ℝ (g (Γ.head e')) (g (Γ.tail e')) ⊆
        ({g (Γ.head e), g (Γ.tail e)} : Set (ℝ × ℝ)) ∩ {g (Γ.head e'), g (Γ.tail e')} := by
  rcases eq_or_ne e e' with rfl | hne
  · exact Or.inl rfl
  · right
    have := Γ₁.meet (σ₁ e) (σ₁ e') (σ₁.injective.ne hne)
    simpa only [h.tail_eq, h.head_eq, segment_symm ℝ (g (Γ.tail e)),
      segment_symm ℝ (g (Γ.tail e')), Set.pair_comm (g (Γ.tail e)),
      Set.pair_comm (g (Γ.tail e'))] using this

/-- Walls of one layer and the one above meet in common corners. -/
theorem strip_inter_next {g₀ g₂ : ℝ × ℝ → ℝ × ℝ} {w : ℝ} (hz : z < z') (hw : z' < w)
    (e e' : Fin Γ.numEdges) (q r : Fin 4) :
    convexHull ℝ (Set.range (Γ.stripOver g₀ g z z' e q)) ∩
        convexHull ℝ (Set.range (Γ.stripOver g g₂ z' w e' r)) ⊆
      convexHull ℝ (Set.range (Γ.stripOver g₀ g z z' e q) ∩
        Set.range (Γ.stripOver g g₂ z' w e' r)) := by
  rintro x ⟨hx, hx'⟩
  have hm : x.2 = z' := le_antisymm (strip_height hz.le hx).2 (strip_height hw.le hx').1
  refine convexHull_mono ?_ (level_inter Set.inter_subset_right Set.inter_subset_right
    (h.meet e e') ⟨(strip_face hz hx).2 hm, (strip_face hw hx').1 hm⟩)
  exact fun v hv => ⟨hv.1.1, hv.2.1⟩

include h'

/-- The moves agree on the levels and on the order of every level. -/
theorem order_move {p q : ℝ × ℝ} (hp : p ∈ Γ.points) (hq : q ∈ Γ.points) :
    (level ε (g p) < level ε (g q) ↔ level ε (g' p) < level ε (g' q)) ∧
      (level ε (g p) = level ε (g q) ↔ level ε (g' p) = level ε (g' q)) :=
  ⟨(h.order p hp q hq).1.symm.trans (h'.order p hp q hq).1,
    (h.level_eq_iff hp hq).symm.trans (h'.level_eq_iff hp hq)⟩

/-- The triangles over a segment are not degenerate. -/
theorem stripOver_affineIndependent (hz : z < z') (e : Fin Γ.numEdges) (q : Fin 4) :
    AffineIndependent ℝ (Γ.stripOver g g' z z' e q) := by
  have ht := PlaneWeb.tail_mem_points (Γ := Γ) e
  have hh := PlaneWeb.head_mem_points (Γ := Γ) e
  rcases lt_or_gt_of_ne (h.level_ne e) with hl | hl
  · exact strip_affineIndependent (σ := -1) (by linarith [(h.order _ ht _ hh).1.1 hl])
      (by linarith [(h'.order _ ht _ hh).1.1 hl]) hz q
  · exact strip_affineIndependent (σ := 1) (by linarith [(h.order _ hh _ ht).1.1 hl])
      (by linarith [(h'.order _ hh _ ht).1.1 hl]) hz q

/-- Two walls of one layer meet in common corners. -/
theorem strip_inter (hz : z < z') (e e' : Fin Γ.numEdges) (q r : Fin 4) :
    convexHull ℝ (Set.range (Γ.stripOver g g' z z' e q)) ∩
        convexHull ℝ (Set.range (Γ.stripOver g g' z z' e' r)) ⊆
      convexHull ℝ (Set.range (Γ.stripOver g g' z z' e q) ∩
        Set.range (Γ.stripOver g g' z z' e' r)) := by
  obtain ⟨q', hq⟩ := Γ.range_stripOver_low g g' ε z z' e q
  obtain ⟨r', hr⟩ := Γ.range_stripOver_low g g' ε z z' e' r
  rw [hq, hr]
  obtain ⟨ma, mb, hl⟩ := h.low_lt_high e
  obtain ⟨mc, md, hl'⟩ := h.low_lt_high e'
  have k₁ := (h.order _ ma _ mb).1.1 hl
  have k₂ := (h'.order _ ma _ mb).1.1 hl
  have k₃ := (h.order _ mc _ md).1.1 hl'
  have k₄ := (h'.order _ mc _ md).1.1 hl'
  -- one wall below another
  have apart : ∀ b c, b ∈ Γ.points → c ∈ Γ.points → level ε b ≤ level ε c →
      level ε (g b) ≤ level ε (g c) ∧ level ε (g' b) ≤ level ε (g' c) ∧
        (level ε (g b) = level ε (g c) → (g b = g c ∧ g' b = g' c) ∨
          0 < ((g b).1 - (g c).1) * ((g' b).1 - (g' c).1)) := by
    intro b c hb hc hle
    refine ⟨le_of_not_gt fun hg => hle.not_gt ((h.order c hc b hb).1.2 hg),
      le_of_not_gt fun hg => hle.not_gt ((h'.order c hc b hb).1.2 hg), fun he => ?_⟩
    have he₀ := (h.level_eq_iff hb hc).2 he
    rcases lt_trichotomy b.1 c.1 with hx | hx | hx
    · exact Or.inr (mul_pos_of_neg_of_neg (sub_neg.2 (((h.order b hb c hc).2 he₀).1 hx))
        (sub_neg.2 (((h'.order b hb c hc).2 he₀).1 hx)))
    · obtain rfl := ext_level he₀ hx
      exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (mul_pos (sub_pos.2 (((h.order c hc b hb).2 he₀.symm).1 hx))
        (sub_pos.2 (((h'.order c hc b hb).2 he₀.symm).1 hx)))
  rcases h.band e e' with ⟨hlo, hhi⟩ | hle | hle
  · rcases h.sideways hlo hhi with ⟨xa, xb⟩ | ⟨xa, xb⟩
    · exact strip_inter_beside k₁ k₂ hz ((h.level_eq_iff ma mc).1 hlo).symm
        ((h.level_eq_iff mb md).1 hhi).symm ((h'.level_eq_iff ma mc).1 hlo).symm
        ((h'.level_eq_iff mb md).1 hhi).symm ((h.fst_le_iff ma mc hlo).1 xa)
        ((h.fst_le_iff mb md hhi).1 xb) ((h'.fst_le_iff ma mc hlo).1 xa)
        ((h'.fst_le_iff mb md hhi).1 xb) q' r'
    · rw [Set.inter_comm, Set.inter_comm (Set.range _)]
      exact strip_inter_beside k₃ k₄ hz ((h.level_eq_iff ma mc).1 hlo)
        ((h.level_eq_iff mb md).1 hhi) ((h'.level_eq_iff ma mc).1 hlo)
        ((h'.level_eq_iff mb md).1 hhi) ((h.fst_le_iff mc ma hlo.symm).1 xa)
        ((h.fst_le_iff md mb hhi.symm).1 xb) ((h'.fst_le_iff mc ma hlo.symm).1 xa)
        ((h'.fst_le_iff md mb hhi.symm).1 xb) r' q'
  · obtain ⟨l₁, l₂, hside⟩ := apart _ _ mb mc hle
    exact strip_inter_apart k₁ k₂ k₃ k₄ hz l₁ l₂ (h.order_move h' mb mc).2 hside q' r'
  · obtain ⟨l₁, l₂, hside⟩ := apart _ _ md ma hle
    rw [Set.inter_comm, Set.inter_comm (Set.range _)]
    exact strip_inter_apart k₃ k₄ k₁ k₂ hz l₁ l₂ (h.order_move h' md ma).2 hside r' q'

/-- Different segments have different centres. -/
theorem stripCentre_inj {e e' : Fin Γ.numEdges}
    (he : g (Γ.head e) + g (Γ.tail e) + g' (Γ.tail e) + g' (Γ.head e) =
      g (Γ.head e') + g (Γ.tail e') + g' (Γ.tail e') + g' (Γ.head e')) : e = e' := by
  have hsum : g (Γ.lowEnd ε e) + g (Γ.highEnd ε e) + g' (Γ.lowEnd ε e) + g' (Γ.highEnd ε e) =
      g (Γ.lowEnd ε e') + g (Γ.highEnd ε e') + g' (Γ.lowEnd ε e') + g' (Γ.highEnd ε e') := by
    rcases Γ.low_high_cases ε e with ⟨a₁, a₂⟩ | ⟨a₁, a₂⟩ <;>
      rcases Γ.low_high_cases ε e' with ⟨b₁, b₂⟩ | ⟨b₁, b₂⟩ <;>
      rw [a₁, a₂, b₁, b₂] <;> linear_combination (norm := abel) he
  obtain ⟨ma, mb, hl⟩ := h.low_lt_high e
  obtain ⟨mc, md, hl'⟩ := h.low_lt_high e'
  have hlev := congrArg (level ε) hsum
  have hx := congrArg Prod.fst hsum
  have hmono : ∀ {p q}, p ∈ Γ.points → q ∈ Γ.points → level ε p ≤ level ε q →
      level ε (g p) ≤ level ε (g q) ∧ level ε (g' p) ≤ level ε (g' q) :=
    fun {p q} hp hq hle => ⟨le_of_not_gt fun hg => hle.not_gt ((h.order q hq p hp).1.2 hg),
      le_of_not_gt fun hg => hle.not_gt ((h'.order q hq p hp).1.2 hg)⟩
  have low : ∀ a a', level ε (Γ.highEnd ε a) ≤ level ε (Γ.lowEnd ε a') →
      level ε (g (Γ.lowEnd ε a) + g (Γ.highEnd ε a) + g' (Γ.lowEnd ε a) + g' (Γ.highEnd ε a)) <
      level ε (g (Γ.lowEnd ε a') + g (Γ.highEnd ε a') + g' (Γ.lowEnd ε a') +
        g' (Γ.highEnd ε a')) := by
    intro a a' hle
    obtain ⟨p₁, p₂, hp⟩ := h.low_lt_high a
    obtain ⟨q₁, q₂, hq⟩ := h.low_lt_high a'
    have a₁ := (h.order _ p₁ _ p₂).1.1 hp
    have a₂ := (h'.order _ p₁ _ p₂).1.1 hp
    have a₃ := (h.order _ q₁ _ q₂).1.1 hq
    have a₄ := (h'.order _ q₁ _ q₂).1.1 hq
    obtain ⟨a₅, a₆⟩ := hmono p₂ q₁ hle
    simp only [level, Prod.fst_add, Prod.snd_add] at *
    linarith
  rcases h.band e e' with ⟨hlo, hhi⟩ | hle | hle
  · simp only [Prod.fst_add] at hx
    have key : ∀ {p q}, p ∈ Γ.points → q ∈ Γ.points → level ε p = level ε q →
        p.1 ≤ q.1 → (g p).1 ≤ (g q).1 ∧ (g' p).1 ≤ (g' q).1 :=
      fun hp hq e hle => ⟨(h.fst_le_iff hp hq e).1 hle, (h'.fst_le_iff hp hq e).1 hle⟩
    have hends : Γ.lowEnd ε e = Γ.lowEnd ε e' ∧ Γ.highEnd ε e = Γ.highEnd ε e' := by
      rcases h.sideways hlo hhi with ⟨xa, xb⟩ | ⟨xa, xb⟩
      · obtain ⟨u₁, u₂⟩ := key ma mc hlo xa
        obtain ⟨u₃, u₄⟩ := key mb md hhi xb
        exact ⟨h.injOn ma mc (ext_level ((h.level_eq_iff ma mc).1 hlo) (by linarith)),
          h.injOn mb md (ext_level ((h.level_eq_iff mb md).1 hhi) (by linarith))⟩
      · obtain ⟨u₁, u₂⟩ := key mc ma hlo.symm xa
        obtain ⟨u₃, u₄⟩ := key md mb hhi.symm xb
        exact ⟨h.injOn ma mc (ext_level ((h.level_eq_iff ma mc).1 hlo) (by linarith)),
          h.injOn mb md (ext_level ((h.level_eq_iff mb md).1 hhi) (by linarith))⟩
    refine Γ.eq_of_ends (Sym2.eq_iff.2 ?_)
    obtain ⟨e₁, e₂⟩ := hends
    rcases Γ.low_high_cases ε e with ⟨a₁, a₂⟩ | ⟨a₁, a₂⟩ <;>
      rcases Γ.low_high_cases ε e' with ⟨b₁, b₂⟩ | ⟨b₁, b₂⟩ <;>
      rw [a₁, b₁] at e₁ <;> rw [a₂, b₂] at e₂ <;> tauto
  · exact absurd hlev (low e e' hle).ne
  · exact absurd hlev (low e' e hle).ne'

end IsLevelMove

end GlFoam
