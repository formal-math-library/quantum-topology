/-
A collar outside the disc of a move.
-/
import Canon.Lemmas.FloerLinks.MoveStep.Placement.TightChains

/-!
# The collar of a disc with a clean rim

Slightly outside a disc with a clean rim a diagram consists of the segments that enter and leave
it, each crossing every circle about the centre once.

## Main definitions and results

* `FloerLinks.MovePlacement.IsArcIndex.stub`: the segment that leads into or out of an arc.
* `FloerLinks.MovePlacement.IsCollar`: the angles of these segments near the disc.
* `FloerLinks.MovePlacement.exists_isCollar`: a collar exists.
-/

noncomputable section

open Set GlFoam FoamCat

namespace FloerLinks.MovePlacement

namespace IsArcIndex

variable {D : DrawnDiagram} {U : Set (ℝ × ℝ)} {a : ℕ} {L : Fin a → ℕ}
  {g : Fin a → ℕ → Fin D.numEdges}

/-- The segment that leads into the arc (`false`) or out of it (`true`). -/
def stub (_h : IsArcIndex D U L g) : Fin a × Bool → Fin D.numEdges
  | (i, false) => (D.existsUnique_prev (g i 0)).exists.choose
  | (i, true) => nextEdge D (g i (L i - 1))

/-- Where the segment into or out of an arc touches it. -/
def rimPoint (_h : IsArcIndex D U L g) : Fin a × Bool → ℝ × ℝ
  | (i, false) => D.tail (g i 0)
  | (i, true) => D.head (g i (L i - 1))

/-- The other end of the segment into or out of an arc. -/
def farEnd (h : IsArcIndex D U L g) : Fin a × Bool → ℝ × ℝ
  | (i, false) => D.tail (h.stub (i, false))
  | (i, true) => D.head (h.stub (i, true))

variable (h : IsArcIndex D U L g)

theorem head_stub_false (i : Fin a) : D.head (h.stub (i, false)) = D.tail (g i 0) :=
  (D.existsUnique_prev (g i 0)).exists.choose_spec

theorem tail_stub_true (i : Fin a) : D.tail (h.stub (i, true)) = D.head (g i (L i - 1)) :=
  tail_nextEdge _

include h in
theorem not_inDisc_stub (x : Fin a × Bool) : ¬InDisc D U (h.stub x) := by
  obtain ⟨i, _ | _⟩ := x
  · exact (h.isEntry i).2 _ (h.head_stub_false i)
  · exact (h.isExit i).2 _ (h.tail_stub_true i)

theorem segment_stub (x : Fin a × Bool) :
    segment ℝ (D.tail (h.stub x)) (D.head (h.stub x)) = segment ℝ (h.rimPoint x) (h.farEnd x) := by
  obtain ⟨i, _ | _⟩ := x
  · rw [segment_symm, h.head_stub_false]; rfl
  · rw [h.tail_stub_true]; rfl

theorem rimPoint_mem (x : Fin a × Bool) : h.rimPoint x ∈ U := by
  obtain ⟨i, _ | _⟩ := x
  exacts [(h.isEntry i).1.1, (h.isExit i).1.2]

theorem farEnd_notMem (x : Fin a × Bool) : h.farEnd x ∉ U := by
  intro hx
  refine h.not_inDisc_stub x ?_
  obtain ⟨i, _ | _⟩ := x
  · exact ⟨hx, h.head_stub_false i ▸ (h.isEntry i).1.1⟩
  · exact ⟨h.tail_stub_true i ▸ (h.isExit i).1.2, hx⟩

theorem rimPoint_injective : Function.Injective h.rimPoint := by
  rintro ⟨i, _ | _⟩ ⟨j, _ | _⟩ e
  · rw [(h.inj i j 0 (h.length_pos i) 0 (h.length_pos j) (D.tail_injective e)).1]
  · exact absurd e.symm (h.ends_ne j i)
  · exact absurd e (h.ends_ne i j)
  · rw [(h.inj i j _ (Nat.sub_lt (h.length_pos i) one_pos) _ (Nat.sub_lt (h.length_pos j) one_pos)
      (D.head_injective e)).1]

theorem stub_injective : Function.Injective h.stub := by
  rintro ⟨i, _ | _⟩ ⟨j, _ | _⟩ e
  · refine h.rimPoint_injective (show D.tail _ = D.tail _ from ?_)
    rw [← h.head_stub_false, e, h.head_stub_false]
  · refine absurd ?_ (h.not_inDisc_stub (i, false))
    exact ⟨e ▸ h.tail_stub_true j ▸ (h.isExit j).1.2, h.head_stub_false i ▸ (h.isEntry i).1.1⟩
  · refine absurd ?_ (h.not_inDisc_stub (j, false))
    exact ⟨e ▸ h.tail_stub_true i ▸ (h.isExit i).1.2, h.head_stub_false j ▸ (h.isEntry j).1.1⟩
  · refine h.rimPoint_injective (show D.head _ = D.head _ from ?_)
    rw [← h.tail_stub_true, e, h.tail_stub_true]

/-- Where an outer segment meets a clean rim it is one of the segments into or out of an arc. -/
theorem exists_stub (hclean : IsCleanRim D U) {e : Fin D.numEdges} (he : ¬InDisc D U e)
    {y : ℝ × ℝ} (hy : y ∈ segment ℝ (D.tail e) (D.head e)) (hyU : y ∈ U) :
    ∃ x, h.stub x = e ∧ y = h.rimPoint x := by
  rcases hclean e he y hy hyU with ⟨rfl, e', he', hee⟩ | ⟨rfl, e', he', hee⟩
  · obtain ⟨i, k, hk, rfl⟩ := h.cover e' he'
    have hlast : k = L i - 1 := by
      by_contra hne
      exact he (D.tail_injective ((h.next i k (by omega)).trans hee) ▸ h.inDisc i _ (by omega))
    subst hlast
    exact ⟨(i, true), D.tail_injective ((h.tail_stub_true i).trans hee), hee.symm⟩
  · obtain ⟨i, k, hk, rfl⟩ := h.cover e' he'
    have hzero : k = 0 := by
      rcases k with _ | d
      · rfl
      · exact absurd (D.head_injective ((h.next i d hk).symm.trans hee) ▸
          h.inDisc i d (by omega)) he
    subst hzero
    exact ⟨(i, false), D.head_injective ((h.head_stub_false i).trans hee), hee.symm⟩

end IsArcIndex

/-- Between the radii `R` and `R₂` the diagram consists of the segments into and out of the arcs,
the one of `x` at the angle `α x σ` on the circle of radius `σ`. -/
structure IsCollar (D : DrawnDiagram) (c : ℝ × ℝ) (R R₂ : ℝ) {a : ℕ} {L : Fin a → ℕ}
    {g : Fin a → ℕ → Fin D.numEdges} (h : IsArcIndex D (roundDisc c R) L g)
    (α : Fin a × Bool → ℝ → ℝ) : Prop where
  lt : R < R₂
  continuous : ∀ x, Continuous (α x)
  rimPoint_eq : ∀ x, h.rimPoint x = polarPoint c R (α x R)
  mem_iff : ∀ x y, (y ∈ segment ℝ (h.rimPoint x) (h.farEnd x) ∧ ‖planeVector c y‖ ≤ R₂) ↔
    ∃ σ ∈ Icc R R₂, y = polarPoint c σ (α x σ)
  farEnd_lt : ∀ x, R₂ < ‖planeVector c (h.farEnd x)‖
  outer : ∀ e, ¬InDisc D (roundDisc c R) e → ∀ y ∈ segment ℝ (D.tail e) (D.head e),
    ‖planeVector c y‖ ≤ R₂ → ∃ x, h.stub x = e
  ne : ∀ x x', x ≠ x' → ∀ σ ∈ Icc R R₂, polarPoint c σ (α x σ) ≠ polarPoint c σ (α x' σ)

/-- A disc with a clean rim has a collar. -/
theorem exists_isCollar {D : DrawnDiagram} {c : ℝ × ℝ} {R : ℝ} (hR : 0 < R) {m a : ℕ}
    (hD : FitsDisc D (roundDisc c R) m) (hclean : IsCleanRim D (roundDisc c R)) {L : Fin a → ℕ}
    {g : Fin a → ℕ → Fin D.numEdges} (h : IsArcIndex D (roundDisc c R) L g) :
    ∃ R₂ α, IsCollar D c R R₂ h α := by
  classical
  set U := roundDisc c R with hU
  have hrim : ∀ x, ‖planeVector c (h.rimPoint x)‖ = R := fun x => by
    obtain ⟨i, _ | _⟩ := x
    exacts [(h.norm_ends hR hD i).1, (h.norm_ends hR hD i).2]
  have hnU : ∀ y, y ∉ U → R < ‖planeVector c y‖ := fun y hy =>
    not_le.1 fun hle => hy ((mem_roundDisc_iff hR.le).2 hle)
  -- what has to stay beyond the collar
  set S : Set (ℝ × ℝ) :=
    (⋃ e ∈ {e | ¬InDisc D U e ∧ ∀ x, h.stub x ≠ e}, segment ℝ (D.tail e) (D.head e)) ∪
      ((⋃ p ∈ {p : (Fin a × Bool) × Fin a × Bool | p.1 ≠ p.2},
        segment ℝ (h.rimPoint p.1) (h.farEnd p.1) ∩ segment ℝ (h.rimPoint p.2) (h.farEnd p.2)) ∪
      range h.farEnd) with hS
  have hcs : ∀ p q : ℝ × ℝ, IsCompact (segment ℝ p q) := fun p q => by
    rw [← convexHull_pair]; exact (toFinite _).isCompact_convexHull _
  have hSc : IsCompact S :=
    ((toFinite _).isCompact_biUnion fun e _ => hcs _ _).union
      (((toFinite _).isCompact_biUnion fun p _ => (hcs _ _).inter (hcs _ _)).union
        (finite_range _).isCompact)
  have hout : ∀ x, ∀ y ∈ segment ℝ (h.rimPoint x) (h.farEnd x), y ∈ U → y = h.rimPoint x := by
    intro x y hy hyU
    rw [← h.segment_stub] at hy
    obtain ⟨x', hx', rfl⟩ := h.exists_stub hclean (h.not_inDisc_stub x) hy hyU
    rw [h.stub_injective hx']
  have hSR : ∀ y ∈ S, R < ‖planeVector c y‖ := by
    intro y hy
    simp only [hS, mem_union, mem_iUnion₂, mem_range, mem_ofPred_eq] at hy
    rcases hy with ⟨e, ⟨he, hne⟩, hye⟩ | ⟨p, hp, hyp, hyq⟩ | ⟨x, rfl⟩
    · refine hnU y fun hyU => ?_
      obtain ⟨x, hx, -⟩ := h.exists_stub hclean he hye hyU
      exact hne x hx
    · refine hnU y fun hyU => hp (h.rimPoint_injective ?_)
      rw [← hout _ y hyp hyU, hout _ y hyq hyU]
    · exact hnU _ (h.farEnd_notMem x)
  obtain ⟨R₂, hR₂, hsep⟩ : ∃ R₂ > R, ∀ y ∈ S, R₂ < ‖planeVector c y‖ := by
    rcases S.eq_empty_or_nonempty with hem | hne
    · exact ⟨R + 1, by linarith, by simp [hem]⟩
    · obtain ⟨y₀, hy₀, hmin⟩ := hSc.exists_isMinOn hne (continuous_planeVector c).norm.continuousOn
      refine ⟨(R + ‖planeVector c y₀‖) / 2, by linarith [hSR y₀ hy₀], fun y hy => ?_⟩
      have : ‖planeVector c y₀‖ ≤ ‖planeVector c y‖ := hmin hy
      linarith [hSR y₀ hy₀]
  have hPQ : ∀ x, h.rimPoint x ≠ h.farEnd x := fun x e =>
    h.farEnd_notMem x (e ▸ h.rimPoint_mem x)
  -- the segments leave the disc away from the centre
  have hdot : ∀ x, 0 ≤ dot2 (h.rimPoint x - c) (h.farEnd x - h.rimPoint x) := by
    intro x
    by_contra hneg
    push Not at hneg
    set d := dot2 (h.rimPoint x - c) (h.farEnd x - h.rimPoint x) with hd
    have hA := dot2_pos (hPQ x)
    set A := dot2 (h.farEnd x - h.rimPoint x) (h.farEnd x - h.rimPoint x) with hA'
    set s := min 1 (-d / A) with hs
    have hs0 : 0 < s := lt_min one_pos (div_pos (neg_pos.2 hneg) hA)
    have hsA : s * A ≤ -d := (le_div_iff₀ hA).1 (min_le_right _ _)
    have hy : AffineMap.lineMap (h.rimPoint x) (h.farEnd x) s ∈
        segment ℝ (h.rimPoint x) (h.farEnd x) :=
      segment_eq_image_lineMap ℝ (h.rimPoint x) (h.farEnd x) ▸
        mem_image_of_mem _ ⟨hs0.le, min_le_left _ _⟩
    have hyU : AffineMap.lineMap (h.rimPoint x) (h.farEnd x) s ∈ U := by
      refine (mem_roundDisc_iff hR.le).2 ((pow_le_pow_iff_left₀ (norm_nonneg _) hR.le
        two_ne_zero).1 ?_)
      rw [dot2_lineMap, dot2_self, hrim, ← hA', ← hd]
      have h1 := mul_le_mul_of_nonneg_left hsA hs0.le
      have h2 := mul_neg_of_pos_of_neg hs0 hneg
      linarith
    have := hout x _ hy hyU
    rw [AffineMap.lineMap_eq_left_iff] at this
    rcases this with e | e
    exacts [hPQ x e, hs0.ne' e]
  set α : Fin a × Bool → ℝ → ℝ := fun x =>
    radialAngle c (h.rimPoint x) (h.farEnd x) (planeVector c (h.rimPoint x)).arg with hα
  have hP : ∀ x, h.rimPoint x = polarPoint c R (planeVector c (h.rimPoint x)).arg := fun x => by
    conv_lhs => rw [← polarPoint_planeVector c (h.rimPoint x), hrim]
  have hfar : ∀ x, R₂ < ‖planeVector c (h.farEnd x)‖ := fun x =>
    hsep _ (.inr (.inr (mem_range_self x)))
  have hmem : ∀ x y, (y ∈ segment ℝ (h.rimPoint x) (h.farEnd x) ∧ ‖planeVector c y‖ ≤ R₂) ↔
      ∃ σ ∈ Icc R R₂, y = polarPoint c σ (α x σ) := by
    intro x y
    rw [mem_segment_iff_radialAngle (hdot x) (hPQ x) hR (hP x), hrim]
    constructor
    · rintro ⟨⟨σ, hσ, rfl⟩, hle⟩
      rw [norm_planeVector_polarPoint c (hR.le.trans hσ.1)] at hle
      exact ⟨σ, ⟨hσ.1, hle⟩, rfl⟩
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨⟨σ, ⟨hσ.1, hσ.2.trans (hfar x).le⟩, rfl⟩,
        by rw [norm_planeVector_polarPoint c (hR.le.trans hσ.1)]; exact hσ.2⟩
  refine ⟨R₂, α, hR₂, fun x => continuous_radialAngle (hdot x) (hPQ x) hR (hP x),
    fun x => (hP x).trans (by
      show _ = polarPoint c R (radialAngle c _ _ _ R)
      rw [radialAngle_of_le (hdot x) (hPQ x) (hrim x).ge]), hmem, hfar, ?_, ?_⟩
  · intro e he y hy hle
    by_contra hne
    push Not at hne
    exact (hsep y (.inl (mem_biUnion (x := e) ⟨he, hne⟩ hy))).not_ge hle
  · intro x x' hne σ hσ e
    obtain ⟨hy, hle⟩ := (hmem x _).2 ⟨σ, hσ, rfl⟩
    obtain ⟨hy', -⟩ := (hmem x' _).2 ⟨σ, hσ, rfl⟩
    rw [← e] at hy'
    exact (hsep _ (.inr (.inl (mem_biUnion (x := (x, x')) hne ⟨hy, hy'⟩)))).not_ge hle

end FloerLinks.MovePlacement

end
