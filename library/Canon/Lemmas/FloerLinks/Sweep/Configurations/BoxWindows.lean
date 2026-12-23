/-
Round windows in pictures by boxes.
-/
import Canon.Lemmas.FloerLinks.MoveStep.MoveMaps
import Canon.Lemmas.FloerLinks.Sweep.Configurations.Boxes
import Canon.Lemmas.FloerLinks.Sweep.Configurations.RimCut

/-!
# Windows of pictures by boxes

For a round disc with an integer centre and an integer radius, that its rim is clear of a picture
by boxes and crosses its segments is decided in integers, and so is that two pictures are a window
pair.  A segment that is nowhere tangent to the rim is cut by it into pieces inside and outside
that follow one another, so the cut diagram has a clean rim.

## Main definitions and results

* `FloerLinks.Sweep.IsRimClear.isCleanRim`: transversal rims give clean rims.
* `FloerLinks.Sweep.sqDist`, `FloerLinks.Sweep.IsOff`: the integral conditions.
* `FloerLinks.Sweep.IsBoxPicture.isRimClear`: the rim is clear.
* `FloerLinks.Sweep.IsBoxPicture.rim_transverse`: the rim is transversal.
* `FloerLinks.Sweep.IsBoxPicture.isWindowPair`: two pictures are a window pair.
-/

open Set GlFoam GlFoam.Witness FoamCat
open FloerLinks.SameLink FloerLinks.MorseFlat

noncomputable section

namespace FloerLinks.Sweep

section Clean

variable {D : DrawnDiagram} {o : ℝ × ℝ} {ρ : ℝ}

/-- Half the velocity of the squared distance from `o` along a segment. -/
def radial (D : DrawnDiagram) (o : ℝ × ℝ) (e : Fin D.numEdges) (s : ℝ) : ℝ :=
  ((point D e s).1 - o.1) * ((D.head e).1 - (D.tail e).1) +
    ((point D e s).2 - o.2) * ((D.head e).2 - (D.tail e).2)

/-- The squared distance along a segment is quadratic. -/
theorem discFun_point (D : DrawnDiagram) (o : ℝ × ℝ) (ρ : ℝ) (e : Fin D.numEdges) (s t : ℝ) :
    discFun o ρ (point D e t) = discFun o ρ (point D e s) + 2 * (t - s) * radial D o e s +
      (t - s) ^ 2 * (((D.head e).1 - (D.tail e).1) ^ 2 + ((D.head e).2 - (D.tail e).2) ^ 2) := by
  simp only [discFun, radial, point_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
  ring

/-- A segment that reaches the rim with a velocity inwards has points inside just after. -/
theorem exists_discFun_neg {e : Fin D.numEdges} {s ε : ℝ} (hs : discFun o ρ (point D e s) = 0)
    (hε : 0 ≠ ε) (hr : ε * radial D o e s < 0) :
    ∃ κ ∈ Ioc (0 : ℝ) 1, discFun o ρ (point D e (s + κ * ε)) < 0 := by
  set a := ((D.head e).1 - (D.tail e).1) ^ 2 + ((D.head e).2 - (D.tail e).2) ^ 2
  have ha : 0 ≤ ε ^ 2 * a := by positivity
  refine ⟨min 1 (-(ε * radial D o e s) / (ε ^ 2 * a + 1)),
    ⟨lt_min one_pos (div_pos (by linarith) (by linarith)), min_le_left _ _⟩, ?_⟩
  set κ := min 1 (-(ε * radial D o e s) / (ε ^ 2 * a + 1))
  have hκ : 0 < κ := lt_min one_pos (div_pos (by linarith) (by linarith))
  have hle : κ * (ε ^ 2 * a + 1) ≤ -(ε * radial D o e s) :=
    (le_div_iff₀ (by linarith)).1 (min_le_right _ _)
  rw [discFun_point D o ρ e s, hs]
  show 0 + 2 * (s + κ * ε - s) * radial D o e s + (s + κ * ε - s) ^ 2 * a < 0
  nlinarith

/-- **A transversal rim is clean.**  Where a piece outside reaches the rim its neighbour is in
the disc. -/
theorem IsRimClear.isCleanRim (h : IsRimClear D o ρ)
    (htr : ∀ e, ∀ s ∈ Icc (0 : ℝ) 1, discFun o ρ (point D e s) = 0 → radial D o e s ≠ 0) :
    MovePlacement.IsCleanRim h.cut (roundDisc o ρ) := by
  intro q hq x hx hxU
  have hout := (h.piece_cases q).resolve_left hq
  obtain ⟨hm, h0, h1, hm', hl, h1', hb⟩ := h.isCuts.piece_spec q
  have hx₀ : x ∈ segment ℝ (point D (parent q) (start q)) (point D (parent q) (stop q)) := hx
  rw [segment_point hl.le] at hx₀
  obtain ⟨s, hs, rfl⟩ := hx₀
  have hz : discFun o ρ (point D (parent q) s) = 0 :=
    le_antisymm (mem_roundDisc_iff_discFun.1 hxU) (hout s hs)
  have hsI := h.isCuts.Icc_subset q hs
  have hd := htr _ s hsI hz
  have hend : s = start q ∨ s = stop q :=
    (hb s (mem_rimCuts.2 (.inr (.inr ⟨hsI, hz⟩)))).imp (fun e => le_antisymm e hs.1)
      (fun e => le_antisymm hs.2 e)
  rcases hend with rfl | rfl
  · refine .inl ⟨rfl, ?_⟩
    obtain ⟨p, hp⟩ := h.isCuts.nextPiece_bijective.2 q
    obtain ⟨-, -, -, -, hlp, -, -⟩ := h.isCuts.piece_spec p
    have hpp : parent q = parent p ∧ start q = stop p := by
      rw [← hp]
      unfold IsCuts.nextPiece
      split_ifs with h'
      · refine absurd hz ?_
        rw [← hp]
        show discFun o ρ (point D (parent (h.isCuts.nextPiece p)) _) ≠ 0
        rw [h.isCuts.point_start_nextPiece, h', point_one]
        exact h.head _
      · exact ⟨parent_pieceFrom .., start_pieceFrom ..⟩
    refine ⟨p, ?_, ?_⟩
    · refine (h.piece_cases p).resolve_right fun hpout => ?_
      have hge : 0 ≤ radial D o (parent q) (start q) := by
        by_contra hneg
        obtain ⟨κ, hκ, hlt⟩ := exists_discFun_neg hz (sub_pos.2 hl).ne
          (mul_neg_of_pos_of_neg (sub_pos.2 hl) (not_le.1 hneg))
        exact hlt.not_ge (hout _ ⟨by nlinarith [hκ.1], by nlinarith [hκ.2]⟩)
      obtain ⟨κ, hκ, hlt⟩ := exists_discFun_neg hz (ε := start p - stop p) (by linarith)
        (mul_neg_of_neg_of_pos (by linarith) (lt_of_le_of_ne hge hd.symm))
      refine hlt.not_ge ?_
      rw [hpp.1, hpp.2]
      exact hpout _ ⟨by nlinarith [hκ.2], by nlinarith [hκ.1]⟩
    · show point D (parent p) (stop p) = _
      rw [hpp.1, hpp.2]
  · refine .inr ⟨rfl, h.isCuts.nextPiece q, ?_, h.isCuts.point_start_nextPiece q⟩
    have hne : stop q ≠ 1 := fun h' => h.head (parent q) (by rwa [h', point_one] at hz)
    have hpar : parent (h.isCuts.nextPiece q) = parent q ∧
        start (h.isCuts.nextPiece q) = stop q := by
      unfold IsCuts.nextPiece
      rw [dif_neg hne]
      exact ⟨parent_pieceFrom .., start_pieceFrom ..⟩
    obtain ⟨-, -, -, -, hln, -, -⟩ := h.isCuts.piece_spec (h.isCuts.nextPiece q)
    refine (h.piece_cases _).resolve_right fun hnout => ?_
    have hle : radial D o (parent q) (stop q) ≤ 0 := by
      by_contra hpos
      obtain ⟨κ, hκ, hlt⟩ := exists_discFun_neg hz (sub_neg.2 hl).ne'
        (mul_neg_of_neg_of_pos (sub_neg.2 hl) (not_le.1 hpos))
      exact hlt.not_ge (hout _ ⟨by nlinarith [hκ.2], by nlinarith [hκ.1]⟩)
    rw [hpar.2] at hln
    obtain ⟨κ, hκ, hlt⟩ := exists_discFun_neg hz
      (ε := stop (h.isCuts.nextPiece q) - stop q) (by linarith)
      (mul_neg_of_pos_of_neg (by linarith) (lt_of_le_of_ne hle hd))
    refine hlt.not_ge ?_
    have := hnout (stop q + κ * (stop (h.isCuts.nextPiece q) - stop q))
      ⟨by rw [hpar.2]; nlinarith [hκ.1], by nlinarith [hκ.2]⟩
    rwa [hpar.1] at this

end Clean

/-- The squared distance of two integer points. -/
def sqDist (o w : ℤ × ℤ) : ℤ := (w.1 - o.1) ^ 2 + (w.2 - o.2) ^ 2

/-- The signed square of the distance from the disc with centre `o` and radius `R`. -/
theorem discFun_intPoint (o w : ℤ × ℤ) (R : ℤ) :
    discFun (intPoint o) R (intPoint w) = (sqDist o w : ℝ) - ((R ^ 2 : ℤ) : ℝ) := by
  simp [discFun, intPoint, sqDist]

/-- An integer point is inside exactly if it is nearer than the radius. -/
theorem discFun_intPoint_neg_iff (o w : ℤ × ℤ) (R : ℤ) :
    discFun (intPoint o) R (intPoint w) < 0 ↔ sqDist o w < R ^ 2 := by
  rw [discFun_intPoint, sub_neg, Int.cast_lt]

/-- The points lie beyond a tangent line of the disc with centre `o` and radius `R`. -/
def IsOff (o : ℤ × ℤ) (R : ℤ) (K : List (ℤ × ℤ)) : Prop :=
  ∃ t, ∀ w ∈ K, 0 < formVal t (w - o) ∧ R ^ 2 * formVal t t < formVal t (w - o) ^ 2

/-- Points to the right of the disc. -/
theorem isOff_of_right {o : ℤ × ℤ} {R : ℤ} (hR : 0 ≤ R) {K : List (ℤ × ℤ)}
    (h : ∀ w ∈ K, o.1 + R < w.1) : IsOff o R K :=
  ⟨(1, 0), fun w hw => by
    have := h w hw
    constructor <;> simp only [formVal, Prod.fst_sub, Prod.snd_sub] <;> nlinarith⟩

/-- Points to the left of the disc. -/
theorem isOff_of_left {o : ℤ × ℤ} {R : ℤ} (hR : 0 ≤ R) {K : List (ℤ × ℤ)}
    (h : ∀ w ∈ K, w.1 < o.1 - R) : IsOff o R K :=
  ⟨(-1, 0), fun w hw => by
    have := h w hw
    constructor <;> simp only [formVal, Prod.fst_sub, Prod.snd_sub] <;> nlinarith⟩

/-- Points above the disc. -/
theorem isOff_of_above {o : ℤ × ℤ} {R : ℤ} (hR : 0 ≤ R) {K : List (ℤ × ℤ)}
    (h : ∀ w ∈ K, o.2 + R < w.2) : IsOff o R K :=
  ⟨(0, 1), fun w hw => by
    have := h w hw
    constructor <;> simp only [formVal, Prod.fst_sub, Prod.snd_sub] <;> nlinarith⟩

/-- Points below the disc. -/
theorem isOff_of_below {o : ℤ × ℤ} {R : ℤ} (hR : 0 ≤ R) {K : List (ℤ × ℤ)}
    (h : ∀ w ∈ K, w.2 < o.2 - R) : IsOff o R K :=
  ⟨(0, -1), fun w hw => by
    have := h w hw
    constructor <;> simp only [formVal, Prod.fst_sub, Prod.snd_sub] <;> nlinarith⟩

/-- The hull of points beyond a tangent line misses the disc. -/
theorem IsOff.disjoint {o : ℤ × ℤ} {R : ℤ} {K : List (ℤ × ℤ)} (h : IsOff o R K) :
    Disjoint (convexHull ℝ (intPoint '' {w | w ∈ K})) (roundDisc (intPoint o) (R : ℝ)) := by
  obtain ⟨t, ht⟩ := h
  set T : ℝ := (t.1 : ℝ) ^ 2 + (t.2 : ℝ) ^ 2 with hT
  let f : ℝ × ℝ →ₗ[ℝ] ℝ := (t.1 : ℝ) • LinearMap.fst ℝ ℝ ℝ + (t.2 : ℝ) • LinearMap.snd ℝ ℝ ℝ
  have hf : ∀ z, f (z - intPoint o) =
      (t.1 : ℝ) * (z.1 - o.1) + (t.2 : ℝ) * (z.2 - o.2) := fun z => by
    simp [f, intPoint]
  set H : ℝ := Real.sqrt ((R : ℝ) ^ 2 * T) with hH
  have hsub : convexHull ℝ (intPoint '' {w | w ∈ K}) ⊆ {z | H < f (z - intPoint o)} := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨h1, h2⟩ := ht w hw
      have e1 : (0 : ℝ) < f (intPoint w - intPoint o) := by
        rw [hf]
        have : (0 : ℝ) < ((formVal t (w - o) : ℤ) : ℝ) := Int.cast_pos.2 h1
        simpa [formVal, intPoint] using this
      show H < _
      rw [hH, Real.sqrt_lt' e1, hf]
      have : ((R ^ 2 * formVal t t : ℤ) : ℝ) < ((formVal t (w - o) ^ 2 : ℤ) : ℝ) :=
        Int.cast_lt.2 h2
      simpa [formVal, intPoint, hT, ← sq] using this
    · simpa only [map_sub, lt_sub_iff_add_lt] using
        convex_halfSpace_gt f.isLinear (H + f (intPoint o))
  refine disjoint_left.2 fun z hz hz' => ?_
  have h1 : H < f (z - intPoint o) := hsub hz
  rw [hf] at h1
  have h2 := mem_roundDisc_iff_discFun.1 hz'
  simp only [discFun, intPoint] at h2
  refine h1.not_ge ((le_abs_self _).trans (Real.abs_le_sqrt ?_))
  nlinarith [sq_nonneg ((t.1 : ℝ) * (z.2 - o.2) - (t.2 : ℝ) * (z.1 - o.1))]

namespace IsBoxPicture

variable {n : ℕ} {σ : Equiv.Perm (Fin n)} {size : Fin n → ℕ} {node : Fin n → ℕ → ℤ × ℤ}
  {X : Type*} [Fintype X] {over under : X → Σ i, Fin (size i)}
  (h : IsBoxPicture σ size node over under) {o : ℤ × ℤ} {R : ℤ}
include h

/-- The corners of a crossing are its nodes. -/
theorem corners_diagram (c : Fin h.diagram.numCrossings) :
    corners h.diagram c =
      intPoint '' {w | w ∈ crossEnds size node over under ((Fintype.equivFin X).symm c)} := by
  rw [image_crossEnds]
  simp [corners, IsBoxPicture.diagram]

/-- A crossing is inner exactly if its nodes are nearer than the radius. -/
theorem isInner_iff (c : Fin h.diagram.numCrossings) :
    IsInner h.diagram (intPoint o) R c ↔
      ∀ w ∈ crossEnds size node over under ((Fintype.equivFin X).symm c), sqDist o w < R ^ 2 := by
  show (∀ z ∈ corners h.diagram c, _) ↔ _
  rw [h.corners_diagram, forall_mem_image]
  simp only [mem_ofPred_eq, discFun_intPoint_neg_iff]

/-- **The rim is clear**: no node is on it and each crossing is inside or beyond a line. -/
theorem isRimClear (hR : 0 < R) (hnode : ∀ e : Σ i, Fin (size i), sqDist o (node e.1 e.2) ≠ R ^ 2)
    (hcross : ∀ c, (∀ w ∈ crossEnds size node over under c, sqDist o w < R ^ 2) ∨
      IsOff o R (crossEnds size node over under c)) :
    IsRimClear h.diagram (intPoint o) (R : ℝ) where
  radius_pos := Int.cast_pos.2 hR
  tail a := by
    show discFun _ _ (intPoint (node _ _)) ≠ 0
    rw [discFun_intPoint, sub_ne_zero]
    exact fun he => hnode _ (Int.cast_injective he)
  crossing c := by
    rcases hcross ((Fintype.equivFin X).symm c) with hc | hc
    · refine .inl ?_
      rw [h.corners_diagram, forall_mem_image]
      exact fun w hw => (discFun_intPoint_neg_iff o w R).2 (hc w hw)
    · exact .inr (h.corners_diagram c ▸ hc.disjoint)

/-- **The rim is transversal** to segments whose lines are not tangent or touch it outside the
segments. -/
theorem rim_transverse
    (htan : ∀ e : Σ i, Fin (size i),
      let u := node e.1 e.2 - o
      let v := node e.1 (e.2 + 1) - node e.1 e.2
      (u.1 * v.2 - u.2 * v.1) ^ 2 ≠ R ^ 2 * formVal v v ∨ 0 < formVal v u ∨
        formVal v (node e.1 (e.2 + 1) - o) < 0)
    (a : Fin h.diagram.numEdges) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hz : discFun (intPoint o) (R : ℝ) (point h.diagram a s) = 0) :
    radial h.diagram (intPoint o) a s ≠ 0 := by
  intro hr
  set e := (Fintype.equivFin _).symm a
  have ht : h.diagram.tail a = intPoint (node e.1 e.2) := rfl
  have hh : h.diagram.head a = intPoint (node e.1 (e.2 + 1)) := rfl
  simp only [discFun, radial, point_eq, ht, hh, intPoint, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul] at hz hr
  set p := node e.1 e.2
  set q := node e.1 (e.2 + 1)
  rcases htan e with h1 | h1 | h1
  · refine h1 (Int.cast_injective (α := ℝ) ?_)
    simp only [formVal, Prod.fst_sub, Prod.snd_sub, Int.cast_pow, Int.cast_mul, Int.cast_sub,
      Int.cast_add]
    linear_combination
      (((q.1 : ℝ) - p.1) * (q.1 - p.1) + ((q.2 : ℝ) - p.2) * (q.2 - p.2)) * hz -
        (((p.1 : ℝ) + s * (q.1 - p.1) - o.1) * (q.1 - p.1) +
          ((p.2 : ℝ) + s * (q.2 - p.2) - o.2) * (q.2 - p.2)) * hr
  all_goals
    have h2 := (Int.cast_lt (R := ℝ)).2 h1
    simp only [formVal, Prod.fst_sub, Prod.snd_sub, Int.cast_mul, Int.cast_sub, Int.cast_add,
      Int.cast_zero] at h2
    nlinarith [sq_nonneg ((q.1 : ℝ) - p.1), sq_nonneg ((q.2 : ℝ) - p.2), hs.1, hs.2]

variable {n' : ℕ} {σ' : Equiv.Perm (Fin n')} {size' : Fin n' → ℕ} {node' : Fin n' → ℕ → ℤ × ℤ}
  {X' : Type*} [Fintype X'] {over' under' : X' → Σ i, Fin (size' i)}
  (h' : IsBoxPicture σ' size' node' over' under')

/-- Crossings with equal nodes, over on over, have the same ends. -/
theorem sameEnds (c : X) (c' : X')
    (ho : ends size' node' (over' c') = ends size node (over c))
    (hu : ends size' node' (under' c') = ends size node (under c)) :
    SameEnds h.diagram h'.diagram (Fintype.equivFin X c) (Fintype.equivFin X' c') := by
  simp only [ends, List.cons.injEq, and_true] at ho hu
  simp [SameEnds, h.edges_diagram, h'.edges_diagram, h.tail_diagram, h.head_diagram,
    h'.tail_diagram, h'.head_diagram, ho, hu]

/-- **A window pair**: outside the open disc the pictures have the same segments and crossings. -/
theorem isWindowPair (hl : IsRimClear h.diagram (intPoint o) (R : ℝ))
    (hr : IsRimClear h'.diagram (intPoint o) (R : ℝ))
    (hseg : ∀ e, ¬(∀ w ∈ ends size node e, sqDist o w < R ^ 2) →
      ∃ e', ends size' node' e' = ends size node e)
    (hseg' : ∀ e', ¬(∀ w ∈ ends size' node' e', sqDist o w < R ^ 2) →
      ∃ e, ends size node e = ends size' node' e')
    (hout : ∀ c, ¬(∀ w ∈ crossEnds size node over under c, sqDist o w < R ^ 2) →
      ∃ c', ends size' node' (over' c') = ends size node (over c) ∧
        ends size' node' (under' c') = ends size node (under c))
    (hout' : ∀ c', ¬(∀ w ∈ crossEnds size' node' over' under' c', sqDist o w < R ^ 2) →
      ∃ c, ends size node (over c) = ends size' node' (over' c') ∧
        ends size node (under c) = ends size' node' (under' c')) :
    IsWindowPair h.diagram h'.diagram (intPoint o) (R : ℝ) where
  left := hl
  right := hr
  uncoloured := h.isUncoloured
  uncoloured' := h'.isUncoloured
  segment a ha := by
    obtain ⟨e', he⟩ := hseg ((Fintype.equivFin _).symm a) fun hw => ha
      ⟨(discFun_intPoint_neg_iff _ _ _).2 (hw _ (by simp [ends])),
        (discFun_intPoint_neg_iff _ _ _).2 (hw _ (by simp [ends]))⟩
    simp only [ends, List.cons.injEq, and_true] at he
    exact ⟨Fintype.equivFin _ e', (h'.tail_diagram e').trans (congrArg intPoint he.1),
      (h'.head_diagram e').trans (congrArg intPoint he.2)⟩
  segment' a ha := by
    obtain ⟨e', he⟩ := hseg' ((Fintype.equivFin _).symm a) fun hw => ha
      ⟨(discFun_intPoint_neg_iff _ _ _).2 (hw _ (by simp [ends])),
        (discFun_intPoint_neg_iff _ _ _).2 (hw _ (by simp [ends]))⟩
    simp only [ends, List.cons.injEq, and_true] at he
    exact ⟨Fintype.equivFin _ e', (h.tail_diagram e').trans (congrArg intPoint he.1),
      (h.head_diagram e').trans (congrArg intPoint he.2)⟩
  outer c hc := by
    obtain ⟨c', ho, hu⟩ := hout _ fun hw => hc ((h.isInner_iff c).2 hw)
    exact ⟨_, (Fintype.equivFin X).apply_symm_apply c ▸ h.sameEnds h' _ c' ho hu⟩
  outer' c hc := by
    obtain ⟨c', ho, hu⟩ := hout' _ fun hw => hc ((h'.isInner_iff c).2 hw)
    exact ⟨_, (Fintype.equivFin X').apply_symm_apply c ▸ h.sameEnds h' c' _ ho.symm hu.symm⟩

end IsBoxPicture

end FloerLinks.Sweep

end
