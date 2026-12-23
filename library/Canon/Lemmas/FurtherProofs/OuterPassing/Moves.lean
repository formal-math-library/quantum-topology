/-
The moves between a piece before a trace and the same piece after one.
-/
import Canon.Lemmas.FloerLinks.Interchange.Moves
import Canon.Lemmas.FloerLinks.TraceMatching.Annuli

/-!
# A piece before and after traces

A piece in a disc followed by the trace of an isotopy and the trace of another followed by the
same piece have colourings that correspond, if the traces keep the colours inside the disc and the
agreement outside, and fix the vertices in the disc.  The moves push everything upright into a
plane, run down or up the columns of the traces and shift the piece by half a storey.  So each
circle goes to a circle with the same sense and back to itself.

## Main definitions

* `FloerLinks.OuterPassing.IsPassage`: the traces and the disc.
* `FloerLinks.OuterPassing.IsPassed`: colourings of the two orders that correspond.
* `FloerLinks.OuterPassing.passMove`, `FloerLinks.OuterPassing.backMove`: the moves.

## Main results

* `FloerLinks.OuterPassing.IsPassage.isContext`: the piece is in two contexts.
* `FloerLinks.OuterPassing.IsPassed.isCircleExchange`: **the circles are exchanged**.
-/

open GlFoam GlFoam.Triangulation GlFoam.FoamBetween FoamCat Set
open FloerLinks.OneLine FloerLinks.Locality FloerLinks.Interchange
  FloerLinks.TraceMatching FloerLinks.Trace

noncomputable section

namespace FloerLinks.OuterPassing

set_option maxSynthPendingDepth 3

variable {N : ℕ} {Γ Γ' Δ Δ' : PlaneWeb} {U : Set (ℝ × ℝ)} {ω ω' : PlaneIsotopy}

/-- Two traces between four webs that are pairwise one inside and one outside a disc: the traces
keep colours inside and agreement outside, fix the vertices in the disc and move common vertices
off it alike, to points off it. -/
structure IsPassage (N : ℕ) (U : Set (ℝ × ℝ)) (ω ω' : PlaneIsotopy) (T : FoamBetween Γ Δ)
    (T' : FoamBetween Γ' Δ') : Prop where
  /-- The disc is strictly convex. -/
  strict : StrictConvex ℝ U
  /-- The disc is closed. -/
  closed : IsClosed U
  /-- The webs end in arcs at the rim. -/
  arcs : ∀ A ∈ [Γ, Γ', Δ, Δ'], IsArcEnd U A
  /-- The lower webs are one inside. -/
  inner : innerSegments U Γ = innerSegments U Δ
  /-- The upper webs are one inside. -/
  innerTop : innerSegments U Γ' = innerSegments U Δ'
  /-- The first webs are one outside. -/
  outer : outerSegments U Γ = outerSegments U Γ'
  /-- The second webs are one outside. -/
  outer' : outerSegments U Δ = outerSegments U Δ'
  /-- The colourings of the four webs can be filled. -/
  fillable : ∀ A ∈ [Γ, Γ', Δ, Δ'], ∀ γ : Fin A.numEdges → Finset (Fin N), A.IsColouring γ →
    IsFillable γ
  /-- The first foam is the trace of the first isotopy. -/
  firstTrace : IsTraceFoam ω T
  /-- The second foam is the trace of the second isotopy. -/
  secondTrace : IsTraceFoam ω' T'
  /-- The first trace keeps the colours inside. -/
  colours : ∀ x : Colouring N T.toFoam,
    SameInnerColours U (T.bottomPigments x) (T.topPigments x)
  /-- The second trace keeps the colours inside. -/
  colours' : ∀ x : Colouring N T'.toFoam,
    SameInnerColours U (T'.bottomPigments x) (T'.topPigments x)
  /-- The traces keep the agreement of colours outside. -/
  coloursOuter : ∀ (x : Colouring N T.toFoam) (x' : Colouring N T'.toFoam),
    SameOuterColours U (T.bottomPigments x) (T'.bottomPigments x') →
    SameOuterColours U (T.topPigments x) (T'.topPigments x')
  /-- A vertex in the disc is fixed by the first trace. -/
  fixed : ∀ p, Γ.IsVertex p → p ∈ U → ω.toFun 1 p = p
  /-- A vertex in the disc is fixed by the second trace. -/
  fixed' : ∀ p, Γ'.IsVertex p → p ∈ U → ω'.toFun 1 p = p
  /-- A vertex off the disc stays off it. -/
  off : ∀ p, Γ.IsVertex p → p ∉ U → ω.toFun 1 p ∉ U
  /-- Common vertices off the disc move alike. -/
  alike : ∀ p, Γ.IsVertex p → Γ'.IsVertex p → p ∉ U → ω'.toFun 1 p = ω.toFun 1 p

open Classical in
/-- From the piece before its trace to the piece after: the piece goes half a storey up, the rest
of its storey onto the lower plane and the trace up its columns onto the upper plane. -/
def passMove (U : Set (ℝ × ℝ)) (ω' : PlaneIsotopy) (v : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  if v.2 ≤ 0 ∨ 1 ≤ v.2 then v
  else if v.2 < 1 / 2 then (if v.1 ∈ U then (v.1, v.2 + 1 / 2) else (v.1, 0))
  else (ω'.toFun 1 ((ω'.toFun (2 * v.2 - 1)).symm v.1), 1)

open Classical in
/-- From the piece after its trace to the piece before. -/
def backMove (U : Set (ℝ × ℝ)) (ω : PlaneIsotopy) (v : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  if v.2 ≤ 0 ∨ 1 ≤ v.2 then v
  else if 1 / 2 < v.2 then (if v.1 ∈ U then (v.1, v.2 - 1 / 2) else (v.1, 1))
  else ((ω.toFun (2 * v.2)).symm v.1, 0)

/-- The move on the piece. -/
theorem passMove_lowerHalf {p : ℝ × ℝ} {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    (z = 0 → passMove U ω' (lowerHalf (p, z)) = (p, 0)) ∧
      (z ≠ 0 → z ≠ 1 → p ∈ U → passMove U ω' (lowerHalf (p, z)) = upperHalf (p, z)) ∧
      (z ≠ 1 → p ∉ U → passMove U ω' (lowerHalf (p, z)) = (p, 0)) ∧
      (z = 1 → passMove U ω' (lowerHalf (p, z)) = (ω'.toFun 1 p, 1)) := by
  show (_ → passMove U ω' (p, z / 2) = _) ∧
    (_ → _ → _ → passMove U ω' (p, z / 2) = (p, (z + 1) / 2)) ∧
    (_ → _ → passMove U ω' (p, z / 2) = _) ∧ (_ → passMove U ω' (p, z / 2) = _)
  have plane : z = 0 → passMove U ω' (p, z / 2) = (p, 0) := fun h => by
    subst h
    rw [passMove, if_pos (Or.inl (by norm_num))]
    norm_num
  refine ⟨plane, fun h h' hp => ?_, fun h' hp => ?_, fun h => ?_⟩
  · have := hz.1.lt_of_ne (Ne.symm h)
    have := hz.2.lt_of_ne h'
    rw [passMove, if_neg (show ¬((p, z / 2).2 ≤ 0 ∨ 1 ≤ (p, z / 2).2) by
      rintro (q | q) <;> dsimp at q <;> linarith), if_pos (show (p, z / 2).2 < 1 / 2 by
      show z / 2 < 1 / 2; linarith), if_pos (show (p, z / 2).1 ∈ U from hp)]
    exact Prod.ext rfl (show z / 2 + 1 / 2 = (z + 1) / 2 by ring)
  · by_cases h : z = 0
    · exact plane h
    have := hz.1.lt_of_ne (Ne.symm h)
    have := hz.2.lt_of_ne h'
    rw [passMove, if_neg (show ¬((p, z / 2).2 ≤ 0 ∨ 1 ≤ (p, z / 2).2) by
      rintro (q | q) <;> dsimp at q <;> linarith), if_pos (show (p, z / 2).2 < 1 / 2 by
      show z / 2 < 1 / 2; linarith), if_neg (show (p, z / 2).1 ∉ U from hp)]
  · subst h
    rw [passMove, if_neg (show ¬((p, (1 : ℝ) / 2).2 ≤ 0 ∨ 1 ≤ (p, (1 : ℝ) / 2).2) by
      rintro (q | q) <;> dsimp at q <;> linarith),
      if_neg (show ¬ (p, (1 : ℝ) / 2).2 < 1 / 2 from lt_irrefl _)]
    show (ω'.toFun 1 ((ω'.toFun (2 * (1 / 2) - 1)).symm p), (1 : ℝ)) = (ω'.toFun 1 p, 1)
    rw [show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num,
      show (ω'.toFun 0).symm p = p from (Homeomorph.symm_apply_eq _).2 (ω'.2.2 p).symm]

/-- The move on the trace: up the column. -/
theorem passMove_upperHalf (p : ℝ × ℝ) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    passMove U ω' (upperHalf (tracePoint ω' (p, z))) = (ω'.toFun 1 p, 1) := by
  show passMove U ω' (ω'.toFun z p, (z + 1) / 2) = _
  by_cases h : z = 1
  · subst h
    rw [passMove, if_pos (Or.inr (by norm_num))]
    norm_num
  have := hz.2.lt_of_ne h
  have := hz.1
  rw [passMove, if_neg (show ¬((ω'.toFun z p, (z + 1) / 2).2 ≤ 0 ∨
      1 ≤ (ω'.toFun z p, (z + 1) / 2).2) by rintro (q | q) <;> dsimp at q <;> linarith),
    if_neg (show ¬ (ω'.toFun z p, (z + 1) / 2).2 < 1 / 2 by
      show ¬ (z + 1) / 2 < 1 / 2; linarith)]
  show (ω'.toFun 1 ((ω'.toFun (2 * ((z + 1) / 2) - 1)).symm (ω'.toFun z p)), (1 : ℝ)) = _
  rw [show 2 * ((z + 1) / 2) - 1 = z by ring, Homeomorph.symm_apply_apply]

/-- The move back on the trace: down the column. -/
theorem backMove_lowerHalf (p : ℝ × ℝ) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    backMove U ω (lowerHalf (tracePoint ω (p, z))) = (p, 0) := by
  show backMove U ω (ω.toFun z p, z / 2) = _
  by_cases h : z = 0
  · subst h
    rw [backMove, if_pos (Or.inl (by norm_num))]
    exact Prod.ext (ω.2.2 p) (by norm_num)
  have := hz.1.lt_of_ne (Ne.symm h)
  have := hz.2
  rw [backMove, if_neg (show ¬((ω.toFun z p, z / 2).2 ≤ 0 ∨ 1 ≤ (ω.toFun z p, z / 2).2) by
      rintro (q | q) <;> dsimp at q <;> linarith),
    if_neg (show ¬ 1 / 2 < (ω.toFun z p, z / 2).2 by show ¬ 1 / 2 < z / 2; linarith)]
  show ((ω.toFun (2 * (z / 2))).symm (ω.toFun z p), (0 : ℝ)) = _
  rw [show 2 * (z / 2) = z by ring, Homeomorph.symm_apply_apply]

/-- The move back on the piece. -/
theorem backMove_upperHalf {p : ℝ × ℝ} {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    (z = 1 → backMove U ω (upperHalf (p, z)) = (p, 1)) ∧
      (z ≠ 0 → z ≠ 1 → p ∈ U → backMove U ω (upperHalf (p, z)) = lowerHalf (p, z)) ∧
      (z ≠ 0 → p ∉ U → backMove U ω (upperHalf (p, z)) = (p, 1)) ∧
      (z = 0 → backMove U ω (upperHalf (p, z)) = ((ω.toFun 1).symm p, 0)) := by
  show (_ → backMove U ω (p, (z + 1) / 2) = _) ∧
    (_ → _ → _ → backMove U ω (p, (z + 1) / 2) = (p, z / 2)) ∧
    (_ → _ → backMove U ω (p, (z + 1) / 2) = _) ∧ (_ → backMove U ω (p, (z + 1) / 2) = _)
  have plane : z = 1 → backMove U ω (p, (z + 1) / 2) = (p, 1) := fun h => by
    subst h
    rw [backMove, if_pos (Or.inr (by norm_num))]
    norm_num
  refine ⟨plane, fun h h' hp => ?_, fun h hp => ?_, fun h => ?_⟩
  · have := hz.1.lt_of_ne (Ne.symm h)
    have := hz.2.lt_of_ne h'
    rw [backMove, if_neg (show ¬((p, (z + 1) / 2).2 ≤ 0 ∨ 1 ≤ (p, (z + 1) / 2).2) by
      rintro (q | q) <;> dsimp at q <;> linarith), if_pos (show 1 / 2 < (p, (z + 1) / 2).2 by
      show 1 / 2 < (z + 1) / 2; linarith), if_pos (show (p, (z + 1) / 2).1 ∈ U from hp)]
    exact Prod.ext rfl (show (z + 1) / 2 - 1 / 2 = z / 2 by ring)
  · by_cases h' : z = 1
    · exact plane h'
    have := hz.1.lt_of_ne (Ne.symm h)
    have := hz.2.lt_of_ne h'
    rw [backMove, if_neg (show ¬((p, (z + 1) / 2).2 ≤ 0 ∨ 1 ≤ (p, (z + 1) / 2).2) by
      rintro (q | q) <;> dsimp at q <;> linarith), if_pos (show 1 / 2 < (p, (z + 1) / 2).2 by
      show 1 / 2 < (z + 1) / 2; linarith), if_neg (show (p, (z + 1) / 2).1 ∉ U from hp)]
  · subst h
    rw [backMove, if_neg (show ¬((p, ((0 : ℝ) + 1) / 2).2 ≤ 0 ∨ 1 ≤ (p, ((0 : ℝ) + 1) / 2).2) by
      rintro (q | q) <;> dsimp at q <;> linarith),
      if_neg (show ¬ 1 / 2 < (p, ((0 : ℝ) + 1) / 2).2 by
        show ¬ 1 / 2 < ((0 : ℝ) + 1) / 2; norm_num)]
    show ((ω.toFun (2 * (((0 : ℝ) + 1) / 2))).symm p, (0 : ℝ)) = _
    rw [show (2 : ℝ) * ((0 + 1) / 2) = 1 by norm_num]

variable {P : LocalTerm N} {W : FoamBetween Γ Γ'} {V : FoamBetween Δ Δ'} {T : FoamBetween Γ Δ}
  {T' : FoamBetween Γ' Δ'}

/-- Colourings of the two orders with the same ends and the same pigments on twins. -/
structure IsPassed (U : Set (ℝ × ℝ)) (W : FoamBetween Γ Γ') (T' : FoamBetween Γ' Δ')
    (T : FoamBetween Γ Δ) (V : FoamBetween Δ Δ')
    (c : Colouring N (W.toSlab.stack T'.toSlab).toFoam)
    (c' : Colouring N (T.toSlab.stack V.toSlab).toFoam) : Prop where
  /-- The same pigments below. -/
  bottom : (T.toSlab.stack V.toSlab).bottomPigments c' =
    (W.toSlab.stack T'.toSlab).bottomPigments c
  /-- The same pigments above. -/
  top : (T.toSlab.stack V.toSlab).topPigments c' = (W.toSlab.stack T'.toSlab).topPigments c
  /-- The same pigments on the twins of the piece. -/
  twin : IsTwinColouring U (W.toSlab.lowerColouring T'.toSlab c)
    (T.toSlab.upperColouring V.toSlab c')

/-- **The piece is in two contexts**, before and after the traces. -/
theorem IsPassage.isContext (h : IsPassage N U ω ω' T T') (hW : P.IsRealizedBy U W)
    (y : Colouring N W.toFoam) (x : Colouring N T.toFoam) (x' : Colouring N T'.toFoam)
    (hx : T.bottomPigments x = W.bottomPigments y)
    (hx' : T'.bottomPigments x' = W.topPigments y) :
    IsContext U (W.bottomPigments y) (W.topPigments y) (T.topPigments x) (T'.topPigments x') where
  strict := h.strict
  closed := h.closed
  arcs := h.arcs Γ (by simp)
  arcsTop := h.arcs Γ' (by simp)
  arcs' := h.arcs Δ (by simp)
  arcsTop' := h.arcs Δ' (by simp)
  inner := h.inner
  innerTop := h.innerTop
  outer := h.outer
  outer' := h.outer'
  fillable := h.fillable Γ (by simp) _ (W.isColouring_bottomPigments y)
  fillableTop := h.fillable Γ' (by simp) _ (W.isColouring_topPigments y)
  fillable' := h.fillable Δ (by simp) _ (T.isColouring_topPigments x)
  fillableTop' := h.fillable Δ' (by simp) _ (T'.isColouring_topPigments x')
  colours := hx ▸ h.colours x
  coloursTop := hx' ▸ h.colours' x'
  coloursOuter _ _ he t k :=
    RootValue.bottomPigments_eq_topPigments h.strict h.closed hW y t k he
  coloursOuter' := h.coloursOuter x x' (by
    rw [hx, hx']
    exact fun _ _ he t k =>
      RootValue.bottomPigments_eq_topPigments h.strict h.closed hW y t k he)

variable {c : Colouring N (W.toSlab.stack T'.toSlab).toFoam}
  {c' : Colouring N (T.toSlab.stack V.toSlab).toFoam}

/-- The ends of the storeys agree. -/
theorem IsPassed.ends (E : IsPassed U W T' T V c c') :
    T.bottomPigments (T.toSlab.lowerColouring V.toSlab c') =
        W.bottomPigments (W.toSlab.lowerColouring T'.toSlab c) ∧
      V.topPigments (T.toSlab.upperColouring V.toSlab c') =
        T'.topPigments (W.toSlab.upperColouring T'.toSlab c) ∧
      W.topPigments (W.toSlab.lowerColouring T'.toSlab c) =
        T'.bottomPigments (W.toSlab.upperColouring T'.toSlab c) ∧
      T.topPigments (T.toSlab.lowerColouring V.toSlab c') =
        V.bottomPigments (T.toSlab.upperColouring V.toSlab c') := by
  have hb := E.bottom
  have ht := E.top
  rw [SlabFoam.bottomPigments_stack, SlabFoam.bottomPigments_stack] at hb
  rw [SlabFoam.topPigments_stack, SlabFoam.topPigments_stack] at ht
  exact ⟨hb, ht, W.toSlab.topPigments_lowerColouring T'.toSlab c,
    T.toSlab.topPigments_lowerColouring V.toSlab c'⟩

variable (h : IsPassage N U ω ω' T T') (hW : P.IsRealizedBy U W) (hV : P.IsRealizedBy U V)
  (E : IsPassed U W T' T V c c') {i j : Fin N}

include h hW E in
/-- The two contexts of corresponding colourings. -/
theorem IsPassed.context :
    IsContext U (W.bottomPigments (W.toSlab.lowerColouring T'.toSlab c))
      (W.topPigments (W.toSlab.lowerColouring T'.toSlab c))
      (V.bottomPigments (T.toSlab.upperColouring V.toSlab c'))
      (V.topPigments (T.toSlab.upperColouring V.toSlab c')) := by
  obtain ⟨e₁, e₂, e₃, e₄⟩ := E.ends
  rw [← e₄, e₂]
  exact h.isContext hW _ _ _ e₁ e₃.symm

include h in
/-- The columns of the first trace: each of its positive points lies on one, which joins two
positive points of the planes. -/
theorem column {w : (ℝ × ℝ) × ℝ}
    (hw : (T.toSlab.lowerColouring V.toSlab c').PositiveAt i j w) :
    ∃ p, Γ.IsVertex p ∧ w = tracePoint ω (p, w.2) ∧
      (T.toSlab.lowerColouring V.toSlab c').PositiveAt i j (p, 0) ∧
      (T.toSlab.lowerColouring V.toSlab c').PositiveAt i j (ω.toFun 1 p, 1) ∧
      (c'.circleGraph i j).Reachable (lowerHalf w) (p, 0) ∧
      (c'.circleGraph i j).Reachable (lowerHalf w) (ω.toFun 1 p, 1 / 2) := by
  obtain ⟨p, hp, e, a₀, a₁, r₀, r₁⟩ := exists_positiveColumn h.firstTrace
    (h.fillable Γ (by simp) _ (T.isColouring_bottomPigments _))
    (h.fillable Δ (by simp) _ (T.isColouring_topPigments _)) hw
  refine ⟨p, hp, e, a₀, a₁, ?_, ?_⟩
  · exact (halves_plane p).1 ▸ reachable_lowerHalf _ _ c' r₀
  · exact (halves_plane (ω.toFun 1 p)).2.1 ▸ reachable_lowerHalf _ _ c' r₁

include h in
/-- The columns of the second trace. -/
theorem column' {w : (ℝ × ℝ) × ℝ}
    (hw : (W.toSlab.upperColouring T'.toSlab c).PositiveAt i j w) :
    ∃ p, Γ'.IsVertex p ∧ w = tracePoint ω' (p, w.2) ∧
      (W.toSlab.upperColouring T'.toSlab c).PositiveAt i j (p, 0) ∧
      (W.toSlab.upperColouring T'.toSlab c).PositiveAt i j (ω'.toFun 1 p, 1) ∧
      (c.circleGraph i j).Reachable (upperHalf w) (p, 1 / 2) ∧
      (c.circleGraph i j).Reachable (upperHalf w) (ω'.toFun 1 p, 1) := by
  obtain ⟨p, hp, e, a₀, a₁, r₀, r₁⟩ := exists_positiveColumn h.secondTrace
    (h.fillable Γ' (by simp) _ (T'.isColouring_bottomPigments _))
    (h.fillable Δ' (by simp) _ (T'.isColouring_topPigments _)) hw
  refine ⟨p, hp, e, a₀, a₁, ?_, ?_⟩
  · exact (halves_plane p).2.2.1 ▸ reachable_upperHalf _ _ c r₀
  · exact (halves_plane (ω'.toFun 1 p)).2.2.2 ▸ reachable_upperHalf _ _ c r₁

include h in
/-- The column over a positive point of the lower plane starts there. -/
theorem column_bottom {p : ℝ × ℝ}
    (hp : (T.toSlab.lowerColouring V.toSlab c').PositiveAt i j (p, 0)) :
    Γ.IsVertex p ∧ (T.toSlab.lowerColouring V.toSlab c').PositiveAt i j (ω.toFun 1 p, 1) ∧
      (c'.circleGraph i j).Reachable (p, 0) (ω.toFun 1 p, 1 / 2) := by
  obtain ⟨q, hq, e, -, a₁, -, r₁⟩ := column h hp
  obtain rfl : p = q := (congrArg Prod.fst e).trans (ω.2.2 q)
  exact ⟨hq, a₁, (halves_plane p).1 ▸ r₁⟩

include h in
/-- The column of the second trace over a positive point of the middle plane starts there. -/
theorem column'_bottom {p : ℝ × ℝ}
    (hp : (W.toSlab.upperColouring T'.toSlab c).PositiveAt i j (p, 0)) :
    Γ'.IsVertex p ∧ (W.toSlab.upperColouring T'.toSlab c).PositiveAt i j (ω'.toFun 1 p, 1) ∧
      (c.circleGraph i j).Reachable (p, 1 / 2) (ω'.toFun 1 p, 1) := by
  obtain ⟨q, hq, e, -, a₁, -, r₁⟩ := column' h hp
  obtain rfl : p = q := (congrArg Prod.fst e).trans (ω'.2.2 q)
  exact ⟨hq, a₁, (halves_plane p).2.2.1 ▸ r₁⟩

include h hW hV E

/-- The piece has open arcs and runs upright off its disc, before and after. -/
theorem IsPassed.upright {w : (ℝ × ℝ) × ℝ} :
    ((W.toSlab.lowerColouring T'.toSlab c).PositiveAt i j w → w.1 ∉ U →
        (W.toSlab.lowerColouring T'.toSlab c).PositiveAt i j (w.1, 0) ∧
          (W.toSlab.lowerColouring T'.toSlab c).PositiveAt i j (w.1, 1) ∧
          (c.circleGraph i j).Reachable (lowerHalf w) (w.1, 0) ∧
          (c.circleGraph i j).Reachable (lowerHalf w) (w.1, 1 / 2)) ∧
      ((T.toSlab.upperColouring V.toSlab c').PositiveAt i j w → w.1 ∉ U →
        (T.toSlab.upperColouring V.toSlab c').PositiveAt i j (w.1, 0) ∧
          (T.toSlab.upperColouring V.toSlab c').PositiveAt i j (w.1, 1) ∧
          (c'.circleGraph i j).Reachable (upperHalf w) (w.1, 1 / 2) ∧
          (c'.circleGraph i j).Reachable (upperHalf w) (w.1, 1)) := by
  have C := E.context h hW
  obtain ⟨q₀, q₁, q₂, q₃⟩ := halves_plane w.1
  refine ⟨fun hw hU => ?_, fun hw hU => ?_⟩
  · obtain ⟨a₀, a₁, r₀, r₁⟩ := exists_upright (C.looksAlike hW hV).walls h.strict C.arcs
      (SlabFoam.isOpenArcs_of_fillable (W := W.toSlab) C.fillable C.fillableTop) hw hU
    exact ⟨a₀, a₁, q₀ ▸ reachable_lowerHalf _ _ c r₀, q₁ ▸ reachable_lowerHalf _ _ c r₁⟩
  · obtain ⟨a₀, a₁, r₀, r₁⟩ := exists_upright (C.looksAlike hW hV).walls' h.strict C.arcs'
      (SlabFoam.isOpenArcs_of_fillable (W := V.toSlab) C.fillable' C.fillableTop') hw hU
    exact ⟨a₀, a₁, q₂ ▸ reachable_upperHalf _ _ c' r₀, q₃ ▸ reachable_upperHalf _ _ c' r₁⟩

/-- The piece's points go to their twins over the disc and to the lower plane off it. -/
theorem IsPassed.move_lower {p : ℝ × ℝ} {z : ℝ}
    (hw : (W.toSlab.lowerColouring T'.toSlab c).PositiveAt i j (p, z)) :
    c'.PositiveAt i j (passMove U ω' (lowerHalf (p, z))) ∧
      (p ∈ U → (c'.circleGraph i j).Reachable (passMove U ω' (lowerHalf (p, z)))
        (upperHalf (p, z))) ∧
      (p ∉ U → (c'.circleGraph i j).Reachable (passMove U ω' (lowerHalf (p, z))) (p, 0)) := by
  have C := E.context h hW
  obtain ⟨e₁, e₂, e₃, -⟩ := E.ends
  obtain ⟨m₀, mU, mout, m₁⟩ :=
    passMove_lowerHalf (U := U) (ω' := ω') (p := p) (mem_Icc_of_positiveAt hw)
  obtain ⟨q₀, q₁, q₂, q₃⟩ := halves_plane p
  have low : ∀ {q}, (W.toSlab.lowerColouring T'.toSlab c).PositiveAt i j (q, 0) →
      (T.toSlab.lowerColouring V.toSlab c').PositiveAt i j (q, 0) := fun {q} hq =>
    (positiveAt_bottom_iff T.toSlab W.toSlab _ _ e₁ q).2 hq
  have stackLow : ∀ {q}, (T.toSlab.lowerColouring V.toSlab c').PositiveAt i j (q, 0) →
      c'.PositiveAt i j (q, 0) := fun {q} hq =>
    (positiveAt_stack_iff _ _ c').2 (Or.inl ⟨_, hq, (halves_plane q).1⟩)
  by_cases hU : p ∈ U
  · suffices c'.PositiveAt i j (passMove U ω' (lowerHalf (p, z))) ∧
        (c'.circleGraph i j).Reachable (passMove U ω' (lowerHalf (p, z))) (upperHalf (p, z)) from
      ⟨this.1, fun _ => this.2, fun h' => absurd hU h'⟩
    have twin := positiveAt_of_twin C hW hV rfl rfl E.twin hw hU
    by_cases h₀ : z = 0
    · obtain rfl := h₀
      obtain ⟨hp, -, r⟩ := column_bottom h (low hw)
      rw [h.fixed p hp hU] at r
      rw [m₀ rfl, q₂]
      exact ⟨stackLow (low hw), r⟩
    have hup : c'.PositiveAt i j (upperHalf (p, z)) :=
      (positiveAt_stack_iff _ _ c').2 (Or.inr ⟨_, twin, rfl⟩)
    by_cases h₁ : z = 1
    · obtain rfl := h₁
      obtain ⟨hp, -, -⟩ := column'_bottom h
        ((positiveAt_top_bottom_iff W.toSlab T'.toSlab _ _ e₃ p).1 hw)
      rw [m₁ rfl, h.fixed' p hp hU, q₃]
      exact ⟨q₃ ▸ hup, SimpleGraph.Reachable.refl _⟩
    · rw [mU h₀ h₁ hU]
      exact ⟨hup, SimpleGraph.Reachable.refl _⟩
  · suffices c'.PositiveAt i j (passMove U ω' (lowerHalf (p, z))) ∧
        (c'.circleGraph i j).Reachable (passMove U ω' (lowerHalf (p, z))) (p, 0) from
      ⟨this.1, fun h' => absurd h' hU, fun _ => this.2⟩
    obtain ⟨a₀, a₁, -, -⟩ := (E.upright h hW hV).1 hw hU
    obtain ⟨hp, b₁, r⟩ := column_bottom h (low a₀)
    by_cases h₁ : z = 1
    · obtain rfl := h₁
      obtain ⟨hp', d₁, -⟩ := column'_bottom h
        ((positiveAt_top_bottom_iff W.toSlab T'.toSlab _ _ e₃ p).1 a₁)
      obtain ⟨s₀, s₁, -, s₃⟩ := halves_plane (ω.toFun 1 p)
      rw [m₁ rfl, h.alike p hp hp' hU]
      rw [h.alike p hp hp' hU] at d₁
      have htop := (positiveAt_top_iff V.toSlab T'.toSlab _ _ e₂ _).2 d₁
      obtain ⟨-, -, k₀, -⟩ :=
        (E.upright h hW hV (w := (ω.toFun 1 p, 1))).2 htop (h.off p hp hU)
      rw [s₃] at k₀
      exact ⟨(positiveAt_stack_iff _ _ c').2 (Or.inr ⟨_, htop, s₃⟩), k₀.trans r.symm⟩
    · rw [mout h₁ hU]
      exact ⟨stackLow (low a₀), SimpleGraph.Reachable.refl _⟩

omit hW hV in
/-- The trace's points go up their columns. -/
theorem IsPassed.move_upper {w : (ℝ × ℝ) × ℝ}
    (hw : (W.toSlab.upperColouring T'.toSlab c).PositiveAt i j w) :
    c'.PositiveAt i j (passMove U ω' (upperHalf w)) ∧
      (c.circleGraph i j).Reachable (upperHalf w) (passMove U ω' (upperHalf w)) ∧
      (passMove U ω' (upperHalf w)).2 = 1 := by
  obtain ⟨-, e₂, -, -⟩ := E.ends
  obtain ⟨p, -, e, -, a₁, -, r₁⟩ := column' h hw
  have hm : passMove U ω' (upperHalf w) = (ω'.toFun 1 p, 1) := by
    conv_lhs => rw [e]
    exact passMove_upperHalf p (mem_Icc_of_positiveAt hw)
  rw [hm]
  exact ⟨(positiveAt_stack_iff _ _ c').2 (Or.inr
    ⟨_, (positiveAt_top_iff V.toSlab T'.toSlab _ _ e₂ _).2 a₁,
      (halves_plane (ω'.toFun 1 p)).2.2.2⟩), r₁, rfl⟩

omit hW hV in
/-- The first trace's points go back down their columns. -/
theorem IsPassed.back_lower {w : (ℝ × ℝ) × ℝ}
    (hw : (T.toSlab.lowerColouring V.toSlab c').PositiveAt i j w) :
    c.PositiveAt i j (backMove U ω (lowerHalf w)) ∧
      (c'.circleGraph i j).Reachable (lowerHalf w) (backMove U ω (lowerHalf w)) ∧
      (backMove U ω (lowerHalf w)).2 = 0 := by
  obtain ⟨e₁, -, -, -⟩ := E.ends
  obtain ⟨p, -, e, a₀, -, r₀, -⟩ := column h hw
  have hm : backMove U ω (lowerHalf w) = (p, 0) := by
    conv_lhs => rw [e]
    exact backMove_lowerHalf p (mem_Icc_of_positiveAt hw)
  rw [hm]
  exact ⟨(positiveAt_stack_iff _ _ c).2 (Or.inl
    ⟨_, (positiveAt_bottom_iff T.toSlab W.toSlab _ _ e₁ _).1 a₀, (halves_plane p).1⟩), r₀, rfl⟩

/-- The piece's points go back to their twins over the disc and to the upper plane off it. -/
theorem IsPassed.back_upper {p : ℝ × ℝ} {z : ℝ}
    (hw : (T.toSlab.upperColouring V.toSlab c').PositiveAt i j (p, z)) :
    c.PositiveAt i j (backMove U ω (upperHalf (p, z))) ∧
      (p ∈ U → (c.circleGraph i j).Reachable (backMove U ω (upperHalf (p, z)))
        (lowerHalf (p, z))) ∧
      (p ∉ U → (c.circleGraph i j).Reachable (backMove U ω (upperHalf (p, z))) (p, 1)) := by
  have C := E.context h hW
  obtain ⟨e₁, e₂, e₃, e₄⟩ := E.ends
  obtain ⟨m₁, mU, mout, m₀⟩ :=
    backMove_upperHalf (U := U) (ω := ω) (p := p) (mem_Icc_of_positiveAt hw)
  obtain ⟨q₀, q₁, q₂, q₃⟩ := halves_plane p
  have stackLow : ∀ {q}, (W.toSlab.lowerColouring T'.toSlab c).PositiveAt i j (q, 0) →
      c.PositiveAt i j (q, 0) := fun {q} hq =>
    (positiveAt_stack_iff _ _ c).2 (Or.inl ⟨_, hq, (halves_plane q).1⟩)
  -- the column below a point of the middle plane
  have below : (T.toSlab.upperColouring V.toSlab c').PositiveAt i j (p, 0) →
      ∃ p₀, Γ.IsVertex p₀ ∧ ω.toFun 1 p₀ = p ∧
        (W.toSlab.lowerColouring T'.toSlab c).PositiveAt i j (p₀, 0) := fun hp => by
    obtain ⟨p₀, h₀, e, a₀, -, -, -⟩ :=
      column h ((positiveAt_top_bottom_iff T.toSlab V.toSlab _ _ e₄ p).2 hp)
    exact ⟨p₀, h₀, (congrArg Prod.fst e).symm,
      (positiveAt_bottom_iff T.toSlab W.toSlab _ _ e₁ p₀).1 a₀⟩
  by_cases hU : p ∈ U
  · suffices c.PositiveAt i j (backMove U ω (upperHalf (p, z))) ∧
        (c.circleGraph i j).Reachable (backMove U ω (upperHalf (p, z))) (lowerHalf (p, z)) from
      ⟨this.1, fun _ => this.2, fun h' => absurd hU h'⟩
    have twin := positiveAt_of_twin C.symm hV hW rfl rfl E.twin.symm hw hU
    have hlow : c.PositiveAt i j (lowerHalf (p, z)) :=
      (positiveAt_stack_iff _ _ c).2 (Or.inl ⟨_, twin, rfl⟩)
    by_cases h₀ : z = 0
    · obtain rfl := h₀
      obtain ⟨p₀, hv, he, a₀⟩ := below hw
      have hin : p₀ ∈ U := by_contra fun hn => h.off p₀ hv hn (he.symm ▸ hU)
      rw [h.fixed p₀ hv hin] at he
      subst he
      rw [m₀ rfl, q₀, show (ω.toFun 1).symm p₀ = p₀ by
        rw [Homeomorph.symm_apply_eq, h.fixed p₀ hv hin]]
      exact ⟨stackLow a₀, SimpleGraph.Reachable.refl _⟩
    by_cases h₁ : z = 1
    · obtain rfl := h₁
      obtain ⟨hp, a₁, r⟩ := column'_bottom h
        ((positiveAt_top_bottom_iff W.toSlab T'.toSlab _ _ e₃ p).1 twin)
      rw [h.fixed' p hp hU] at r a₁
      rw [m₁ rfl, q₁]
      exact ⟨(positiveAt_stack_iff _ _ c).2 (Or.inr ⟨_, a₁, q₃⟩), r.symm⟩
    · rw [mU h₀ h₁ hU]
      exact ⟨hlow, SimpleGraph.Reachable.refl _⟩
  · suffices c.PositiveAt i j (backMove U ω (upperHalf (p, z))) ∧
        (c.circleGraph i j).Reachable (backMove U ω (upperHalf (p, z))) (p, 1) from
      ⟨this.1, fun h' => absurd h' hU, fun _ => this.2⟩
    obtain ⟨a₀, a₁, -, -⟩ := (E.upright h hW hV).2 hw hU
    by_cases h₀ : z = 0
    · obtain rfl := h₀
      obtain ⟨p₀, hv, he, b₀⟩ := below a₀
      have hout : p₀ ∉ U := fun hin => hU (he ▸ (h.fixed p₀ hv hin).symm ▸ hin)
      obtain ⟨-, b₁, -, r⟩ := (E.upright h hW hV (w := (p₀, 0))).1 b₀ hout
      obtain ⟨hv', -, r'⟩ := column'_bottom h
        ((positiveAt_top_bottom_iff W.toSlab T'.toSlab _ _ e₃ p₀).1 b₁)
      rw [h.alike p₀ hv hv' hout, he] at r'
      rw [(halves_plane p₀).1] at r
      rw [m₀ rfl, show (ω.toFun 1).symm p = p₀ by rw [Homeomorph.symm_apply_eq, he]]
      exact ⟨stackLow b₀, r.trans r'⟩
    · rw [mout h₀ hU]
      exact ⟨(positiveAt_stack_iff _ _ c).2 (Or.inr
        ⟨_, (positiveAt_top_iff V.toSlab T'.toSlab _ _ e₂ p).1 a₁, q₃⟩),
        SimpleGraph.Reachable.refl _⟩

/-- The move carries positive arcs to circles. -/
theorem IsPassed.carry (x : c.PositiveSides i j) :
    (c'.circleGraph i j).Reachable
      (passMove U ω' (tail (W.toSlab.stack T'.toSlab).vertex x.1))
      (passMove U ω' (head (W.toSlab.stack T'.toSlab).vertex x.1)) := by
  have C := E.context h hW
  obtain ⟨s, hs, hp⟩ := x
  rcases W.toSlab.stackSide_cases T'.toSlab s with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · obtain ⟨a, b⟩ := W.toSlab.circleSide_lowerSide T'.toSlab c i j u
    rw [show tail (W.toSlab.stack T'.toSlab).vertex _ = _ from W.toSlab.tail_lowerSide T'.toSlab u,
      show head (W.toSlab.stack T'.toSlab).vertex _ = _ from W.toSlab.head_lowerSide T'.toSlab u]
    obtain ⟨hiff, hup⟩ := head_mem_iff_tail_mem (C.looksAlike hW hV).walls h.strict C.arcs
      (W.toSlab.lowerColouring T'.toSlab c) ⟨u, a.1 hs, b.1 hp⟩
    obtain ⟨-, tin, tout⟩ := E.move_lower h hW hV
      (p := (tail W.vertex u).1) (z := (tail W.vertex u).2) ⟨u, a.1 hs, b.1 hp, Or.inl rfl⟩
    obtain ⟨-, hin, hout⟩ := E.move_lower h hW hV
      (p := (head W.vertex u).1) (z := (head W.vertex u).2) ⟨u, a.1 hs, b.1 hp, Or.inr rfl⟩
    by_cases hU : (head W.vertex u).1 ∈ U
    · obtain ⟨z, z₁, z₂⟩ := C.exists_innerArc hW hV rfl rfl E.twin ⟨⟨u, a.1 hs, b.1 hp⟩, hU⟩
      have k := reachable_upperHalf _ _ c'
        (((T.toSlab.upperColouring V.toSlab c').circleGraph_adj z.1.2.1).reachable)
      rw [show tail V.vertex z.1.1 = tail W.vertex u from z₂,
        show head V.vertex z.1.1 = head W.vertex u from z₁] at k
      exact ((tin (hiff.1 hU)).trans k).trans (hin hU).symm
    · have k := hout hU
      rw [show ((head W.vertex u).1, (0 : ℝ)) = ((tail W.vertex u).1, 0) from
        Prod.ext (hup hU) rfl] at k
      exact (tout fun q => hU (hiff.2 q)).trans k.symm
  · obtain ⟨a, -⟩ := W.toSlab.circleSide_upperSide T'.toSlab c i j u
    rw [show tail (W.toSlab.stack T'.toSlab).vertex _ = _ from W.toSlab.tail_upperSide T'.toSlab u,
      show head (W.toSlab.stack T'.toSlab).vertex _ = _ from W.toSlab.head_upperSide T'.toSlab u]
    obtain ⟨p, -, hon⟩ := exists_column (polyhedron_of_isTraceFoam ω' h.secondTrace) (a.1 hs)
    obtain ⟨z₀, hz₀, h₀⟩ := hon 0 ⟨le_rfl, zero_le_one⟩
    obtain ⟨z₁, hz₁, h₁⟩ := hon 1 ⟨zero_le_one, le_rfl⟩
    simp only [zero_smul, add_zero] at h₀
    simp only [one_smul, add_sub_cancel] at h₁
    rw [show tail T'.toSlab.vertex u = _ from h₀, show head T'.toSlab.vertex u = _ from h₁,
      passMove_upperHalf p hz₀, passMove_upperHalf p hz₁]

/-- The move back carries positive arcs to circles. -/
theorem IsPassed.carry' (x : c'.PositiveSides i j) :
    (c.circleGraph i j).Reachable
      (backMove U ω (tail (T.toSlab.stack V.toSlab).vertex x.1))
      (backMove U ω (head (T.toSlab.stack V.toSlab).vertex x.1)) := by
  have C := (E.context h hW).symm
  obtain ⟨s, hs, hp⟩ := x
  rcases T.toSlab.stackSide_cases V.toSlab s with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · obtain ⟨a, -⟩ := T.toSlab.circleSide_lowerSide V.toSlab c' i j u
    rw [show tail (T.toSlab.stack V.toSlab).vertex _ = _ from T.toSlab.tail_lowerSide V.toSlab u,
      show head (T.toSlab.stack V.toSlab).vertex _ = _ from T.toSlab.head_lowerSide V.toSlab u]
    obtain ⟨p, -, hon⟩ := exists_column (polyhedron_of_isTraceFoam ω h.firstTrace) (a.1 hs)
    obtain ⟨z₀, hz₀, h₀⟩ := hon 0 ⟨le_rfl, zero_le_one⟩
    obtain ⟨z₁, hz₁, h₁⟩ := hon 1 ⟨zero_le_one, le_rfl⟩
    simp only [zero_smul, add_zero] at h₀
    simp only [one_smul, add_sub_cancel] at h₁
    rw [show tail T.toSlab.vertex u = _ from h₀, show head T.toSlab.vertex u = _ from h₁,
      backMove_lowerHalf p hz₀, backMove_lowerHalf p hz₁]
  · obtain ⟨a, b⟩ := T.toSlab.circleSide_upperSide V.toSlab c' i j u
    rw [show tail (T.toSlab.stack V.toSlab).vertex _ = _ from T.toSlab.tail_upperSide V.toSlab u,
      show head (T.toSlab.stack V.toSlab).vertex _ = _ from T.toSlab.head_upperSide V.toSlab u]
    obtain ⟨hiff, hup⟩ := head_mem_iff_tail_mem (C.looksAlike hV hW).walls h.strict C.arcs
      (T.toSlab.upperColouring V.toSlab c') ⟨u, a.1 hs, b.1 hp⟩
    obtain ⟨-, tin, tout⟩ := E.back_upper h hW hV
      (p := (tail V.vertex u).1) (z := (tail V.vertex u).2) ⟨u, a.1 hs, b.1 hp, Or.inl rfl⟩
    obtain ⟨-, hin, hout⟩ := E.back_upper h hW hV
      (p := (head V.vertex u).1) (z := (head V.vertex u).2) ⟨u, a.1 hs, b.1 hp, Or.inr rfl⟩
    by_cases hU : (head V.vertex u).1 ∈ U
    · obtain ⟨z, z₁, z₂⟩ :=
        C.exists_innerArc hV hW rfl rfl E.twin.symm ⟨⟨u, a.1 hs, b.1 hp⟩, hU⟩
      have k := reachable_lowerHalf _ _ c
        (((W.toSlab.lowerColouring T'.toSlab c).circleGraph_adj z.1.2.1).reachable)
      rw [show tail W.vertex z.1.1 = tail V.vertex u from z₂,
        show head W.vertex z.1.1 = head V.vertex u from z₁] at k
      exact ((tin (hiff.1 hU)).trans k).trans (hin hU).symm
    · have k := hout hU
      rw [show ((head V.vertex u).1, (1 : ℝ)) = ((tail V.vertex u).1, 1) from
        Prod.ext (hup hU) rfl] at k
      exact (tout fun q => hU (hiff.2 q)).trans k.symm

/-- **The circles are exchanged.** -/
theorem IsPassed.isCircleExchange (i j : Fin N) :
    IsCircleExchange c c' i j (passMove U ω') (backMove U ω) := by
  have C := E.context h hW
  have carryAll : ∀ u, c.IsCircleSide i j u → (c'.circleGraph i j).Reachable
      (passMove U ω' (tail (W.toSlab.stack T'.toSlab).vertex u))
      (passMove U ω' (head (W.toSlab.stack T'.toSlab).vertex u)) := by
    rintro u ⟨hth, hor | hor⟩
    · exact circleGraph_swap c' ▸ E.carry h hW hV (i := j) (j := i)
        ⟨u, ⟨hth, Or.inr hor⟩, hor.1, hor.2⟩
    · exact E.carry h hW hV (i := i) (j := j) ⟨u, ⟨hth, Or.inr hor⟩, hor.1, hor.2⟩
  have carryAll' : ∀ u, c'.IsCircleSide i j u → (c.circleGraph i j).Reachable
      (backMove U ω (tail (T.toSlab.stack V.toSlab).vertex u))
      (backMove U ω (head (T.toSlab.stack V.toSlab).vertex u)) := by
    rintro u ⟨hth, hor | hor⟩
    · exact circleGraph_swap c ▸ E.carry' h hW hV (i := j) (j := i)
        ⟨u, ⟨hth, Or.inr hor⟩, hor.1, hor.2⟩
    · exact E.carry' h hW hV (i := i) (j := j) ⟨u, ⟨hth, Or.inr hor⟩, hor.1, hor.2⟩
  have fixP : ∀ v : (ℝ × ℝ) × ℝ, (v.2 ≤ 0 ∨ 1 ≤ v.2) → passMove U ω' v = v := fun v hv =>
    if_pos hv
  have fixB : ∀ v : (ℝ × ℝ) × ℝ, (v.2 ≤ 0 ∨ 1 ≤ v.2) → backMove U ω v = v := fun v hv =>
    if_pos hv
  refine ⟨fixP, fixB, carryAll, carryAll', fun v hv => ?_, fun v hv => ?_, fun v hv => ?_,
    fun v hv => ?_⟩
  · rcases (positiveAt_stack_iff _ _ c).1 hv with ⟨⟨p, z⟩, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · obtain ⟨-, hin, hout⟩ := E.move_lower h hW hV hw
      by_cases hU : p ∈ U
      · exact (reachable_map c' c carryAll' (hin hU)).trans
          ((E.back_upper h hW hV (positiveAt_of_twin C hW hV rfl rfl E.twin hw hU)).2.1 hU)
      · have k := reachable_map c' c carryAll' (hout hU)
        rw [fixB (p, 0) (Or.inl le_rfl)] at k
        exact k.trans ((E.upright h hW hV).1 hw hU).2.2.1.symm
    · obtain ⟨-, r, e⟩ := E.move_upper h hw
      rw [fixB _ (Or.inr e.ge)]
      exact r.symm
  · rcases (positiveAt_stack_iff _ _ c').1 hv with ⟨w, hw, rfl⟩ | ⟨⟨p, z⟩, hw, rfl⟩
    · obtain ⟨-, r, e⟩ := E.back_lower h hw
      rw [fixP _ (Or.inl e.le)]
      exact r.symm
    · obtain ⟨-, hin, hout⟩ := E.back_upper h hW hV hw
      by_cases hU : p ∈ U
      · exact (reachable_map c c' carryAll (hin hU)).trans ((E.move_lower h hW hV
          (positiveAt_of_twin C.symm hV hW rfl rfl E.twin.symm hw hU)).2.1 hU)
      · have k := reachable_map c c' carryAll (hout hU)
        rw [fixP (p, 1) (Or.inr le_rfl)] at k
        exact k.trans ((E.upright h hW hV).2 hw hU).2.2.2.symm
  · rcases (positiveAt_stack_iff _ _ c).1 hv with ⟨⟨p, z⟩, hw, rfl⟩ | ⟨w, hw, rfl⟩
    exacts [(E.move_lower h hW hV hw).1, (E.move_upper h hw).1]
  · rcases (positiveAt_stack_iff _ _ c').1 hv with ⟨w, hw, rfl⟩ | ⟨⟨p, z⟩, hw, rfl⟩
    exacts [(E.back_lower h hw).1, (E.back_upper h hW hV hw).1]

end FloerLinks.OuterPassing

end
