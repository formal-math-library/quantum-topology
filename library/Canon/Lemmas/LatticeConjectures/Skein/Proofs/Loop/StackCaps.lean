/-
The layer of the caps and legs at a vertex at the end of the move of a loop.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Loop.CurvesDiagram
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.MoveIndependent
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.StackArches
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.StackStrands
import Canon.Lemmas.RibbonGraph.StructureDiagrams

/-!
# The layer of caps and legs at a vertex

Above the crossing, the part of the moved loop and of a state in the box of a vertex is drawn in
the upper half of the cube as a planar diagram: a cap round each corner, from the slot of the
exit to that of the next entry, with one nondegenerate maximum, and a vertical over each leg and
over each slot on a leg.

## Main definitions

* `LatticeConjectures.Skein.StackProfile.topPoint`: a point of the rows above the crossing.

## Main results

* `LatticeConjectures.Skein.ThickGraph.iSup_topStrands_eq`: the figure of the strands in space.
* `LatticeConjectures.Skein.ThickGraph.exists_stackCaps`: the diagram, with its figure.
-/

open CombinatorialMapB CategoryTheory MonoidalCategory Set RibbonGraphB Real Filter Function
open LatticeConjectures.Modular (isExit)
open scoped ContDiff Topology

noncomputable section

namespace LatticeConjectures.Skein

universe u w v'

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  {P : Type*} {L : PlaquetteCurves Γ P} {p : P} {v : V}

/-- A point of the rows above the crossing, as a point of a boundary in the middle plane. -/
def StackProfile.topPoint {C : Type w} (K : StackProfile) (G : ThickGraph Γ) (X : C) (dir : Bool)
    (up : E → Bool) (col : E → C) (i : StackLabel L p v) :
    (ℝ × ℝ) × (ℝ × ℝ) × C × Bool :=
  ((1 / 2, K.rowAt (G.topPosition i)), (1, 0), (G.stackPoint X dir up col i).1,
    (G.stackPoint X dir up col i).2)

/-- A point of the rows that is not on a corner starts a strand. -/
theorem start_of_not_corner {i : StackLabel L p v} (hi : i.corner = false) :
    ∀ q, i = Sum.inl q → q.1.2.1 = true → isExit L q.1 = true := by
  rintro q rfl hq
  exact absurd hq (by simpa [StackLabel.corner] using hi)

/-- A point of the rows starts a strand or is the other side of a corner from one that does. -/
theorem start_or_cornerSide (i : StackLabel L p v) :
    (∀ q, i = Sum.inl q → q.1.2.1 = true → isExit L q.1 = true) ∨
      ∃ q q' : LoopEnd L p v, i = Sum.inl q ∧ q'.1.2.1 = true ∧ isExit L q'.1 = true ∧
        q.1 = joinPoint q'.1 := by
  by_cases hi : ∀ q, i = Sum.inl q → q.1.2.1 = true → isExit L q.1 = true
  · exact Or.inl hi
  · simp only [not_forall] at hi
    obtain ⟨q, rfl, hq, hx⟩ := hi
    obtain ⟨q', hq', hc', hqx⟩ := exists_cornerSide q hq
    exact Or.inr ⟨q, q', rfl, hc', by simpa [hx] using hqx,
      by rw [hq']; exact (L.isCurveFamily.involutive_join q.1).symm⟩

/-- The velocity of a curve of the middle plane. -/
theorem deriv_planeCurve {r t : ℝ → ℝ} (hr : Differentiable ℝ r) (ht : Differentiable ℝ t)
    (s : ℝ) : deriv (fun s => (((1 / 2 : ℝ), r s, t s) : ℝ × ℝ × ℝ)) s =
      (0, deriv r s, deriv t s) :=
  ((hasDerivAt_const s _).prodMk ((hr s).hasDerivAt.prodMk (ht s).hasDerivAt)).deriv

namespace ThickGraph

variable {G : ThickGraph Γ} {C : Type w} [Category.{v'} C]

open Classical in
/-- **The figure of the strands above the crossing in space** is that of the moved loop and of
the legs of a state from the height `61 / 64` to the top. -/
theorem iSup_topStrands_eq (K : StackProfile) (hK : 17 / 16 < K.upright 1) {u : ℝ → ℝ}
    (hu : ContDiff ℝ ∞ u) (hu' : ∀ s, 0 < deriv u s)
    (hum : ∀ s, u s ∈ Ioo (crossTime (15 / 16)) (41 / 10 - crossTime (15 / 16)))
    (hu0 : u 0 = crossTime (61 / 64)) (hu1 : u 1 = 41 / 10 - crossTime (61 / 64))
    (X : C) (dir : Bool) (up : E → Bool) (col : E → C) (r t : StackLabel L p v → ℝ → ℝ)
    (hvert : ∀ i : StackLabel L p v, i.corner = false →
      r i = (fun _ => K.rowAt (G.topPosition i)) ∧ t i = id)
    (hroll : ∀ q : LoopEnd L p v, q.1.2.1 = true → isExit L q.1 = true → ∀ s,
      (K.across (r (Sum.inl q) s), K.upright ((1 + t (Sum.inl q) s) / 2), (0 : ℝ)) =
        G.rollMove L 1 q.1 (u s)) :
    (⨆ i : {i : StackLabel L p v //
        ∀ q, i = Sum.inl q → q.1.2.1 = true → isExit L q.1 = true},
      curveFigureOn (Icc 0 1) (K.topCurve G v (r i.1) (t i.1)) (K.topFraming G v (r i.1) (t i.1))
        (outward (G.stackPoint X dir up col i.1).2) (G.stackPoint X dir up col i.1).1) =
        (⨆ k : ChordAt L p v,
          (if (L.chord (loopPoint L p (k.1 : ℤ))).2.1 then
            G.loopArc L p X dir (Icc (chordMidTime (k.1 : ℤ) + crossTime (61 / 64))
              (chordMidTime ((k.1 : ℤ) + 1) - crossTime (61 / 64)))
          else G.loopArc L p X dir (Icc (chordMidTime (k.1 : ℤ) + crossTime (61 / 64))
              (chordMidTime (k.1 : ℤ) + crossTime (K.upright 1)))) ⊔
          (if (loopPoint L p (k.1 : ℤ)).2.1 then ⊥ else G.loopArc L p X dir
            (Icc (chordMidTime (k.1 : ℤ) - crossTime (K.upright 1))
              (chordMidTime (k.1 : ℤ) - crossTime (61 / 64))))) ⊔
        ⨆ d : {d : D // Γ.vert d = v}, curveFigureOn (Icc (61 / 64) (K.upright 1))
          (fun y => G.vertexMap v (legPosition Γ G.base d.1, y, 0))
          (fun y => fderiv ℝ (G.vertexMap v) (legPosition Γ G.base d.1, y, 0) (0, 0, 1))
          (outward (G.legEnd up col d.1).2) (G.legEnd up col d.1).1 := by
  set F : StackLabel L p v → Figure C := fun i =>
    curveFigureOn (Icc 0 1) (K.topCurve G v (r i) (t i)) (K.topFraming G v (r i) (t i))
      (outward (G.stackPoint X dir up col i).2) (G.stackPoint X dir up col i).1 with hF
  set R₁ : ChordAt L p v → Figure C := fun k =>
    if (L.chord (loopPoint L p (k.1 : ℤ))).2.1 then
      G.loopArc L p X dir (Icc (chordMidTime (k.1 : ℤ) + crossTime (61 / 64))
        (chordMidTime ((k.1 : ℤ) + 1) - crossTime (61 / 64)))
    else G.loopArc L p X dir (Icc (chordMidTime (k.1 : ℤ) + crossTime (61 / 64))
        (chordMidTime (k.1 : ℤ) + crossTime (K.upright 1)))
  set R₂ : ChordAt L p v → Figure C := fun k =>
    if (loopPoint L p (k.1 : ℤ)).2.1 then ⊥ else G.loopArc L p X dir
      (Icc (chordMidTime (k.1 : ℤ) - crossTime (K.upright 1))
        (chordMidTime (k.1 : ℤ) - crossTime (61 / 64)))
  set R₃ : {d : D // Γ.vert d = v} → Figure C := fun d =>
    curveFigureOn (Icc (61 / 64) (K.upright 1))
      (fun y => G.vertexMap v (legPosition Γ G.base d.1, y, 0))
      (fun y => fderiv ℝ (G.vertexMap v) (legPosition Γ G.base d.1, y, 0) (0, 0, 1))
      (outward (G.legEnd up col d.1).2) (G.legEnd up col d.1).1
  have hexit : ∀ (q : LoopEnd L p v) (k : ChordAt L p v),
      q.1 = L.chord (loopPoint L p (k.1 : ℤ)) → F (Sum.inl q) = R₁ k := by
    intro q k hk
    have hx : isExit L q.1 = true := hk ▸ isExit_chord_loopPoint p _
    have hpt : G.stackPoint X dir up col (Sum.inl q : StackLabel L p v) = (X, dir) := by
      simp [stackPoint, hx]
    simp only [hF, R₁, hpt]
    rcases Bool.eq_false_or_eq_true q.1.2.1 with hq | hq
    · rw [if_pos (hk ▸ hq), loopArc_corner_eq K hu hu' hum hu0 hu1 hk hq (hroll q hq hx)]
    · rw [if_neg (show ¬(L.chord (loopPoint L p (k.1 : ℤ))).2.1 = true by rw [← hk, hq]; simp),
        loopArc_exit_eq K hK hk hq, (hvert (Sum.inl q) hq).1,
        (hvert (Sum.inl q) hq).2]
      rfl
  have hentry : ∀ (q : LoopEnd L p v) (k : ChordAt L p v),
      q.1 = loopPoint L p (k.1 : ℤ) → q.1.2.1 = false → F (Sum.inl q) = R₂ k := by
    intro q k hk hq
    have hx : isExit L q.1 = false := hk ▸ isExit_loopPoint p _
    have hpt : G.stackPoint X dir up col (Sum.inl q : StackLabel L p v) = (X, !dir) := by
      simp [stackPoint, hx]
    simp only [hF, R₂, hpt]
    rw [if_neg (show ¬(loopPoint L p (k.1 : ℤ)).2.1 = true by rw [← hk, hq]; simp),
      loopArc_entry_eq K hK hk hq, (hvert (Sum.inl q) hq).1,
        (hvert (Sum.inl q) hq).2]
    rfl
  have hleg : ∀ d : {d : D // Γ.vert d = v}, F (Sum.inr d) = R₃ d := by
    intro d
    simp only [hF, R₃, (hvert (Sum.inr d) rfl).1, (hvert (Sum.inr d) rfl).2]
    refine (K.curveFigureOn_eq_vertical G v (K.mem_range_across (Ioo_subset_Icc_self
      (topPosition_mem_box (Sum.inr d : StackLabel L p v)))) (f := id) (image_id _)
      (fun θ _ => Eventually.of_forall fun u => rfl) (fun θ _ => rfl)
      (fun θ _ => ⟨1, ?_, hasDerivAt_id θ⟩) _).symm
    simp only [stackPoint, Sum.elim_inr]
    cases (G.legEnd up col d.1).2 <;> simp [outward]
  refine le_antisymm (iSup_le fun i => ?_)
    (sup_le (iSup_le fun k => sup_le ?_ ?_) (iSup_le fun d => ?_))
  · obtain ⟨q | d, hi⟩ := i
    · rcases Bool.eq_false_or_eq_true (isExit L q.1) with hx | hx
      · obtain ⟨k, hk⟩ := exists_chordAt_of_isExit q hx
        exact (hexit q k hk).le.trans (le_sup_of_le_left (le_iSup_of_le k le_sup_left))
      · obtain ⟨k, hk⟩ := exists_chordAt_of_not_isExit q hx
        have hq : q.1.2.1 = false := by
          by_contra hc
          simp only [Bool.not_eq_false] at hc
          simpa [hx] using hi q rfl hc
        exact (hentry q k hk hq).le.trans (le_sup_of_le_left (le_iSup_of_le k le_sup_right))
    · exact (hleg d).le.trans (le_sup_of_le_right (le_iSup_of_le d le_rfl))
  · let q : LoopEnd L p v := ⟨L.chord (loopPoint L p (k.1 : ℤ)),
      LatticeConjectures.Modular.eq_pointCurve (Or.inr (by
        rw [L.chord_chord]; exact entersAt_loopPoint p _)),
      (L.chord_vert _).trans k.2⟩
    refine le_iSup_of_le ⟨Sum.inl q, fun q' hq' _ => ?_⟩ (hexit q k rfl).ge
    obtain rfl := Sum.inl.inj hq'
    exact isExit_chord_loopPoint p _
  · rcases Bool.eq_false_or_eq_true (loopPoint L p (k.1 : ℤ)).2.1 with hq | hq
    · simp only [hq, if_true]
      exact bot_le
    · let q : LoopEnd L p v := ⟨loopPoint L p (k.1 : ℤ),
        LatticeConjectures.Modular.eq_pointCurve (Or.inl (entersAt_loopPoint p _)), k.2⟩
      refine le_iSup_of_le ⟨Sum.inl q, fun q' hq' hc => ?_⟩ (hentry q k rfl hq).ge
      obtain rfl := Sum.inl.inj hq'
      simp [q, hq] at hc
  · exact le_iSup_of_le ⟨Sum.inr d, fun q hq => nomatch hq⟩ (hleg d).ge

variable [MonoidalCategory C] [RightRigidCategory C]

omit [MonoidalCategory C] [RightRigidCategory C] [Category.{v'} C] in
/-- The time along the loop of a cap. -/
theorem exists_capTime : ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ (∀ s, 0 < deriv u s) ∧
    (∀ s, u s ∈ Ioo (crossTime (15 / 16)) (41 / 10 - crossTime (15 / 16))) ∧
    u 0 = crossTime (61 / 64) ∧ u 1 = 41 / 10 - crossTime (61 / 64) := by
  obtain ⟨-, hw1, hw1'⟩ := crossTime_spec (Y := 61 / 64) (by norm_num)
  obtain ⟨-, ha, -⟩ := crossTime_spec (Y := 15 / 16) (by norm_num)
  have haw := (image_legHeight (Y := 15 / 16) (Y' := 61 / 64) (by norm_num) (by norm_num)
    (by norm_num)).1
  obtain ⟨u, hu, hu', hum, hul⟩ := exists_bounded_interpolation
    (lo := crossTime (15 / 16)) (hi := 41 / 10 - crossTime (15 / 16)) (by linarith)
    [(0, crossTime (61 / 64)), (1, 41 / 10 - crossTime (61 / 64))]
    (by simp; linarith) (by simp only [List.mem_cons, List.not_mem_nil, or_false, mem_Ioo,
      forall_eq_or_imp, forall_eq, sub_lt_sub_iff_left]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith)
  exact ⟨u, hu, hu', hum, hul (0, _) List.mem_cons_self, hul (1, _) (by simp)⟩

omit [MonoidalCategory C] [RightRigidCategory C] [Category.{v'} C] in
/-- A strand with both ends in the lower row joins the two sides of a corner. -/
theorem topStrand_joins (K : StackProfile) {i i₁ i₂ : StackLabel L p v} {r t : ℝ → ℝ}
    (h0 : r 0 = K.rowAt (G.topPosition i)) (hopen : i.corner = false → t 1 = 1)
    (hcap : ∀ q q' : LoopEnd L p v, i = Sum.inl q → q.1.2.1 = true → q'.1 = joinPoint q.1 →
      r 1 = K.rowAt (G.topPosition (Sum.inl q' : StackLabel L p v)))
    (hne : i₁ ≠ i₂) {b b' : Bool}
    (h₁ : r (level b) = K.rowAt (G.topPosition i₁) ∧ t (level b) = 0)
    (h₂ : r (level b') = K.rowAt (G.topPosition i₂) ∧ t (level b') = 0) :
    ∃ q q' : LoopEnd L p v, i₁ = Sum.inl q ∧ i₂ = Sum.inl q' ∧ q.1.2.1 = true ∧
      q'.1 = joinPoint q.1 := by
  have hinj : ∀ {k l : StackLabel L p v},
      K.rowAt (G.topPosition k) = K.rowAt (G.topPosition l) → k = l := fun {k l} h =>
    topPosition_injective (G := G) (by
      rw [← K.across_rowAt (K.mem_range_across (Ioo_subset_Icc_self (topPosition_mem_box k))),
        ← K.across_rowAt (K.mem_range_across (Ioo_subset_Icc_self (topPosition_mem_box l))), h])
  have hb : b ≠ b' := fun h => hne (hinj (by rw [← h₁.1, ← h₂.1, h]))
  have h : i.corner = true := by
    by_contra h
    have ht1 := hopen (by simpa using h)
    cases b with
    | true => simp [level, ht1] at h₁
    | false =>
      obtain rfl : b' = true := by revert hb; cases b' <;> simp
      simp [level, ht1] at h₂
  obtain ⟨q, hq, hc⟩ := StackLabel.exists_of_corner h
  obtain ⟨q', hq', hc', -⟩ := exists_cornerSide q hc
  have hr1 := hcap q q' hq hc hq'
  cases b <;> cases b' <;> simp only [ne_eq, not_true_eq_false] at hb <;>
    simp only [level, Bool.false_eq_true, if_false, if_true, h0, hr1] at h₁ h₂ <;>
    obtain rfl := hinj h₁.1 <;> obtain rfl := hinj h₂.1
  · exact ⟨q, q', hq, rfl, hc, hq'⟩
  · exact ⟨q', q, rfl, hq, hc', by rw [hq']; exact (L.isCurveFamily.involutive_join _).symm⟩

omit [Category.{v'} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The two ends of a strand above the crossing are free, on a point of one of the rows. -/
theorem topStrand_free (K : StackProfile) {X : C} {dir : Bool} {up : E → Bool} {col : E → C}
    {A Z : Boundary C}
    (hA : A.pts = range fun i : StackLabel L p v => K.topPoint G X dir up col i)
    (hZ : Z.pts = (fun i : StackLabel L p v => K.topPoint G X dir up col i) ''
      {i | i.corner = false})
    {i : StackLabel L p v} (hi : ∀ q, i = Sum.inl q → q.1.2.1 = true → isExit L q.1 = true)
    {r t : ℝ → ℝ} (hev : ∀ b, ∀ᶠ s in 𝓝 (level b), r s = r (level b))
    (hbot : r 0 = K.rowAt (G.topPosition i) ∧ t 0 = 0)
    (htop : ∀ q : LoopEnd L p v, i = Sum.inl q → q.1.2.1 = true →
      ∀ q' : LoopEnd L p v, q'.1 = joinPoint q.1 →
        r 1 = K.rowAt (G.topPosition (Sum.inl q' : StackLabel L p v)) ∧ t 1 = 0)
    (hopenEnd : i.corner = false → r 1 = K.rowAt (G.topPosition i) ∧ t 1 = 1) (b : Bool) :
    ∃ top, ∃ z : ℝ × ℝ, (((1 / 2 : ℝ), r (level b), t (level b)) : ℝ × ℝ × ℝ) =
        (z.1, z.2, level top) ∧
      (∀ᶠ s in 𝓝[Icc 0 1] (level b), (1 / 2 : ℝ) = z.1 ∧ r s = z.2) ∧
      (z, ((1 : ℝ), (0 : ℝ)), (G.stackPoint X dir up col i).1,
        ((b == (G.stackPoint X dir up col i).2) == top)) ∈ (if top then Z else A).pts := by
  have hev' : ∀ x, r (level b) = x →
      ∀ᶠ s in 𝓝[Icc 0 1] level b, r s = x := fun x hx =>
    nhdsWithin_le_nhds (hx ▸ hev b)
  cases b
  · refine ⟨false, (1 / 2, K.rowAt (G.topPosition i)), ?_, ?_, ?_⟩
    · simp [level, hbot.1, hbot.2]
    · exact (hev' _ (by simp [level, hbot.1])).mono fun s hs => ⟨rfl, hs⟩
    · simp only [Bool.false_eq_true, if_false, hA]
      exact ⟨i, by simp [StackProfile.topPoint]⟩
  by_cases h : i.corner = true
  · obtain ⟨q, hq, hc⟩ := StackLabel.exists_of_corner h
    obtain ⟨q', hq', -, hqx⟩ := exists_cornerSide q hc
    obtain ⟨hr1, ht1⟩ := htop q hq hc q' hq'
    refine ⟨false, (1 / 2, K.rowAt (G.topPosition (Sum.inl q' : StackLabel L p v))),
      ?_, ?_, ?_⟩
    · simp [level, hr1, ht1]
    · exact (hev' _ (by simpa [level] using hr1)).mono fun s hs => ⟨rfl, hs⟩
    · simp only [Bool.false_eq_true, if_false, hA]
      refine ⟨Sum.inl q', ?_⟩
      have hx : isExit L q.1 = true := hi q hq hc
      have hd : G.stackPoint X dir up col i = (X, dir) := by
        simp [hq, stackPoint, hx]
      simp only [StackProfile.topPoint, hd]
      simp [stackPoint, hqx, hx]
  · simp only [Bool.not_eq_true] at h
    obtain ⟨hr1, ht1⟩ := hopenEnd h
    refine ⟨true, (1 / 2, K.rowAt (G.topPosition i)), ?_, ?_, ?_⟩
    · simp [level, hr1, ht1]
    · exact (hev' _ (by simpa [level] using hr1)).mono fun s hs => ⟨rfl, hs⟩
    · simp only [if_true, hZ]
      exact ⟨i, h, by simp [StackProfile.topPoint]⟩

open Classical in
/-- **The layer of the caps and legs at a vertex.** Between the row `A` of all points above the
crossing and the row `Z` of those that are not on corners there is a diagram without coupons in
the middle plane with caps between the two sides of every corner and verticals, whose image in
the box of the vertex is the part of the moved loop and of the legs of a state from the height
`61 / 64` to the top. -/
theorem exists_stackCaps (K : StackProfile) (hK : 17 / 16 < K.upright 1) (X : C) (dir : Bool)
    (up : E → Bool) (col : E → C) (A Z : Boundary C)
    (hA : A.pts = range fun i : StackLabel L p v => K.topPoint G X dir up col i)
    (hZ : Z.pts = (fun i : StackLabel L p v => K.topPoint G X dir up col i) ''
      {i | i.corner = false}) :
    ∃ Λ : Diagram A Z, Λ.graph.coupons = 0 ∧ (∀ r, Λ.graph.annular r = false) ∧
      Λ.InCentrePlane ∧
      (∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (deriv (Λ.strand r) s).2.2 = 0 →
        iteratedDeriv 2 (fun s => (Λ.strand r s).2.2) s < 0) ∧
      (∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
        (deriv (Λ.strand r) s).2.2 = 0 → (deriv (Λ.strand r) s').2.2 = 0 → s = s') ∧
      (∀ i : StackLabel L p v, i.corner = false → ∃ r e e',
        Λ.strand r (level e) = ((1 / 2 : ℝ), K.rowAt (G.topPosition i), level false) ∧
        Λ.strand r (level e') = ((1 / 2 : ℝ), K.rowAt (G.topPosition i), level true)) ∧
      (∀ i j : StackLabel L p v, i ≠ j → ∀ r e e',
        Λ.strand r (level e) = ((1 / 2 : ℝ), K.rowAt (G.topPosition i), level false) →
        Λ.strand r (level e') = ((1 / 2 : ℝ), K.rowAt (G.topPosition j), level false) →
        ∃ q q' : LoopEnd L p v, i = Sum.inl q ∧ j = Sum.inl q' ∧ q.1.2.1 = true ∧
          q'.1 = joinPoint q.1) ∧
      (Λ.figure.map (squeeze true)).map (K.stackBox G v) =
        (⨆ k : ChordAt L p v,
          (if (L.chord (loopPoint L p (k.1 : ℤ))).2.1 then
            G.loopArc L p X dir (Icc (chordMidTime (k.1 : ℤ) + crossTime (61 / 64))
              (chordMidTime ((k.1 : ℤ) + 1) - crossTime (61 / 64)))
          else G.loopArc L p X dir (Icc (chordMidTime (k.1 : ℤ) + crossTime (61 / 64))
              (chordMidTime (k.1 : ℤ) + crossTime (K.upright 1)))) ⊔
          (if (loopPoint L p (k.1 : ℤ)).2.1 then ⊥ else G.loopArc L p X dir
            (Icc (chordMidTime (k.1 : ℤ) - crossTime (K.upright 1))
              (chordMidTime (k.1 : ℤ) - crossTime (61 / 64))))) ⊔
        ⨆ d : {d : D // Γ.vert d = v}, curveFigureOn (Icc (61 / 64) (K.upright 1))
          (fun y => G.vertexMap v (legPosition Γ G.base d.1, y, 0))
          (fun y => fderiv ℝ (G.vertexMap v) (legPosition Γ G.base d.1, y, 0) (0, 0, 1))
          (outward (G.legEnd up col d.1).2) (G.legEnd up col d.1).1 := by
  obtain ⟨u, hu, hu', hum, hu0, hu1⟩ := exists_capTime
  choose rr tt hr ht hrI hopen hindep hneg huniq hinj hev hbot hvert hcap using
    fun i : StackLabel L p v => exists_topStrand (G := G) K hK hu hu' hum hu0 hu1 i
  let ι := {i : StackLabel L p v // ∀ q, i = Sum.inl q → q.1.2.1 = true → isExit L q.1 = true}
  have hrowne : ∀ i j : ι, i ≠ j → ∀ s s', rr i.1 s ≠ rr j.1 s' := fun i j hne s s' he =>
    topStrand_ne (G := G) K i.2 j.2 (fun e => hne (Subtype.ext e))
      (fun h => congrFun (hvert i.1 h).1 s)
      (fun q hq hc => (hcap i.1 q hq hc (i.2 q hq hc)).2.1 s)
      (fun h => he.trans (congrFun (hvert j.1 h).1 s'))
      (fun q hq hc => he ▸ (hcap j.1 q hq hc (j.2 q hq hc)).2.1 s')
  have htop : ∀ i : ι, ∀ q : LoopEnd L p v, i.1 = Sum.inl q → q.1.2.1 = true →
      ∀ q' : LoopEnd L p v, q'.1 = joinPoint q.1 →
        rr i.1 1 = K.rowAt (G.topPosition (Sum.inl q' : StackLabel L p v)) ∧ tt i.1 1 = 0 := by
    intro i q hq hc q' hq'
    simp only [topPosition, Sum.elim_inl, hq']
    exact (hcap i.1 q hq hc (i.2 q hq hc)).1
  have hopenEnd : ∀ i : ι, i.1.corner = false →
      rr i.1 1 = K.rowAt (G.topPosition i.1) ∧ tt i.1 1 = 1 := fun i h => by
    rw [(hvert i.1 h).1, (hvert i.1 h).2]
    exact ⟨rfl, rfl⟩
  let e := (Fintype.equivFin ι).symm
  let M : CurvesData A Z (Fintype.card ι) :=
    { curve := fun n s => ((1 / 2 : ℝ), rr (e n).1 s, tt (e n).1 s)
      colour := fun n => (G.stackPoint X dir up col (e n).1).1
      dir := fun n => (G.stackPoint X dir up col (e n).1).2
      contDiff := fun n => contDiff_const.prodMk ((hr _).prodMk (ht _))
      independent := fun n s _ => by
        rw [deriv_planeCurve ((hr _).differentiable (by simp)) ((ht _).differentiable (by simp))]
        exact linearIndependent_of_fst_eq_zero rfl fun h =>
          hindep _ s (congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h)
            (congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) h)
      injective := fun i j s _ s' _ he => by
        simp only [Prod.mk.injEq, true_and] at he
        by_cases hij : e i = e j
        · obtain rfl := e.injective hij
          exact ⟨rfl, hinj _ s s' he.1 he.2⟩
        · exact absurd he.1 (hrowne _ _ hij s s')
      mem_openCube := fun n s hs => ⟨⟨by norm_num, hrI _ s⟩, hopen _ s hs⟩
      free_end := fun n b => topStrand_free K hA hZ (e n).2 (hev (e n).1) (hbot (e n).1)
        (fun q hq hc q' hq' => htop (e n) q hq hc q' hq') (hopenEnd (e n)) b
      covered := fun top a ha => by
        cases top
        · simp only [Bool.false_eq_true, if_false, hA] at ha
          obtain ⟨i, rfl⟩ := ha
          rcases start_or_cornerSide i with hi | ⟨q, q', rfl, hc', hx', hj⟩
          · refine ⟨e.symm ⟨i, hi⟩, false, ?_⟩
            simp [level, hbot, StackProfile.topPoint]
          · have hi' : ∀ q'', (Sum.inl q' : StackLabel L p v) = Sum.inl q'' →
                q''.1.2.1 = true → isExit L q''.1 = true := fun q'' he _ => Sum.inl.inj he ▸ hx'
            obtain ⟨hr1, ht1⟩ := htop ⟨_, hi'⟩ q' rfl hc' q hj
            refine ⟨e.symm ⟨_, hi'⟩, true, ?_⟩
            simp [level, hr1, ht1, StackProfile.topPoint]
        · simp only [if_true, hZ] at ha
          obtain ⟨i, hi, rfl⟩ := ha
          have hi' := start_of_not_corner hi
          obtain ⟨hr1, ht1⟩ := hopenEnd ⟨i, hi'⟩ hi
          refine ⟨e.symm ⟨i, hi'⟩, true, ?_⟩
          simp [level, hr1, ht1, StackProfile.topPoint] }
  have hdz : ∀ n s, (deriv (M.diagram.strand n) s).2.2 = deriv (tt (e n).1) s := fun n s =>
    congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) (deriv_planeCurve ((hr _).differentiable (by simp))
      ((ht _).differentiable (by simp)) s)
  refine ⟨M.diagram, M.coupons_diagram, M.annular_diagram,
    M.inCentrePlane_diagram fun n s _ => rfl, fun n s _ hd => hneg (e n).1 s (by rwa [← hdz]),
    fun n s _ s' _ hd hd' => huniq (e n).1 s s' (by rwa [← hdz]) (by rwa [← hdz]),
    fun i hi => ?_, fun i j hij n b b' hi hj => ?_, ?_⟩
  · have hi' := start_of_not_corner hi
    obtain ⟨hr1, ht1⟩ := hopenEnd ⟨i, hi'⟩ hi
    refine ⟨e.symm ⟨i, hi'⟩, false, true, ?_, ?_⟩ <;>
      simp [CurvesData.diagram, M, level, hbot, hr1, ht1]
  · simp only [CurvesData.diagram, M, Prod.mk.injEq, true_and] at hi hj
    exact topStrand_joins K (hbot (e n).1).1 (fun h => (hopenEnd (e n) h).2)
      (fun q q' hq hc hq' => (htop (e n) q hq hc q' hq').1) hij hi hj
  -- the figure
  · rw [M.figure_diagram, Figure.map_iSup, Figure.map_iSup,
      iSup_congr fun n => K.map_curveFigure_top G v ((hr (e n).1).differentiable (by simp))
        ((ht (e n).1).differentiable (by simp)) _ _,
      e.iSup_comp (g := fun i : ι => curveFigureOn (Icc 0 1) (K.topCurve G v (rr i.1) (tt i.1))
        (K.topFraming G v (rr i.1) (tt i.1)) (outward (G.stackPoint X dir up col i.1).2)
        (G.stackPoint X dir up col i.1).1),
      iSup_topStrands_eq K hK hu hu' hum hu0 hu1 X dir up col rr tt hvert
        fun q hq hx => (hcap _ q rfl hq hx).2.2]

end ThickGraph

end LatticeConjectures.Skein
