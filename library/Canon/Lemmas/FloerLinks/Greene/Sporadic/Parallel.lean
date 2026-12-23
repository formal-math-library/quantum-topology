/-
A loop around a twisted parallel of the line, with its words.
-/
import Canon.Lemmas.FloerLinks.Greene.Sporadic.BraidLoop
import Canon.Lemmas.FloerLinks.Greene.Sporadic.LineCrossing
import Canon.Lemmas.FloerLinks.Greene.Sporadic.OffLoops
import Canon.Lemmas.FloerLinks.Greene.Sporadic.TwistClass

/-!
# The twisted parallel as a loop

A point of the chart is joined to a translate of the line after two turns; from there the
translate is followed to the point opposite its crossing, and the twisted translate once round.
On any picture of the surface this loop reads, up to the word of the connection, as the line
followed by the powers of the braid moved to the crossing.

## Main results

* `FloerLinks.Greene.Sporadic.Model.IsLine.exists_parallelLoop`: the loop and its words.
-/

open Set Manifold3 Manifold3.TunnelOne Surface Surface.PointPush
open scoped Real

noncomputable section

namespace FloerLinks.Greene.Sporadic

open SolidTorusBraid
open Knot.SphereTunnel (S3)

namespace Model

variable (M : Model)

/-- The braid on the surface, by its turns. -/
def braidCurve : C(ℝ, ↥(frontier sideOne)) :=
  ⟨fun T => ⟨M.braid 0 (2 * π * T / M.turns), braidKnot_mem_frontier M.turns_pos M.period_pos _⟩,
    ((M.braid.contMDiff 0).continuous.comp (by fun_prop)).subtype_mk _⟩

/-- The braid on the surface is the middle line of the lane. -/
theorem braidCurve_eq (T : ℝ) :
    (M.braidCurve T : S3) = lanePoint M.turns M.lift M.period (T, 0) :=
  (lanePoint_zero M.turns_pos M.period_pos T).symm

/-- Within its turns the braid on the surface is that of the chart. -/
theorem readingOn_braidCurve (g : C(↥(frontier sideOne), ↥twicePuncturedPlane)) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ M.turns) :
    readingOn (g.comp M.braidCurve) s t =
      readingOn ((g.comp chartSurface).comp M.braidTrack) s t :=
  readingOn_congr _ _ _ _ _ _ fun u => congrArg g (Subtype.ext (M.chartMap_braidTrack
    ⟨hs.trans (combination_mem hst u).1, (combination_mem hst u).2.trans ht⟩).symm)

variable {M} {lam : ℝ}

/-- A translate of the line on the surface, as its knot. -/
def IsLine.lineCurve (h : M.IsLine) (hlam : |lam| ≤ M.slant) : C(ℝ, ↥(frontier sideOne)) :=
  chartSurface.comp ((h.linePoint hlam).comp ⟨M.lineTurns, by unfold lineTurns; fun_prop⟩)

/-- The curve of a translate runs along its knot. -/
theorem IsLine.lineCurve_eq (h : M.IsLine) (hlam : |lam| ≤ M.slant) (t : ℝ) :
    (h.lineCurve hlam t : S3) = h.lineKnot hlam 0 t :=
  (h.lineKnot_apply hlam t).symm

/-- A piece of the translate reads as the piece over its turns in the chart. -/
theorem IsLine.readingOn_lineCurve (h : M.IsLine) (hlam : |lam| ≤ M.slant)
    (g : C(↥(frontier sideOne), ↥twicePuncturedPlane)) (s t : ℝ) :
    readingOn (g.comp (h.lineCurve hlam)) s t =
      readingOn ((g.comp chartSurface).comp (h.linePoint hlam)) (M.lineTurns s) (M.lineTurns t) :=
  readingOn_congr _ _ _ _ _ _ fun u => by
    show g (chartSurface (h.linePoint hlam (M.lineTurns _))) =
      g (chartSurface (h.linePoint hlam _))
    congr 3
    simp only [lineTurns]
    ring

/-- The translate meets the braid after `2 + lam / slant` turns. -/
theorem IsLine.lineTurns_crossing (h : M.IsLine) :
    M.lineTurns (2 * π * lam / (M.slant * M.line.length)) = 2 + lam / M.slant := by
  have := h.slant_spec.1.ne'
  have hL : (M.line.length : ℝ) ≠ 0 := by exact_mod_cast h.length_pos.ne'
  rw [lineTurns]
  field_simp

/-- **The loop of a twisted parallel.**  It runs from `P` along `seg`, along the translate to the
point opposite its crossing, once round the twisted translate, and back. -/
theorem IsLine.exists_parallelLoop (h : M.IsLine) (hlam : |lam| ≤ M.slant)
    (hlam' : |lam| ≤ M.slant / 4) (hneg : lam ≤ 0) {η : ℝ} {j : ℤ}
    (hthin : IsThin M.turns M.lift M.period (fun t => h.lineKnot hlam 0 t)
      (2 * π * lam / (M.slant * M.line.length)) (2 + lam / M.slant) (M.line.length / (2 * π))
      (M.slant * (M.line.length / (2 * π))) η)
    {P : ↥chartDomain} (seg : Path P (h.linePoint hlam 2)) :
    ∃ γ : Path (chartSurface P) (chartSurface P),
      (∀ u, (∃ v, (γ u : S3) = chartMap (seg v).1) ∨
        (∃ t ∈ Icc 0 (2 * π * lam / (M.slant * M.line.length) + π),
          (γ u : S3) = h.lineKnot hlam 0 t) ∨
        ∃ t, (γ u : S3) = twistCurve M.turns M.lift M.period (fun t => h.lineKnot hlam 0 t)
          (2 * π * lam / (M.slant * M.line.length)) (2 + lam / M.slant) (M.line.length / (2 * π))
          (M.slant * (M.line.length / (2 * π))) j η t) ∧
      ∀ g : C(↥(frontier sideOne), ↥twicePuncturedPlane),
        reading (γ.map g.continuous) =
          MulAut.conj (reading ((seg.map chartSurface.continuous).map g.continuous))
            (readingOn ((g.comp chartSurface).comp (h.linePoint hlam)) 2 (2 + M.line.length) *
              MulAut.conj
                (readingOn ((g.comp chartSurface).comp (h.linePoint hlam)) 2 (2 + lam / M.slant) *
                  readingOn ((g.comp chartSurface).comp M.braidTrack) (2 + lam / M.slant) 2)
                ((readingOn ((g.comp chartSurface).comp M.braidTrack) 2 M.turns *
                  readingOn ((g.comp chartSurface).comp M.braidTrack) 0 2) ^ j)) := by
  obtain ⟨hs0, -, -⟩ := h.slant_spec
  have hL : (0 : ℝ) < M.line.length := by exact_mod_cast h.length_pos
  have hw : (3 : ℝ) ≤ M.turns := by exact_mod_cast h.turns_gt
  have hπ := Real.pi_pos
  set t₁ := 2 * π * lam / (M.slant * M.line.length) with ht₁
  set T₁ := 2 + lam / M.slant with hT₁
  have hT : 1 ≤ T₁ ∧ T₁ ≤ 2 := by
    obtain ⟨l1, -⟩ := abs_le.1 hlam'
    constructor
    · rw [hT₁, ← sub_nonneg, show 2 + lam / M.slant - 1 = (lam + M.slant) / M.slant by
        field_simp; ring]
      exact div_nonneg (by linarith) hs0.le
    · have := div_nonpos_of_nonpos_of_nonneg hneg hs0.le
      linarith
  set c' := h.lineCurve hlam
  set zb := M.braidCurve
  let zk : C(ℝ, ↥(frontier sideOne)) :=
    ⟨fun t => ⟨twistCurve M.turns M.lift M.period (fun t => h.lineKnot hlam 0 t) t₁ T₁
      (M.line.length / (2 * π)) (M.slant * (M.line.length / (2 * π))) j η t,
      hthin.mem_frontier t⟩,
      (Topology.IsInducing.subtypeVal.continuous_iff.2
        hthin.contDiff_twistCurve.continuous).subtype_mk _⟩
  have hk0 : zk (t₁ + π) = c' (t₁ + π) := Subtype.ext (by
    rw [h.lineCurve_eq]
    refine hthin.twistCurve_eq ?_
    have e : phase t₁ (t₁ + π) = -π := (toIcoMod_eq_iff Real.two_pi_pos).2
      ⟨⟨le_rfl, by linarith⟩, 1, by rw [one_zsmul]; ring⟩
    rw [e, abs_neg, abs_of_pos hπ]
    linarith [hthin.small])
  have hk1 : zk (t₁ + π + 2 * π) = zk (t₁ + π) := Subtype.ext (hthin.twistCurve_periodic _)
  have hc0 : chartSurface (h.linePoint hlam 2) = c' 0 := by
    show _ = chartSurface (h.linePoint hlam (M.lineTurns 0))
    rw [show M.lineTurns 0 = 2 by simp [lineTurns]]
  let p : Path (chartSurface P) (c' (t₁ + π)) :=
    (seg.map chartSurface.continuous).trans ((pathOn c' 0 (t₁ + π)).cast hc0 rfl)
  let K : Path (c' (t₁ + π)) (c' (t₁ + π)) :=
    (pathOn zk (t₁ + π) (t₁ + π + 2 * π)).cast hk0.symm (hk0.symm.trans hk1.symm)
  refine ⟨(p.trans K).trans p.symm, ?_, fun g => ?_⟩
  · have ht : 0 ≤ t₁ + π := by
      obtain ⟨l1, -⟩ := abs_le.1 hlam'
      have e : t₁ + π = π / (M.slant * M.line.length) * (2 * lam + M.slant * M.line.length) := by
        rw [ht₁]; field_simp
      have h1 : (1 : ℝ) ≤ M.line.length := by exact_mod_cast h.length_pos
      rw [e]
      exact mul_nonneg (by positivity) (by nlinarith)
    have hp : ∀ u, (∃ v, (p u : S3) = chartMap (seg v).1) ∨
        ∃ t ∈ Icc 0 (t₁ + π), (p u : S3) = h.lineKnot hlam 0 t := by
      intro u
      simp only [p, Path.trans_apply]
      split_ifs
      · exact Or.inl ⟨_, rfl⟩
      · rename_i hv
        refine Or.inr ⟨_, combination_mem ht ⟨2 * (u : ℝ) - 1, by linarith [not_le.1 hv],
          by linarith [u.2.2]⟩, ?_⟩
        rw [Path.cast_coe, pathOn_apply, h.lineCurve_eq]
    intro u
    have hps : ∀ u, (∃ v, (p.symm u : S3) = chartMap (seg v).1) ∨
        ∃ t ∈ Icc 0 (t₁ + π), (p.symm u : S3) = h.lineKnot hlam 0 t := fun u => hp _
    rw [Path.trans_apply]
    split_ifs
    · rw [Path.trans_apply]
      split_ifs
      · exact (hp _).imp_right Or.inl
      · exact Or.inr (Or.inr ⟨_, congrArg Subtype.val (pathOn_apply zk _ _ _)⟩)
    · exact (hps _).imp_right Or.inl
  have pc : Function.Periodic (g.comp c') (2 * π) := fun t => congrArg g (Subtype.ext (by
    rw [h.lineCurve_eq, h.lineCurve_eq]; exact (h.lineKnot hlam).periodic 0 t))
  have pb : Function.Periodic (g.comp zb) M.turns := fun T => congrArg g (Subtype.ext (by
    rw [M.braidCurve_eq, M.braidCurve_eq]; exact lanePoint_add_period M.turns_pos (T, 0)))
  have mc : ∀ {x y x' y' : ↥(frontier sideOne)} (γ : Path x y) (hx : x' = x) (hy : y' = y),
      (γ.cast hx hy).map g.continuous = (γ.map g.continuous).cast (congrArg g hx) (congrArg g hy) :=
    fun _ _ _ => rfl
  have er : ∀ (z : C(ℝ, ↥twicePuncturedPlane)) (s t : ℝ),
      reading (pathOn z s t) = readingOn z s t := fun _ _ _ => rfl
  simp only [p, K, Path.map_trans, reading_trans, ← Path.map_symm, reading_symm, mc, reading_cast,
    map_pathOn, er]
  rw [hthin.readingOn_twistCurve g zk c' zb (fun _ => rfl) (h.lineCurve_eq hlam) M.braidCurve_eq]
  -- once round from the crossing
  have hround : readingOn (g.comp c') t₁ (t₁ + π) * readingOn (g.comp c') (t₁ - π) t₁ =
      (readingOn (g.comp c') 0 t₁)⁻¹ * readingOn (g.comp c') 0 (2 * π) *
        readingOn (g.comp c') 0 t₁ := by
    have h1 := readingOn_shift pc (t₁ - π) t₁ 1
    rw [Int.cast_one, one_mul, show t₁ - π + 2 * π = t₁ + π by ring] at h1
    have h2 := readingOn_period pc 0 t₁
    rw [zero_add] at h2
    rw [← h1, readingOn_trans, h2]
    group
  have hb : readingOn (g.comp zb) T₁ (T₁ + M.turns) =
      MulAut.conj (readingOn ((g.comp chartSurface).comp M.braidTrack) T₁ 2)
        (readingOn ((g.comp chartSurface).comp M.braidTrack) 2 M.turns *
          readingOn ((g.comp chartSurface).comp M.braidTrack) 0 2) := by
    have h1 := readingOn_shift pb 0 2 1
    rw [Int.cast_one, one_mul, zero_add] at h1
    rw [readingOn_period pb T₁ 2, ← readingOn_trans (g.comp zb) 2 M.turns (2 + M.turns), h1,
      M.readingOn_braidCurve g (by linarith) hT.2 (by linarith),
      M.readingOn_braidCurve g (by linarith) (by linarith) le_rfl,
      M.readingOn_braidCurve g le_rfl (by linarith) (by linarith), MulAut.conj_apply]
  have e0 : M.lineTurns 0 = 2 := by simp [lineTurns]
  have e1 : M.lineTurns (2 * π) = 2 + M.line.length := by
    rw [lineTurns]; field_simp
  have hE := h.readingOn_lineCurve hlam g 0 t₁
  have hF := h.readingOn_lineCurve hlam g 0 (2 * π)
  rw [e0, h.lineTurns_crossing] at hE
  rw [e0, e1] at hF
  rw [← hE, ← hF]
  set A := readingOn (g.comp c') (t₁ - π) t₁
  set C := readingOn (g.comp c') t₁ (t₁ + π)
  set E := readingOn (g.comp c') 0 t₁ with hEdef
  rw [← readingOn_trans (g.comp c') 0 t₁ (t₁ + π), ← hEdef, hb, ← map_zpow]
  have hA : A = C⁻¹ * (E⁻¹ * readingOn (g.comp c') 0 (2 * π) * E) := by
    rw [← hround]; group
  rw [hA]
  simp only [MulAut.conj_apply, C, c']
  group

end Model

end FloerLinks.Greene.Sporadic

end
