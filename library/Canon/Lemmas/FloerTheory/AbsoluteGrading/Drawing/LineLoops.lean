/-
All loops in the plane with holes on a line, and their turns round the centres.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Drawing.LineLassos
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.CycleClass
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Winding.ArcFormula
import Mathlib.Topology.Subpath

/-!
# Generation by spans and turns round a centre

A loop in the plane with holes on a line whose small round neighbourhoods lie in that plane is cut
into short pieces; each is straight up to homotopy, so it stays in one closed half plane or goes
from one to the other through a point of the line.  So the loop is a product of spans from one
point of the line.  The turns of a loop round a real point in a hole give a homomorphism to the
integers, which on a span is read off from the sides of the two points.

## Main results

* `FloerTheory.AbsoluteGrading.LinePlane.mem_closure_span`: spans from one point generate.
* `FloerTheory.AbsoluteGrading.LinePlane.exists_turnsHom_span`: the turns and their value on spans.
-/

noncomputable section

open Set Complex FundamentalGroup
open FloerAnalysis.Increment (increment increment_mul increment_eq increment_congr)
open scoped unitInterval Real
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk)

namespace FloerTheory.AbsoluteGrading.LinePlane

variable {ι : Type*} {P : ι → ℂ} {r : ι → ℝ}

/-- Paths in one convex part of the holed plane have one class. -/
theorem mk_eq_of_convex {C : Set ℂ} (hC : Convex ℝ C) (hsub : C ⊆ holedPlane P r)
    {x y : ↥(holedPlane P r)} (p q : Path x y) (hp : ∀ t, (p t : ℂ) ∈ C)
    (hq : ∀ t, (q t : ℂ) ∈ C) : mk p = mk q := by
  have hmem : ∀ s : I × I, (1 - (s.1 : ℝ)) • (p s.2 : ℂ) + (s.1 : ℝ) • (q s.2 : ℂ) ∈ C :=
    fun s => hC (hp _) (hq _) (sub_nonneg.2 s.1.2.2) s.1.2.1 (sub_add_cancel _ _)
  refine Path.Homotopic.Quotient.eq.2 ⟨
    { toFun := fun s => ⟨_, hsub (hmem s)⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun t => Subtype.ext (by simp)
      map_one_left := fun t => Subtype.ext (by simp)
      prop' := fun s t ht => Subtype.ext ?_ }⟩
  rcases ht with rfl | rfl <;>
    simp [← add_mul, p.source, q.source, p.target, q.target]

/-- The straight path in a convex part of the holed plane. -/
def straight {C : Set ℂ} (hC : Convex ℝ C) (hsub : C ⊆ holedPlane P r)
    (x y : ↥(holedPlane P r)) (hx : (x : ℂ) ∈ C) (hy : (y : ℂ) ∈ C) : Path x y where
  toFun t := ⟨Path.segment (x : ℂ) y t,
    hsub (hC.segment_subset hx hy (Path.range_segment (x : ℂ) y ▸ mem_range_self t))⟩
  continuous_toFun := (Path.segment (x : ℂ) (y : ℂ)).continuous.subtype_mk _
  source' := Subtype.ext (Path.segment _ _).source
  target' := Subtype.ext (Path.segment _ _).target

/-- It stays in the segment. -/
theorem straight_mem {C : Set ℂ} (hC : Convex ℝ C) (hsub : C ⊆ holedPlane P r)
    (x y : ↥(holedPlane P r)) (hx : (x : ℂ) ∈ C) (hy : (y : ℂ) ∈ C) (t : I) :
    (straight hC hsub x y hx hy t : ℂ) ∈ segment ℝ (x : ℂ) y :=
  Path.range_segment (x : ℂ) y ▸ mem_range_self t

variable [Finite ι] (hP : ∀ q, (P q).im = 0)

/-- An arc backwards is the arc of the ends exchanged. -/
theorem arc_symm {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (a b : halfPlane P r ε) :
    (arc hP hε a b).symm = arc hP hε b a := by
  have h : (arc hP hε a b).trans (arc hP hε b a) = Quotient.refl _ :=
    (arc_trans hP hε a b a).trans (arc_self hP hε a)
  calc (arc hP hε a b).symm
      = (arc hP hε a b).symm.trans ((arc hP hε a b).trans (arc hP hε b a)) := by
        rw [h, Path.Homotopic.Quotient.trans_refl]
    _ = arc hP hε b a := by
        rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
          Path.Homotopic.Quotient.refl_trans]

variable (o : halfPlane P r 1) (base : Axis P r)

/-- The subgroup of the spans from one point of the line. -/
def spans : Subgroup (FundamentalGroup ↥(holedPlane P r) (o : ↥(holedPlane P r))) :=
  Subgroup.closure (range fun u => span hP o base u)

/-- The way below the line from the base point of the plane. -/
def lowTail (x : halfPlane P r (-1)) : Quotient (o : ↥(holedPlane P r)) x.1 :=
  (descent hP o base).trans (arc hP (.inr rfl) (side (-1) base) x)

open Classical in
/-- The way from the base point to any point, above the line if possible. -/
def tail (x : ↥(holedPlane P r)) : Quotient (o : ↥(holedPlane P r)) x :=
  if h : 0 ≤ (x : ℂ).im then arc hP (.inl rfl) o ⟨x, by simpa [halfPlane] using h⟩
  else lowTail hP o base ⟨x, show (0 : ℝ) ≤ -1 * (x : ℂ).im by linarith [not_le.1 h]⟩

/-- A class closed up by the two ways is a product of spans. -/
def IsSpanned {x y : ↥(holedPlane P r)} (q : Quotient x y) : Prop :=
  fromPath ((tail hP o base x).trans (q.trans (tail hP o base y).symm)) ∈ spans hP o base

variable {hP o base}

/-- Composites of spanned classes are spanned. -/
theorem IsSpanned.trans {x y z : ↥(holedPlane P r)} {p : Quotient x y} {q : Quotient y z}
    (hp : IsSpanned hP o base p) (hq : IsSpanned hP o base q) :
    IsSpanned hP o base (p.trans q) := by
  show fromPath _ ∈ spans hP o base
  convert mul_mem hq hp using 1
  simp only [FundamentalGroup.mul_def, fromPath, Path.Homotopic.Quotient.trans_assoc]
  congr 2
  rw [← Path.Homotopic.Quotient.trans_assoc (tail hP o base y).symm,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

/-- Constant classes are spanned. -/
theorem isSpanned_refl (x : ↥(holedPlane P r)) :
    IsSpanned hP o base (Quotient.refl x) := by
  show fromPath _ ∈ spans hP o base
  rw [Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_symm]
  exact one_mem _

/-- Equal endpoints do not matter. -/
theorem isSpanned_cast {x y x' y' : ↥(holedPlane P r)} {q : Quotient x y} (hx : x' = x)
    (hy : y' = y) : IsSpanned hP o base (q.cast hx hy) ↔ IsSpanned hP o base q := by
  subst hx hy
  rw [Path.Homotopic.Quotient.cast_rfl_rfl]

/-- The way to a point above. -/
theorem tail_eq (a : halfPlane P r 1) :
    tail hP o base a.1 = arc hP (.inl rfl) o a := by
  have h : (0 : ℝ) ≤ (a.1 : ℂ).im := by simpa [halfPlane] using a.2
  rw [tail, dif_pos h]

/-- An arc above is spanned. -/
theorem isSpanned_arc_upper (a b : halfPlane P r 1) :
    IsSpanned hP o base (arc hP (.inl rfl) a b) := by
  show fromPath _ ∈ spans hP o base
  rw [tail_eq, tail_eq, ← Path.Homotopic.Quotient.trans_assoc, arc_trans,
    Path.Homotopic.Quotient.trans_symm]
  exact one_mem _

/-- The two ways to a point below differ by spans. -/
theorem tail_lowTail_mem (a : halfPlane P r (-1)) :
    fromPath ((tail hP o base a.1).trans (lowTail hP o base a).symm) ∈ spans hP o base := by
  have ha : (a.1 : ℂ).im ≤ 0 := by
    have h : (0 : ℝ) ≤ -1 * (a.1 : ℂ).im := a.2
    linarith
  rcases ha.lt_or_eq with h | h
  · rw [tail, dif_neg h.not_ge, Path.Homotopic.Quotient.trans_symm]
    exact one_mem _
  let u : Axis P r := ⟨a.1, h⟩
  have hmul := span_mul_span hP o base u base
  rw [span_self] at hmul
  have hrev : ∀ {x y w : ↥(holedPlane P r)} (p : Quotient x y) (q : Quotient y w),
      (p.trans q).symm = q.symm.trans p.symm := fun p q => by
    induction p, q using Path.Homotopic.Quotient.ind₂ with
    | mk p q => simp only [← Path.Homotopic.Quotient.mk_trans,
        ← Path.Homotopic.Quotient.mk_symm, Path.trans_symm]
  have e : (lowTail hP o base a).symm = (lower hP u base).trans (ascent hP o base) :=
    (hrev _ _).trans (congrArg₂ Quotient.trans (arc_symm hP (.inr rfl) (side (-1) base) a)
      (arc_symm hP (.inl rfl) o (side 1 base)))
  have ht : tail hP o base a.1 = descent hP o u := tail_eq (side 1 u)
  rw [e, ht, ← Path.Homotopic.Quotient.trans_assoc,
    show fromPath (((descent hP o u).trans (lower hP u base)).trans (ascent hP o base)) =
      (span hP o base u)⁻¹ from eq_inv_of_mul_eq_one_left hmul]
  exact inv_mem (Subgroup.subset_closure ⟨u, rfl⟩)

/-- An arc below is spanned. -/
theorem isSpanned_arc_lower (a b : halfPlane P r (-1)) :
    IsSpanned hP o base (arc hP (.inr rfl) a b) := by
  have hrev : ∀ {x y w : ↥(holedPlane P r)} (p : Quotient x y) (q : Quotient w y),
      (p.trans q.symm).symm = q.trans p.symm := fun p q => by
    induction p, q using Path.Homotopic.Quotient.ind₂ with
    | mk p q => simp only [← Path.Homotopic.Quotient.mk_trans,
        ← Path.Homotopic.Quotient.mk_symm, Path.trans_symm, Path.symm_symm]
  have hlow : (lowTail hP o base a).trans (arc hP (.inr rfl) a b) = lowTail hP o base b :=
    (Path.Homotopic.Quotient.trans_assoc _ _ _).trans
      (congrArg (Quotient.trans (descent hP o base)) (arc_trans hP (.inr rfl) (side (-1) base) a b))
  show fromPath _ ∈ spans hP o base
  convert mul_mem (inv_mem (tail_lowTail_mem (hP := hP) (o := o) (base := base) b))
    (tail_lowTail_mem a) using 1
  simp only [FundamentalGroup.mul_def, FundamentalGroup.inv_def, fromPath]
  rw [hrev, ← hlow, Path.Homotopic.Quotient.trans_assoc (tail hP o base a.1),
    Path.Homotopic.Quotient.trans_assoc (lowTail hP o base a),
    ← Path.Homotopic.Quotient.trans_assoc (lowTail hP o base a).symm,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

/-- A path in a convex part between points on one side is spanned. -/
theorem isSpanned_of_side {C : Set ℂ} (hC : Convex ℝ C) (hsub : C ⊆ holedPlane P r)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {x y : ↥(holedPlane P r)} (p : Path x y)
    (hp : ∀ t, (p t : ℂ) ∈ C) (hx : 0 ≤ ε * (x : ℂ).im) (hy : 0 ≤ ε * (y : ℂ).im) :
    IsSpanned hP o base (mk p) := by
  have hxC : (x : ℂ) ∈ C := by simpa using hp 0
  have hyC : (y : ℂ) ∈ C := by simpa using hp 1
  set q := straight hC hsub x y hxC hyC
  have hseg : ∀ t, (q t : ℂ) ∈ segment ℝ (x : ℂ) y := straight_mem hC hsub x y hxC hyC
  have hq : ∀ t, q t ∈ halfPlane P r ε := fun t => by
    obtain ⟨c, d, hc, hd, -, e⟩ := hseg t
    show 0 ≤ ε * (q t : ℂ).im
    rw [← e]
    simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
    nlinarith [mul_nonneg hc hx, mul_nonneg hd hy]
  rw [mk_eq_of_convex hC hsub p q hp fun t => hC.segment_subset hxC hyC (hseg t)]
  have e : mk q = arc hP hε ⟨x, hx⟩ ⟨y, hy⟩ :=
    mk_eq_arc hP hε (a := (⟨x, hx⟩ : halfPlane P r ε)) (b := ⟨y, hy⟩) q hq
  rw [e]
  rcases hε with rfl | rfl
  · exact isSpanned_arc_upper ⟨x, hx⟩ ⟨y, hy⟩
  · exact isSpanned_arc_lower ⟨x, hx⟩ ⟨y, hy⟩

/-- **A path in a convex part of the holed plane is spanned.** -/
theorem isSpanned_of_convex {C : Set ℂ} (hC : Convex ℝ C) (hsub : C ⊆ holedPlane P r)
    {x y : ↥(holedPlane P r)} (p : Path x y) (hp : ∀ t, (p t : ℂ) ∈ C) :
    IsSpanned hP o base (mk p) := by
  have hxC : (x : ℂ) ∈ C := by simpa using hp 0
  have hyC : (y : ℂ) ∈ C := by simpa using hp 1
  by_cases hup : 0 ≤ (x : ℂ).im ∧ 0 ≤ (y : ℂ).im
  · exact isSpanned_of_side hC hsub (.inl rfl) p hp (by simpa using hup.1) (by simpa using hup.2)
  by_cases hdown : (x : ℂ).im ≤ 0 ∧ (y : ℂ).im ≤ 0
  · exact isSpanned_of_side hC hsub (.inr rfl) p hp
      (mul_nonneg_of_nonpos_of_nonpos (by norm_num) hdown.1)
      (mul_nonneg_of_nonpos_of_nonpos (by norm_num) hdown.2)
  -- otherwise the segment meets the line
  obtain ⟨u, huseg, hu⟩ : ∃ u ∈ segment ℝ (x : ℂ) y, u.im = 0 := by
    have h0 : (0 : ℝ) ∈ Set.uIcc (x : ℂ).im (y : ℂ).im := by
      rw [Set.mem_uIcc]
      rcases le_total 0 (x : ℂ).im with h | h
      · exact .inr ⟨(not_le.1 fun h' => hup ⟨h, h'⟩).le, h⟩
      · exact .inl ⟨h, (not_le.1 fun h' => hdown ⟨h, h'⟩).le⟩
    rw [← segment_eq_uIcc, segment_eq_image] at h0
    obtain ⟨s, hs, e⟩ := h0
    refine ⟨_, (segment_eq_image ℝ (x : ℂ) y).symm ▸ mem_image_of_mem _ hs, ?_⟩
    simpa using e
  have huC : u ∈ C := hC.segment_subset hxC hyC huseg
  let w : ↥(holedPlane P r) := ⟨u, hsub huC⟩
  let p₁ := straight hC hsub x w hxC huC
  let p₂ := straight hC hsub w y huC hyC
  have h₁ : ∀ t, (p₁ t : ℂ) ∈ C := fun t =>
    hC.segment_subset hxC huC (straight_mem hC hsub x w hxC huC t)
  have h₂ : ∀ t, (p₂ t : ℂ) ∈ C := fun t =>
    hC.segment_subset huC hyC (straight_mem hC hsub w y huC hyC t)
  rw [mk_eq_of_convex hC hsub p (p₁.trans p₂) hp fun t => by
      rw [Path.trans_apply]; split_ifs
      exacts [h₁ _, h₂ _], Path.Homotopic.Quotient.mk_trans]
  have hside : ∀ {a b : ↥(holedPlane P r)} (q : Path a b), (∀ t, (q t : ℂ) ∈ C) →
      ((a : ℂ).im = 0 ∨ (b : ℂ).im = 0) → IsSpanned hP o base (mk q) := fun {a b} q hq hz => by
    have key : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → 0 ≤ ε * (a : ℂ).im → 0 ≤ ε * (b : ℂ).im →
        IsSpanned hP o base (mk q) := fun ε hε => isSpanned_of_side hC hsub hε q hq
    rcases hz with hz | hz
    · rcases le_total 0 (b : ℂ).im with h | h
      · exact key 1 (.inl rfl) (by simp [hz]) (by simpa using h)
      · exact key (-1) (.inr rfl) (by simp [hz]) (mul_nonneg_of_nonpos_of_nonpos (by norm_num) h)
    · rcases le_total 0 (a : ℂ).im with h | h
      · exact key 1 (.inl rfl) (by simpa using h) (by simp [hz])
      · exact key (-1) (.inr rfl) (mul_nonneg_of_nonpos_of_nonpos (by norm_num) h) (by simp [hz])
  exact (hside p₁ h₁ (.inr hu)).trans (hside p₂ h₂ (.inl hu))

variable (hP o base)

/-- **Spans from one point of the line generate** the loops with room round them. -/
theorem mem_closure_span (l : Path (o : ↥(holedPlane P r)) o) {δ : ℝ} (hδ : 0 < δ)
    (hball : ∀ t, Metric.ball (l t : ℂ) δ ⊆ holedPlane P r) :
    fromPath (mk l) ∈ Subgroup.closure (range fun u => span hP o base u) := by
  have hc : Continuous fun t : I => (l t : ℂ) := by fun_prop
  obtain ⟨η, hη, hmod⟩ :=
    Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous hc) δ hδ
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
  have hNpos : (0 : ℝ) < N := (by positivity : (0 : ℝ) < 1 / η).trans hN
  let τ : ℕ → I := fun k => projIcc 0 1 zero_le_one ((k : ℝ) / N)
  have hk : ∀ k, IsSpanned hP o base (mk (l.subpath 0 (τ k))) := by
    intro k
    induction k with
    | zero =>
      rw [show τ 0 = 0 from by
          simp only [τ, Nat.cast_zero, zero_div, projIcc_left]; rfl,
        Path.subpath_self]
      exact isSpanned_refl _
    | succ k ih =>
      have hstep : IsSpanned hP o base (mk (l.subpath (τ k) (τ (k + 1)))) := by
        refine isSpanned_of_convex (convex_ball _ _) (hball (τ k)) _ fun t => hmod ?_
        have hη' : 1 / (N : ℝ) < η := by
          rw [div_lt_iff₀ hNpos]
          linarith [(div_lt_iff₀ hη).1 hN]
        refine lt_of_le_of_lt ?_ hη'
        have hmono : τ k ≤ τ (k + 1) := monotone_projIcc _ (by gcongr; linarith)
        have hle : ((τ (k + 1) : I) : ℝ) - τ k ≤ 1 / N := by
          have h := (LipschitzWith.projIcc zero_le_one).dist_le_mul
            (((k + 1 : ℕ) : ℝ) / N) ((k : ℝ) / N)
          rw [Subtype.dist_eq, Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,
            show ((k + 1 : ℕ) : ℝ) / N - (k : ℝ) / N = 1 / N by push_cast; ring,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / N)] at h
          exact (le_abs_self _).trans h
        rw [Subtype.dist_eq, Real.dist_eq]
        have hm : Icc.convexComb (τ k) (τ (k + 1)) t ∈ uIcc (τ k) (τ (k + 1)) :=
          Path.range_subpathAux (τ k) (τ (k + 1)) ▸ mem_range_self t
        rw [uIcc_of_le hmono] at hm
        have h₁ : ((τ k : I) : ℝ) ≤ (Icc.convexComb (τ k) (τ (k + 1)) t : I) := hm.1
        have h₂ : ((Icc.convexComb (τ k) (τ (k + 1)) t : I) : ℝ) ≤ τ (k + 1) := hm.2
        rw [abs_of_nonneg (sub_nonneg.2 h₁)]
        linarith
      have h := ih.trans hstep
      rwa [← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq.2
        ⟨Path.Homotopy.subpathTransSubpath l 0 (τ k) (τ (k + 1))⟩] at h
  have h := hk N
  rw [show τ N = 1 from by
      simp only [τ, div_self hNpos.ne', projIcc_right]; rfl,
    Path.subpath_zero_one, Path.Homotopic.Quotient.mk_cast, isSpanned_cast] at h
  have ht : tail hP o base o.1 = Quotient.refl _ := (tail_eq o).trans (arc_self hP (.inl rfl) o)
  have hsymm : (Quotient.refl (o : ↥(holedPlane P r))).symm = Quotient.refl _ := by
    rw [← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_symm, Path.refl_symm]
  rw [IsSpanned, ht, hsymm, Path.Homotopic.Quotient.refl_trans,
    Path.Homotopic.Quotient.trans_refl] at h
  exact h

omit [Finite ι] in
/-- The turns of a path in one half plane round a real point off it. -/
theorem im_increment_halfPlane {c : ℂ} (hc : ∀ w ∈ holedPlane P r, w ≠ c) (hcim : c.im = 0)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {a b : ↥(holedPlane P r)} (p : Path a b)
    (hp : ∀ t, p t ∈ halfPlane P r ε) :
    (increment (fun t => (p.extend t : ℂ) - c) 0 1).im =
      arg (-(ε : ℂ) * Complex.I * ((b : ℂ) - c)) - arg (-(ε : ℂ) * Complex.I * ((a : ℂ) - c)) := by
  have hk : -(ε : ℂ) * Complex.I ≠ 0 := by rcases hε with rfl | rfl <;> simp
  have hcont : Continuous fun t : ℝ => (p.extend t : ℂ) - c := by fun_prop
  have h0 : ∀ t : ℝ, (p.extend t : ℂ) - c ≠ 0 := fun t =>
    sub_ne_zero.2 (hc _ (p.extend t).2)
  have hmul := increment_mul (a := 0) (b := 1) (f := fun _ : ℝ => -(ε : ℂ) * Complex.I)
    continuousOn_const (fun _ _ => hk) hcont.continuousOn fun t _ => h0 t
  rw [increment_eq (f := fun _ : ℝ => -(ε : ℂ) * Complex.I) (L := fun _ => log (-(ε : ℂ) * Complex.I))
    continuousOn_const (fun _ _ => exp_log hk), sub_self, zero_add] at hmul
  rw [← hmul, im_increment_eq_arg (h := fun t => -(ε : ℂ) * Complex.I * ((p.extend t : ℂ) - c))
    (continuous_const.mul hcont).continuousOn ?_ fun t _ => mul_ne_zero hk (h0 t)]
  · simp
  · intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have h : 0 ≤ ε * (p ⟨t, ht⟩ : ℂ).im := hp ⟨t, ht⟩
    simp only [Path.extend_apply p ht, Complex.mul_re, Complex.mul_im, Complex.neg_re,
      Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.sub_re, Complex.sub_im, hcim]
    linarith

/-- **The turns round a real point in a hole** are a homomorphism, and on a span they are read
off from the directions to the two points. -/
theorem exists_turnsHom_span {c : ℂ} (hc : ∀ w ∈ holedPlane P r, w ≠ c) (hcim : c.im = 0) :
    ∃ χ : FundamentalGroup ↥(holedPlane P r) (o : ↥(holedPlane P r)) →* Multiplicative ℤ,
      (∀ l : Path (o : ↥(holedPlane P r)) o, ((χ (fromPath (mk l))).toAdd : ℝ) * (2 * π) =
        (increment (fun t => (l.extend t : ℂ) - c) 0 1).im) ∧
      ∀ u v : Axis P r, ((χ (span hP o u v)).toAdd : ℝ) * (2 * π) =
        arg (-Complex.I * ((u.1 : ℂ) - c)) - arg (-Complex.I * ((v.1 : ℂ) - c)) +
          (arg (Complex.I * ((v.1 : ℂ) - c)) - arg (Complex.I * ((u.1 : ℂ) - c))) := by
  have hne : ∀ w : ↥(holedPlane P r), (w : ℂ) - c ≠ 0 := fun w => sub_ne_zero.2 (hc _ w.2)
  have hn : ∀ w : ↥(holedPlane P r), (‖(w : ℂ) - c‖ : ℂ) ≠ 0 := fun w =>
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne w))
  let dir : C(↥(holedPlane P r), Circle) :=
    ⟨fun w => ⟨((w : ℂ) - c) / ‖(w : ℂ) - c‖, mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hne w))])⟩,
      ((Continuous.div (by fun_prop) (by fun_prop) hn)).subtype_mk _⟩
  have hturns : ∀ {x y : ↥(holedPlane P r)} (p : Path x y),
      (turns dir p.extend).im = (increment (fun t => (p.extend t : ℂ) - c) 0 1).im := by
    intro x y p
    have h1 : Continuous fun t : ℝ => (‖(p.extend t : ℂ) - c‖ : ℂ) := by fun_prop
    have h2 : Continuous fun t : ℝ => (dir (p.extend t) : ℂ) :=
      continuous_subtype_val.comp (dir.continuous.comp p.continuous_extend)
    have e := increment_mul (a := 0) (b := 1) h1.continuousOn (fun t _ => hn (p.extend t))
      h2.continuousOn fun t _ => Circle.coe_ne_zero _
    have e' : increment (fun t => (‖(p.extend t : ℂ) - c‖ : ℂ) * (dir (p.extend t) : ℂ)) 0 1 =
        increment (fun t => (p.extend t : ℂ) - c) 0 1 :=
      increment_congr fun t _ => mul_div_cancel₀ _ (hn (p.extend t))
    rw [e'] at e
    rw [e, Complex.add_im, im_increment_eq_arg h1.continuousOn (fun t _ => by simp)
      fun t _ => hn (p.extend t), Complex.arg_ofReal_of_nonneg (norm_nonneg _),
      Complex.arg_ofReal_of_nonneg (norm_nonneg _), sub_self, zero_add]
    rfl
  have hloop : ∀ l : Path (o : ↥(holedPlane P r)) o,
      (turnsCount dir l.extend : ℂ) * (2 * π * Complex.I) = turns dir l.extend := fun l => by
    rw [turnsCount_mul dir l.continuous_extend, l.extend_zero, l.extend_one, sub_self, sub_zero]
  let g : FundamentalGroup ↥(holedPlane P r) (o : ↥(holedPlane P r)) → ℤ := fun p =>
    _root_.Quotient.liftOn (toPath p) (fun l => turnsCount dir l.extend) fun l l' h =>
      Int.cast_injective (α := ℂ) (mul_right_cancel₀ Complex.two_pi_I_ne_zero
        (by rw [hloop, hloop, turns_eq_of_homotopic dir h]))
  let χ : FundamentalGroup ↥(holedPlane P r) (o : ↥(holedPlane P r)) →* Multiplicative ℤ :=
    MonoidHom.mk' (fun p => Multiplicative.ofAdd (g p)) fun p q => by
      induction p using Path.Homotopic.Quotient.ind with | mk l => ?_
      induction q using Path.Homotopic.Quotient.ind with | mk m => ?_
      refine congrArg Multiplicative.ofAdd ?_
      change turnsCount dir (m.trans l).extend =
        turnsCount dir l.extend + turnsCount dir m.extend
      refine Int.cast_injective (α := ℂ) (mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_)
      rw [hloop, Int.cast_add, add_mul, hloop, hloop, turns_trans, add_comm]
  have hval : ∀ l : Path (o : ↥(holedPlane P r)) o,
      ((χ (fromPath (mk l))).toAdd : ℝ) * (2 * π) = (turns dir l.extend).im := fun l => by
    show ((turnsCount dir l.extend : ℤ) : ℝ) * _ = _
    rw [← hloop l]
    simp
  refine ⟨χ, fun l => (hval l).trans (hturns l), fun u v => ?_⟩
  have harc : ∀ {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (a b : halfPlane P r ε),
      ∃ p : Path a.1 b.1, mk p = arc hP hε a b ∧
        (turns dir p.extend).im = arg (-(ε : ℂ) * Complex.I * ((b.1 : ℂ) - c)) -
          arg (-(ε : ℂ) * Complex.I * ((a.1 : ℂ) - c)) := fun {ε} hε a b => by
    have : ContractibleSpace (halfPlane P r ε) := contractibleSpace_halfPlane hP hε
    let p := (PathConnectedSpace.somePath a b).map continuous_subtype_val
    exact ⟨p, mk_eq_arc hP hε p fun t => ((PathConnectedSpace.somePath a b) t).2,
      (hturns p).trans (im_increment_halfPlane hc hcim hε p
        fun t => ((PathConnectedSpace.somePath a b) t).2)⟩
  obtain ⟨p₁, e₁, t₁⟩ : ∃ p : Path (o : ↥(holedPlane P r)) u.1, mk p = descent hP o u ∧ _ :=
    harc (.inl rfl) o (side 1 u)
  obtain ⟨p₂, e₂, t₂⟩ : ∃ p : Path u.1 v.1, mk p = lower hP u v ∧ _ :=
    harc (.inr rfl) (side (-1) u) (side (-1) v)
  obtain ⟨p₃, e₃, t₃⟩ : ∃ p : Path v.1 (o : ↥(holedPlane P r)), mk p = ascent hP o v ∧ _ :=
    harc (.inl rfl) (side 1 v) o
  have e : span hP o u v = fromPath (mk ((p₁.trans p₂).trans p₃)) :=
    congrArg fromPath (congrArg₂ Quotient.trans (congrArg₂ Quotient.trans e₁ e₂) e₃).symm
  rw [e, hval, turns_trans, turns_trans, Complex.add_im, Complex.add_im]
  simp only [side, Complex.ofReal_one, Complex.ofReal_neg, neg_neg, neg_mul, one_mul]
    at t₁ t₂ t₃ ⊢
  linarith

end FloerTheory.AbsoluteGrading.LinePlane
