/-
Layouts: the chains of the picture of a layout are closed chains.
-/
import Canon.Lemmas.Knot.SeifertAlgorithm.LayoutSides
import Canon.Lemmas.Surface.PermChain
import Canon.Lemmas.Diagram.PresentsComponents

/-!
# Layouts: the chains of the Seifert circles

The chain of a Seifert circle of the picture of a layout (`Knot.SeifertAlgorithm.layoutPicture`)
consists of the sides of the outgoing darts on the circle, and it is a closed chain.  The two
arcs of the smoothing in a window are arcs of chains.  Off the open window squares a Seifert
circle is a piece of the curve.
-/

open Set
open scoped ContDiff Manifold

noncomputable section

namespace Knot.SeifertAlgorithm

open Diagram

variable {P : PD} {o : P.Orientation} {D : PlaneDiagram 1} {par step : P.Dart → ℝ} {l : ℝ}

/-- The arc of a curve between two parameters, evaluated. -/
theorem paramArc_apply (γ : ℝ → E2) (hγ : Continuous γ) (a b : ℝ) (s : unitInterval) :
    paramArc γ hγ a b s = γ (a + (s : ℝ) * (b - a)) := rfl

/-- The chain of a component without crossings: two half turns of the curve. -/
theorem layoutChain_inr (o : P.Orientation) (D : PlaneDiagram 1) (par step : P.Dart → ℝ) (l : ℝ)
    (M : BandModel) (i : Fin P.loops) :
    layoutChain o D par step l M (Sum.inr i) =
      [paramArc (D 0) (D.contDiff 0).continuous 0 Real.pi,
        paramArc (D 0) (D.contDiff 0).continuous Real.pi (2 * Real.pi)] := rfl

/-- **The arcs of the chain of a circle through a crossing** are the sides of the outgoing darts
on the circle. -/
theorem mem_layoutChain_inl_iff (D : PlaneDiagram 1) (par step : P.Dart → ℝ) (l : ℝ)
    (M : BandModel) {r : P.Dart}
    (hr : P.IsFirstOnCircle (P.seifertResolution o) r) (a : C(unitInterval, E2)) :
    a ∈ layoutChain o D par step l M (Sum.inl ⟨r, hr⟩) ↔
      ∃ x : P.Dart × Bool, o.out x.1 = true ∧ P.circleRoot (P.seifertResolution o) x.1 = r ∧
        sideArc o D par step l M x = a := by
  have hm := two_le_minimalPeriod_sidePerm o (outEnd o r)
  show a ∈ cycleChain o D par step l M (outEnd o r) ↔ _
  rw [cycleChain, List.mem_ofFn']
  constructor
  · rintro ⟨k, rfl⟩
    obtain ⟨h1, h2⟩ := (exists_pow_sidePerm_eq_iff hr _).1 ⟨(k : ℕ), rfl⟩
    exact ⟨_, h1, h2, rfl⟩
  · rintro ⟨x, h1, h2, rfl⟩
    obtain ⟨k, hk⟩ := (exists_pow_sidePerm_eq_iff hr x).2 ⟨h1, h2⟩
    refine ⟨⟨k % Function.minimalPeriod (sidePerm o) (outEnd o r, false),
      Nat.mod_lt _ (by omega)⟩, ?_⟩
    have := Function.iterate_mod_minimalPeriod_eq (f := sidePerm o) (x := (outEnd o r, false))
      (n := k)
    rw [Equiv.Perm.iterate_eq_pow, Equiv.Perm.iterate_eq_pow] at this
    simp only
    rw [this, hk]

/-- The side of an outgoing dart is an arc of the chain of the circle through the dart. -/
theorem sideArc_mem_layoutChain (D : PlaneDiagram 1) (par step : P.Dart → ℝ) (l : ℝ)
    (M : BandModel) {x : P.Dart × Bool} (hx : o.out x.1 = true) :
    sideArc o D par step l M x ∈
      layoutChain o D par step l M (P.dartCircle (P.seifertResolution o) x.1) :=
  (mem_layoutChain_inl_iff D par step l M _ _).2 ⟨x, hx, rfl, rfl⟩

/-- **A Seifert circle through a crossing** is the union of the sides of the outgoing darts on
the circle. -/
theorem circle_inl (D : PlaneDiagram 1) (par step : P.Dart → ℝ) (l : ℝ)
    (M : BandModel) {r : P.Dart} (hr : P.IsFirstOnCircle (P.seifertResolution o) r) :
    (layoutPicture o D par step l M).circle (Sum.inl ⟨r, hr⟩) =
      ⋃ x ∈ {x : P.Dart × Bool | o.out x.1 = true ∧ P.circleRoot (P.seifertResolution o) x.1 = r},
        range (sideArc o D par step l M x) := by
  ext p
  simp only [SeifertPicture.circle, mem_iUnion, exists_prop, mem_ofPred_eq]
  constructor
  · rintro ⟨a, ha, hp⟩
    obtain ⟨x, h1, h2, rfl⟩ := (mem_layoutChain_inl_iff D par step l M hr a).1 ha
    exact ⟨x, ⟨h1, h2⟩, hp⟩
  · rintro ⟨x, ⟨h1, h2⟩, hp⟩
    exact ⟨_, (mem_layoutChain_inl_iff D par step l M hr _).2 ⟨x, h1, h2, rfl⟩, hp⟩

/-- **The Seifert circle of a component without crossings** is the whole curve. -/
theorem circle_inr (o : P.Orientation) (D : PlaneDiagram 1) (par step : P.Dart → ℝ) (l : ℝ)
    (M : BandModel) (i : Fin P.loops) :
    (layoutPicture o D par step l M).circle (Sum.inr i) = range (D 0) := by
  have hπ := Real.pi_pos
  ext p
  simp only [SeifertPicture.circle, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨a, ha, s, rfl⟩
    have ha' : a ∈ layoutChain o D par step l M (Sum.inr i) := ha
    rw [layoutChain_inr] at ha'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
    rcases ha' with rfl | rfl <;> exact ⟨_, rfl⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨t', ht', k, hk⟩ : ∃ t' ∈ Ico (0 : ℝ) (2 * Real.pi), ∃ k : ℤ,
        t = t' + k * (2 * Real.pi) := by
      refine ⟨toIcoMod (by positivity : (0 : ℝ) < 2 * Real.pi) 0 t, ?_, toIcoDiv
        (by positivity : (0 : ℝ) < 2 * Real.pi) 0 t, ?_⟩
      · simpa using toIcoMod_mem_Ico (by positivity : (0 : ℝ) < 2 * Real.pi) 0 t
      · have := toIcoMod_add_toIcoDiv_zsmul (by positivity : (0 : ℝ) < 2 * Real.pi) 0 t
        rw [zsmul_eq_mul] at this
        exact this.symm
    have hD : D 0 t = D 0 t' := by
      rw [hk]
      exact (D.periodic 0).int_mul k t'
    rw [hD]
    rcases le_or_gt t' Real.pi with hle | hgt
    · refine ⟨paramArc (D 0) (D.contDiff 0).continuous 0 Real.pi, ?_,
        ⟨⟨t' / Real.pi, div_nonneg ht'.1 hπ.le, (div_le_one hπ).2 hle⟩, ?_⟩⟩
      · show _ ∈ layoutChain o D par step l M (Sum.inr i)
        rw [layoutChain_inr]
        simp
      · rw [paramArc_apply]
        congr 1
        simp only [sub_zero, zero_add]
        field_simp
    · refine ⟨paramArc (D 0) (D.contDiff 0).continuous Real.pi (2 * Real.pi), ?_,
        ⟨⟨(t' - Real.pi) / Real.pi, div_nonneg (by linarith) hπ.le,
          (div_le_one hπ).2 (by linarith [ht'.2])⟩, ?_⟩⟩
      · show _ ∈ layoutChain o D par step l M (Sum.inr i)
        rw [layoutChain_inr]
        simp
      · rw [paramArc_apply]
        congr 1
        simp only
        field_simp
        ring

/-- The two darts of a strand through a crossing lie both on the over strand or both on the
under strand. -/
theorem isOver_opp (P : PD) (d : P.Dart) : P.isOver (P.opp d) = P.isOver d := by
  have key : ∀ i : ZMod 4, decide (i + 2 = 1 ∨ i + 2 = 3) = decide (i = 1 ∨ i = 3) := by decide
  obtain ⟨c, i⟩ := d
  show P.isOver (c, i + 2) = P.isOver (c, i)
  rw [P.isOver_eq c (i + 2), P.isOver_eq c i, key i]

/-- The side after the free arc of the outgoing dart `d`, when that free arc ends on the over
strand: the left arc of the smoothing in the next window. -/
theorem sideArc_true_of_isOver (o : P.Orientation) (D : PlaneDiagram 1) (par step : P.Dart → ℝ)
    (l : ℝ) (M : BandModel) {d : P.Dart} (hd : P.isOver (P.edge d) = true) :
    sideArc o D par step l M (d, true) =
      (layoutWindows o D par l).winArc (P.edge d).1 (leftArc M.ρ M.contDiff_ρ.continuous) := by
  simp [sideArc, hd]

/-- The side after the free arc of the outgoing dart `d`, when that free arc ends on the under
strand: the right arc of the smoothing in the next window. -/
theorem sideArc_true_of_not_isOver (o : P.Orientation) (D : PlaneDiagram 1)
    (par step : P.Dart → ℝ) (l : ℝ) (M : BandModel) {d : P.Dart}
    (hd : P.isOver (P.edge d) = false) :
    sideArc o D par step l M (d, true) =
      (layoutWindows o D par l).winArc (P.edge d).1 (rightArc M.ρ M.contDiff_ρ.continuous) := by
  simp [sideArc, hd]

/-- The dart at which the over strand arrives at a crossing is the end of a run. -/
theorem out_edge_opp (o : P.Orientation) {d : P.Dart} (hd : o.out d = true) :
    o.out (P.edge (P.opp d)) = true := by
  rw [o.out_edge, o.out_opp, hd]
  rfl

/-- The left arc of the smoothing in a window is an arc of a chain. -/
theorem layoutPicture_left_mem (o : P.Orientation) (D : PlaneDiagram 1) (par step : P.Dart → ℝ)
    (l : ℝ) (M : BandModel) (c : P.Crossing) :
    ∃ j, (layoutPicture o D par step l M).winArc c (leftArc M.ρ M.contDiff_ρ.continuous) ∈
      (layoutPicture o D par step l M).chain j := by
  have hout := out_edge_opp o (out_overOut o c)
  have hov : P.isOver (P.edge (P.edge (P.opp (overOut o c)))) = true := by
    rw [P.edge_edge, isOver_opp, isOver_overOut]
  have hc : (P.edge (P.edge (P.opp (overOut o c)))).1 = c := by
    rw [P.edge_edge]
    exact overOut_fst o c
  have := sideArc_mem_layoutChain D par step l M
    (x := (P.edge (P.opp (overOut o c)), true)) hout
  rw [sideArc_true_of_isOver o D par step l M hov, hc] at this
  exact ⟨P.dartCircle (P.seifertResolution o) (P.edge (P.opp (overOut o c))), this⟩

/-- The right arc of the smoothing in a window is an arc of a chain. -/
theorem layoutPicture_right_mem (o : P.Orientation) (D : PlaneDiagram 1) (par step : P.Dart → ℝ)
    (l : ℝ) (M : BandModel) (c : P.Crossing) :
    ∃ j, (layoutPicture o D par step l M).winArc c (rightArc M.ρ M.contDiff_ρ.continuous) ∈
      (layoutPicture o D par step l M).chain j := by
  have hout := out_edge_opp o (out_underOut o c)
  have hov : P.isOver (P.edge (P.edge (P.opp (underOut o c)))) = false := by
    rw [P.edge_edge, isOver_opp, isOver_underOut]
  have hc : (P.edge (P.edge (P.opp (underOut o c)))).1 = c := by
    rw [P.edge_edge]
    exact underOut_fst o c
  have := sideArc_mem_layoutChain D par step l M
    (x := (P.edge (P.opp (underOut o c)), true)) hout
  rw [sideArc_true_of_not_isOver o D par step l M hov, hc] at this
  exact ⟨P.dartCircle (P.seifertResolution o) (P.edge (P.opp (underOut o c))), this⟩

namespace IsLayout

/-- A layout whose code has a component without crossings has no crossing. -/
theorem isEmpty_crossing_of_loops (h : IsLayout o D par step l) (i : Fin P.loops) :
    IsEmpty P.Crossing := by
  refine ⟨fun c => ?_⟩
  have hl : P.loops = Nat.card {i : Fin 1 // ∀ t, D i t ∉ D.crossings} := h.isMarking.2.2.2.2.2.2
  have hpos : 0 < Nat.card {i : Fin 1 // ∀ t, D i t ∉ D.crossings} := by
    rw [← hl]
    exact i.pos
  obtain ⟨⟨i0, hi0⟩⟩ := (Nat.card_pos_iff.1 hpos).1
  have := h.isMarking.mem_crossings (c, 0)
  rw [Subsingleton.elim i0 0] at hi0
  exact hi0 _ this

/-- The two half turns of an embedded circle form a closed chain. -/
theorem isClosedChain_halves (h : IsLayout o D par step l) (hne : IsEmpty P.Crossing) :
    Surface.IsClosedChain [paramArc (D 0) (D.contDiff 0).continuous 0 Real.pi,
      paramArc (D 0) (D.contDiff 0).continuous Real.pi (2 * Real.pi)] := by
  have hπ := Real.pi_pos
  have key : ∀ {t θ : ℝ}, D 0 t = D 0 θ → ∃ k : ℤ, t = θ + k * (2 * Real.pi) :=
    fun heq => h.eq_add_of_apply_eq_of_isEmpty hne heq
  -- an integer multiple of `2π` of absolute value less than `2π` vanishes
  have hk0 : ∀ {k : ℤ} {x : ℝ}, x = k * (2 * Real.pi) → |x| < 2 * Real.pi → x = 0 := by
    intro k x hx hlt
    have hk : |(k : ℝ)| < 1 := by
      rw [hx, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hlt
      nlinarith [abs_nonneg (k : ℝ)]
    have : k = 0 := by
      have h1 : |k| < 1 := by exact_mod_cast hk
      exact Int.abs_lt_one_iff.1 h1
    rw [hx, this]
    simp
  -- the four coincidences of the two arcs
  have h01 : ∀ s t : unitInterval,
      paramArc (D 0) (D.contDiff 0).continuous 0 Real.pi s =
        paramArc (D 0) (D.contDiff 0).continuous Real.pi (2 * Real.pi) t →
      (s = 1 ∧ t = 0) ∨ (s = 0 ∧ t = 1) := by
    intro s t hst
    rw [paramArc_apply, paramArc_apply] at hst
    obtain ⟨k, hk⟩ := key hst
    have hs0 := s.2.1
    have hs1 := s.2.2
    have ht0 := t.2.1
    have ht1 := t.2.2
    have hk' : ((s : ℝ) - 1 - t) = (k : ℝ) * 2 := by
      have : (s : ℝ) * Real.pi = (1 + t + k * 2) * Real.pi := by linarith
      have := mul_right_cancel₀ hπ.ne' this
      linarith
    have hkr : (-2 : ℝ) ≤ (k : ℝ) * 2 ∧ (k : ℝ) * 2 ≤ 0 := by
      constructor <;> linarith
    have hkk : k = 0 ∨ k = -1 := by
      have h1 : (-1 : ℝ) ≤ k := by linarith
      have h2 : (k : ℝ) ≤ 0 := by linarith
      have h1' : (-1 : ℤ) ≤ k := by exact_mod_cast h1
      have h2' : k ≤ 0 := by exact_mod_cast h2
      omega
    rcases hkk with rfl | rfl
    · left
      have e1 : (s : ℝ) = 1 := by push_cast at hk'; linarith
      have e2 : (t : ℝ) = 0 := by push_cast at hk'; linarith
      exact ⟨Subtype.ext e1, Subtype.ext e2⟩
    · right
      have e1 : (s : ℝ) = 0 := by push_cast at hk'; linarith
      have e2 : (t : ℝ) = 1 := by push_cast at hk'; linarith
      exact ⟨Subtype.ext e1, Subtype.ext e2⟩
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · intro s t hst
      rw [paramArc_apply, paramArc_apply] at hst
      obtain ⟨k, hk⟩ := key hst
      have hs0 := s.2.1
      have hs1 := s.2.2
      have ht0 := t.2.1
      have ht1 := t.2.2
      have hx : ((s : ℝ) - t) * Real.pi = k * (2 * Real.pi) := by linarith
      have hlt : |((s : ℝ) - t) * Real.pi| < 2 * Real.pi := by
        rw [abs_mul, abs_of_pos hπ]
        have : |(s : ℝ) - t| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
        nlinarith
      have := hk0 hx hlt
      have h2 : (s : ℝ) - t = 0 := (mul_eq_zero.1 this).resolve_right hπ.ne'
      exact Subtype.ext (by linarith)
    · intro s t hst
      rw [paramArc_apply, paramArc_apply] at hst
      obtain ⟨k, hk⟩ := key hst
      have hs0 := s.2.1
      have hs1 := s.2.2
      have ht0 := t.2.1
      have ht1 := t.2.2
      have hx : ((s : ℝ) - t) * Real.pi = k * (2 * Real.pi) := by linarith
      have hlt : |((s : ℝ) - t) * Real.pi| < 2 * Real.pi := by
        rw [abs_mul, abs_of_pos hπ]
        have : |(s : ℝ) - t| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
        nlinarith
      have := hk0 hx hlt
      have h2 : (s : ℝ) - t = 0 := (mul_eq_zero.1 this).resolve_right hπ.ne'
      exact Subtype.ext (by linarith)
  · intro i hi
    have hi2 : i < 2 := by simpa using hi
    interval_cases i
    · show paramArc (D 0) (D.contDiff 0).continuous 0 Real.pi 1 =
        paramArc (D 0) (D.contDiff 0).continuous Real.pi (2 * Real.pi) 0
      simp [paramArc_apply]
    · have := (D.periodic 0) 0
      rw [zero_add] at this
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMod,
        List.getElem_cons_zero, List.getElem_cons_succ, paramArc_apply, Set.Icc.coe_one,
        Set.Icc.coe_zero, one_mul, zero_mul, add_zero]
      rw [← this]
      congr 1
      ring
  · intro i j hi hj s t hij hst
    have hi2 : i < 2 := by simpa using hi
    have hj2 : j < 2 := by simpa using hj
    interval_cases i <;> interval_cases j
    · exact absurd rfl hij
    · rcases h01 s t hst with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by simp, h1, h2⟩
      · exact Or.inr ⟨by simp, h1, h2⟩
    · rcases h01 t s hst.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨by simp, h2, h1⟩
      · exact Or.inl ⟨by simp, h2, h1⟩
    · exact absurd rfl hij

/-- The chains of the picture of a layout are closed chains. -/
theorem isClosedChain (h : IsLayout o D par step l) (M : BandModel)
    (j : P.Circle (P.seifertResolution o)) :
    Surface.IsClosedChain ((layoutPicture o D par step l M).chain j) := by
  rcases j with ⟨r, hr⟩ | i
  · show Surface.IsClosedChain (cycleChain o D par step l M (outEnd o r))
    refine Surface.isClosedChain_ofFn_pow (sidePerm o) (sideArc o D par step l M)
      (fun x => o.out x.1 = true) (fun x hx => out_sidePerm hx)
      (fun x hx => h.sideArc_injective M hx) (fun x hx => h.sideArc_one M hx)
      (fun a b s t ha hb hne heq => h.sideArc_eq_imp M ha hb hne heq) (outEnd o r, false)
      (out_outEnd o r) (two_le_minimalPeriod_sidePerm o _) ?_ ?_
    · rw [← Equiv.Perm.iterate_eq_pow]
      exact Function.iterate_minimalPeriod
    · intro k hk hkm hcon
      rw [← Equiv.Perm.iterate_eq_pow] at hcon
      exact Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod hk.ne' hkm hcon
  · show Surface.IsClosedChain (layoutChain o D par step l M (Sum.inr i))
    rw [layoutChain_inr]
    exact h.isClosedChain_halves (h.isEmpty_crossing_of_loops i)

/-- The straight part of a branch through a crossing, without its ends, lies in the open window
square of the crossing. -/
theorem apply_add_mem_image (h : IsLayout o D par step l) (d : P.Dart) {ϑ : ℝ} (hϑ : |ϑ| < l) :
    D 0 (par d + ϑ) ∈ (layoutWindows o D par l).win d.1 '' {q | |q 0| < 1 ∧ |q 1| < 1} := by
  have hl := h.l_pos
  have h1 : |ϑ / l| < 1 := by
    rw [abs_div, abs_of_pos hl]
    exact (div_lt_one hl).2 hϑ
  cases hd : P.isOver d
  · refine ⟨_, ?_, (h.apply_add_of_not_isOver hd hϑ.le).symm⟩
    simpa using h1
  · refine ⟨_, ?_, (h.apply_add_of_isOver hd hϑ.le).symm⟩
    simpa using h1

/-- **Off the open window squares a Seifert circle is a piece of the curve**: a point of a
Seifert circle which lies in no open window square is a point of the curve with one parameter
only, and the points of the curve with parameters close to this one lie on the circle. -/
theorem exists_image_Ioo_subset_circle (h : IsLayout o D par step l) (M : BandModel)
    {j : P.Circle (P.seifertResolution o)} {p : E2}
    (hp : p ∈ (layoutPicture o D par step l M).circle j)
    (hp' : p ∉ ⋃ c, (layoutWindows o D par l).win c '' {q | |q 0| < 1 ∧ |q 1| < 1}) :
    ∃ θ₀ η : ℝ, 0 < η ∧ D 0 θ₀ = p ∧ (∀ t, D 0 t = p → ∃ k : ℤ, t = θ₀ + k * (2 * Real.pi)) ∧
      D 0 '' Ioo (θ₀ - η) (θ₀ + η) ⊆ (layoutPicture o D par step l M).circle j := by
  have hl := h.l_pos
  rcases j with ⟨r, hr⟩ | i
  · rw [circle_inl D par step l M hr] at hp ⊢
    simp only [mem_iUnion, exists_prop] at hp
    obtain ⟨⟨d, b⟩, ⟨hout, hroot⟩, hpx⟩ := hp
    have hout' : o.out d = true := hout
    cases b
    · -- a point of a free arc
      rw [h.range_sideArc_false M hout'] at hpx
      obtain ⟨t, ⟨ht1, ht2⟩, rfl⟩ := hpx
      have hstep := h.two_mul_le_step d hout'
      have h1 : l ≤ t - par d := by
        by_contra hcon
        rw [not_le] at hcon
        refine hp' (mem_iUnion.2 ⟨d.1, ?_⟩)
        have := h.apply_add_mem_image d (ϑ := t - par d)
          (abs_lt.2 ⟨by linarith, hcon⟩)
        rwa [add_sub_cancel] at this
      have h2 : t - par d ≤ step d - l := by
        by_contra hcon
        rw [not_le] at hcon
        refine hp' (mem_iUnion.2 ⟨(P.edge d).1, ?_⟩)
        have := h.apply_add_mem_image (P.edge d) (ϑ := t - par d - step d)
          (abs_lt.2 ⟨by linarith, by linarith⟩)
        rwa [← h.apply_add_step hout' (t - par d), add_sub_cancel] at this
      refine ⟨t, l / 4, by positivity, rfl, fun t' ht' => ?_, ?_⟩
      · have := h.eq_add_of_apply_eq hout' (θ := t - par d) ⟨by linarith, by linarith⟩
          (t := t') (by rw [add_sub_cancel]; exact ht')
        rwa [add_sub_cancel] at this
      · rintro _ ⟨t', ⟨ht'1, ht'2⟩, rfl⟩
        refine mem_iUnion₂.2 ⟨(d, false), ⟨hout, hroot⟩, ?_⟩
        rw [h.range_sideArc_false M hout']
        exact ⟨t', ⟨by linarith, by linarith⟩, rfl⟩
    · -- a point of an arc of a smoothing lies in an open window square
      exfalso
      refine hp' (mem_iUnion.2 ⟨(P.edge d).1, ?_⟩)
      cases hov : P.isOver (P.edge d)
      · rw [h.range_sideArc_true_of_not_isOver M hov] at hpx
        obtain ⟨q, ⟨hq0, hq1⟩, rfl⟩ := hpx
        refine ⟨q, ⟨?_, by linarith⟩, rfl⟩
        rw [hq0, abs_of_pos (M.ρ_pos _)]
        linarith [M.ρ_le _ hq1]
      · rw [h.range_sideArc_true_of_isOver M hov] at hpx
        obtain ⟨q, ⟨hq0, hq1⟩, rfl⟩ := hpx
        refine ⟨q, ⟨?_, by linarith⟩, rfl⟩
        rw [hq0, abs_neg, abs_of_pos (M.ρ_pos _)]
        linarith [M.ρ_le _ hq1]
  · rw [circle_inr] at hp ⊢
    obtain ⟨θ₀, rfl⟩ := hp
    refine ⟨θ₀, 1, one_pos, rfl, fun t ht => ?_, image_subset_range _ _⟩
    exact h.eq_add_of_apply_eq_of_isEmpty (h.isEmpty_crossing_of_loops i) ht

end IsLayout

end Knot.SeifertAlgorithm
