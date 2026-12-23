/-
Layouts: the knot over a layout whose strands are the strands of the band model in the windows.
-/
import Canon.Lemmas.Knot.SeifertAlgorithm.LayoutBasic
import Canon.Lemmas.Knot.SeifertAlgorithm.LayoutComb
import Canon.Lemmas.Knot.SeifertAlgorithm.Window
import Canon.Lemmas.Diagram.BumpLift
import Canon.Lemmas.Diagram.PresentsCurls
import Canon.Lemmas.Diagram.PresentsErase

/-!
# Layouts: the knot over a layout

The diagram of a layout is the vertical projection of a knot which lies at height `0` off the
middle parts of the windows and which, in the window of every crossing, consists of the two
strands of the band model.

## Main statements

* `Knot.SeifertAlgorithm.IsLayout.exists_link`: the knot over a layout.
-/

open Set
open scoped ContDiff Manifold

noncomputable section

namespace Knot.SeifertAlgorithm

open Diagram

variable {P : PD} {o : P.Orientation} {D : PlaneDiagram 1} {par step : P.Dart → ℝ} {l : ℝ}

namespace IsLayout

/-- The parameter of a dart, moved by a multiple of the period, is a parameter of a crossing:
the curve passes through the same point at the parameter of the next dart of the crossing, which
is a different point of the parameter circle. -/
theorem exists_eq_par_add (h : IsLayout o D par step l) (d : P.Dart) (k : ℤ) :
    ∃ (j : Fin 1) (u : ℝ), D 0 (par d + k * (2 * Real.pi)) = D j u ∧
      ¬ SameParam 0 j (par d + k * (2 * Real.pi)) u := by
  refine ⟨0, par (P.rot d), ?_, ?_⟩
  · rw [(D.periodic 0).int_mul k]
    exact h.isMarking.apply_eq_of_fst_eq (d := d) (e := P.rot d) rfl
  · rintro ⟨-, k', hk'⟩
    exact h.isMarking.not_sameParam_rot d ⟨rfl, k' - k, by push_cast; linarith⟩

/-- A parameter of a crossing is the parameter of an outgoing dart, up to the period. -/
theorem exists_par_of_mem_crossings (h : IsLayout o D par step l) {s : ℝ}
    (hs : D 0 s ∈ D.crossings) :
    ∃ d : P.Dart, o.out d = true ∧ ∃ k : ℤ, s = par d + k * (2 * Real.pi) := by
  obtain ⟨d, ⟨-, k, hk⟩, hd⟩ := h.isMarking.exists_dart hs true
  exact ⟨d, hd, -k, by push_cast; linarith⟩

/-- The open run of an outgoing dart meets no crossing, whatever the multiple of the period
added to its parameters. -/
theorem notMem_crossings_add (h : IsLayout o D par step l) {d : P.Dart} (hd : o.out d = true)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 (step d)) (k : ℤ) :
    D 0 (par d + θ + k * (2 * Real.pi)) ∉ D.crossings := by
  rw [(D.periodic 0).int_mul k]
  exact h.notMem_crossings d hd θ hθ

/-- Two parameters of crossings which are different points of the parameter circle are at
distance at least `2 l`. -/
theorem two_mul_le_abs_sub (h : IsLayout o D par step l) {s t : ℝ} (hs : D 0 s ∈ D.crossings)
    (ht : D 0 t ∈ D.crossings) (hne : ¬ SameParam (0 : Fin 1) 0 s t) (k : ℤ) :
    2 * l ≤ |s - t - k * (2 * Real.pi)| := by
  by_contra hlt
  rw [not_le, abs_lt] at hlt
  obtain ⟨d, hd, k₀, rfl⟩ := h.exists_par_of_mem_crossings ht
  obtain ⟨d', hd', k₀', rfl⟩ := h.exists_par_of_mem_crossings hs
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = par d' + k₀' * (2 * Real.pi) - (par d + k₀ * (2 * Real.pi)) -
      k * (2 * Real.pi) := ⟨_, rfl⟩
  rw [← hx] at hlt
  rcases lt_trichotomy x 0 with hx0 | hx0 | hx0
  · refine h.notMem_crossings_add hd' (θ := -x)
      ⟨by linarith, by linarith [h.two_mul_le_step d' hd']⟩ (k₀' - k) ?_
    have e : par d' + -x + ((k₀' - k : ℤ) : ℝ) * (2 * Real.pi) =
        par d + k₀ * (2 * Real.pi) := by
      push_cast
      linarith
    rw [e]
    exact ht
  · exact hne ⟨rfl, k, by linarith⟩
  · refine h.notMem_crossings_add hd (θ := x)
      ⟨hx0, by linarith [h.two_mul_le_step d hd]⟩ (k₀ + k) ?_
    have e : par d + x + ((k₀ + k : ℤ) : ℝ) * (2 * Real.pi) =
        par d' + k₀' * (2 * Real.pi) := by
      push_cast
      linarith
    rw [e]
    exact hs

/-- A parameter of the run of an outgoing dart at distance at least `r` from the two ends of the
run is at distance at least `r` from the parameters of the crossings. -/
theorem le_abs_sub_of_mem_crossings (h : IsLayout o D par step l) {d : P.Dart}
    (hd : o.out d = true) {θ r : ℝ} (h0 : r ≤ θ) (h1 : θ ≤ step d - r) (k : ℤ) {s : ℝ}
    (hs : D 0 s ∈ D.crossings) : r ≤ |par d + θ + k * (2 * Real.pi) - s| := by
  by_contra hlt
  rw [not_le, abs_lt] at hlt
  refine h.notMem_crossings_add hd (θ := s - par d - k * (2 * Real.pi))
    ⟨by linarith, by linarith⟩ k ?_
  have e : par d + (s - par d - k * (2 * Real.pi)) + k * (2 * Real.pi) = s := by ring
  rw [e]
  exact hs

/-- A point of the window square of a crossing which does not lie in the middle part of the
square lies in the middle part of no window. -/
theorem win_notMem_iUnion_zone (h : IsLayout o D par step l) {c : P.Crossing} {p : E2}
    (hp : p ∈ square) (hz : p ∉ zone) :
    (layoutWindows o D par l).win c p ∉ ⋃ c', (layoutWindows o D par l).win c' '' zone := by
  intro hmem
  obtain ⟨c', p', hp', heq⟩ := mem_iUnion.1 hmem
  have hsq : p' ∈ square := ⟨hp'.1, hp'.2.le.trans (by norm_num)⟩
  by_cases hc : c' = c
  · subst hc
    rw [(layoutWindows o D par l).win_injective c' heq] at hp'
    exact hz hp'
  · exact Set.disjoint_left.1 (h.win_disjoint hc) (mem_image_of_mem _ hsq)
      (heq ▸ mem_image_of_mem _ hp)

/-- **The knot over a layout.**  The diagram of a layout is the vertical projection of a knot
whose image consists of the points at height `0` over the curve, off the middle parts of the
windows, and of the two strands of the band model in every window. -/
theorem exists_link (h : IsLayout o D par step l) (M : BandModel) :
    ∃ L : Knot.Link (𝓡 3) E3 1, D.IsProjectionOf L ∧
      L.carrier =
        {q | q 2 = 0 ∧
          vertProj q ∈ range (D 0) \ ⋃ c, (layoutWindows o D par l).win c '' zone} ∪
        ⋃ c, (layoutWindows o D par l).win3 c '' strands M.ζo M.ζu := by
  classical
  have hl := h.l_pos
  have hlπ : l < Real.pi := h.l_lt_one.trans (by linarith [Real.two_le_pi])
  have hcr : ∀ (i : Fin 1) (s : ℝ), (∃ j u, D i s = D j u ∧ ¬ SameParam i j s u) →
      D 0 s ∈ D.crossings := by
    rintro i s ⟨j, u, hsu, hne⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact ⟨0, j, s, u, rfl, hsu.symm, hne⟩
  obtain ⟨L, hL, hLb, hLz⟩ := D.exists_isProjectionOf_of_bumps M.contDiff_ζo M.contDiff_ζu
    M.ζo_eq_zero M.ζu_eq_zero M.ζu_lt_ζo hl hlπ (fun i s t hs ht hne k => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact h.two_mul_le_abs_sub (hcr 0 s hs) (hcr 0 t ht) hne k)
  refine ⟨L, hL, ?_⟩
  set W := layoutWindows o D par l with hW
  have hper : Function.Periodic (D.IsOver 0) (2 * Real.pi) := fun t =>
    propext (D.isOver_periodic 0 t)
  have hproj : ∀ a b z : ℝ, vertProj (!₂[a, b, z] : E3) = !₂[a, b] := fun a b z => by
    ext i
    fin_cases i <;> rfl
  -- the knot over the two strands through a crossing
  have hover : ∀ (d : P.Dart) (ϑ : ℝ) (k : ℤ), P.isOver d = true → |ϑ| ≤ l →
      L 0 (par d + ϑ + k * (2 * Real.pi)) = W.win3 d.1 !₂[ϑ / l, ϑ / l, M.ζo (ϑ / l)] := by
    intro d ϑ k hd hϑ
    apply eq_of_vertProj_eq_of_height_eq
    · rw [← hL.1, W.vertProj_win3, (D.periodic 0).int_mul k, h.apply_add_of_isOver hd hϑ, hproj]
    · have e : par d + ϑ + k * (2 * Real.pi) = par d + k * (2 * Real.pi) + ϑ := by ring
      rw [W.win3_apply_two, e, hLb 0 _ (h.exists_eq_par_add d k) ϑ hϑ, if_pos]
      · simp
      · rw [hper.int_mul k]
        exact (h.isMarking.isOver_iff d).1 hd
  have hunder : ∀ (d : P.Dart) (ϑ : ℝ) (k : ℤ), P.isOver d = false → |ϑ| ≤ l →
      L 0 (par d + ϑ + k * (2 * Real.pi)) = W.win3 d.1 !₂[-(ϑ / l), ϑ / l, M.ζu (ϑ / l)] := by
    intro d ϑ k hd hϑ
    apply eq_of_vertProj_eq_of_height_eq
    · rw [← hL.1, W.vertProj_win3, (D.periodic 0).int_mul k, h.apply_add_of_not_isOver hd hϑ,
        hproj]
    · have e : par d + ϑ + k * (2 * Real.pi) = par d + k * (2 * Real.pi) + ϑ := by ring
      rw [W.win3_apply_two, e, hLb 0 _ (h.exists_eq_par_add d k) ϑ hϑ, if_neg]
      · simp
      · rw [hper.int_mul k]
        intro hov
        rw [(h.isMarking.isOver_iff d).2 hov] at hd
        exact Bool.noConfusion hd
  -- in both cases: a point of a strand of the model
  have key : ∀ (d : P.Dart) (ϑ : ℝ) (k : ℤ), |ϑ| ≤ l →
      ∃ r : E3, L 0 (par d + ϑ + k * (2 * Real.pi)) = W.win3 d.1 r ∧ |r 0| = |ϑ / l| ∧
        r 1 = ϑ / l ∧ (|ϑ / l| ≤ 3 / 4 → r ∈ strands M.ζo M.ζu) ∧
        (3 / 4 ≤ |ϑ / l| → r 2 = 0) := by
    intro d ϑ k hϑ
    cases hd : P.isOver d
    · exact ⟨_, hunder d ϑ k hd hϑ, by simp, by simp, fun hy => ⟨ϑ / l, hy, Or.inr rfl⟩,
        fun hy => by simpa using M.ζu_eq_zero _ hy⟩
    · exact ⟨_, hover d ϑ k hd hϑ, by simp, by simp, fun hy => ⟨ϑ / l, hy, Or.inl rfl⟩,
        fun hy => by simpa using M.ζo_eq_zero _ hy⟩
  have hdiv : ∀ ϑ : ℝ, |ϑ| ≤ l → |ϑ / l| ≤ 1 := fun ϑ hϑ => by
    rw [abs_div, abs_of_pos hl]
    exact (div_le_one hl).2 hϑ
  -- the knot at a parameter within `l` of the parameter of a dart
  have hwin : ∀ (d : P.Dart) (ϑ : ℝ) (k : ℤ), |ϑ| ≤ l →
      L 0 (par d + ϑ + k * (2 * Real.pi)) ∈
        {q | q 2 = 0 ∧ vertProj q ∈ range (D 0) \ ⋃ c, W.win c '' zone} ∪
          ⋃ c, W.win3 c '' strands M.ζo M.ζu := by
    intro d ϑ k hϑ
    obtain ⟨r, hr, hr0, hr1, hrs, hrz⟩ := key d ϑ k hϑ
    rcases le_total |ϑ / l| (3 / 4) with hy | hy
    · exact Or.inr (mem_iUnion.2 ⟨d.1, r, hrs hy, hr.symm⟩)
    · refine Or.inl ⟨by rw [hr, W.win3_apply_two]; exact hrz hy, ⟨_, hL.1 0 _⟩, ?_⟩
      rw [hr, W.vertProj_win3]
      refine h.win_notMem_iUnion_zone ⟨?_, ?_⟩ fun hz => ?_
      · show |r 0| ≤ 1
        rw [hr0]
        exact hdiv ϑ hϑ
      · show |r 1| ≤ 1
        rw [hr1]
        exact hdiv ϑ hϑ
      · have : |r 1| < 3 / 4 := hz.2
        rw [hr1] at this
        linarith
  have hwin0 : ∀ (d : P.Dart) (ϑ : ℝ) (k : ℤ), |ϑ| ≤ l →
      D 0 (par d + ϑ + k * (2 * Real.pi)) ∉ ⋃ c, W.win c '' zone →
      L 0 (par d + ϑ + k * (2 * Real.pi)) 2 = 0 := by
    intro d ϑ k hϑ hz
    obtain ⟨r, hr, hr0, hr1, hrs, hrz⟩ := key d ϑ k hϑ
    rw [hr, W.win3_apply_two]
    apply hrz
    by_contra hy
    rw [not_le] at hy
    apply hz
    rw [hL.1, hr, W.vertProj_win3]
    refine mem_iUnion.2 ⟨d.1, _, ⟨?_, ?_⟩, rfl⟩
    · show |r 0| ≤ 1
      rw [hr0]
      exact hdiv ϑ hϑ
    · show |r 1| < 3 / 4
      rw [hr1]
      exact hy
  -- the knot at the other parameters
  have hmid : ∀ (d : P.Dart) (θ : ℝ) (k : ℤ), o.out d = true → l ≤ θ → θ ≤ step d - l →
      L 0 (par d + θ + k * (2 * Real.pi)) 2 = 0 := by
    intro d θ k hd h0 h1
    exact hLz 0 _ fun s hs => h.le_abs_sub_of_mem_crossings hd h0 h1 k (hcr 0 s hs)
  have hend : ∀ (d : P.Dart) (θ : ℝ) (k : ℤ), o.out d = true →
      ∃ k' : ℤ, par d + θ + k * (2 * Real.pi) =
        par (P.edge d) + (θ - step d) + k' * (2 * Real.pi) := by
    intro d θ k hd
    obtain ⟨k₁, hk₁⟩ := h.par_edge d hd
    exact ⟨k - k₁, by rw [hk₁]; push_cast; ring⟩
  have hempty : IsEmpty P.Crossing → ∀ t, L 0 t 2 = 0 := fun he t =>
    hLz 0 t fun s hs => absurd (hcr 0 s hs) (h.notMem_crossings_of_isEmpty he s)
  ext q
  constructor
  · intro hq
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hq
    obtain rfl : i = 0 := Subsingleton.elim _ _
    by_cases hne : Nonempty P.Crossing
    · obtain ⟨d, hd, θ, hθ, k, rfl⟩ := h.exists_run hne t
      rcases le_or_gt θ l with h1 | h1
      · exact hwin d θ k (by rw [abs_of_nonneg hθ.1]; exact h1)
      rcases le_or_gt (step d - l) θ with h2 | h2
      · obtain ⟨k', hk'⟩ := hend d θ k hd
        rw [hk']
        exact hwin _ _ k' (by rw [abs_of_nonpos (by linarith [hθ.2])]; linarith)
      · refine Or.inl ⟨hmid d θ k hd h1.le h2.le, ⟨_, hL.1 0 _⟩, fun hz => ?_⟩
        obtain ⟨c, hc⟩ := mem_iUnion.1 hz
        rw [← hL.1, (D.periodic 0).int_mul k] at hc
        have hzs : zone ⊆ square := fun p hp => ⟨hp.1, hp.2.le.trans (by norm_num)⟩
        have hsq : D 0 (par d + θ) ∈ W.win c '' square := image_mono hzs hc
        have hθ' : θ ∈ Ioo 0 (step d) := ⟨by linarith, hθ.2⟩
        rcases h.mem_square_run hd hθ' hsq with ⟨-, h3⟩ | ⟨-, h3⟩
        · linarith
        · linarith
    · rw [not_nonempty_iff] at hne
      exact Or.inl ⟨hempty hne t, ⟨_, hL.1 0 _⟩, fun hz => by
        obtain ⟨c, -⟩ := mem_iUnion.1 hz
        exact hne.false c⟩
  · rintro (⟨hq2, ⟨t, ht⟩, hz⟩ | hq)
    · refine mem_iUnion.2 ⟨0, t, eq_of_vertProj_eq_of_height_eq ((hL.1 0 t).symm.trans ht) ?_⟩
      rw [hq2]
      rw [← ht] at hz
      by_cases hne : Nonempty P.Crossing
      · obtain ⟨d, hd, θ, hθ, k, rfl⟩ := h.exists_run hne t
        rcases le_or_gt θ l with h1 | h1
        · exact hwin0 d θ k (by rw [abs_of_nonneg hθ.1]; exact h1) hz
        rcases le_or_gt (step d - l) θ with h2 | h2
        · obtain ⟨k', hk'⟩ := hend d θ k hd
          rw [hk'] at hz ⊢
          exact hwin0 _ _ k' (by rw [abs_of_nonpos (by linarith [hθ.2])]; linarith) hz
        · exact hmid d θ k hd h1.le h2.le
      · rw [not_nonempty_iff] at hne
        exact hempty hne t
    · obtain ⟨c, r, ⟨y, hy, hr | hr⟩, rfl⟩ := mem_iUnion.1 hq
      · have hyl : |y * l| ≤ l := by
          rw [abs_mul, abs_of_pos hl]
          nlinarith
        have h3 := hover (overOut o c) (y * l) 0 (isOver_overOut o c) hyl
        rw [overOut_fst, mul_div_cancel_right₀ _ hl.ne', ← hr] at h3
        exact mem_iUnion.2 ⟨0, _, h3⟩
      · have hyl : |y * l| ≤ l := by
          rw [abs_mul, abs_of_pos hl]
          nlinarith
        have h3 := hunder (underOut o c) (y * l) 0 (isOver_underOut o c) hyl
        rw [underOut_fst, mul_div_cancel_right₀ _ hl.ne', ← hr] at h3
        exact mem_iUnion.2 ⟨0, _, h3⟩

end IsLayout

end Knot.SeifertAlgorithm
