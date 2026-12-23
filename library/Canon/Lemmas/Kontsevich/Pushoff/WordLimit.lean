/-
The integrals of the words of chords between a knot and its push-offs, as the push-offs approach the
knot.
-/
import Canon.Lemmas.Kontsevich.Pushoff.Majorant
import Canon.Lemmas.Kontsevich.Pushoff.Measurable
import Canon.Lemmas.Kontsevich.Invariance.EdgeDiagram
import Canon.Lemmas.ChordDiagram.NeighbouringFeet
import Canon.Lemmas.ChordDiagram.Order

/-!
# Words of chords between a knot and its push-offs in the limit

Let copies `K' u` of a Morse knot `K` tend to `K` as `u` decreases to zero, with the critical
parameters of `K` and its height near them.  The chord diagram of a word of chords between `K` and
`K' u` is the diagram of the word for small `u`, if the chords join different edges; a chord that
joins an edge to its copy becomes isolated.  Hence, up to diagrams with isolated chords, the
integrals of the words tend to those of `K`, and the words with a chord from an edge to its copy
disappear.

## Main definitions

* `Kontsevich.Pushoff.Approaches`: copies of a Morse knot that tend to the knot.

## Main results

* `Kontsevich.Pushoff.Approaches.tendsto_integral`: the limit of the integral of a word.
-/

open ChordDiagram MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace Kontsevich

namespace Pushoff

open Invariance Invariance.Picture

/-- The copies `K' u` of the knot `K` with the picture `M` tend to `K` as `u` decreases to zero.
For small `u` they are presented by `M` with other positions `ζ u`, they have the height of `K` at
the distance less than `η` from the critical parameters, and the forms of the chords between `K` and
`K' u` have a common bound; the forms and the points of the edges converge. -/
structure Approaches (K : Knot3) (M : Picture) (s : Fin (M.c + 1) → ℝ) (K' : ℝ → Knot3)
    (ζ : ℝ → Fin M.c → ℝ → ℂ) (η C : ℝ) : Prop where
  /-- The picture presents the knot. -/
  presents : M.PresentsBy K s
  /-- The picture is that of a Morse knot. -/
  morse : M.IsMorseLike
  /-- The width of the neighbourhoods of the critical parameters is positive. -/
  eta_pos : 0 < η
  /-- The constant of the bound is not negative. -/
  bound_nonneg : 0 ≤ C
  /-- The copies are presented by the picture with other positions. -/
  presents_copy : ∀ᶠ u in 𝓝[>] (0 : ℝ), Picture.PresentsBy { M with pos := ζ u } (K' u) s
  /-- The copies have the height of the knot near the critical parameters. -/
  height_eq : ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ j, ∀ x ∈ Ioo (s j - η) (s j + η),
    (K' u).height 0 x = K.height 0 x
  /-- The common bound of the forms. -/
  form_le : ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ (e f : Fin M.c) (t : ℝ), M.Alive e t → M.Alive f t →
    ‖mixedForm M (ζ u) (e, f) t‖ ≤ C * (M.edgeWeight e t + M.edgeWeight f t) +
      (if f = finRotate M.c e then C / |t - M.tipLevel e| else 0) +
      (if e = finRotate M.c f then C / |t - M.tipLevel f| else 0)
  /-- The forms of the chords between different edges converge. -/
  tendsto_form : ∀ (e f : Fin M.c) (t : ℝ), e ≠ f → M.Alive e t → M.Alive f t →
    Tendsto (fun u => mixedForm M (ζ u) (e, f) t) (𝓝[>] 0) (𝓝 (M.form (e, f) t))
  /-- The points of the edges converge. -/
  tendsto_param : ∀ (f : Fin M.c) (t : ℝ), M.Alive f t →
    Tendsto (fun u => edgeParam (K' u) s f t) (𝓝[>] 0) (𝓝 (edgeParam K s f t))

variable {m : ℕ} {K K' : Knot3} {M : Picture} {ζ : Fin M.c → ℝ → ℂ} {s : Fin (M.c + 1) → ℝ}

/-- The integrand of a word of chords between a knot and a copy of it is measurable. -/
theorem measurable_mixedIntegrand (hP : M.PresentsBy K s)
    (hP' : Picture.PresentsBy { M with pos := ζ } K' s) (w : Fin m → Fin M.c × Fin M.c) :
    Measurable (mixedIntegrand M ζ w) := by
  classical
  unfold mixedIntegrand
  refine Finset.measurable_prod _ fun j _ => ?_
  set A : Set ℝ := {t | M.Alive (w j).1 t ∧ M.Alive (w j).2 t} with hA
  have hAo : IsOpen A := M.isOpen_alive _ _
  have h1 : ContinuousOn (M.pos (w j).1) A :=
    (hP.contDiffOn_pos (w j).1).continuousOn.mono fun t ht => ht.1
  have h2 : ContinuousOn (ζ (w j).2) A :=
    (hP'.contDiffOn_pos (w j).2).continuousOn.mono fun t ht => ht.2
  have h3 : ContinuousOn (deriv (M.pos (w j).1)) A :=
    ((hP.contDiffOn_pos (w j).1).continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)).mono
      fun t ht => ht.1
  have h4 : ContinuousOn (deriv (ζ (w j).2)) A :=
    ((hP'.contDiffOn_pos (w j).2).continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)).mono
      fun t ht => ht.2
  have h5 := ((h3.sub h4).measurable_piecewise (g := fun _ => (0 : ℂ)) continuousOn_const
    hAo.measurableSet).div ((h1.sub h2).measurable_piecewise (g := fun _ => (1 : ℂ))
      continuousOn_const hAo.measurableSet)
  have h6 : Measurable fun t : ℝ =>
      if M.Alive (w j).1 t ∧ M.Alive (w j).2 t then mixedForm M ζ (w j) t else 0 := by
    convert h5 using 1
    funext t
    by_cases ht : M.Alive (w j).1 t ∧ M.Alive (w j).2 t
    · have htA : t ∈ A := ht
      rw [if_pos ht, Pi.div_apply, piecewise_eq_of_mem _ _ _ htA, piecewise_eq_of_mem _ _ _ htA]
      rfl
    · have htA : t ∉ A := ht
      rw [if_neg ht, Pi.div_apply, piecewise_eq_of_notMem _ _ _ htA, zero_div]
  exact h6.comp (measurable_pi_apply j)

/-- A chord is isolated if its feet are in an interval without other feet. -/
private theorem hasIsolatedChord_of_near {x : Fin m → Bool → ℝ} {j : Fin m} {a r : ℝ}
    (hin : ∀ b, a - r < x j b ∧ x j b < a + r)
    (hout : ∀ i b, i ≠ j → a - r < x i b → x i b < a + r → False) :
    (ofEndpoints fun i b => ((0 : Fin 1), x i b)).HasIsolatedChord := by
  refine hasIsolatedChord_ofEndpoints_of_notMem_uIcc _ j 0 (fun _ => rfl) fun i b hi _ hz => ?_
  obtain hz | hz := mem_uIcc.1 hz
  · exact hout i b hi ((hin false).1.trans_le hz.1) (hz.2.trans_lt (hin true).2)
  · exact hout i b hi ((hin true).1.trans_le hz.1) (hz.2.trans_lt (hin false).2)

namespace Approaches

variable {K' : ℝ → Knot3} {ζ : ℝ → Fin M.c → ℝ → ℂ} {η C : ℝ} {w : Fin m → Fin M.c × Fin M.c}
  {τ : Fin m → ℝ}

/-- The parameters of the feet of a word of chords between the knot and a copy of it tend to those
of the feet on the edges of the knot. -/
theorem tendsto_feet (h : Approaches K M s K' ζ η C)
    (ha : ∀ j, M.Alive (w j).1 (τ j) ∧ M.Alive (w j).2 (τ j)) (p : Fin m × Bool) :
    Tendsto (fun u => bif p.2 then edgeParam (K' u) s (w p.1).2 (τ p.1)
      else edgeParam K s (w p.1).1 (τ p.1)) (𝓝[>] 0) (𝓝 (edgeParam K s (foot w p) (τ p.1))) := by
  obtain ⟨j, b⟩ := p
  cases b
  · exact tendsto_const_nhds
  · exact h.tendsto_param _ _ (ha j).2

/-- At a height of its letter the edge of a foot is there. -/
theorem alive_foot (ha : ∀ j, M.Alive (w j).1 (τ j) ∧ M.Alive (w j).2 (τ j)) (p : Fin m × Bool) :
    M.Alive (foot w p) (τ p.1) := by
  obtain ⟨j, b⟩ := p
  cases b
  · exact (ha j).1
  · exact (ha j).2

/-- Feet of different chords have different parameters. -/
theorem edgeParam_ne (hP : M.PresentsBy K s) (hτ : StrictAnti τ)
    (ha : ∀ j, M.Alive (w j).1 (τ j) ∧ M.Alive (w j).2 (τ j)) {p q : Fin m × Bool}
    (hpq : p.1 ≠ q.1) :
    edgeParam K s (foot w p) (τ p.1) ≠ edgeParam K s (foot w q) (τ q.1) := by
  intro h
  have h1 := hP.height_edgeParam (alive_foot ha p)
  have h2 := hP.height_edgeParam (alive_foot ha q)
  rw [h, h2] at h1
  exact hpq (hτ.injective h1).symm

/-- The chord diagram of a word of chords between different edges is the diagram of the word, for
all copies near the knot. -/
theorem eventually_mixedDiagram_eq (h : Approaches K M s K' ζ η C) (hτ : StrictAnti τ)
    (ha : ∀ j, M.Alive (w j).1 (τ j) ∧ M.Alive (w j).2 (τ j)) (hw : ∀ j, (w j).1 ≠ (w j).2) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), mixedDiagram K (K' u) s w τ = wordDiagram M.up w := by
  have hev : ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ p q : Fin m × Bool,
      ((bif p.2 then edgeParam (K' u) s (w p.1).2 (τ p.1) else edgeParam K s (w p.1).1 (τ p.1)) ≤
        bif q.2 then edgeParam (K' u) s (w q.1).2 (τ q.1) else edgeParam K s (w q.1).1 (τ q.1)) ↔
      edgeParam K s (foot w p) (τ p.1) ≤ edgeParam K s (foot w q) (τ q.1) := by
    refine Filter.eventually_all.2 fun p => Filter.eventually_all.2 fun q => ?_
    by_cases hpq : p = q
    · subst hpq
      exact Eventually.of_forall fun u => iff_of_true le_rfl le_rfl
    · have hne : edgeParam K s (foot w p) (τ p.1) ≠ edgeParam K s (foot w q) (τ q.1) := by
        by_cases h1 : p.1 = q.1
        · intro h2
          obtain ⟨j, b⟩ := p
          obtain ⟨j', b'⟩ := q
          obtain rfl : j = j' := h1
          have h3 := h.presents.edgeParam_mem (alive_foot ha (j, b))
          have h4 := h.presents.edgeParam_mem (alive_foot ha (j, b'))
          rw [h2] at h3
          have h5 := h.presents.eq_of_mem_Ioo h3 h4
          cases b <;> cases b'
          · exact hpq rfl
          · exact hw j h5
          · exact hw j h5.symm
          · exact hpq rfl
        · exact edgeParam_ne h.presents hτ ha h1
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · filter_upwards [(h.tendsto_feet ha p).eventually_lt (h.tendsto_feet ha q) hlt] with u hu
        exact iff_of_true hu.le hlt.le
      · filter_upwards [(h.tendsto_feet ha q).eventually_lt (h.tendsto_feet ha p) hlt] with u hu
        exact iff_of_false (not_le.2 hu) (not_le.2 hlt)
  filter_upwards [hev] with u hu
  exact ofEndpoints_eq_wordDiagram M.up w _ fun j b j' b' => (hu (j, b) (j', b')).trans
    (h.presents.edgeParam_le_edgeParam_iff hτ (alive_foot ha (j, b)) (alive_foot ha (j', b')))

/-- A chord from an edge of the knot to its copy is isolated, for all copies near the knot. -/
theorem eventually_hasIsolatedChord (h : Approaches K M s K' ζ η C) (hτ : StrictAnti τ)
    (ha : ∀ j, M.Alive (w j).1 (τ j) ∧ M.Alive (w j).2 (τ j)) {j : Fin m}
    (hj : (w j).1 = (w j).2) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), (mixedDiagram K (K' u) s w τ).HasIsolatedChord := by
  classical
  set a : ℝ := edgeParam K s (w j).1 (τ j) with ha'
  have hfoot : ∀ b, edgeParam K s (foot w (j, b)) (τ j) = a := by
    intro b
    cases b
    · rfl
    · change edgeParam K s (w j).2 (τ j) = a
      rw [← hj]
  -- an interval around the foot without other feet
  obtain ⟨r, hr, hle⟩ := Finite.exists_pos_forall_le (f := fun p : Fin m × Bool =>
    if p.1 = j then 1 else |edgeParam K s (foot w p) (τ p.1) - a| / 2) fun p => by
      by_cases hp : p.1 = j
      · rw [if_pos hp]
        exact one_pos
      · rw [if_neg hp]
        have h1 := edgeParam_ne h.presents hτ ha (p := p) (q := (j, false)) hp
        exact half_pos (abs_pos.2 (sub_ne_zero.2 h1))
  have hev : ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ p : Fin m × Bool,
      |(bif p.2 then edgeParam (K' u) s (w p.1).2 (τ p.1) else edgeParam K s (w p.1).1 (τ p.1)) -
        edgeParam K s (foot w p) (τ p.1)| < r := by
    refine Filter.eventually_all.2 fun p => ?_
    filter_upwards [(h.tendsto_feet ha p).eventually (Metric.ball_mem_nhds _ hr)] with u hu
    rwa [Real.dist_eq] at hu
  filter_upwards [hev] with u hu
  set x : Fin m → Bool → ℝ := fun i b =>
    bif b then edgeParam (K' u) s (w i).2 (τ i) else edgeParam K s (w i).1 (τ i) with hx
  have hin : ∀ b, a - r < x j b ∧ x j b < a + r := by
    intro b
    have h1 := abs_lt.1 (hu (j, b))
    rw [hfoot b] at h1
    change -r < x j b - a ∧ x j b - a < r at h1
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hout : ∀ i b, i ≠ j → a - r < x i b → x i b < a + r → False := by
    intro i b hi hz1 hz2
    have h3 := hu (i, b)
    have h4 := hle (i, b)
    rw [if_neg hi] at h4
    change |x i b - edgeParam K s (foot w (i, b)) (τ i)| < r at h3
    have h5 : |x i b - a| ≤ r := abs_le.2 ⟨by linarith, by linarith⟩
    have h6 := abs_sub_le (edgeParam K s (foot w (i, b)) (τ i)) (x i b) a
    rw [abs_sub_comm _ (x i b)] at h6
    change r ≤ |edgeParam K s (foot w (i, b)) (τ i) - a| / 2 at h4
    linarith
  exact hasIsolatedChord_of_near (x := x) hin hout

/-- **The integral of a word of chords between a knot and copies of it tends to the integral of the
word**, with the values `g D` at the chord diagrams `D` as coefficients, if `g` vanishes at the
diagrams with an isolated chord; it tends to zero if a chord joins an edge to its copy. -/
theorem tendsto_integral (h : Approaches K M s K' ζ η C) (w : Fin m → Fin M.c × Fin M.c)
    {g : OnCircles 1 → ℂ} (hg : ∀ D, D.HasIsolatedChord → g D = 0) :
    Tendsto (fun u => ∫ τ in {τ : Fin m → ℝ | StrictAnti τ},
        mixedIntegrand M (ζ u) w τ * g (mixedDiagram K (K' u) s w τ)) (𝓝[>] 0)
      (𝓝 (if ∀ j, (w j).1 ≠ (w j).2 then M.wordIntegral w * g (wordDiagram M.up w) else 0)) := by
  classical
  -- the coefficients are bounded
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ D : OnCircles 1, D.order = m → ‖g D‖ ≤ B := by
    obtain ⟨B, hB⟩ := ((OnCircles.finite_order 1 m).image fun D => ‖g D‖).bddAbove
    exact ⟨B, fun D hD => hB ⟨D, hD, rfl⟩⟩
  have hB0 : 0 ≤ B := by
    have h1 := hB (wordDiagram M.up w) (order_ofEndpoints _)
    exact (norm_nonneg _).trans h1
  -- the majorant
  obtain ⟨δ, hδ, hguard⟩ := exists_guard h.presents h.morse h.eta_pos
  obtain ⟨Φ, hΦ, hΦ0, hle⟩ := exists_majorant h.morse h.bound_nonneg hδ w
  have hlim : (if ∀ j, (w j).1 ≠ (w j).2 then M.wordIntegral w * g (wordDiagram M.up w) else 0) =
      ∫ τ in {τ : Fin m → ℝ | StrictAnti τ},
        if ∀ j, (w j).1 ≠ (w j).2 then M.wordIntegrand w τ * g (wordDiagram M.up w) else 0 := by
    by_cases hw : ∀ j, (w j).1 ≠ (w j).2
    · simp only [if_pos hw]
      rw [integral_mul_const]
      rfl
    · simp only [if_neg hw, integral_zero]
  rw [hlim]
  refine tendsto_integral_filter_of_dominated_convergence (fun τ => Φ τ * B) ?_ ?_
    (hΦ.mul_const B) ?_
  · filter_upwards [h.presents_copy] with u hu
    exact ((measurable_mixedIntegrand h.presents hu w).mul
      (measurable_mixedDiagram h.presents hu w g)).aestronglyMeasurable
  · filter_upwards [h.presents_copy, h.height_eq, h.form_le] with u hP' hK hC
    refine (ae_restrict_iff' (measurableSet_strictAnti m)).2 (Eventually.of_forall fun τ hτ => ?_)
    by_cases ha : ∀ j, M.Alive (w j).1 (τ j) ∧ M.Alive (w j).2 (τ j)
    · by_cases hD : (mixedDiagram K (K' u) s w τ).HasIsolatedChord
      · rw [hg _ hD, mul_zero, norm_zero]
        exact mul_nonneg (hΦ0 τ) hB0
      · rw [norm_mul]
        refine mul_le_mul ?_ (hB _ (order_ofEndpoints _)) (norm_nonneg _) (hΦ0 τ)
        have h1 := hle τ ha (hguard (K' u) (ζ u) hP' hK w τ hτ ha hD)
          (fun j => ‖mixedForm M (ζ u) (w j) (τ j)‖) (fun j => norm_nonneg _)
          fun j => hC (w j).1 (w j).2 (τ j) (ha j).1 (ha j).2
        refine le_trans (le_of_eq ?_) h1
        unfold mixedIntegrand
        rw [norm_prod]
        exact Finset.prod_congr rfl fun j _ => by rw [if_pos (ha j)]
    · have h0 : mixedIntegrand M (ζ u) w τ = 0 := by
        rw [not_forall] at ha
        obtain ⟨j, hj⟩ := ha
        exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
      rw [h0, zero_mul, norm_zero]
      exact mul_nonneg (hΦ0 τ) hB0
  · refine (ae_restrict_iff' (measurableSet_strictAnti m)).2 (Eventually.of_forall fun τ hτ => ?_)
    by_cases ha : ∀ j, M.Alive (w j).1 (τ j) ∧ M.Alive (w j).2 (τ j)
    · by_cases hw : ∀ j, (w j).1 ≠ (w j).2
      · rw [if_pos hw]
        refine Tendsto.mul ?_ ?_
        · unfold mixedIntegrand wordIntegrand
          refine tendsto_finsetProd _ fun j _ => ?_
          simp only [if_pos (ha j)]
          exact h.tendsto_form _ _ _ (hw j) (ha j).1 (ha j).2
        · refine tendsto_nhds_of_eventually_eq ?_
          filter_upwards [h.eventually_mixedDiagram_eq hτ ha hw] with u hu
          rw [hu]
      · rw [if_neg hw]
        rw [not_forall] at hw
        obtain ⟨j, hj⟩ := hw
        refine tendsto_nhds_of_eventually_eq ?_
        filter_upwards [h.eventually_hasIsolatedChord hτ ha (not_not.1 hj)] with u hu
        rw [hg _ hu, mul_zero]
    · rw [not_forall] at ha
      obtain ⟨j, hj⟩ := ha
      have h0 : M.wordIntegrand w τ = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
      rw [h0, zero_mul, ite_self]
      refine tendsto_nhds_of_eventually_eq (Eventually.of_forall fun u => ?_)
      have h1 : mixedIntegrand M (ζ u) w τ = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
      rw [h1, zero_mul]

end Approaches

end Pushoff

end Kontsevich

end
