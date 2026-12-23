/-
The boundary arcs of a punctured disc have classes on the conormal torus.
-/
import Canon.Lemmas.KnotContact.DiscWeight.Coordinates
import Canon.Lemmas.KnotContact.TorusCoordinates
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Lifting

/-!
# Every disc has arc classes

The boundary of a disc tends to the ends of the chords.  So it has continuous coordinates on the
conormal torus, with limits at the punctures, which differ from given coordinates of the ends of the
chords by whole turns.

## Main results

* `KnotContact.ConeDisc.tendsto_boundary_lift`: the limits of the boundary at the punctures.
* `KnotContact.ConeDisc.exists_hasArcClasses`
-/

open Set Filter Topology

noncomputable section

namespace KnotContact.ConeDisc

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase} {N : ℝ → Space}

/-- The pairs of whole turns. -/
def turnPairs : AddSubgroup (Fin 2 → ℝ) :=
  AddSubgroup.pi univ fun _ => AddSubgroup.zmultiples (2 * Real.pi)

theorem mem_turnPairs {v : Fin 2 → ℝ} :
    v ∈ turnPairs ↔ ∀ j, ∃ m : ℤ, v j = m * (2 * Real.pi) := by
  simp [turnPairs, AddSubgroup.mem_pi, AddSubgroup.mem_zmultiples_iff, eq_comm]

/-- The coordinates of the conormal torus are angles. -/
theorem isAngleMap_torusPoint (hN : IsSeifertNormal K N) :
    IsAngleMap (fun v : Fin 2 → ℝ => torusPoint K N (v 0) (v 1)) turnPairs where
  continuous := by
    have hcross : Continuous fun q : Space × Space => cross q.1 q.2 := by
      simp only [cross, crossProduct]
      fun_prop
    have hd : Continuous (deriv (K 0)) := (K.contDiff 0).continuous_deriv (by simp)
    have hT : Continuous (unitTangent K) :=
      (hd.norm.inv₀ fun s => norm_ne_zero_iff.2 (K.deriv_ne_zero 0 s)).smul hd
    have hK := (K.contDiff 0).continuous
    have hN' := hN.contDiff.continuous
    have h : Continuous fun v : Fin 2 → ℝ => cross (unitTangent K (v 0)) (N (v 0)) :=
      hcross.comp ((hT.comp (continuous_apply 0)).prodMk (hN'.comp (continuous_apply 0)))
    exact (hK.comp (continuous_apply 0)).prodMk
      (((Real.continuous_cos.comp (continuous_apply 1)).smul (hN'.comp (continuous_apply 0))).add
        ((Real.continuous_sin.comp (continuous_apply 1)).smul h))
  eq_iff {v w} := by
    rw [mem_turnPairs]
    constructor
    · intro h
      obtain ⟨m, n, hm, hn⟩ := exists_int_of_torusPoint_eq hN h.symm
      exact Fin.forall_fin_two.2 ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    · intro h
      obtain ⟨m, hm⟩ := h 0
      obtain ⟨n, hn⟩ := h 1
      have h₀ : w 0 = v 0 + m * (2 * Real.pi) := by linarith [hm, Pi.sub_apply w v 0]
      have h₁ : w 1 = v 1 + n * (2 * Real.pi) := by linarith [hn, Pi.sub_apply w v 1]
      have hper : Function.Periodic (deriv (K 0)) (2 * Real.pi) := fun t => by
        rw [← deriv_comp_add_const, show (fun y => K 0 (y + 2 * Real.pi)) = K 0 from
          funext (K.periodic 0)]
      simp only [torusPoint, unitTangent, h₀, h₁, (K.periodic 0).int_mul m (v 0),
        hN.periodic.int_mul m (v 0), hper.int_mul m (v 0), Real.cos_add_int_mul_two_pi,
        Real.sin_add_int_mul_two_pi]
  exists_int _ h := mem_turnPairs.1 h
  mem m := mem_turnPairs.2 fun j => ⟨2 * m j, by push_cast; ring⟩

/-- Along the boundary near a puncture the map tends to an end of the chord, `θ` being the argument
of the boundary there. -/
private theorem tendsto_chordEnd {u : ℂ → Phase} {x σ : ℝ} {c : ReebChord K}
    (h : IsAsymptoticTo u x σ c) {F : Filter ℝ} {θ : ℝ}
    (hF : ∀ R : ℝ, ∀ᶠ t : ℝ in F, t ≠ x ∧ R ≤ σ * Real.log |t - x|)
    (hθ : ∀ᶠ t : ℝ in F, ((t - x : ℝ) : ℂ).arg = θ) :
    Tendsto (fun t : ℝ => ((u t).1, direction (u t))) F
      (𝓝 (c.start.1 + (θ / Real.pi * c.length) • c.start.2, c.start.2)) := by
  have hF' (R : ℝ) : ∀ᶠ z : ℂ in map (fun t : ℝ => (t : ℂ)) F,
      0 ≤ (z - x).im ∧ z ≠ (x : ℂ) ∧ R ≤ σ * Real.log ‖z - x‖ := by
    refine eventually_map.2 ((hF R).mono fun t ht => ⟨by simp, by exact_mod_cast ht.1, ?_⟩)
    rw [← Complex.ofReal_sub, Complex.norm_real]
    exact ht.2
  refine Tendsto.prodMk_nhds ?_ (tendsto_map'_iff.1 (tendsto_direction h hF'))
  obtain ⟨a, -, hd⟩ := h
  obtain ⟨δ, hδ, C, R, hC⟩ := hd 0
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun t =>
    norm_nonneg _) (g := fun t : ℝ => C * Real.exp (-δ * (σ * Real.log |t - x|))) ?_ ?_)
  · filter_upwards [hF R, hθ] with t ⟨h1, h2⟩ h3
    obtain ⟨hm, he, hre⟩ := exists_log_near (z := ((t - x : ℝ) : ℂ)) (by simp)
      (by exact_mod_cast sub_ne_zero.2 h1)
    rw [Complex.norm_real, Real.norm_eq_abs] at hre
    have := hC _ hm (by rw [hre]; exact h2)
    rw [norm_iteratedFDerivWithin_zero, Prod.norm_def, he, hre, ← Complex.ofReal_add,
      add_sub_cancel] at this
    refine le_trans (le_of_eq ?_) ((le_max_left _ _).trans this)
    simp only [chordCylinder, Complex.log_im, h3]
  · have ht : Tendsto (fun t : ℝ => σ * Real.log |t - x|) F atTop :=
      tendsto_atTop.2 fun R => (hF R).mono fun z hz => hz.2
    simpa using ((Real.tendsto_exp_atBot.comp
      (ht.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul C)

/-- **The boundary of a disc, projected to the lift, runs between the ends of its chords.** -/
theorem tendsto_boundary_lift (D : ConeDisc K J) :
    Tendsto (fun t : ℝ => ((D.toFun t).1, direction (D.toFun t))) atTop (𝓝 D.positive.start) ∧
      Tendsto (fun t : ℝ => ((D.toFun t).1, direction (D.toFun t))) atBot (𝓝 D.positive.finish) ∧
      ∀ i, Tendsto (fun t : ℝ => ((D.toFun t).1, direction (D.toFun t))) (𝓝[<] D.puncture i)
          (𝓝 (D.negative i).finish) ∧
        Tendsto (fun t : ℝ => ((D.toFun t).1, direction (D.toFun t))) (𝓝[>] D.puncture i)
          (𝓝 (D.negative i).start) := by
  have hstart {x σ : ℝ} {c : ReebChord K} (h : IsAsymptoticTo D.toFun x σ c) {F : Filter ℝ}
      (hF : ∀ R : ℝ, ∀ᶠ t : ℝ in F, x < t ∧ R ≤ σ * Real.log |t - x|) :
      Tendsto (fun t : ℝ => ((D.toFun t).1, direction (D.toFun t))) F (𝓝 c.start) := by
    have := tendsto_chordEnd h (θ := 0) (fun R => (hF R).mono fun t ht => ⟨ht.1.ne', ht.2⟩)
      ((hF 0).mono fun t ht => Complex.arg_ofReal_of_nonneg (sub_nonneg.2 ht.1.le))
    rwa [zero_div, zero_mul, zero_smul, add_zero] at this
  have hfinish {x σ : ℝ} {c : ReebChord K} (h : IsAsymptoticTo D.toFun x σ c) {F : Filter ℝ}
      (hF : ∀ R : ℝ, ∀ᶠ t : ℝ in F, t < x ∧ R ≤ σ * Real.log |t - x|) :
      Tendsto (fun t : ℝ => ((D.toFun t).1, direction (D.toFun t))) F (𝓝 c.finish) := by
    have := tendsto_chordEnd h (θ := Real.pi) (fun R => (hF R).mono fun t ht => ⟨ht.1.ne, ht.2⟩)
      ((hF 0).mono fun t ht => Complex.arg_ofReal_of_neg (sub_neg.2 ht.1))
    rwa [div_self Real.pi_ne_zero, one_mul] at this
  have hfar {R t : ℝ} (h : Real.exp R < |t - 0|) : R ≤ 1 * Real.log |t - 0| := by
    rw [one_mul]
    exact (Real.le_log_iff_exp_le ((Real.exp_pos R).trans h)).2 h.le
  have hnear {R t x : ℝ} (h₀ : t ≠ x) (h : |t - x| < Real.exp (-R)) :
      R ≤ -1 * Real.log |t - x| := by
    have := (Real.log_le_iff_le_exp (abs_pos.2 (sub_ne_zero.2 h₀))).2 h.le
    linarith
  refine ⟨hstart D.asymptotic_positive fun R => ?_, hfinish D.asymptotic_positive fun R => ?_,
    fun i => ⟨hfinish (D.asymptotic_negative i) fun R => ?_,
      hstart (D.asymptotic_negative i) fun R => ?_⟩⟩
  · filter_upwards [eventually_gt_atTop (Real.exp R)] with t ht
    have h₀ := (Real.exp_pos R).trans ht
    exact ⟨h₀, hfar (by rwa [sub_zero, abs_of_pos h₀])⟩
  · filter_upwards [eventually_lt_atBot (-Real.exp R)] with t ht
    have h₀ : t < 0 := ht.trans (neg_lt_zero.2 (Real.exp_pos R))
    exact ⟨h₀, hfar (by rw [sub_zero, abs_of_neg h₀]; linarith)⟩
  · filter_upwards [Ioo_mem_nhdsLT (sub_lt_self (D.puncture i) (Real.exp_pos (-R)))] with t ht
    exact ⟨ht.2, hnear ht.2.ne (by rw [abs_of_neg (sub_neg.2 ht.2)]; linarith [ht.1])⟩
  · filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right (D.puncture i) (Real.exp_pos (-R)))]
      with t ht
    exact ⟨ht.1, hnear ht.1.ne' (by rw [abs_of_pos (sub_pos.2 ht.1)]; linarith [ht.2])⟩

/-- Off the punctures the boundary, projected to the lift, is continuous and on the lift. -/
theorem continuousAt_boundary_lift (D : ConeDisc K J) {s : ℝ} (hs : ∀ i, s ≠ D.puncture i) :
    ContinuousAt (fun t : ℝ => ((D.toFun t).1, direction (D.toFun t))) s ∧
      ((D.toFun s).1, direction (D.toFun s)) ∈ unitConormal K := by
  have hs' : (s : ℂ) ∈ puncturedHalf D.puncture := ⟨by simp, fun i => by exact_mod_cast hs i⟩
  have hc : ContinuousAt (fun t : ℝ => D.toFun t) s :=
    (D.contDiffOn.continuousOn _ hs').tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨Complex.continuous_ofReal.tendsto s, (eventually_all.2 fun i =>
        isOpen_ne.mem_nhds (hs i)).mono fun t ht => ⟨by simp, fun i => by exact_mod_cast ht i⟩⟩)
  obtain ⟨h₀, t, ht, ho⟩ := D.boundary s hs
  exact ⟨hc.fst.prodMk ((hc.snd.norm.inv₀ (norm_ne_zero_iff.2 (D.fibre_ne_zero _ hs'))).smul
    hc.snd), t, ht, by simp [direction, norm_smul, h₀], by simp [direction, inner_smul_left, ho]⟩

/-- **Every disc has arc classes.** -/
theorem exists_hasArcClasses (D : ConeDisc K J) (hN : IsSeifertNormal K N)
    (path : ∀ c, CappingCoord K N c) : ∃ A, D.HasArcTurns hN path A := by
  have hΦ := isAngleMap_torusPoint hN
  set Φ : (Fin 2 → ℝ) → Phase := fun v => torusPoint K N (v 0) (v 1)
  set f : ℝ → Phase := fun t => ((D.toFun t).1, direction (D.toFun t))
  -- the boundary tends to the ends of the chords
  have hstart (c : ReebChord K) : Φ (path c).startAngles = c.start := (path c).torusPoint_start
  have hfinish (c : ReebChord K) : Φ (path c).finishAngles = c.finish := (path c).torusPoint_finish
  obtain ⟨htop, hbot, hlr⟩ := D.tendsto_boundary_lift
  simp only [← hstart, ← hfinish] at htop hbot hlr
  -- so it has coordinates with limits there
  have hf (s : ℝ) (hs : ∀ i, s ≠ D.puncture i) : ContinuousAt f s ∧ f s ∈ range Φ := by
    obtain ⟨hc, hm⟩ := D.continuousAt_boundary_lift hs
    obtain ⟨a, ha⟩ := exists_torusPoint hN hm
    exact ⟨hc, ![a.1, a.2], ha⟩
  obtain ⟨L, top, bot, left, right, hL, hLtop, hLbot, hLlr⟩ := hΦ.exists_lifts
    D.puncture_strictMono hf hbot htop hlr
  -- which differ from those of the capping paths by whole turns
  have hlim {F : Filter ℝ} [F.NeBot] (hF : F ≤ cofinite) {v w : Fin 2 → ℝ}
      (hv : Tendsto L F (𝓝 v)) (hw : Tendsto f F (𝓝 (Φ w))) (l : Fin 2) :
      ∃ m : ℤ, v l - w l = m * (2 * Real.pi) := by
    have hs : ∀ᶠ s in F, ∀ i, s ≠ D.puncture i :=
      eventually_all.2 fun i => hF (finite_singleton (D.puncture i)).compl_mem_cofinite
    exact mem_turnPairs.1 (hΦ.eq_iff.1 (tendsto_nhds_unique hw
      (((hΦ.continuous.tendsto v).comp hv).congr' (hs.mono fun s hs => (hL s hs).2)))) l
  have h₁ (j : Fin (D.arity + 1)) (l : Fin 2) : ∃ m : ℤ,
      (Fin.cons bot right : Fin (D.arity + 1) → Fin 2 → ℝ) j l -
        (Fin.cons (path D.positive).finishAngles fun i => (path (D.negative i)).startAngles :
          Fin (D.arity + 1) → Fin 2 → ℝ) j l = m * (2 * Real.pi) := by
    induction j using Fin.cases with
    | zero => exact hlim atBot_le_cofinite hLbot hbot l
    | succ i =>
      exact hlim ((nhdsGT_le_nhdsNE _).trans (nhdsNE_le_cofinite _)) (hLlr i).2 (hlr i).2 l
  have h₂ (j : Fin (D.arity + 1)) (l : Fin 2) : ∃ m : ℤ,
      (Fin.snoc left top : Fin (D.arity + 1) → Fin 2 → ℝ) j l -
        (Fin.snoc (fun i => (path (D.negative i)).finishAngles) (path D.positive).startAngles :
          Fin (D.arity + 1) → Fin 2 → ℝ) j l = m * (2 * Real.pi) := by
    induction j using Fin.lastCases with
    | last => simpa using hlim atTop_le_cofinite hLtop htop l
    | cast i =>
      simpa using hlim ((nhdsLT_le_nhdsNE _).trans (nhdsNE_le_cofinite _)) (hLlr i).1 (hlr i).1 l
  choose m hm using h₁
  choose n hn using h₂
  refine ⟨fun j l => n j l - m j l, L, top, bot, left, right, hL, hLtop, hLbot, hLlr, fun j l => ?_⟩
  push_cast
  linarith [hm j l, hn j l]

end KnotContact.ConeDisc

end
