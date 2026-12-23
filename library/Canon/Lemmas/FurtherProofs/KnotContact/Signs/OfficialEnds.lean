/-
The linearised equations of discs tend at the ends to the operators of their chords.
-/
import Canon.Lemmas.KnotContact.MorseChords
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.TwoEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.CobordismGauge
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Images
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Naturality
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Targets
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ChordEnds

/-!
# The ends of the linearised equations of discs

At each of its punctures the linearised equation of a disc tends to the capping operators of the
chord there, or to the cocapping ones if the puncture is finite and positive.  So these operators
can be glued in.

## Main results

* `KnotContact.IsDisc.hasEnds`: the discs on a link.
* `KnotContact.Cobordism.hasEnds`, `KnotContact.Cobordism.hasEnds_turn`: the discs of a short
  cobordism.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- A Lagrangian frame is totally real in every complex frame. -/
theorem FramedTarget.IsComplex.linearIndependent_inverse {T : FramedTarget} (hT : T.IsComplex)
    {y : Phase} (hy : y.2 ≠ 0) (hJ : IsTamed (T.acs y)) {N : (Fin 3 → ℝ) →L[ℝ] Phase}
    (hN : Function.Injective N) (hL : ∀ e e', liouvillePairing (N e) (N e') = 0) :
    LinearIndependent ℂ fun i => (T.frame y).inverse (N (Pi.single i 1)) := by
  refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
  have h1 (v : Fin 3 → ℝ) : N v = ∑ i, v i • N (Pi.single i 1) := by
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp
  have h2 : complexify T.acs (fun _ => N) y g = T.frame y 0 := by
    rw [← hg, map_sum, complexify_apply, h1, h1, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h3 (v : Vec) : g i • v = (g i).re • v + (g i).im • Complex.I • v := by
      ext j
      simp [← mul_assoc, ← add_mul, Complex.re_add_im]
    rw [h3, map_add, map_smul, map_smul, map_smul, hT.map_I_smul y hy,
      (hT.isInvertible hy).self_apply_inverse]
  exact congrFun ((bijective_complexify (N := fun _ => N) hJ hN hL).injective
    (h2.trans ((map_zero _).trans (map_zero _).symm))) i

variable {k : ℕ} {x : Fin k → ℝ} {u : ℂ → Phase} {top : EndOperator} {E : Fin k → EndOperator}

section Chord

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}

theorem LinkChord.cylinder_zero (c : LinkChord K p) (b : Bool) :
    c.cylinder b 0 = bif b then c.finish else c.start := by
  cases b <;> simp [LinkChord.cylinder, flowCylinder, LinkChord.finish, reebFlow]

theorem LinkChord.cylinder_pi (c : LinkChord K p) (b : Bool) :
    c.cylinder b (Real.pi * Complex.I) = bif b then c.start else c.finish := by
  cases b <;> simp [LinkChord.cylinder, flowCylinder, LinkChord.finish, reebFlow]

/-- **The end of a linearised equation.**  Near an end of a disc a diffeomorphism `L` carries the
target to that of a link, and the disc to a map that is asymptotic to the chord `c`.  Then the
linearised equation tends to the operators of this chord. -/
theorem IsDisc.hasEnd {M : Set Phase} {T : FramedTarget} {v : ℂ → Phase} {ends : Fin k → ℂ → Phase}
    {r : Vec} (hu : IsDisc M T.acs x u v ends) (hT : T.IsComplex) (hp : ∀ s, K 0 s ≠ p)
    {c : LinkChord K p} {b : Bool} {C : EndOperator}
    (hC : bif b then IsCocapping J c C else IsCapping J c C) {L : Phase → Phase}
    (hL : ContDiff ℝ ∞ L) {Ω : Set Phase} (hΩ : IsOpen Ω)
    (h0 : ∀ y ∈ Ω, y.2 ≠ 0 ∧ (L y).2 ≠ 0)
    (hJL : ∀ y ∈ Ω, (J (L y)).comp (fderiv ℝ L y) = (fderiv ℝ L y).comp (T.acs y))
    (hF : ∀ y ∈ Ω, complexFrame J (L y) = (fderiv ℝ L y).comp (T.frame y))
    (hB : ∀ y ∈ Ω, y ∈ M → L y ∈ conormalCone K ∪ fibreCone p ∧
      linkFrame K p (L y) = (fderiv ℝ L y).comp (T.boundary y)) {a σ R : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hR : ∀ w ∈ endStrip, R ≤ σ * w.re → u (a + Complex.exp w) ∈ Ω)
    (h : IsAsymptoticToCylinder (fun z => L (u z)) a σ (c.cylinder b)) :
    (T.problem x u r).HasEnd a σ C := by
  obtain ⟨hJ, R', hR'⟩ : IsCylindrical J ∧ ∃ R, C.IsStaticBeyond J (c.cylinder b)
      (linkCondition K p J (c.cylinder b 0))
        (linkCondition K p J (c.cylinder b (Real.pi * Complex.I))) R := by
    rw [c.cylinder_zero, c.cylinder_pi]
    cases b
    exacts [hC.2.1, hC.2.2.1]
  obtain ⟨R₀, hx, hus⟩ := hu.exists_contDiffOn_exp a (σ := σ)
    (by rcases hσ with rfl | rfl <;> simp)
  refine DiscProblem.hasEnd_of_isAsymptoticToCylinder (R := max R R₀) hJ hp (c.isCylinderMap b)
    (c.fderiv_cylinder hJ b) ?_ ?_ hσ (hL.comp_contDiffOn (hus.mono fun w hw => ⟨hw.1,
      (le_max_right _ _).trans hw.2⟩)) h (fun w hw hw' => ?_) (fun s t ht hs => ?_) hR'
  · rw [c.cylinder_zero]
    cases b
    exacts [Compactness.union_subset_union c.start_mem, Compactness.union_subset_union c.finish_mem]
  · rw [c.cylinder_pi]
    cases b
    exacts [Compactness.union_subset_union c.finish_mem, Compactness.union_subset_union c.start_mem]
  · have hz := hx w hw ((le_max_right _ _).trans hw'.le)
    have hz' := hR w hw ((le_max_left _ _).trans hw'.le)
    refine ⟨(h0 _ hz').2, ?_⟩
    have hn := hΩ.mem_nhds hz'
    have hd : DifferentiableWithinAt ℝ u upperHalf (a + Complex.exp w) :=
      ((hu.contDiffOn _ hz).mono_of_mem_nhdsWithin
        (puncturedHalf_mem_nhdsWithin hz)).differentiableWithinAt (by simp)
    exact (FramedTarget.termOn_comp (T' := linkTarget K p J) hT (isComplex_linkTarget hJ)
      (uniqueDiffOn_upperHalf _ hz.1) hd (h0 _ hz').1 (h0 _ hz').2 hL.contDiffAt
      (mem_of_superset hn hJL) (mem_of_superset hn hF) (hu.holomorphic _ hz)).symm
  · obtain ⟨w, hw, hw', hsw⟩ : ∃ w ∈ endStrip, max R R₀ ≤ σ * w.re ∧
        (s : ℂ) = a + Complex.exp w := by
      have hπ := Real.pi_pos.le
      rcases (abs_eq (Real.exp_pos t).le).1 hs with h1 | h1
      · refine ⟨t, ⟨by simp, by simpa using hπ⟩, by simpa using ht.le, ?_⟩
        rw [← Complex.ofReal_exp, ← h1]
        simp
      · refine ⟨t + Real.pi * Complex.I, ⟨by simpa using hπ, by simp⟩, by simpa using ht.le, ?_⟩
        rw [Complex.exp_add_pi_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_neg, ← h1]
        simp
    have hz := hx w hw ((le_max_right _ _).trans hw')
    have hz' := hR w hw ((le_max_left _ _).trans hw')
    rw [← hsw] at hz hz'
    obtain ⟨h1, h2⟩ := hB _ hz' (hu.boundary s fun i hi => hz.2 i (congrArg _ hi))
    refine ⟨h1, ContinuousLinearMap.ext fun e => ?_⟩
    have h3 := (isComplex_linkTarget (K := K) (p := p) hJ).isInvertible (h0 _ hz').2
    refine (h3.inverse_apply_eq.2 ?_).symm
    change linkFrame K p (L (u s)) e =
      complexFrame J (L (u s)) ((T.frame (u s)).inverse (T.boundary (u s) e))
    rw [h2, hF _ hz', ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      (hT.isInvertible (h0 _ hz').1).self_apply_inverse]

end Chord

/-- The linearised equation of a disc has ends if it has each of them. -/
theorem IsDisc.hasEnds_of_hasEnd {M : Set Phase} {T : FramedTarget} {v : ℂ → Phase}
    {ends : Fin k → ℂ → Phase} {r : Vec} (hu : IsDisc M T.acs x u v ends) (hT : T.IsComplex)
    (hJ : ∀ y : Phase, y.2 ≠ 0 → IsTamed (T.acs y)) {N : Phase → (Fin 3 → ℝ) →L[ℝ] Phase}
    (hNs : ContDiffOn ℝ ∞ N {y | y.2 ≠ 0}) (hN : ∀ y ∈ M, T.boundary y = N y)
    (hi : ∀ y ∈ M, Function.Injective (N y))
    (hL : ∀ y ∈ M, ∀ e e', liouvillePairing (N y e) (N y e') = 0)
    (hs : ∀ i, ∀ᶠ z in 𝓝 (x i : ℂ), z ∈ puncturedHalf x → ∀ᶠ c : ℝ in 𝓝 1, ∀ v,
      T.acs (scaleFibre c (u z)) (scaleFibre c v) = scaleFibre c (T.acs (u z) v))
    (htop : (T.problem x u r).HasEnd 0 1 top)
    (hE : ∀ i, (T.problem x u r).HasEnd (x i) (-1) (E i)) : (T.problem x u r).HasEnds top E := by
  have hreal {s : ℝ} (hs : ∀ i, s ≠ x i) : (s : ℂ) ∈ puncturedHalf x :=
    ⟨by simp, fun i h => hs i (Complex.ofReal_injective h)⟩
  have hfr (s : ℝ) (hs : ∀ i, s ≠ x i) :
      T.boundaryFrame u s = (T.frame (u s)).inverse.comp (N (u s)) := by
    rw [FramedTarget.boundaryFrame, hN _ (hu.boundary s hs)]
  refine ⟨(((hT.contDiffOn_inverse contDiffOn_id fun _ h => h).clm_comp hNs).comp
    (hu.contDiffOn.comp Complex.ofRealCLM.contDiff.contDiffOn fun s (hs : ∀ i, s ≠ x i) =>
      hreal hs) fun s (hs : ∀ i, s ≠ x i) => hu.fibre_ne_zero _ (hreal hs)).congr hfr,
    fun s hs => ?_, htop, hE, hu.exists_image_eq_zero hT hs⟩
  have h0 := hu.fibre_ne_zero _ (hreal hs)
  have h1 := hu.boundary s hs
  change LinearIndependent ℂ fun i => T.boundaryFrame u s (Pi.single i 1)
  rw [hfr s hs]
  exact hT.linearIndependent_inverse h0 (hJ _ h0) (hi _ h1) (hL _ h1)

/-- **The ends of the linearised equation** of a disc on a link are those of the operators of its
chords, also if the disc is turned about. -/
theorem IsDisc.hasEnds {K : SpaceKnot} {p : Space} {T : FramedTarget} {L : Set Phase}
    {a : LinkChord K p} {b : Fin k → LinkChord K p} {s₀ : Bool} {s : Fin k → Bool}
    (hT : T.frame = complexFrame T.acs) (hL : L ⊆ conormalCone K ∪ fibreCone p)
    (hb : ∀ y ∈ L, T.boundary y = linkFrame K p y) (h : HasMorseLinkChords K p)
    (hu : IsDisc L T.acs x u (a.cylinder s₀) fun i => (b i).cylinder (s i))
    (htop : bif s₀ then IsCocapping T.acs a top else IsCapping T.acs a top)
    (hE : ∀ i, bif s i then IsCocapping T.acs (b i) (E i) else IsCapping T.acs (b i) (E i)) :
    (T.problem x u (a.radial T.acs)).HasEnds top E := by
  have hJ : IsCylindrical T.acs := by
    cases s₀
    exacts [htop.2.1.1, htop.2.2.1.1]
  have hTc : T.IsComplex := (isComplex_linkTarget (K := K) (p := p) hJ).congr rfl hT
  obtain ⟨V⟩ := nonempty_linkField h.notMem
  obtain ⟨N, hNs, -, hN⟩ := exists_linkFrame_extension h.notMem
  have hV {y : Phase} (hy : y ∈ L) : y.2 ≠ 0 ∧ ∃ A : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ, A.det < 0 ∧
      N y = (V.frame y).comp A :=
    ⟨(hL hy).elim And.left And.right, hN y (hL hy) ▸ V.exists_linkFrame_eq (hL hy)⟩
  have hend (y σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (c : LinkChord K p) (b' : Bool) (C : EndOperator)
      (hC : bif b' then IsCocapping T.acs c C else IsCapping T.acs c C)
      (ha : IsAsymptoticToCylinder u y σ (c.cylinder b')) :
      (T.problem x u (a.radial T.acs)).HasEnd y σ C := by
    obtain ⟨R, hR, -⟩ := hu.exists_contDiffOn_exp y (σ := σ)
      (by rcases hσ with rfl | rfl <;> simp)
    exact hu.hasEnd hTc h.notMem hC (L := id) contDiff_id
      (isOpen_ne_fun continuous_snd continuous_const) (fun y hy => ⟨hy, hy⟩)
      (fun y _ => by rw [fderiv_id]; rfl) (fun y _ => by rw [fderiv_id, hT]; rfl)
      (fun y _ hy => ⟨hL hy, by rw [fderiv_id, hb y hy]; rfl⟩) hσ
      (fun w hw hw' => hu.fibre_ne_zero _ (hR w hw hw')) ha
  refine hu.hasEnds_of_hasEnd hTc (fun _ => hJ.isTamed) hNs
    (fun y hy => (hb y hy).trans (hN y (hL hy)).symm) (fun y hy => ?_) (fun y hy e e' => ?_)
      (fun i => .of_forall fun z hz => (eventually_gt_nhds one_pos).mono fun c hc =>
        hJ.apply_scale _ c (hu.fibre_ne_zero z hz) hc)
          (hend 0 1 (.inl rfl) a s₀ top htop hu.asymptotic_top)
            fun i => hend (x i) (-1) (.inr rfl) (b i) (s i) (E i) (hE i) (hu.asymptotic i)
  · obtain ⟨h0, A, hA, h1⟩ := hV hy
    rw [h1]
    exact (V.injective_frame h0).comp (LinearMap.equivOfDetNeZero A.toLinearMap hA.ne).injective
  · obtain ⟨h0, A, hA, h1⟩ := hV hy
    rw [h1]
    exact V.liouvillePairing_frame _ _ _

/-- What holds at the end of the strip at a point holds near the point. -/
theorem eventually_of_end {P : ℂ → Prop} {a R : ℝ}
    (h : ∀ w ∈ endStrip, R ≤ -1 * w.re → P (a + Complex.exp w)) :
    ∀ᶠ z in 𝓝 (a : ℂ), z ∈ upperHalf → z ≠ a → P z := by
  filter_upwards [Metric.ball_mem_nhds (a : ℂ) (Real.exp_pos (-R))] with z hz hzu hza
  obtain ⟨w, hw, hzw, hn⟩ := exists_exp_eq hzu hza
  rw [hzw]
  rw [mem_ball_iff_norm, hn, Real.exp_lt_exp] at hz
  exact h w hw (by linarith)

namespace Cobordism

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
  (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁) {y : Phase}

/-- At the lower end the structure does not see the scale of the covectors. -/
theorem eventually_apply_scaleFibre_lower (hJ : IsCylindrical J₀) (hy : y.2 ≠ 0) (h : ‖y.2‖ < 1) :
    ∀ᶠ c : ℝ in 𝓝 1, ∀ v, C.acs (scaleFibre c y) (scaleFibre c v) = scaleFibre c (C.acs y v) := by
  have h1 : Tendsto (fun c : ℝ => ‖(scaleFibre c y).2‖) (𝓝 1) (𝓝 ‖y.2‖) :=
    Continuous.tendsto' (continuous_id.smul continuous_const).norm _ _ (by simp)
  filter_upwards [h1.eventually (eventually_lt_nhds h), eventually_gt_nhds one_pos] with c hc hc0 v
  rw [C.lower y hy h.le, C.lower _ (smul_ne_zero hc0.ne' hy) hc.le]
  exact hJ.apply_scale y c hy hc0 v

/-- At the upper end the structure does not see the scale of the covectors. -/
theorem eventually_apply_scaleFibre_upper (hJ : IsCylindrical J₁) (hy : y.2 ≠ 0)
    (h : C.ratio < ‖(cotangentLift C.map y).2‖) :
    ∀ᶠ c : ℝ in 𝓝 1, ∀ v, C.acs (scaleFibre c y) (scaleFibre c v) = scaleFibre c (C.acs y v) := by
  have h1 : Tendsto (fun c : ℝ => ‖(cotangentLift C.map (scaleFibre c y)).2‖) (𝓝 1)
      (𝓝 ‖(cotangentLift C.map y).2‖) := by
    simp only [cotangentLift_scaleFibre]
    exact Continuous.tendsto' (continuous_id.smul continuous_const).norm _ _ (by simp)
  filter_upwards [h1.eventually (eventually_gt_nhds h), eventually_gt_nhds one_pos] with c hc hc0 v
  refine Compactness.fderiv_cotangentLift_injective C.map (scaleFibre c y) ?_
  rw [← C.apply_fderiv_of_ratio_le hc.le, Compactness.fderiv_cotangentLift_scaleFibre,
    Compactness.fderiv_cotangentLift_scaleFibre, ← C.apply_fderiv_of_ratio_le h.le,
    cotangentLift_scaleFibre]
  exact hJ.apply_scale _ c (cotangentLift_snd_ne_zero C.map hy) hc0 _

/-- At the lower end the boundary condition is that of the lower data. -/
theorem boundary_of_norm_le (h : ‖y.2‖ ≤ 1) : C.target.boundary y = linkFrame K₀ p₀ y := by
  ext1 e
  simp [target, joined, C.height_eq_zero h]

/-- At the upper end the lift carries the boundary condition to that of the upper data. -/
theorem boundary_of_ratio_le (h : C.ratio ≤ ‖(cotangentLift C.map y).2‖) :
    linkFrame K₁ p₁ (cotangentLift C.map y) =
      (fderiv ℝ (cotangentLift C.map) y).comp (C.target.boundary y) := by
  ext1 e
  simp [target, joined, C.height_eq_one h,
    (isInvertible_fderiv_cotangentLift C.map y).self_apply_inverse]

section Ends

variable {v : ℂ → Phase} {ends : Fin k → ℂ → Phase} {r : Vec} {b : Bool} {a σ : ℝ} {D : EndOperator}

/-- **The upper ends** of the linearised equation of a disc of a cobordism. -/
theorem hasEnd_upper (hC : C.IsShort) (hp : ∀ s, K₁ 0 s ≠ p₁)
    (hu : IsDisc (conormalCone K₀ ∪ fibreCone p₀) C.acs x u v ends) {c : LinkChord K₁ p₁}
    (hD : bif b then IsCocapping J₁ c D else IsCapping J₁ c D) (hσ : σ = bif b then -1 else 1)
    (h : IsAsymptoticToCylinder u a σ (C.upperCylinder c b)) :
    (∃ R, ∀ w ∈ endStrip, R ≤ σ * w.re →
      C.ratio < ‖(cotangentLift C.map (u (a + Complex.exp w))).2‖) ∧
        (C.target.problem x u r).HasEnd a σ D := by
  have hL := contDiff_cotangentLift C.map
  have hσ' : σ = 1 ∨ σ = -1 := by cases b <;> simp [hσ]
  obtain ⟨R, hR, hus⟩ := hu.exists_contDiffOn_exp a (σ := σ)
    (by rcases hσ' with rfl | rfl <;> simp)
  have h1 := IsAsymptoticToCylinder.lift C.map ((c.isCylinderMap b).lift C.map.symm) hσ' hus h
  simp only [Compactness.cotangentLift_apply_symm] at h1
  obtain ⟨R', hR'⟩ := h1.exists_lt_norm hσ C.ratio
  refine ⟨⟨R', hR'⟩, hu.hasEnd (C.isComplex_target hC) hp hD hL
    (isOpen_lt continuous_const hL.continuous.snd.norm) (fun y hy => ?_)
    (fun y hy => ContinuousLinearMap.ext (C.apply_fderiv_of_ratio_le (le_of_lt hy)))
    (fun y hy => C.complexFrame_of_ratio_le (le_of_lt hy)) (fun y hy hy' =>
      ⟨(Set.ext_iff.1 C.preimage_union y).2 hy', C.boundary_of_ratio_le (le_of_lt hy)⟩)
    hσ' hR' h1⟩
  have h0 : (cotangentLift C.map y).2 ≠ 0 := norm_pos_iff.1 (C.ratio_pos.trans hy)
  exact ⟨(cotangentLift_snd_eq_zero_iff C.map y).not.1 h0, h0⟩

/-- **The lower ends** of the linearised equation of a disc of a cobordism. -/
theorem hasEnd_lower (hC : C.IsShort) (hp : ∀ s, K₀ 0 s ≠ p₀)
    (hu : IsDisc (conormalCone K₀ ∪ fibreCone p₀) C.acs x u v ends) {c : LinkChord K₀ p₀}
    (hD : bif b then IsCocapping J₀ c D else IsCapping J₀ c D) (hσ : σ = bif b then 1 else -1)
    (h : IsAsymptoticToCylinder u a σ (c.cylinder b)) :
    (∃ R, ∀ w ∈ endStrip, R ≤ σ * w.re → ‖(u (a + Complex.exp w)).2‖ < 1) ∧
      (C.target.problem x u r).HasEnd a σ D := by
  have hσ' : σ = 1 ∨ σ = -1 := by cases b <;> simp [hσ]
  obtain ⟨R, hR, -⟩ := hu.exists_contDiffOn_exp a (σ := σ)
    (by rcases hσ' with rfl | rfl <;> simp)
  obtain ⟨R', hR'⟩ := h.exists_norm_lt_of_eq hσ one_pos
  refine ⟨⟨R', hR'⟩, hu.hasEnd (C.isComplex_target hC) hp hD contDiff_id
    (Ω := {y | y.2 ≠ 0 ∧ ‖y.2‖ < 1}) ((isOpen_ne_fun continuous_snd continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const)) (fun y hy => ⟨hy.1, hy.1⟩)
    (fun y hy => ?_) (fun y hy => ?_) (fun y hy hy' => ⟨hy', ?_⟩) hσ' (R := max R R')
    (fun w hw hr => ⟨hu.fibre_ne_zero _ (hR w hw ((le_max_left _ _).trans hr)),
      hR' w hw ((le_max_right _ _).trans hr)⟩) h⟩
  · rw [fderiv_id]
    exact (C.lower y hy.1 hy.2.le).symm
  · rw [fderiv_id]
    exact C.complexFrame_of_norm_le hy.1 hy.2.le
  · rw [fderiv_id]
    exact (C.boundary_of_norm_le hy.2.le).symm

/-- The linearised equation of a disc of a cobordism has ends if it has the one at infinity. -/
theorem hasEnds_of_hasEnd_top (hC : C.IsShort) (h₀ : HasMorseLinkChords K₀ p₀)
    (h₁ : HasMorseLinkChords K₁ p₁) {b : Fin k → LinkChord K₀ p₀ ⊕ LinkChord K₁ p₁}
    (hu : IsDisc (conormalCone K₀ ∪ fibreCone p₀) C.acs x u v fun i => C.endCylinder (b i))
    (htop : (C.target.problem x u r).HasEnd 0 1 top)
    (hE : ∀ i, (b i).elim (fun c => IsCapping J₀ c (E i)) fun c => IsCocapping J₁ c (E i)) :
    (C.target.problem x u r).HasEnds top E := by
  obtain ⟨V⟩ := nonempty_linkField h₀.notMem
  obtain ⟨N₀, hN₀s, -, hN₀⟩ := exists_linkFrame_extension h₀.notMem
  obtain ⟨N₁, hN₁s, -, hN₁⟩ := exists_linkFrame_extension h₁.notMem
  have hL := contDiff_cotangentLift C.map
  have hNb (y : Phase) (hy : y ∈ conormalCone K₀ ∪ fibreCone p₀) :
      C.target.boundary y = C.joined (N₀ y) (N₁ (cotangentLift C.map y)) y := by
    rw [hN₀ y hy, hN₁ _ ((Set.ext_iff.1 C.preimage_union y).2 hy)]
    rfl
  have hends (i : Fin k) : (∀ᶠ z in 𝓝 (x i : ℂ), z ∈ puncturedHalf x → ∀ᶠ c : ℝ in 𝓝 1, ∀ v,
      C.acs (scaleFibre c (u z)) (scaleFibre c v) = scaleFibre c (C.acs (u z) v)) ∧
        (C.target.problem x u r).HasEnd (x i) (-1) (E i) := by
    have h := hu.asymptotic i
    have hEi := hE i
    generalize b i = e at h hEi
    rcases e with c | c
    · obtain ⟨⟨R, hR⟩, h2⟩ := C.hasEnd_lower hC h₀.notMem hu (b := false) (r := r) hEi rfl h
      refine ⟨?_, h2⟩
      filter_upwards [eventually_of_end (P := fun z => ‖(u z).2‖ < 1) hR] with z hz hzx
      exact C.eventually_apply_scaleFibre_lower hEi.2.1.1 (hu.fibre_ne_zero _ hzx)
        (hz hzx.1 (hzx.2 i))
    · obtain ⟨⟨R, hR⟩, h2⟩ := C.hasEnd_upper hC h₁.notMem hu (b := true) (r := r) hEi rfl h
      refine ⟨?_, h2⟩
      filter_upwards [eventually_of_end
        (P := fun z => C.ratio < ‖(cotangentLift C.map (u z)).2‖) hR] with z hz hzx
      exact C.eventually_apply_scaleFibre_upper hEi.2.2.1.1 (hu.fibre_ne_zero _ hzx)
        (hz hzx.1 (hzx.2 i))
  refine hu.hasEnds_of_hasEnd (C.isComplex_target hC) (fun _ => C.isTamed)
    (N := fun y => C.joined (N₀ y) (N₁ (cotangentLift C.map y)) y)
    (((contDiffOn_const.sub C.contDiffOn_height).smul hN₀s).add (C.contDiffOn_height.smul
      ((contDiffOn_inverse (hL.fderiv_right (by simp)).contDiffOn fun x _ =>
        isInvertible_fderiv_cotangentLift C.map x).clm_comp (hN₁s.comp hL.contDiffOn
          fun y hy => cotangentLift_snd_ne_zero C.map hy))))
    hNb (fun y hy => hNb y hy ▸ hC.2 y hy) (fun y hy e e' => ?_) (fun i => (hends i).1)
      htop fun i => (hends i).2
  rw [← hNb y hy]
  obtain ⟨f, hf⟩ := (C.range_boundary V hC hy).subset ⟨e, rfl⟩
  obtain ⟨f', hf'⟩ := (C.range_boundary V hC hy).subset ⟨e', rfl⟩
  rw [← hf, ← hf']
  exact V.liouvillePairing_frame _ _ _

end Ends

/-- **The ends of the linearised equation** of a disc of a cobordism. -/
theorem hasEnds (hC : C.IsShort) (h₀ : HasMorseLinkChords K₀ p₀)
    (h₁ : HasMorseLinkChords K₁ p₁) {a : LinkChord K₁ p₁}
    {b : Fin k → LinkChord K₀ p₀ ⊕ LinkChord K₁ p₁}
    (hu : IsDisc (conormalCone K₀ ∪ fibreCone p₀) C.acs x u (C.upperCylinder a false)
      fun i => C.endCylinder (b i))
    (htop : IsCapping J₁ a top)
    (hE : ∀ i, (b i).elim (fun c => IsCapping J₀ c (E i)) fun c => IsCocapping J₁ c (E i)) :
    (C.target.problem x u (a.radial J₁)).HasEnds top E :=
  C.hasEnds_of_hasEnd_top hC h₀ h₁ hu
    (C.hasEnd_upper hC h₁.notMem hu (b := false) htop rfl hu.asymptotic_top).2 hE

/-- **The ends of the linearised equation** of a disc of a cobordism that is turned about, with a
lower chord at infinity. -/
theorem hasEnds_turn (hC : C.IsShort) (h₀ : HasMorseLinkChords K₀ p₀)
    (h₁ : HasMorseLinkChords K₁ p₁) {a : LinkChord K₀ p₀}
    {b : Fin k → LinkChord K₀ p₀ ⊕ LinkChord K₁ p₁}
    (hu : IsDisc (conormalCone K₀ ∪ fibreCone p₀) C.acs x u (a.cylinder true)
      fun i => C.endCylinder (b i))
    (htop : IsCocapping J₀ a top)
    (hE : ∀ i, (b i).elim (fun c => IsCapping J₀ c (E i)) fun c => IsCocapping J₁ c (E i)) :
    (C.target.problem x u (a.radial J₀)).HasEnds top E :=
  C.hasEnds_of_hasEnd_top hC h₀ h₁ hu
    (C.hasEnd_lower hC h₀.notMem hu (b := true) htop rfl hu.asymptotic_top).2 hE

end Cobordism

end KnotContact

end
