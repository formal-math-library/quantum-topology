/-
The linearised equations of the discs of a cobordism are gauged by the global frame.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.LiftedEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.CobordismFrame
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.GaugedDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.GaugedEnds

/-!
# Gauged discs of cobordisms

Near a lower end the target of a cobordism is that of the lower data, near an upper end the
cotangent lift carries it to that of the upper data.  So in the global frame the linearised equation
of a disc tends at the ends to those of the cylinders there.

## Main results

* `KnotContact.Cobordism.Disc.exists_isGaugedBy`
-/

open Set
open scoped RealInnerProductSpace ContDiff Manifold
open FloerAnalysis (CR.realSubspace)

noncomputable section

namespace KnotContact

section Ends

variable {u U : ℂ → Phase} {x σ κ : ℝ} (φ : Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space)

/-- The cotangent lift carries cylinders to cylinders. -/
theorem IsCylinderMap.lift (hU : IsCylinderMap U κ) :
    IsCylinderMap (fun w => cotangentLift φ (U w)) κ :=
  ⟨(contDiff_cotangentLift φ).comp hU.1, fun w => cotangentLift_snd_ne_zero φ (hU.2.1 w),
    fun w t => (congrArg _ (hU.2.2 w t)).trans (cotangentLift_scaleFibre φ _ _)⟩

/-- The cotangent lift keeps the convergence to cylinders. -/
theorem IsAsymptoticToCylinder.lift (hU : IsCylinderMap U κ) (hσ : σ = 1 ∨ σ = -1) {R : ℝ}
    (hu : ContDiffOn ℝ ∞ (fun w => u (x + Complex.exp w)) {w ∈ endStrip | R ≤ σ * w.re})
    (h : IsAsymptoticToCylinder u x σ U) :
    IsAsymptoticToCylinder (fun z => cotangentLift φ (u z)) x σ fun w => cotangentLift φ (U w) := by
  have h1 := IsAsymptoticToCylinder.lift_comp φ (β := fun t : ℝ => U (t * Complex.I)) hσ
    (hU.1.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)) (fun t => hU.2.1 _) hu
    (by rwa [← funext hU.eq_scaleFibre])
  simp only [← cotangentLift_scaleFibre, ← hU.eq_scaleFibre] at h1
  exact h1

/-- Near an end the covectors are as large as those of the cylinder, up to a factor. -/
theorem IsAsymptoticToCylinder.exists_norm_le (hU : IsCylinderMap U κ)
    (h : IsAsymptoticToCylinder u x σ U) : ∃ a > 0, ∃ R : ℝ, ∀ w ∈ endStrip, R ≤ σ * w.re →
      a * ‖(U w).2‖ ≤ ‖(u (x + Complex.exp w)).2‖ ∧
        ‖(u (x + Complex.exp w)).2‖ ≤ 3 * a * ‖(U w).2‖ := by
  obtain ⟨a, ha, h⟩ := h.exists_forall_le
  obtain ⟨R, hR⟩ := h (a / 2) (by positivity)
  refine ⟨a / 2, by positivity, R, fun w hw hr => ?_⟩
  have h1 := (hR w hw hr).2
  have h2 := norm_pos_iff.2 (hU.2.1 w)
  rw [norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ h2] at h1
  have h3 : ‖a • (U w).2‖ = a * ‖(U w).2‖ := by rw [norm_smul, Real.norm_of_nonneg ha.le]
  have h4 := norm_sub_norm_le (a • (U w).2) (u (x + Complex.exp w)).2
  have h5 := norm_sub_norm_le (u (x + Complex.exp w)).2 (a • (U w).2)
  rw [norm_sub_rev] at h4
  constructor <;> nlinarith

variable {K : SpaceKnot} {p : Space}

theorem LinkChord.norm_cylinder (c : LinkChord K p) (b : Bool) (w : ℂ) : ‖(c.cylinder b w).2‖ =
    Real.exp (c.length / Real.pi * ((bif b then -1 else 1) * w.re)) := by
  cases b
  · exact (norm_flowCylinder c.norm_start c.length w).trans (by simp)
  · exact (norm_flowCylinder c.norm_start c.length (Real.pi * Complex.I - w)).trans (by simp)

variable {c : LinkChord K p} {b : Bool}

/-- At a positive puncture the covectors tend to infinity. -/
theorem IsAsymptoticToCylinder.exists_lt_norm (h : IsAsymptoticToCylinder u x σ (c.cylinder b))
    (hσ : σ = bif b then -1 else 1) (M : ℝ) : ∃ R : ℝ, ∀ w ∈ endStrip, R ≤ σ * w.re →
      M < ‖(u (x + Complex.exp w)).2‖ := by
  obtain ⟨a, ha, R, hR⟩ := h.exists_norm_le (c.isCylinderMap b)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (((Real.tendsto_exp_atTop.comp
    (Filter.tendsto_id.const_mul_atTop (div_pos c.length_pos Real.pi_pos))).const_mul_atTop
      ha).eventually_gt_atTop M)
  refine ⟨max R N, fun w hw hr => (hN _ ((le_max_right _ _).trans hr)).trans_le ?_⟩
  have h1 := (hR w hw ((le_max_left _ _).trans hr)).1
  rwa [c.norm_cylinder, ← hσ] at h1

/-- Where the covectors of the cylinder over a chord tend to zero, so do those of a map that is
asymptotic to it. -/
theorem IsAsymptoticToCylinder.exists_norm_lt_of_eq
    (h : IsAsymptoticToCylinder u x σ (c.cylinder b)) (hσ : σ = bif b then 1 else -1) {ε : ℝ}
    (hε : 0 < ε) : ∃ R : ℝ, ∀ w ∈ endStrip, R ≤ σ * w.re → ‖(u (x + Complex.exp w)).2‖ < ε := by
  obtain ⟨a, ha, R, hR⟩ := h.exists_norm_le (c.isCylinderMap b)
  have h2 : Filter.Tendsto (fun r : ℝ => 3 * a * Real.exp (c.length / Real.pi * -r)) Filter.atTop
      (nhds (3 * a * 0)) := (Real.tendsto_exp_atBot.comp
    (Filter.tendsto_neg_atTop_atBot.const_mul_atBot
      (div_pos c.length_pos Real.pi_pos))).const_mul _
  rw [mul_zero] at h2
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (h2.eventually_lt_const hε)
  refine ⟨max R N, fun w hw hr => lt_of_le_of_lt ?_ (hN _ ((le_max_right _ _).trans hr))⟩
  refine (hR w hw ((le_max_left _ _).trans hr)).2.trans_eq ?_
  rw [c.norm_cylinder, hσ]
  cases b <;> simp

/-- At a negative puncture the covectors tend to zero. -/
theorem IsAsymptoticToCylinder.exists_norm_lt
    (h : IsAsymptoticToCylinder u x (-1) (c.cylinder false)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ w ∈ endStrip, R ≤ -1 * w.re → ‖(u (x + Complex.exp w)).2‖ < ε :=
  h.exists_norm_lt_of_eq rfl hε

end Ends

/-- A linear map that carries one frame to another carries the complex frames to each other. -/
theorem complexify_eq_comp {J J' : Phase → Phase →L[ℝ] Phase}
    {N N' : Phase → (Fin 3 → ℝ) →L[ℝ] Phase} {x y : Phase} {A : Phase →L[ℝ] Phase}
    (hN : ∀ e, N' y e = A (N x e)) (hJ : ∀ v, J' y (A v) = A (J x v)) :
    complexify J' N' y = A.comp (complexify J N x) := by
  refine ContinuousLinearMap.ext fun ζ => ?_
  rw [ContinuousLinearMap.comp_apply, complexify_apply, complexify_apply, map_add, hN, hN, hJ]

namespace Cobordism

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
  (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁) (V₀ : LinkField K₀ p₀) (V₁ : LinkField K₁ p₁) {y : Phase}

theorem contDiff_upperChange : ContDiff ℝ ∞ (C.upperChange V₀) := by
  refine contDiff_clm_apply_iff.2 fun e => ?_
  exact (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap.contDiff.comp
    (((C.contDiff_stretch V₀).pow 2).smul ((contDiff_cotangentLift C.map).comp
      (contDiff_id.prodMk (contDiff_const (c := toSpace e)))).snd)

theorem injective_upperChange (q : Space) : Function.Injective (C.upperChange V₀ q) := by
  refine (injective_iff_map_eq_zero _).2 fun e he => ?_
  have h1 := C.toSpace_upperChange V₀ q e
  rw [he, map_zero, eq_comm, smul_eq_zero_iff_right (pow_ne_zero 2 (C.stretch_pos V₀ q).ne')] at h1
  have h2 := (isInvertible_adjoint_fderiv C.map q).self_apply_inverse (toSpace e)
  rw [h1, map_zero] at h2
  exact injective_toSpace (h2.symm.trans (map_zero _).symm)

/-- The frame of the upper data in the coordinates of the global frame. -/
def upperFrame (y : Phase) : (Fin 3 → ℝ) →L[ℝ] Phase :=
  (V₁.frame y).comp (C.upperChange V₀ (C.map.symm y.1))

/-- The target of the upper data in the coordinates of the global frame. -/
def upperTarget : FramedTarget where
  acs := J₁
  frame := complexify J₁ (C.upperFrame V₀ V₁)
  boundary := C.upperFrame V₀ V₁

theorem isComplex_upperTarget (hJ : IsCylindrical J₁) : (C.upperTarget V₀ V₁).IsComplex :=
  .of_eq_complexify rfl hJ.contDiffOn (fun _ => hJ.isTamed)
    (V₁.contDiffOn_frame.clm_comp ((C.contDiff_upperChange V₀).comp
      ((contDiff_diffeomorph C.map.symm).comp contDiff_fst)).contDiffOn)
    (fun _ hx => (V₁.injective_frame hx).comp (C.injective_upperChange V₀ _))
    fun _ _ _ => V₁.liouvillePairing_frame _ _ _

theorem isInvariant_upperTarget (hJ : IsCylindrical J₁) : (C.upperTarget V₀ V₁).IsInvariant :=
  .of_eq_complexify rfl hJ fun _ hc x _ => V₁.frame_scaleFibre hc x _

/-- At the upper end the lift carries the structure to that of the upper data. -/
theorem apply_fderiv_of_ratio_le (hy : C.ratio ≤ ‖(cotangentLift C.map y).2‖) (v : Phase) :
    J₁ (cotangentLift C.map y) (fderiv ℝ (cotangentLift C.map) y v) =
      fderiv ℝ (cotangentLift C.map) y (C.acs y v) := by
  rw [C.upper y hy]
  exact ((isInvertible_fderiv_cotangentLift C.map y).self_apply_inverse _).symm

/-- At the upper end the lift carries the global frame to that of the upper data. -/
theorem frame_upperTarget (hy : C.ratio ≤ ‖(cotangentLift C.map y).2‖) :
    (C.upperTarget V₀ V₁).frame (cotangentLift C.map y) =
      (fderiv ℝ (cotangentLift C.map) y).comp ((C.globalTarget V₀ V₁).frame y) :=
  complexify_eq_comp (fun e => by
    rw [C.globalFrame_of_ratio_le V₀ V₁ hy]
    change V₁.frame _ (C.upperChange V₀ (C.map.symm (C.map y.1)) e) = _
    rw [C.map.symm_apply_apply]) (C.apply_fderiv_of_ratio_le hy)

/-- At the upper end the lift carries the frame of the target to that of the upper data. -/
theorem complexFrame_of_ratio_le (hy : C.ratio ≤ ‖(cotangentLift C.map y).2‖) :
    complexFrame J₁ (cotangentLift C.map y) =
      (fderiv ℝ (cotangentLift C.map) y).comp (C.target.frame y) := by
  rw [complexFrame_eq, target_frame_eq]
  refine complexify_eq_comp (fun e => ?_) (C.apply_fderiv_of_ratio_le hy)
  simp [joined, C.height_eq_one hy,
    (isInvertible_fderiv_cotangentLift C.map y).self_apply_inverse]

/-- At the lower end the frame of the target is that of the lower data. -/
theorem complexFrame_of_norm_le (hy : y.2 ≠ 0) (h : ‖y.2‖ ≤ 1) :
    complexFrame J₀ y = C.target.frame y := by
  refine ContinuousLinearMap.ext fun ζ => ?_
  rw [complexFrame_eq, target_frame_eq, complexify_apply, complexify_apply, C.lower y hy h]
  simp [joined, C.height_eq_zero h]

/-- At the lower end the global frame is that of the lower data. -/
theorem frame_target_of_norm_le (hy : y.2 ≠ 0) (h : ‖y.2‖ ≤ 1) :
    (V₀.target J₀).frame y = (C.globalTarget V₀ V₁).frame y := by
  refine ContinuousLinearMap.ext fun ζ => ?_
  change complexify J₀ V₀.frame y ζ = complexify C.acs (C.globalFrame V₀ V₁) y ζ
  rw [complexify_apply, complexify_apply, C.lower y hy h, C.globalFrame_of_norm_le V₀ V₁ h]

namespace Disc

variable {C} (D : C.Disc)

/-- Near an upper end the image of a disc under the lift tends to the cylinder of the chord. -/
theorem isAsymptotic_lift {c : LinkChord K₁ p₁} {b : Bool} {a σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (h : IsAsymptoticToCylinder D.toFun a σ (C.upperCylinder c b)) :
    IsAsymptoticToCylinder (fun z => cotangentLift C.map (D.toFun z)) a σ (c.cylinder b) := by
  obtain ⟨R, -, hus⟩ := D.isDisc.exists_contDiffOn_exp a (σ := σ)
    (by rcases hσ with rfl | rfl <;> simp)
  have h1 := IsAsymptoticToCylinder.lift C.map ((c.isCylinderMap b).lift C.map.symm) hσ hus h
  simpa only [Compactness.cotangentLift_apply_symm] using h1

/-- The term at an end. -/
def endTerm : Option (Fin D.arity) → ℝ → Vec →L[ℝ] Vec
  | none => (C.upperTarget V₀ V₁).endTerm (D.top.cylinder false)
  | some i => (D.chord i).elim (fun b => (V₀.target J₀).endTerm (b.cylinder false))
    fun a => (C.upperTarget V₀ V₁).endTerm (a.cylinder true)

/-- **The gauge of a disc of a cobordism.** -/
theorem exists_isGaugedBy (hC : C.IsShort) (hJ₀ : IsCylindrical J₀) (hJ₁ : IsCylindrical J₁) :
    ∃ Φ, D.problem.IsGaugedBy Φ (D.endTerm V₀ V₁) := by
  have hu := D.isDisc
  have hT := C.isComplex_target hC
  have hG := C.isComplex_globalTarget V₀ V₁
  obtain ⟨Φ, hΦs, hΦ⟩ := FramedTarget.exists_gauge hT hG rfl hu.contDiffOn hu.fibre_ne_zero
  have hL := contDiff_cotangentLift C.map
  have hupper (c : LinkChord K₁ p₁) (b : Bool) (a σ : ℝ) (hσ : σ = bif b then -1 else 1)
      (h : IsAsymptoticToCylinder D.toFun a σ (C.upperCylinder c b)) :
      (∃ G : ℝ → Vec →L[ℂ] Vec, ContDiffOn ℝ ∞ G (Icc 0 Real.pi) ∧
        (∀ θ ∈ Icc 0 Real.pi, Function.Bijective (G θ)) ∧
          IsExpDecaying σ fun w => Φ (a + Complex.exp w) - G w.im) ∧
      IsExpDecaying σ fun w => (starRingEnd ℂ) (Complex.exp w) •
        gaugePotential Φ (C.target.potential D.toFun) (a + Complex.exp w) -
          (C.upperTarget V₀ V₁).endTerm (c.cylinder b) w.im := by
    have hσ' : σ = 1 ∨ σ = -1 := by cases b <;> simp [hσ]
    obtain ⟨R, hR, hus⟩ := hu.exists_contDiffOn_exp a (σ := σ)
      (by rcases hσ' with rfl | rfl <;> simp)
    have h1 := D.isAsymptotic_lift hσ' h
    obtain ⟨R', hR'⟩ := h1.exists_lt_norm hσ C.ratio
    have h0 {y : Phase} (hy : C.ratio < ‖(cotangentLift C.map y).2‖) :
        (cotangentLift C.map y).2 ≠ 0 := norm_pos_iff.1 (C.ratio_pos.trans hy)
    obtain ⟨h2, h3⟩ := FramedTarget.exists_gauge_end (T := C.target) (T₁ := C.globalTarget V₀ V₁)
      (S := linkTarget K₁ p₁ J₁) (S₁ := C.upperTarget V₀ V₁) (L := cotangentLift C.map)
      (Ω := {y | C.ratio < ‖(cotangentLift C.map y).2‖}) (R := max R R') hG
      (isComplex_linkTarget hJ₁) (C.isComplex_upperTarget V₀ V₁ hJ₁) rfl
      (isInvariant_linkTarget hJ₁) (C.isInvariant_upperTarget V₀ V₁ hJ₁) hL
      (isOpen_lt continuous_const hL.continuous.snd.norm)
      (fun y hy => ⟨(cotangentLift_snd_eq_zero_iff C.map y).not.1 (h0 hy), h0 hy⟩)
      (fun y hy => ContinuousLinearMap.ext (C.apply_fderiv_of_ratio_le (le_of_lt hy)))
      (fun y hy => C.complexFrame_of_ratio_le (le_of_lt hy))
      (fun y hy => C.frame_upperTarget V₀ V₁ (le_of_lt hy)) (c.isCylinderMap b)
      (c.fderiv_cylinder hJ₁ b) hσ' (hus.mono fun w hw => ⟨hw.1, (le_max_left _ _).trans hw.2⟩) h1
      fun w hw hr => by
        have hz := hR w hw ((le_max_left _ _).trans hr)
        exact ⟨hR' w hw ((le_max_right _ _).trans hr), hu.holomorphic _ hz, (hΦ _ hz).2.1⟩
    exact ⟨h2, h3.congr (R := R) fun w hw hr => by rw [(hΦ _ (hR w hw hr.le)).2.2]⟩
  have hlower (c : LinkChord K₀ p₀) (a : ℝ)
      (h : IsAsymptoticToCylinder D.toFun a (-1) (c.cylinder false)) :
      (∃ G : ℝ → Vec →L[ℂ] Vec, ContDiffOn ℝ ∞ G (Icc 0 Real.pi) ∧
        (∀ θ ∈ Icc 0 Real.pi, Function.Bijective (G θ)) ∧
          IsExpDecaying (-1) fun w => Φ (a + Complex.exp w) - G w.im) ∧
      IsExpDecaying (-1) fun w => (starRingEnd ℂ) (Complex.exp w) •
        gaugePotential Φ (C.target.potential D.toFun) (a + Complex.exp w) -
          (V₀.target J₀).endTerm (c.cylinder false) w.im := by
    obtain ⟨R, hR, hus⟩ := hu.exists_contDiffOn_exp a (σ := -1) (by simp)
    obtain ⟨R', hR'⟩ := h.exists_norm_lt one_pos
    obtain ⟨h2, h3⟩ := FramedTarget.exists_gauge_end (T := C.target) (T₁ := C.globalTarget V₀ V₁)
      (S := linkTarget K₀ p₀ J₀) (S₁ := V₀.target J₀) (L := id) (Ω := {y | y.2 ≠ 0 ∧ ‖y.2‖ < 1})
      (R := max R R') hG (isComplex_linkTarget hJ₀)
      (V₀.isComplex_target hJ₀.contDiffOn fun _ => hJ₀.isTamed) rfl (isInvariant_linkTarget hJ₀)
      (V₀.isInvariant_target hJ₀) contDiff_id ((isOpen_ne_fun continuous_snd continuous_const).inter
        (isOpen_lt continuous_snd.norm continuous_const)) (fun y hy => ⟨hy.1, hy.1⟩)
      (fun y hy => by
        rw [fderiv_id]
        exact (C.lower y hy.1 hy.2.le).symm)
      (fun y hy => by
        rw [fderiv_id]
        exact C.complexFrame_of_norm_le hy.1 hy.2.le)
      (fun y hy => by
        rw [fderiv_id]
        exact C.frame_target_of_norm_le V₀ V₁ hy.1 hy.2.le) (c.isCylinderMap false)
      (c.fderiv_cylinder hJ₀ false) (.inr rfl)
      (hus.mono fun w hw => ⟨hw.1, (le_max_left _ _).trans hw.2⟩) h
      fun w hw hr => by
        have hz := hR w hw ((le_max_left _ _).trans hr)
        exact ⟨⟨hu.fibre_ne_zero _ hz, hR' w hw ((le_max_right _ _).trans hr)⟩,
          hu.holomorphic _ hz, (hΦ _ hz).2.1⟩
    exact ⟨h2, h3.congr (R := R) fun w hw hr => by rw [(hΦ _ (hR w hw hr.le)).2.2]⟩
  have hends (i : Fin D.arity) : (∃ G : ℝ → Vec →L[ℂ] Vec, ContDiffOn ℝ ∞ G (Icc 0 Real.pi) ∧
        (∀ θ ∈ Icc 0 Real.pi, Function.Bijective (G θ)) ∧
          IsExpDecaying (-1) fun w => Φ (D.puncture i + Complex.exp w) - G w.im) ∧
      IsExpDecaying (-1) fun w => (starRingEnd ℂ) (Complex.exp w) •
        gaugePotential Φ (C.target.potential D.toFun) (D.puncture i + Complex.exp w) -
          D.endTerm V₀ V₁ (some i) w.im := by
    have h := hu.asymptotic i
    simp only [endTerm]
    generalize D.chord i = e at h ⊢
    rcases e with c | c
    · exact hlower c _ h
    · exact hupper c true _ _ rfl h
  have htop := hupper D.top false 0 1 rfl hu.asymptotic_top
  simp only [Complex.ofReal_zero, zero_add] at htop
  refine ⟨Φ, hu.strictMono.injective, hT.contDiffOn_potential hu.contDiffOn hu.fibre_ne_zero, hΦs,
    fun z hz => (hΦ z hz).1, fun s hs => ?_, fun e => ?_, fun i => (hends i).1, htop.1,
    fun i => (hends i).2, htop.2⟩
  · have hs' : (s : ℂ) ∈ puncturedHalf D.puncture :=
      ⟨by simp, fun i h => hs i (Complex.ofReal_injective h)⟩
    have h1 := hT.isInvertible (hu.fibre_ne_zero _ hs')
    change range ((C.target.frame (D.toFun s)).inverse ∘ C.target.boundary (D.toFun s)) = _
    rw [range_comp, C.range_boundary V₀ hC (hu.boundary s hs),
      ← C.range_globalFrame V₀ V₁ (hu.boundary s hs), ← image_complexify (J := C.acs), image_image]
    refine image_congr fun ζ _ => ?_
    exact (congrArg _ ((hΦ _ hs').2.1 ζ)).trans (h1.inverse_apply_self _)
  · have h1 := C.isComplex_upperTarget V₀ V₁ hJ₁
    rcases e with _ | i
    · exact FramedTarget.contDiffOn_endTerm h1 (D.top.isCylinderMap false)
    · simp only [endTerm]
      rcases D.chord i with c | c
      · exact FramedTarget.contDiffOn_endTerm
          (V₀.isComplex_target hJ₀.contDiffOn fun _ => hJ₀.isTamed) (c.isCylinderMap false)
      · exact FramedTarget.contDiffOn_endTerm h1 (c.isCylinderMap true)

end Disc

end Cobordism

end KnotContact

end
