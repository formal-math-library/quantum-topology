import Canon.Lemmas.Links2.Proofs.StringLink.BraidTangle
import Canon.Lemmas.Links2.Proofs.StringLink.SlabTangle

/-!
# Tangles of pure braids

A pure braid in the plane consists of curves that are at different points at every depth, each of
which ends where it starts.  These curves give a tangle in the slab.  Braids with homotopic loops of
configurations give isotopic tangles, and so the tangle is the one of a pure word.

## Main results

* `Published2.Links.PureCurves.isIsotopic_pureTangle`: homotopic loops.
* `Published2.Links.PureCurves.exists_isIsotopic_braidTangle`: the tangle of a word.
-/

open Set unitInterval
open scoped ContDiff
open Braid (planeBase)
open Canon (SlabTangle BraidWord)
open Canon.BraidGroup (ofWord toPerm)
open Canon.SlabTangle (braidTangle midDepth)
open Checks.GeometricBraid

noncomputable section

namespace Published2.Links.PureCurves

variable {m : ℕ} {δ : ℝ}

/-- Smooth curves over the height, at different points of the plane at every height, that are at the
points `0, …, m - 1` near the two ends. -/
structure IsLevelCurves (δ : ℝ) (f : Fin m → ℝ → ℂ) : Prop where
  /-- The curves are smooth. -/
  contDiff : ∀ k, ContDiff ℝ ∞ (f k)
  /-- At every height the curves are at different points. -/
  injective : ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective fun k => f k t
  /-- The curves rest near the two ends. -/
  vertical : ∀ k t, t < δ ∨ 1 - δ < t → f k t = (k.val : ℂ)

/-- The tangle whose arcs are at the points of the curves, moved by one to the right. -/
def levelTangle (hδ : 0 < δ) {f : Fin m → ℝ → ℂ} (h : IsLevelCurves δ f) : SlabTangle m 0 where
  toFun k t := !₂[(f k t).re + 1, (f k t).im, t]
  smooth k := contDiff_euclidean.2 fun j => by
    fin_cases j
    · exact (Complex.reCLM.contDiff.comp (h.contDiff k)).add contDiff_const
    · exact Complex.imCLM.contDiff.comp (h.contDiff k)
    · exact contDiff_id
  deriv_ne_zero k t _ h0 := by
    have hs : Differentiable ℝ fun t : ℝ =>
        (!₂[(f k t).re + 1, (f k t).im, t] : EuclideanSpace ℝ (Fin 3)) :=
      (contDiff_euclidean.2 fun j => by
        fin_cases j
        · exact (Complex.reCLM.contDiff.comp (h.contDiff k)).add contDiff_const
        · exact Complex.imCLM.contDiff.comp (h.contDiff k)
        · exact contDiff_id : ContDiff ℝ ∞ _).differentiable (by simp)
    have h2 := SlabTangle.deriv_coord (hs t) 2
    rw [h0] at h2
    simp at h2
  vertical := ⟨δ, hδ, fun k t ht => by simp [h.vertical k t ht]⟩
  mem_slab k t ht := by simpa using ht
  injective k l s hs t _ e := by
    obtain rfl : s = t := by simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) e
    refine ⟨h.injective s hs (Complex.ext ?_ ?_), rfl⟩
    · simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) e
    · simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) e
  avoids k t _ := fun ⟨j, _⟩ => j.elim0

/-- A smooth family of curves joins tangles. -/
theorem isIsotopic_of_family (hδ : 0 < δ) {Γ : ℝ → Fin m → ℝ → ℂ}
    (hΓ : ∀ k, ContDiff ℝ ∞ fun q : ℝ × ℝ => Γ q.1 k q.2) (h : ∀ u, IsLevelCurves δ (Γ u))
    {γ γ' : SlabTangle m 0}
    (h0 : ∀ k t, γ.toFun k t = !₂[(Γ 0 k t).re + 1, (Γ 0 k t).im, t])
    (h1 : ∀ k t, γ'.toFun k t = !₂[(Γ 1 k t).re + 1, (Γ 1 k t).im, t]) : γ.IsIsotopic γ' :=
  .rel _ _ ⟨fun u => levelTangle hδ (h u), fun k => contDiff_euclidean.2 fun j => by
    fin_cases j
    · exact (Complex.reCLM.contDiff.comp (hΓ k)).add contDiff_const
    · exact Complex.imCLM.contDiff.comp (hΓ k)
    · exact contDiff_snd, ⟨δ, hδ, fun u k t ht => by simp [levelTangle, (h u).vertical k t ht]⟩,
    fun k t _ => ⟨(h0 k t).symm, (h1 k t).symm⟩⟩

/-! ### Homotopic loops of configurations -/

/-- Smooth curves at different points of the plane at every depth, each of which leads from one of
the points `0, …, m - 1` back to this point. -/
structure IsPureCurves (γ : Fin m → ℝ → ℂ) : Prop where
  /-- The curves are smooth. -/
  contDiff : ∀ k, ContDiff ℝ ∞ (γ k)
  /-- The curves start at the points `0, …, m - 1`. -/
  top : ∀ k, γ k 0 = (k.val : ℂ)
  /-- The curves end where they start. -/
  bottom : ∀ k, γ k 1 = (k.val : ℂ)
  /-- At every depth the curves are at different points. -/
  injective : ∀ s ∈ Icc (0 : ℝ) 1, Function.Injective fun k => γ k s

/-- The numbered points of the curves. -/
def pureTuple {γ : Fin m → ℝ → ℂ} (h : IsPureCurves γ) :
    C(I, TopCat.configurationSpace (Fin m) ℂ) :=
  UnorderedConfigurationSpace.strandTuples (fun k => ⟨fun t => place (γ k t),
    continuous_place.comp ((h.contDiff k).continuous.comp continuous_subtype_val)⟩)
    fun t => place_injective.comp (h.injective t t.2)

/-- The loop of configurations that the curves run through. -/
def pureLoop {γ : Fin m → ℝ → ℂ} (h : IsPureCurves γ) : Path (planeBase m) (planeBase m) where
  toFun t := UnorderedConfigurationSpace.mk (pureTuple h t)
  continuous_toFun := UnorderedConfigurationSpace.continuous_mk.comp (pureTuple h).continuous
  source' := mk_eq_base fun k => ⟨k, by
    show place (γ k (0 : I)) = _
    rw [Icc.coe_zero, h.top, place_natCast]⟩
  target' := mk_eq_base fun k => ⟨k, by
    show place (γ k (1 : I)) = _
    rw [Icc.coe_one, h.bottom, place_natCast]⟩

/-- Curves with homotopic loops are joined by a smooth family of curves. -/
theorem exists_contDiff_family {γ γ' : Fin m → ℝ → ℂ} (h : IsPureCurves γ) (h' : IsPureCurves γ')
    (H : (pureLoop h).Homotopic (pureLoop h')) :
    ∃ Γ : ℝ × ℝ → Fin m → ℂ, ContDiff ℝ ∞ Γ ∧
      (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, Function.Injective (Γ z)) ∧
      (∀ s, Γ (0, s) = fun k => γ k s) ∧ (∀ s, Γ (1, s) = fun k => γ' k s) ∧
      (∀ v, Γ (v, 0) = fun k => (k.val : ℂ)) ∧ ∀ v, Γ (v, 1) = fun k => (k.val : ℂ) := by
  obtain ⟨H⟩ := H
  -- the homotopy of the numbered points
  obtain ⟨L⟩ : (pureTuple h).HomotopicRel (pureTuple h') {0, 1} :=
    ⟨(UnorderedConfigurationSpace.isCoveringMap_mk (ι := Fin m) (M := ℂ)).liftHomotopyRel H
      ⟨0, Or.inl rfl, by
        refine Subtype.ext (funext fun k => congrArg place ?_)
        show γ k (0 : I) = γ' k (0 : I)
        rw [Icc.coe_zero, h.top, h'.top]⟩ rfl rfl⟩
  -- the same in the plane of the curves
  let back : ℂ → ℂ := fun z => starRingEnd ℂ (z - 1)
  have hback : ∀ z, back (place z) = z := fun z => by simp [back, place]
  have hbackc : Continuous back := Complex.continuous_conj.comp (continuous_id.sub continuous_const)
  have hbacki : Function.Injective back := fun z z' e =>
    sub_left_injective ((starRingEnd ℂ).injective e)
  let M : I × I → Fin m → ℂ := fun z k => back ((L z).1 k)
  have hMc : Continuous M := continuous_pi fun k =>
    hbackc.comp ((continuous_apply k).comp (continuous_subtype_val.comp L.continuous))
  let K : ℝ × ℝ → Fin m → ℂ := fun z =>
    M (projIcc 0 1 zero_le_one z.1, projIcc 0 1 zero_le_one z.2)
  have hK : Continuous K := hMc.comp ((continuous_projIcc.comp continuous_fst).prodMk
    (continuous_projIcc.comp continuous_snd))
  have hproj : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), (projIcc 0 1 zero_le_one s : I) = ⟨s, hs⟩ :=
    fun s hs => projIcc_of_mem _ hs
  have hU : IsOpen {Q : Fin m → ℂ | Function.Injective Q} := by
    have : {Q : Fin m → ℂ | Function.Injective Q} =
        ⋂ (i : Fin m) (j : Fin m) (_ : i ≠ j), {Q : Fin m → ℂ | Q i ≠ Q j} := by
      ext Q
      simp only [mem_ofPred_eq, mem_iInter]
      exact ⟨fun h i j hij e => hij (h e), fun h i j e => by_contra fun hij => h i j hij e⟩
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_ne_fun (continuous_apply i) (continuous_apply j)
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hL : ∀ {z : I × I} {Q : TopCat.configurationSpace (Fin m) ℂ} {q : Fin m → ℂ}, L z = Q →
      (∀ k, Q.1 k = place (q k)) → M z = q := fun e hQ => by
    funext k
    show back ((L _).1 k) = _
    rw [e, hQ, hback]
  refine exists_contDiff_square hU hK.continuousOn (fun z _ => hbacki.comp (L _).2)
    (contDiff_pi.2 h.contDiff) (contDiff_pi.2 h'.contDiff) (fun s hs => ?_) (fun s hs => ?_)
    (fun v hv => ?_) fun v hv => ?_
  · show M (projIcc 0 1 zero_le_one 0, projIcc 0 1 zero_le_one s) = _
    rw [hproj 0 h01, hproj s hs]
    exact hL (L.apply_zero _) fun k => rfl
  · show M (projIcc 0 1 zero_le_one 1, projIcc 0 1 zero_le_one s) = _
    rw [hproj 1 h11, hproj s hs]
    exact hL (L.apply_one _) fun k => rfl
  · show M (projIcc 0 1 zero_le_one v, projIcc 0 1 zero_le_one 0) = _
    rw [hproj 0 h01, hproj v hv]
    exact hL (L.eq_fst _ (Or.inl rfl)) fun k => congrArg place (h.top k)
  · show M (projIcc 0 1 zero_le_one v, projIcc 0 1 zero_le_one 1) = _
    rw [hproj 1 h11, hproj v hv]
    exact hL (L.eq_fst _ (Or.inr rfl)) fun k => congrArg place (h.bottom k)

/-! ### The tangle of a loop -/

/-- The function of the height that goes from `0` to `1` in the middle half. -/
def step (t : ℝ) : ℝ := Real.smoothTransition (2 * t - 1 / 2)

theorem contDiff_step : ContDiff ℝ ∞ step :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem step_mem (t : ℝ) : step t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem step_of_le {t : ℝ} (ht : t < 1 / 4) : step t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem step_of_ge {t : ℝ} (ht : 1 - 1 / 4 < t) : step t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- Pure curves, run in the middle half of the heights. -/
theorem IsPureCurves.isLevelCurves {γ : Fin m → ℝ → ℂ} (h : IsPureCurves γ) :
    IsLevelCurves (1 / 4) fun k t => γ k (1 - step t) where
  contDiff k := (h.contDiff k).comp (contDiff_const.sub contDiff_step)
  injective t _ := h.injective _ ⟨by linarith [(step_mem t).2], by linarith [(step_mem t).1]⟩
  vertical k t ht := by
    rcases ht with ht | ht
    · rw [step_of_le ht, sub_zero, h.bottom]
    · rw [step_of_ge ht, sub_self, h.top]

/-- The tangle of pure curves. -/
def pureTangle {γ : Fin m → ℝ → ℂ} (h : IsPureCurves γ) : SlabTangle m 0 :=
  levelTangle (by norm_num) h.isLevelCurves

theorem smoothTransition_mem (v : ℝ) : Real.smoothTransition v ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg v, Real.smoothTransition.le_one v⟩

/-- Pure curves with homotopic loops have isotopic tangles. -/
theorem isIsotopic_pureTangle {γ γ' : Fin m → ℝ → ℂ} (h : IsPureCurves γ) (h' : IsPureCurves γ')
    (H : (pureLoop h).Homotopic (pureLoop h')) : (pureTangle h).IsIsotopic (pureTangle h') := by
  obtain ⟨Γ, hΓ, hi, h0, h1, ht, hb⟩ := exists_contDiff_family h h' H
  have hc : ∀ k, ContDiff ℝ ∞ fun q : ℝ × ℝ => Γ (Real.smoothTransition q.1, 1 - step q.2) k :=
    fun k => (contDiff_pi.1 hΓ k).comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
      (contDiff_const.sub (contDiff_step.comp contDiff_snd)))
  refine isIsotopic_of_family (δ := 1 / 4) (by norm_num)
    (Γ := fun v k t => Γ (Real.smoothTransition v, 1 - step t) k) hc (fun v => ⟨fun k =>
    (hc k).comp (f := fun t : ℝ => (v, t)) (contDiff_const.prodMk contDiff_id), fun t _ =>
    hi _ ⟨smoothTransition_mem v, by linarith [(step_mem t).2], by linarith [(step_mem t).1]⟩,
    fun k t ht' => ?_⟩) (fun k t => ?_) fun k t => ?_
  · rcases ht' with ht' | ht'
    · rw [step_of_le ht', sub_zero, hb]
    · rw [step_of_ge ht', sub_self, ht]
  · simp only [Real.smoothTransition.zero, h0]
    rfl
  · simp only [Real.smoothTransition.one, h1]
    rfl

/-- Curves over the height, read from the top to the bottom. -/
theorem IsLevelCurves.isPureCurves (hδ : 0 < δ) {f : Fin m → ℝ → ℂ} (h : IsLevelCurves δ f) :
    IsPureCurves fun k s => f k (1 - s) where
  contDiff k := (h.contDiff k).comp (contDiff_const.sub contDiff_id)
  top k := h.vertical k _ (.inr (by linarith))
  bottom k := h.vertical k _ (.inl (by linarith))
  injective s hs := h.injective _ ⟨by linarith [hs.2], by linarith [hs.1]⟩

/-- Squeezing the curves into the middle half of the heights gives an isotopic tangle. -/
theorem isIsotopic_levelTangle (hδ : 0 < δ) {f : Fin m → ℝ → ℂ} (h : IsLevelCurves δ f) :
    (levelTangle hδ h).IsIsotopic (pureTangle (h.isPureCurves hδ)) := by
  have hc : ∀ k, ContDiff ℝ ∞ fun q : ℝ × ℝ => f k ((1 - Real.smoothTransition q.1) * q.2 +
      Real.smoothTransition q.1 * step q.2) := fun k => by
    have hτ : ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.smoothTransition q.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    exact (h.contDiff k).comp (((contDiff_const.sub hτ).mul contDiff_snd).add
      (hτ.mul (contDiff_step.comp contDiff_snd)))
  refine isIsotopic_of_family (δ := min δ (1 / 4)) (lt_min hδ (by norm_num))
    (Γ := fun v k t => f k ((1 - Real.smoothTransition v) * t + Real.smoothTransition v * step t))
    hc (fun v => ⟨fun k => (hc k).comp (f := fun t : ℝ => (v, t))
      (contDiff_const.prodMk contDiff_id), fun t ht => h.injective _ ?_, fun k t ht =>
      h.vertical k _ ?_⟩) (fun k t => ?_) fun k t => ?_
  · exact convex_Icc (0 : ℝ) 1 ht (step_mem t) (sub_nonneg.2 (smoothTransition_mem v).2)
      (smoothTransition_mem v).1 (sub_add_cancel _ _)
  · refine ht.imp (fun ht => ?_) fun ht => ?_
    · exact convex_Iio δ (ht.trans_le (min_le_left _ _))
        (show step t < δ by rwa [step_of_le (ht.trans_le (min_le_right _ _))]) (sub_nonneg.2
        (smoothTransition_mem v).2) (smoothTransition_mem v).1 (sub_add_cancel _ _)
    · exact convex_Ioi (1 - δ) (show 1 - δ < t by linarith [min_le_left δ (1 / 4)])
        (show 1 - δ < step t by
          rw [step_of_ge (by linarith [min_le_right δ (1 / 4)])]
          linarith) (sub_nonneg.2 (smoothTransition_mem v).2) (smoothTransition_mem v).1
        (sub_add_cancel _ _)
  · simp [levelTangle]
  · simp [levelTangle, pureTangle]

/-! ### The tangle of a word -/

variable {w : BraidWord m}

theorem strandPerm_eq_one_iff : Braid.strandPerm w = 1 ↔ toPerm (ofWord w) = 1 := by
  rw [← Braid.track_perm_eq_strandPerm]
  exact inv_eq_one

/-- The strands of a pure word. -/
theorem isPureCurves_word (hw : toPerm (ofWord w) = 1) :
    IsPureCurves fun k s => Braid.strand w k (w.length * s) where
  contDiff := (isStrands_word w).contDiff
  top := (isStrands_word w).top
  bottom k := by rw [mul_one, Braid.strand_length, strandPerm_eq_one_iff.2 hw, Equiv.Perm.one_apply]
  injective s hs := ((isStrands_word w).mem s hs).1

/-- The two tangles of a pure word are isotopic. -/
theorem isIsotopic_braidTangle (hw : toPerm (ofWord w) = 1) :
    (pureTangle (isPureCurves_word hw)).IsIsotopic (braidTangle w hw) := by
  have hsp := strandPerm_eq_one_iff.2 hw
  have hτ : ∀ v, 1 - Real.smoothTransition v ∈ Icc (0 : ℝ) 1 := fun v =>
    ⟨sub_nonneg.2 (smoothTransition_mem v).2, by linarith [(smoothTransition_mem v).1]⟩
  have hc : ∀ k, ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      Clasper.BraidBall.blend w (1 - Real.smoothTransition q.1) k (w.length * (1 - step q.2)) :=
    fun k => (Clasper.BraidBall.contDiff_blend w k).comp ((contDiff_const.sub
      (Real.smoothTransition.contDiff.comp contDiff_fst)).prodMk (contDiff_const.mul
        (contDiff_const.sub (contDiff_step.comp contDiff_snd))))
  refine isIsotopic_of_family (δ := 1 / 4) (by norm_num)
    (Γ := fun v k t => Clasper.BraidBall.blend w (1 - Real.smoothTransition v) k
      (w.length * (1 - step t))) hc (fun v => ⟨fun k =>
    (hc k).comp (f := fun t : ℝ => (v, t)) (contDiff_const.prodMk contDiff_id), fun t _ =>
    Clasper.BraidBall.blend_injective w (hτ v) _, fun k t ht =>
    Clasper.BraidBall.blend_of_outside hsp _ k ?_⟩) (fun k t => ?_) fun k t => ?_
  · rcases ht with ht | ht
    · exact .inr (by rw [step_of_le ht, sub_zero, mul_one])
    · exact .inl (by rw [step_of_ge ht, sub_self, mul_zero])
  · simp [Clasper.BraidBall.blend_one, pureTangle, levelTangle]
  · simp [Clasper.BraidBall.blend, braidTangle, Canon.SlabTangle.trackTangle_toFun, midDepth, step]

/-- Pure curves whose loop is homotopic to that of a word have the tangle of this word. -/
theorem isIsotopic_of_homotopic_wordLoop {γ : Fin m → ℝ → ℂ} (h : IsPureCurves γ)
    (H : (wordLoop w).Homotopic (pureLoop h)) :
    ∃ hw : toPerm (ofWord w) = 1, (pureTangle h).IsIsotopic (braidTangle w hw) := by
  have hw : toPerm (ofWord w) = 1 := by
    obtain ⟨K⟩ := H
    have L := (UnorderedConfigurationSpace.isCoveringMap_mk (ι := Fin m) (M := ℂ)).liftHomotopyRel K
      (f₀' := strandTuple (isStrands_word w)) (f₁' := pureTuple h) ⟨0, Or.inl rfl, by
        refine Subtype.ext (funext fun k => congrArg place ?_)
        show Braid.strand w k (w.length * (0 : I)) = γ k (0 : I)
        rw [Icc.coe_zero, mul_zero, Braid.strand_zero, h.top]⟩ rfl rfl
    refine strandPerm_eq_one_iff.1 (Equiv.ext fun k => Fin.ext ?_)
    have e := place_injective (congrFun (congrArg Subtype.val
      (L.fst_eq_snd (show (1 : I) ∈ ({0, 1} : Set I) from Or.inr rfl))) k)
    have e' : Braid.strand w k (w.length * (1 : I)) = γ k (1 : I) := e
    rw [Icc.coe_one, mul_one, Braid.strand_length, h.bottom] at e'
    exact_mod_cast e'
  exact ⟨hw, .trans _ _ _ (isIsotopic_pureTangle h (isPureCurves_word hw) H.symm)
    (isIsotopic_braidTangle hw)⟩

/-- Pure curves have the tangle of a pure word. -/
theorem exists_isIsotopic_braidTangle {γ : Fin m → ℝ → ℂ} (h : IsPureCurves γ) :
    ∃ (w : BraidWord m) (hw : toPerm (ofWord w) = 1),
      (pureTangle h).IsIsotopic (braidTangle w hw) := by
  obtain ⟨φ, hφ, hw⟩ := exists_hom_wordLoop m
  obtain ⟨b, hb⟩ := hφ.2
    (MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (pureLoop h))))
  obtain ⟨w, rfl⟩ : ∃ w, Braid.BraidGroup.mk m (FreeGroup.mk w) = b := by
    obtain ⟨x, rfl⟩ := PresentedGroup.mk_surjective _ b
    exact ⟨x.toWord, congrArg _ FreeGroup.mk_toWord⟩
  rw [hw] at hb
  exact ⟨w, isIsotopic_of_homotopic_wordLoop h
    (Path.Homotopic.Quotient.eq.1 (MulOpposite.op_injective hb))⟩

end Published2.Links.PureCurves
