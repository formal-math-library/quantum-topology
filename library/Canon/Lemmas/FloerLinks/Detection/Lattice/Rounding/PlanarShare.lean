/-
Lemmas only: the sign share next to faces of one sign and where both signs are near.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.PlanarSector
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# The sign share of a sector with a free axis

On the level `15 / 16` of the indicator the sign share is at least `15 / 256` next to one sign
only.  Its slope on an axis is at most twice that of the indicator unless both signs are near on a
free axis.  Where both signs are near it is regular along the level.

## Main results

* `FloerLinks.Lattice.IsPlanarAt.le_signShare_of_sign`, `signShare_le_of_sign`
* `FloerLinks.Lattice.IsPlanarAt.abs_fderiv_signShare_le`
* `FloerLinks.Lattice.IsPlanarAt.fderiv_signShare_ne_zero`
-/

open Grid.Cubical Finset
open scoped ContDiff

noncomputable section

namespace FloerLinks.Lattice

variable {sheets : Set Square} {neg : Square → Bool} {v : Vertex} {o : Octant} {A B C : Plane}
  {p w : ℝ × ℝ × ℝ}

/-- A share lies between zero and one. -/
theorem axisShare_mem (v : Vertex) (A : Plane) (u : Bool) (p : ℝ × ℝ × ℝ) :
    axisShare v A u p ∈ Set.Icc 0 1 :=
  ⟨sideWeight_nonneg _ _, by
    show sideWeight u _ ≤ 1
    linarith [sideWeight_add u (pointCoord A p - normalCoord A v),
      sideWeight_nonneg (!u) (pointCoord A p - normalCoord A v)]⟩

/-- A share is strictly between zero and one in the overlap. -/
theorem axisShare_mem_Ioo {u : Bool} (h : |pointCoord A p - normalCoord A v| < 1 / 4) :
    axisShare v A u p ∈ Set.Ioo 0 1 := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 h
  set t := pointCoord A p - (normalCoord A v : ℝ)
  have hs : 0 < step t ∧ step t < 1 := by
    refine ⟨(step_nonneg t).lt_of_ne fun h0 => ?_, (step_le_one t).lt_of_ne fun h0 => ?_⟩
    · exact (deriv_step_pos (by linarith) h₂).ne' (IsLocalMin.deriv_eq_zero
        (Filter.Eventually.of_forall fun s => h0 ▸ step_nonneg s))
    · exact (deriv_step_pos (by linarith) h₂).ne' (IsLocalMax.deriv_eq_zero
        (Filter.Eventually.of_forall fun s => h0 ▸ step_le_one s))
  cases u <;> exact ⟨by simp [axisShare, sideWeight, t] at hs ⊢; linarith,
    by simp [axisShare, sideWeight, t] at hs ⊢; linarith⟩

/-- Outside the open interval of shares the step is flat. -/
theorem axisShare_mem_Ioo_of_deriv_ne_zero {u : Bool}
    (h : deriv step (pointCoord A p - normalCoord A v) ≠ 0) :
    axisShare v A u p ∈ Set.Ioo 0 1 := by
  set t := pointCoord A p - (normalCoord A v : ℝ)
  have h₀ : step t ≠ 0 := fun h0 => h (IsLocalMin.deriv_eq_zero
    (Filter.Eventually.of_forall fun s => h0 ▸ step_nonneg s))
  have h₁ : step t ≠ 1 := fun h0 => h (IsLocalMax.deriv_eq_zero
    (Filter.Eventually.of_forall fun s => h0 ▸ step_le_one s))
  have h2 := (step_nonneg t).lt_of_ne' h₀
  have h3 := (step_le_one t).lt_of_ne h₁
  cases u <;> exact ⟨by simp [axisShare, sideWeight]; linarith,
    by simp [axisShare, sideWeight]; linarith⟩

/-- The slope of a share along a line. -/
theorem hasDerivAt_axisShare (u : Bool) (p w : ℝ × ℝ × ℝ) :
    HasDerivAt (fun t : ℝ => axisShare v A u (p + t • w))
      (sideSgn u * deriv step (pointCoord A p - normalCoord A v) * pointCoord A w) 0 := by
  have hl : HasDerivAt (fun t : ℝ => pointCoord A (p + t • w) - (normalCoord A v : ℝ))
      (pointCoord A w) 0 := by
    simpa only [pointCoord_add_smul, id, one_mul] using
      (((hasDerivAt_id (0 : ℝ)).mul_const (pointCoord A w)).const_add
        (pointCoord A p)).sub_const (normalCoord A v : ℝ)
  have := (hasDerivAt_sideWeight u _).comp (0 : ℝ) hl
  simp only [zero_smul, add_zero] at this
  exact this

/-- The slope of a function of two shares from its two partial slopes. -/
theorem hasDerivAt_of_partial {Φ : ℝ → ℝ → ℝ} {X Z : ℝ → ℝ} {a b x z : ℝ}
    (hd : DifferentiableAt ℝ (Function.uncurry Φ) (X 0, Z 0))
    (ha : HasDerivAt (fun X => Φ X (Z 0)) a (X 0)) (hb : HasDerivAt (Φ (X 0)) b (Z 0))
    (hX : HasDerivAt X x 0) (hZ : HasDerivAt Z z 0) :
    HasDerivAt (fun t => Φ (X t) (Z t)) (a * x + b * z) 0 := by
  have h := hd.hasFDerivAt
  have e₁ : fderiv ℝ (Function.uncurry Φ) (X 0, Z 0) (1, 0) = a :=
    (h.comp_hasDerivAt (f := fun X => (X, Z 0)) (X 0)
      ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))).unique ha
  have e₂ : fderiv ℝ (Function.uncurry Φ) (X 0, Z 0) (0, 1) = b :=
    (h.comp_hasDerivAt (f := fun Z => (X 0, Z)) (Z 0)
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))).unique hb
  refine (h.comp_hasDerivAt (f := fun t => (X t, Z t)) 0 (hX.prodMk hZ)).congr_deriv ?_
  rw [show (x, z) = x • ((1 : ℝ), (0 : ℝ)) + z • ((0 : ℝ), (1 : ℝ)) by simp, map_add, map_smul,
    map_smul, e₁, e₂, smul_eq_mul, smul_eq_mul]
  ring

/-- Plane indicators are differentiable. -/
theorem differentiableAt_planeFun (m : Bool → Bool → Bool) (x : ℝ × ℝ) :
    DifferentiableAt ℝ (Function.uncurry (planeFun m)) x := by
  have hw : ∀ i, Differentiable ℝ (planeWeight i) := fun i => by
    cases i
    exacts [(differentiable_const (1 : ℝ)).sub (differentiable_id (𝕜 := ℝ) (E := ℝ)),
      differentiable_id (𝕜 := ℝ) (E := ℝ)]
  unfold planeFun Function.uncurry
  refine DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ => ?_
  cases m i j
  · simp
  · exact ((hw i).differentiableAt.comp x differentiableAt_fst).mul
      ((hw j).differentiableAt.comp x differentiableAt_snd)

/-- Plane sign shares are differentiable. -/
theorem differentiableAt_planeShare (m : Bool → Bool → Bool) (σ τ : Bool → Bool → ℝ)
    (x : ℝ × ℝ) : DifferentiableAt ℝ (Function.uncurry (planeShare m σ τ)) x := by
  have hw : ∀ i, Differentiable ℝ (planeWeight i) := fun i => by
    cases i
    exacts [(differentiable_const (1 : ℝ)).sub (differentiable_id (𝕜 := ℝ) (E := ℝ)),
      differentiable_id (𝕜 := ℝ) (E := ℝ)]
  have hf : ∀ i, DifferentiableAt ℝ (fun y : ℝ × ℝ => planeWeight i y.1) x := fun i =>
    (hw i).differentiableAt.comp x differentiableAt_fst
  have hg : ∀ i, DifferentiableAt ℝ (fun y : ℝ × ℝ => planeWeight i y.2) x := fun i =>
    (hw i).differentiableAt.comp x differentiableAt_snd
  unfold planeShare Function.uncurry
  refine DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ => ?_
  cases m i j
  · simp
  simp only [if_true]
  refine DifferentiableAt.add ?_ ?_
  · cases m (!i) j
    · simpa using (((hf i).mul (hf (!i))).mul (hg j)).const_mul (σ i j)
    · simp
  · cases m i (!j)
    · simpa using (((hf i).mul (hg j)).mul (hg (!j))).const_mul (τ i j)
    · simp

/-- The differential of the indicator in a plane model. -/
theorem PlaneModel.fderiv_sectorFun (M : PlaneModel sheets neg v o A B) :
    fderiv ℝ (sectorFun sheets v o) p w =
      planeFunDX M.sector (axisShare v B (M.up B) p) *
          (sideSgn (M.up A) * deriv step (pointCoord A p - normalCoord A v) * pointCoord A w) +
        planeFunDX (fun i j => M.sector j i) (axisShare v A (M.up A) p) *
          (sideSgn (M.up B) * deriv step (pointCoord B p - normalCoord B v) * pointCoord B w) := by
  rw [← (contDiff_sectorFun.differentiable (by simp) p).lineDeriv_eq_fderiv, lineDeriv,
    show (fun t : ℝ => sectorFun sheets v o (p + t • w)) = fun t : ℝ => planeFun M.sector
      (axisShare v A (M.up A) (p + t • w)) (axisShare v B (M.up B) (p + t • w)) from
        funext fun t => M.fun_eq _]
  refine (hasDerivAt_of_partial (differentiableAt_planeFun _ _) ?_ ?_
    (hasDerivAt_axisShare _ p w) (hasDerivAt_axisShare _ p w)).deriv
  · simpa using hasDerivAt_planeFun M.sector (axisShare v A (M.up A) p) _
  · simpa [planeFun_swap] using hasDerivAt_planeFun (fun i j => M.sector j i)
      (axisShare v B (M.up B) p) (axisShare v A (M.up A) p)

/-- The differential of the sign share in a plane model. -/
theorem PlaneModel.fderiv_signShare (M : PlaneModel sheets neg v o A B) :
    fderiv ℝ (signShare sheets neg v o) p w =
      planeShareDX M.sector M.signA M.signB (axisShare v A (M.up A) p)
          (axisShare v B (M.up B) p) *
          (sideSgn (M.up A) * deriv step (pointCoord A p - normalCoord A v) * pointCoord A w) +
        planeShareDX (fun i j => M.sector j i) (fun i j => M.signB j i) (fun i j => M.signA j i)
          (axisShare v B (M.up B) p) (axisShare v A (M.up A) p) *
          (sideSgn (M.up B) * deriv step (pointCoord B p - normalCoord B v) * pointCoord B w) := by
  rw [← (contDiff_signShare.differentiable (by simp) p).lineDeriv_eq_fderiv, lineDeriv,
    show (fun t : ℝ => signShare sheets neg v o (p + t • w)) = fun t : ℝ =>
      planeShare M.sector M.signA M.signB (axisShare v A (M.up A) (p + t • w))
        (axisShare v B (M.up B) (p + t • w)) from funext fun t => M.share_eq _]
  refine (hasDerivAt_of_partial (differentiableAt_planeShare _ _ _ _) ?_ ?_
    (hasDerivAt_axisShare _ p w) (hasDerivAt_axisShare _ p w)).deriv
  · simpa using hasDerivAt_planeShare M.sector M.signA M.signB (axisShare v A (M.up A) p) _
  · simpa [planeShare_swap] using hasDerivAt_planeShare (fun i j => M.sector j i)
      (fun i j => M.signB j i) (fun i j => M.signA j i) (axisShare v B (M.up B) p)
      (axisShare v A (M.up A) p)

/-- Changing both signs changes the share. -/
theorem planeShare_neg (m : Bool → Bool → Bool) (σ τ : Bool → Bool → ℝ) (X Z : ℝ) :
    planeShare m (fun i j => -σ i j) (fun i j => -τ i j) X Z = -planeShare m σ τ X Z := by
  simp only [planeShare, ← sum_neg_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by split_ifs <;> ring

namespace IsPlanarAt

/-- **Next to positive faces only the share is positive.** -/
theorem le_signShare_of_sign (h : IsPlanarAt sheets neg v o A B C) (hac : IsAcuteAt sheets v)
    (hF : sectorFun sheets v o p = 15 / 16) (hp : IsShareOfSign sheets neg v o p 1) :
    15 / 256 ≤ signShare sheets neg v o p := by
  obtain ⟨M⟩ := h.exists_planeModel hac
  rw [M.share_eq]
  exact le_planeShare_of_pure M.isUp (axisShare_mem _ _ _ _) (axisShare_mem _ _ _ _)
    ((M.fun_eq p).symm.trans hF) ((M.pure_iff p 1).1 hp)

/-- **Next to negative faces only the share is negative.** -/
theorem signShare_le_of_sign (h : IsPlanarAt sheets neg v o A B C) (hac : IsAcuteAt sheets v)
    (hF : sectorFun sheets v o p = 15 / 16) (hp : IsShareOfSign sheets neg v o p (-1)) :
    signShare sheets neg v o p ≤ -(15 / 256) := by
  obtain ⟨M⟩ := h.exists_planeModel hac
  obtain ⟨h₁, h₂⟩ := (M.pure_iff p (-1)).1 hp
  have := le_planeShare_of_pure (σ := fun i j => -M.signA i j) (τ := fun i j => -M.signB i j)
    M.isUp (axisShare_mem _ _ _ _) (axisShare_mem _ _ _ _) ((M.fun_eq p).symm.trans hF)
    ⟨fun i j hw => by simp only [h₁ i j hw, neg_neg],
      fun i j hw => by simp only [h₂ i j hw, neg_neg]⟩
  rw [planeShare_neg] at this
  rw [M.share_eq]
  linarith

/-- **On an axis with faces, or next to one sign, the share is at most twice as steep as the
indicator.** -/
theorem abs_fderiv_signShare_le (h : IsPlanarAt sheets neg v o A B C) (hac : IsAcuteAt sheets v)
    (hw : ∀ r, r ≠ A → pointCoord r w = 0)
    (hone : (∃ a, SameSector sheets v o a ∧ IsExposed sheets v a A) ∨
      ∃ s, IsShareOfSign sheets neg v o p s) :
    |fderiv ℝ (signShare sheets neg v o) p w| ≤ 2 * |fderiv ℝ (sectorFun sheets v o) p w| := by
  obtain ⟨M⟩ := h.exists_planeModel hac
  rw [M.fderiv_signShare, M.fderiv_sectorFun, hw B h.ne.symm]
  simp only [mul_zero, add_zero]
  rcases eq_or_ne (deriv step (pointCoord A p - normalCoord A v)) 0 with h0 | h0
  · simp [h0]
  rw [abs_mul, abs_mul (planeFunDX M.sector _), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  refine le_trans (abs_planeShareDX_le M.isUp (fun i j => ?_) (fun i j => ?_)
    (axisShare_mem _ _ _ _)
    (axisShare_mem _ _ _ _) (fun hfree _ => ?_) (axisShare_mem_Ioo_of_deriv_ne_zero h0))
    (mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two)
  · rcases M.unitA i j with e | e <;> simp [e]
  · rcases M.unitB i j with e | e <;> simp [e]
  · rcases hone with hex | ⟨s, hs⟩
    · exact absurd hfree (M.exposed_iff.1 hex)
    · exact ⟨s, (M.pure_iff p s).1 hs⟩

/-- **Where both signs are near the share is regular along the level.** -/
theorem fderiv_signShare_ne_zero (h : IsPlanarAt sheets neg v o A B C) (hac : IsAcuteAt sheets v)
    (hneg : ¬IsShareOfSign sheets neg v o p (-1)) (hpos : ¬IsShareOfSign sheets neg v o p 1)
    (hA : pointCoord A w ≠ 0 → |pointCoord A p - normalCoord A v| < 1 / 4)
    (hB : pointCoord B w ≠ 0 → |pointCoord B p - normalCoord B v| < 1 / 4)
    (hw : pointCoord A w ≠ 0 ∨ pointCoord B w ≠ 0)
    (hlevel : fderiv ℝ (sectorFun sheets v o) p w = 0) :
    fderiv ℝ (signShare sheets neg v o) p w ≠ 0 := by
  obtain ⟨M⟩ := h.exists_planeModel hac
  rw [M.fderiv_signShare]
  rw [M.fderiv_sectorFun] at hlevel
  have hne : ∀ {r : Plane} (u : Bool), pointCoord r w ≠ 0 →
      |pointCoord r p - normalCoord r v| < 1 / 4 →
      sideSgn u * deriv step (pointCoord r p - normalCoord r v) * pointCoord r w ≠ 0 :=
    fun u hr habs => mul_ne_zero (mul_ne_zero (by cases u <;> simp [sideSgn])
      (deriv_step_pos (by linarith [(abs_lt.1 habs).1]) (abs_lt.1 habs).2).ne') hr
  exact planeShare_dir_ne_zero M.isUp M.unitA M.unitB (axisShare_mem _ _ _ _)
    (axisShare_mem _ _ _ _) (fun e => hneg ((M.pure_iff p _).2 e))
    (fun e => hpos ((M.pure_iff p _).2 e)) (hw.imp (fun e => hne _ e (hA e))
      fun e => hne _ e (hB e))
    hlevel

end IsPlanarAt

end FloerLinks.Lattice

end
