import Canon.Lemmas.FoundationalLemmas.OmegaReplacement.Spectrum
import Canon.Topology.OmegaSpectrum
import Mathlib.Topology.Order.Compact

/-!
# The replacement is an Ω-spectrum

The adjoint `LX_n → Ω LX_{n+1}` of the structure map of the replacement is a homotopy equivalence:
a loop of the telescope has bounded height, and above that height it is a loop of one stage,
which is a point of `LX_n`.

## Main definitions and results

* `loopEquiv X n`: the homotopy equivalence `LX_n ≃ Ω LX_{n+1}`.
* `loopEquiv_apply`: its map is the adjoint of the structure map.
* `toOmegaSpectrum X`: the replacement as a `Topology.OmegaSpectrum`.
-/

universe u

open CategoryTheory
open scoped unitInterval

noncomputable section

namespace FoundationalLemmas.OmegaReplacement

variable {X : SequentialSpectrum.{u}} {n : ℕ}

/-- The loops of a level of the telescope at its base point. -/
abbrev TelescopeLoop (X : SequentialSpectrum.{u}) (n : ℕ) : Type u :=
  Path (Telescope.base X (n + 1)) (Telescope.base X (n + 1))

/-- The adjoint of the structure map of the replacement. -/
def toLoop (X : SequentialSpectrum.{u}) (n : ℕ) : C(Telescope X n, TelescopeLoop X n) :=
  ⟨fun p =>
    { toContinuousMap :=
        ⟨fun t => step t p, continuous_step.comp (continuous_id.prodMk continuous_const)⟩
      source' := step_zero p
      target' := step_one p },
    Path.continuous_uncurry_iff.1
      (continuous_step.comp (continuous_snd.prodMk continuous_fst))⟩

/-- The height of a loop: the greatest height of its points. -/
def loopHeight (γ : TelescopeLoop X n) : ℝ := sSup ((fun t => (γ t).height) '' Set.univ)

/-- The height of a loop depends continuously on it. -/
theorem continuous_loopHeight : Continuous (loopHeight : TelescopeLoop X n → ℝ) := by
  refine isCompact_univ.continuous_sSup ?_
  exact Telescope.continuous_height.comp continuous_eval

/-- The points of a loop lie below its height. -/
theorem le_loopHeight (γ : TelescopeLoop X n) (t : I) : (γ t).height ≤ loopHeight γ :=
  le_csSup (isCompact_univ.image (Telescope.continuous_height.comp γ.continuous)).bddAbove
    ⟨t, trivial, rfl⟩

/-- The height of a loop is not negative. -/
theorem loopHeight_nonneg (γ : TelescopeLoop X n) : 0 ≤ loopHeight γ :=
  (γ 0).height_nonneg.trans (le_loopHeight γ 0)

/-- The height of the loop of a point is the height of the point less one, cut off at `0`. -/
theorem loopHeight_toLoop (p : Telescope X n) : loopHeight (toLoop X n p) = lowered p := by
  refine le_antisymm (csSup_le ⟨_, 0, trivial, rfl⟩ ?_) ?_
  · rintro _ ⟨t, -, rfl⟩
    exact climb_le _ t
  · exact (climb_half (lowered_nonneg p)).ge.trans (le_loopHeight (toLoop X n p) half)

/-- A point of a loop with height below `j + 2`, less one, has an image in the stage `j`. -/
theorem height_lt_of_loopHeight_lt (γ : TelescopeLoop X n) {j : ℕ}
    (h : loopHeight γ + 1 < (j + 1 : ℕ) + 1) (t : I) : (γ t).height < j + 1 := by
  push_cast at h
  linarith [le_loopHeight γ t]

/-- The loop of the stage `j` given by a loop of the telescope that is low enough. -/
def stageLoop (γ : TelescopeLoop X n) (j : ℕ) (h : loopHeight γ + 1 < (j + 1 : ℕ) + 1) :
    (iterLoop X (j + 1) n).carrier :=
  ({ toContinuousMap := ⟨fun t => (γ t).pt j (height_lt_of_loopHeight_lt γ h t),
       Telescope.continuous_pt_comp γ.continuous j _⟩
     source' := Telescope.pt_congr γ.source j _
     target' := Telescope.pt_congr γ.target j _ } :
    Path (iterLoop X j (n + 1)).base (iterLoop X j (n + 1)).base)

/-- A loop of the telescope as a point one level down, one step above the height of the loop. -/
def ofLoop (X : SequentialSpectrum.{u}) (n : ℕ) : C(TelescopeLoop X n, Telescope X n) :=
  ⟨fun γ => Telescope.mk (loopHeight γ + 1) (by linarith [loopHeight_nonneg γ])
      (fun k => match k with
        | 0 => fun h => absurd h (by push_cast; linarith [loopHeight_nonneg γ])
        | j + 1 => fun h => stageLoop γ j h)
      fun k h h' => match k with
        | 0 => absurd h (by push_cast; linarith [loopHeight_nonneg γ])
        | j + 1 => evalLoop_ext fun t =>
            (γ t).compat j (height_lt_of_loopHeight_lt γ h t)
              (height_lt_of_loopHeight_lt γ h' t),
    Telescope.continuous_iff.2 ⟨continuous_loopHeight.add continuous_const, fun k => by
      cases k with
      | zero =>
        refine continuous_iff_continuousAt.2 fun γ => absurd γ.2 ?_
        simp only [Nat.cast_zero, zero_add, not_lt]
        linarith [loopHeight_nonneg γ.1]
      | succ j =>
        refine Path.continuous_uncurry_iff.1 ?_
        exact Telescope.continuous_pt_comp
          (continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk
            continuous_snd)) j fun w => height_lt_of_loopHeight_lt w.1.1 w.1.2 w.2⟩⟩

/-- The time `r` between the run and the plain parameter. -/
def blend (r : I) (L : ℝ) (t : I) : I :=
  Set.projIcc 0 1 zero_le_one ((1 - (r : ℝ)) * runTime L t + r * t)

/-- A blended time starts at `0`. -/
theorem blend_zero {r : I} {L : ℝ} (hL : 0 ≤ L) : blend r L 0 = 0 := by
  simp [blend, runTime_zero hL]

/-- A blended time ends at `1`. -/
theorem blend_one {r : I} {L : ℝ} (hL : 0 ≤ L) : blend r L 1 = 1 := by
  simp [blend, runTime_one hL]

/-- Blending by `0` gives the time of the run. -/
theorem blend_zero_left (L : ℝ) (t : I) : blend 0 L t = runTime L t := by
  simp [blend]

/-- Blending by `1` gives the plain time. -/
theorem blend_one_left (L : ℝ) (t : I) : blend 1 L t = t := by
  simp [blend]

/-- Without a climb every blended time is the plain time. -/
theorem blend_zero_top (r t : I) : blend r 0 t = t := by
  unfold blend
  rw [runTime_zero_left, ← add_mul, sub_add_cancel, one_mul, Set.projIcc_val]

/-- Blending is continuous. -/
theorem continuous_blend : Continuous fun q : I × ℝ × I => blend q.1 q.2.1 q.2.2 := by
  unfold blend
  have := continuous_subtype_val.comp
    (continuous_runTime.comp (continuous_snd (X := I) (Y := ℝ × I)))
  exact continuous_projIcc.comp (((continuous_const.sub
    (continuous_subtype_val.comp continuous_fst)).mul this).add
      ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))

/-- The height at the time `r` of the deformation of a point. -/
def deformHeight (r : I) (p : Telescope X n) : ℝ :=
  (1 - (r : ℝ)) * (lowered p + 1) + r * p.height

/-- The deformation does not go below the height of the point. -/
theorem height_le_deformHeight (r : I) (p : Telescope X n) :
    p.height ≤ deformHeight r p := by
  have h : p.height ≤ lowered p + 1 := by
    have := le_max_left (p.height - 1) 0
    unfold lowered
    linarith
  unfold deformHeight
  nlinarith [mul_le_mul_of_nonneg_left h (sub_nonneg.2 r.2.2)]

/-- The deformed point has images in the stages above its height. -/
theorem height_lt_of_deformHeight_lt {r : I} {p : Telescope X n} {k : ℕ}
    (h : deformHeight r p < k + 1) : p.height < k + 1 :=
  (height_le_deformHeight r p).trans_lt h

/-- A deformed point below height `1` has no climb. -/
theorem lowered_eq_zero_of_deformHeight_lt {r : I} {p : Telescope X n}
    (h : deformHeight r p < ((0 : ℕ) : ℝ) + 1) : lowered p = 0 :=
  max_eq_right (by
    have := height_lt_of_deformHeight_lt h
    push_cast at this
    linarith)

/-- The reparametrised loop of the stage `j + 1` of a point. -/
def blendLoop (r : I) (p : Telescope X n) (j : ℕ) (h : p.height < (j + 1 : ℕ) + 1) :
    (iterLoop X (j + 1) n).carrier :=
  ({ toContinuousMap := ⟨fun t => evalLoop (p.pt (j + 1) h) (blend r (lowered p) t),
       (continuous_evalLoop j n).comp (continuous_const.prodMk (continuous_blend.comp
         (continuous_const.prodMk (continuous_const.prodMk continuous_id))))⟩
     source' := by simp [blend_zero (lowered_nonneg p)]
     target' := by simp [blend_one (lowered_nonneg p)] } :
    Path (iterLoop X j (n + 1)).base (iterLoop X j (n + 1)).base)

/-- The deformation of a point from the point of its loop to itself. -/
def deformPoint (r : I) (p : Telescope X n) : Telescope X n :=
  Telescope.mk (deformHeight r p) (p.height_nonneg.trans (height_le_deformHeight r p))
    (fun k => match k with
      | 0 => fun h => p.pt 0 (height_lt_of_deformHeight_lt h)
      | j + 1 => fun h => blendLoop r p j (height_lt_of_deformHeight_lt h))
    fun k h h' => match k with
      | 0 => evalLoop_ext fun t =>
          (congrArg (fun y => evalLoop y t) (p.compat 0 (height_lt_of_deformHeight_lt h)
            (height_lt_of_deformHeight_lt h'))).trans
            (congrArg (evalLoop (p.pt 1 (height_lt_of_deformHeight_lt h')))
              (by rw [lowered_eq_zero_of_deformHeight_lt h, blend_zero_top]))
      | j + 1 => evalLoop_ext fun t =>
          congrArg (fun y => evalLoop y (blend r (lowered p) t))
            (p.compat (j + 1) (height_lt_of_deformHeight_lt h) (height_lt_of_deformHeight_lt h'))

/-- The deformation of points is continuous. -/
theorem continuous_deformPoint :
    Continuous fun q : I × Telescope X n => deformPoint q.1 q.2 := by
  have hh : Continuous fun q : I × Telescope X n => deformHeight q.1 q.2 :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_lowered.comp continuous_snd).add continuous_const)).add
      ((continuous_subtype_val.comp continuous_fst).mul
        (Telescope.continuous_height.comp continuous_snd))
  refine Telescope.continuous_iff.2 ⟨hh, fun k => ?_⟩
  let U := {q : I × Telescope X n // deformHeight q.1 q.2 < k + 1}
  have hpt : Continuous fun q : U => q.1.2.pt k (height_lt_of_deformHeight_lt q.2) :=
    Telescope.continuous_pt_comp (continuous_snd.comp continuous_subtype_val) k _
  cases k with
  | zero => exact hpt
  | succ j =>
    refine Path.continuous_uncurry_iff.1 ?_
    exact (continuous_evalLoop j n).comp ((hpt.comp continuous_fst).prodMk
      (continuous_blend.comp ((continuous_fst.comp (continuous_subtype_val.comp
        continuous_fst)).prodMk ((continuous_lowered.comp (continuous_snd.comp
          (continuous_subtype_val.comp continuous_fst))).prodMk continuous_snd))))

/-- The point of the loop of a point is homotopic to the point. -/
def ofLoopToLoopHomotopy (X : SequentialSpectrum.{u}) (n : ℕ) :
    ((ofLoop X n).comp (toLoop X n)).Homotopy (ContinuousMap.id _) where
  toFun q := deformPoint q.1 q.2
  continuous_toFun := continuous_deformPoint
  map_zero_left p := by
    refine Telescope.ext_of (show deformHeight 0 p = loopHeight (toLoop X n p) + 1 by
        rw [loopHeight_toLoop]; simp [deformHeight])
      fun k hp hq => ?_
    cases k with
    | zero =>
      exact absurd hq (not_lt.2 (by
        simp only [ofLoop, Nat.cast_zero, zero_add, ContinuousMap.comp_apply,
          ContinuousMap.coe_mk]
        linarith [loopHeight_nonneg (toLoop X n p)]))
    | succ j =>
      have hl : lowered p < j + 1 := by
        have h := hq
        change loopHeight (toLoop X n p) + 1 < _ at h
        rw [loopHeight_toLoop] at h
        push_cast at h
        linarith
      refine evalLoop_ext fun t => Eq.trans ?_ (dif_pos hl).symm
      exact congrArg (evalLoop _) (blend_zero_left _ _)
  map_one_left p := by
    refine Telescope.ext_of (show deformHeight 1 p = p.height by simp [deformHeight])
      fun k hp hq => ?_
    cases k with
    | zero => rfl
    | succ j => exact evalLoop_ext fun t => congrArg (evalLoop _) (blend_one_left _ _)

/-- The top of the climb at the time `r` of the deformation of a loop. -/
def liftTop (r : I) (γ : TelescopeLoop X n) : ℝ := (r : ℝ) * loopHeight γ

/-- The top of the climb of a deformed loop is not negative. -/
theorem liftTop_nonneg (r : I) (γ : TelescopeLoop X n) : 0 ≤ liftTop r γ :=
  mul_nonneg r.2.1 (loopHeight_nonneg γ)

/-- The point at a time of a loop that climbs a share `r` of its height before it runs. -/
def liftPoint (r : I) (γ : TelescopeLoop X n) (t : I) : Telescope X (n + 1) :=
  Telescope.mk (max (γ (runTime (liftTop r γ) t)).height (climb (liftTop r γ) t))
    ((Telescope.height_nonneg _).trans (le_max_left _ _))
    (fun k h => (γ (runTime (liftTop r γ) t)).pt k ((le_max_left _ _).trans_lt h))
    fun k h h' => (γ (runTime (liftTop r γ) t)).compat k ((le_max_left _ _).trans_lt h)
      ((le_max_left _ _).trans_lt h')

/-- A deformed loop starts at the base point. -/
theorem liftPoint_zero (r : I) (γ : TelescopeLoop X n) :
    liftPoint r γ 0 = Telescope.base X (n + 1) := by
  have e : γ (runTime (liftTop r γ) 0) = Telescope.base X (n + 1) := by
    rw [runTime_zero (liftTop_nonneg r γ)]; exact γ.source
  refine Telescope.ext_of ?_ fun k _ _ => Telescope.pt_congr e k _
  change max _ _ = (0 : ℝ)
  rw [e, climb_zero (liftTop_nonneg r γ)]
  exact max_self _

/-- A deformed loop ends at the base point. -/
theorem liftPoint_one (r : I) (γ : TelescopeLoop X n) :
    liftPoint r γ 1 = Telescope.base X (n + 1) := by
  have e : γ (runTime (liftTop r γ) 1) = Telescope.base X (n + 1) := by
    rw [runTime_one (liftTop_nonneg r γ)]; exact γ.target
  refine Telescope.ext_of ?_ fun k _ _ => Telescope.pt_congr e k _
  change max _ _ = (0 : ℝ)
  rw [e, climb_one (liftTop_nonneg r γ)]
  exact max_self _

/-- The deformation of loops is continuous. -/
theorem continuous_liftPoint :
    Continuous fun q : (I × TelescopeLoop X n) × I => liftPoint q.1.1 q.1.2 q.2 := by
  have hL : Continuous fun q : (I × TelescopeLoop X n) × I => (liftTop q.1.1 q.1.2, q.2) :=
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul
      (continuous_loopHeight.comp (continuous_snd.comp continuous_fst))).prodMk continuous_snd
  have hP : Continuous fun q : (I × TelescopeLoop X n) × I =>
      q.1.2 (runTime (liftTop q.1.1 q.1.2) q.2) :=
    continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk
      (continuous_runTime.comp hL))
  exact Telescope.continuous_iff.2
    ⟨(Telescope.continuous_height.comp hP).max (continuous_climb.comp hL), fun k =>
      Telescope.continuous_pt_comp (hP.comp continuous_subtype_val) k _⟩

/-- The loop that climbs a share `r` of the height of a loop before it runs. -/
def liftLoop (r : I) (γ : TelescopeLoop X n) : TelescopeLoop X n where
  toFun t := liftPoint r γ t
  continuous_toFun := continuous_liftPoint.comp
    ((continuous_const (y := (r, γ))).prodMk continuous_id)
  source' := liftPoint_zero r γ
  target' := liftPoint_one r γ

/-- A loop is homotopic to the loop of its point. -/
def toLoopOfLoopHomotopy (X : SequentialSpectrum.{u}) (n : ℕ) :
    (ContinuousMap.id _).Homotopy ((toLoop X n).comp (ofLoop X n)) where
  toFun q := liftLoop q.1 q.2
  continuous_toFun := Path.continuous_uncurry_iff.1 continuous_liftPoint
  map_zero_left γ := by
    have h : liftTop 0 γ = 0 := by simp [liftTop]
    refine Path.ext (funext fun t => ?_)
    have e : γ (runTime (liftTop 0 γ) t) = γ t := by rw [h, runTime_zero_left]
    refine Telescope.ext_of ?_ fun k _ _ => Telescope.pt_congr e k _
    change max _ _ = (γ t).height
    rw [e, h, climb_zero_left]
    exact max_eq_left (Telescope.height_nonneg _)
  map_one_left γ := by
    refine Path.ext (funext fun t => ?_)
    have h1 : liftTop 1 γ = loopHeight γ := by simp [liftTop]
    have h2 : lowered (ofLoop X n γ) = loopHeight γ := by
      show max (loopHeight γ + 1 - 1) 0 = loopHeight γ
      rw [add_sub_cancel_right, max_eq_left (loopHeight_nonneg γ)]
    refine Telescope.ext_of ?_ fun k hp hq => ?_
    · change max _ _ = climb (lowered (ofLoop X n γ)) t
      rw [h1, h2]
      refine max_eq_right ?_
      rcases (climb_le (loopHeight γ) t).lt_or_eq with h | h
      · rcases runTime_of_climb_lt h with e | e <;> rw [e]
        · rw [γ.source]; exact climb_nonneg (loopHeight_nonneg γ) t
        · rw [γ.target]; exact climb_nonneg (loopHeight_nonneg γ) t
      · exact (le_loopHeight γ _).trans h.ge
    · change _ = dite _ _ _
      split_ifs with h
      · exact Telescope.pt_congr (p := γ (runTime (liftTop 1 γ) t))
          (q := γ (runTime (lowered (ofLoop X n γ)) t)) (by rw [h1, h2]) k _
      · have hlt : climb (loopHeight γ) t < loopHeight γ := by
          rw [h2] at h
          change climb (lowered (ofLoop X n γ)) t < _ at hq
          rw [h2] at hq
          exact hq.trans_le (not_lt.1 h)
        rcases runTime_of_climb_lt hlt with e | e
        · exact Telescope.pt_congr (p := γ (runTime (liftTop 1 γ) t))
            (q := Telescope.base X (n + 1)) (by rw [h1, e]; exact γ.source) k _
        · exact Telescope.pt_congr (p := γ (runTime (liftTop 1 γ) t))
            (q := Telescope.base X (n + 1)) (by rw [h1, e]; exact γ.target) k _

/-- The homotopy equivalence `LX_n ≃ Ω LX_{n+1}`. -/
def loopEquiv (X : SequentialSpectrum.{u}) (n : ℕ) :
    ContinuousMap.HomotopyEquiv (Telescope X n) (TelescopeLoop X n) where
  toFun := toLoop X n
  invFun := ofLoop X n
  left_inv := ⟨ofLoopToLoopHomotopy X n⟩
  right_inv := ⟨(toLoopOfLoopHomotopy X n).symm⟩

/-- The homotopy equivalence `LX_n ≃ Ω LX_{n+1}` is the adjoint of the structure map. -/
theorem loopEquiv_apply (X : SequentialSpectrum.{u}) (n : ℕ) (p : Telescope X n) (t : I) :
    (loopEquiv X n).toFun p t = (replacementObj X).structMap n (t, p) := rfl

/-- The replacement, as an Ω-spectrum. -/
def toOmegaSpectrum (X : SequentialSpectrum.{u}) : Topology.OmegaSpectrum.{u} where
  space := Telescope X
  base := Telescope.base X
  equiv := loopEquiv X
  equiv_base _ := Path.ext (funext fun t => step_base t)

end FoundationalLemmas.OmegaReplacement

end
