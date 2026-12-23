/-
The indices of ends given by complex linear and by diagonal frames.
-/
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Index
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.ScaledFrames
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.TameEnds
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Families of tame paths

The index of an end that is given by a tame path of frames depends on the values of the frames at
real vectors alone, if these form Lagrangian subspaces.  For diagonal frames it is a sum over the
entries, each of which counts by how many multiples of `π` its argument turns.

## Main definitions

* `ScaledHalfPlane.expFrame L`: diagonal frames with given logarithms.

## Main results

* `ScaledHalfPlane.isTamePath_and_endIndex_eq`: complex linear frames suffice.
* `ScaledHalfPlane.endIndex_expFrame`: the index of a diagonal path.
-/

open Set
open scoped ContDiff
open FloerAnalysis (CR.realSubspace Continuation.standardForm)
open FloerAnalysis.Scaling (mulI)

noncomputable section

namespace ScaledHalfPlane

variable {d : ℕ} {E E' : ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ}

/-- Terms that agree on the interval have one index. -/
theorem IsInvertibleEnd.endIndex_congr {T T' : ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ}
    (hT : IsInvertibleEnd T) (h : EqOn T' T (Icc 0 Real.pi)) :
    IsInvertibleEnd T' ∧ endIndex T' = endIndex T := by
  obtain ⟨ε, hε, h2⟩ := hT.exists_near
  exact h2 _ (hT.1.congr h) fun θ hθ => by rw [h hθ, sub_self, norm_zero]; exact hε.le

/-- Paths of frames count up to their values on the interval. -/
theorem IsTamePath.congr (hE : IsTamePath E) (h : EqOn E' E (Icc 0 Real.pi)) :
    IsTamePath E' ∧ endIndex (twistTerm E') = endIndex (twistTerm E) := by
  have h0 := h (left_mem_Icc.2 Real.pi_pos.le)
  have hπ := h (right_mem_Icc.2 Real.pi_pos.le)
  refine ⟨⟨hE.contDiffOn.congr h, fun θ hθ v hv => h hθ ▸ hE.tame θ hθ v hv,
    fun a ha b hb => h0 ▸ hπ ▸ hE.lagrangian a ha b hb,
    fun a ha b hb => h0 ▸ hπ ▸ hE.transverse a ha b hb⟩, ?_⟩
  have h1 : EqOn (twistTerm E') (twistTerm E) (Icc 0 Real.pi) := fun θ hθ => by
    rw [twistTerm, twistTerm, h hθ, derivWithin_congr h (h hθ)]
  obtain ⟨ε, hε, h2⟩ := hE.isInvertibleEnd.exists_near
  exact (h2 _ (hE.isInvertibleEnd.1.congr h1) fun θ hθ => by
    rw [h1 hθ, sub_self, norm_zero]; exact hε.le).2

/-- The index is constant in families of tame paths that are given on the interval alone. -/
theorem endIndex_eq_of_family {G : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ}
    (hG : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => G x.1 x.2) (Icc 0 1 ×ˢ Icc 0 Real.pi))
    (h : ∀ s ∈ Icc (0 : ℝ) 1, IsTamePath (G s)) (h0 : EqOn E (G 0) (Icc 0 Real.pi))
    (h1 : EqOn E' (G 1) (Icc 0 Real.pi)) :
    endIndex (twistTerm E) = endIndex (twistTerm E') :=
  ((h 0 (left_mem_Icc.2 zero_le_one)).congr h0).2.trans ((endIndex_twistTerm_eq hG h).trans
    ((h 1 (right_mem_Icc.2 zero_le_one)).congr h1).2.symm)

/-- **Complex linear frames suffice**: a tame path of frames of Lagrangian subspaces has the index
of the complex linear one with the same values at the real vectors. -/
theorem isTamePath_and_endIndex_eq (hE : ContDiffOn ℝ ∞ E (Icc 0 Real.pi))
    (htame : ∀ θ ∈ Icc 0 Real.pi, ∀ v, v ≠ 0 →
      0 < Continuation.standardForm d (E θ v) (E θ (Complex.I • v)))
    (hL : ∀ θ ∈ Icc 0 Real.pi, ∀ a ∈ CR.realSubspace d, ∀ b ∈ CR.realSubspace d,
      Continuation.standardForm d (E θ a) (E θ b) = 0)
    (htrans : ∀ a ∈ CR.realSubspace d, ∀ b ∈ CR.realSubspace d, E 0 a = E Real.pi b → a = 0)
    (hE' : ∀ θ ∈ Icc 0 Real.pi, ∀ v,
      E' θ v = E θ (reVector d v) + Complex.I • E θ (imVector d v)) :
    IsTamePath E ∧ endIndex (twistTerm E) = endIndex (twistTerm E') := by
  have h0 := left_mem_Icc.2 Real.pi_pos.le
  have hπ := right_mem_Icc.2 Real.pi_pos.le
  refine ⟨⟨hE, htame, fun a ha b hb => ⟨hL 0 h0 a ha b hb, hL _ hπ a ha b hb⟩, htrans⟩, Eq.symm ?_⟩
  have hG : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => scaledFrame x.1 (E x.2))
      (Icc 0 1 ×ˢ Icc 0 Real.pi) := fun x hx => by
    have h1 : ContDiffWithinAt ℝ ∞ (fun x : ℝ × ℝ => E x.2) (Icc 0 1 ×ˢ Icc 0 Real.pi) x :=
      (hE x.2 hx.2).comp x contDiffWithinAt_snd fun y hy => hy.2
    have h2 : ContDiffWithinAt ℝ ∞ (fun x : ℝ × ℝ => Ring.inverse (E x.2))
        (Icc 0 1 ×ˢ Icc 0 Real.pi) x := by
      obtain ⟨u, hu⟩ := isUnit_of_tame (htame x.2 hx.2)
      have h3 : ContDiffAt ℝ ∞ Ring.inverse (E x.2) := hu ▸ contDiffAt_ringInverse ℝ u
      exact h3.comp_contDiffWithinAt x h1
    have h3 := (h1.mul (contDiffWithinAt_const (c := mulI (Fin d → ℂ)))).mul h2
    have h4 := (FloerAnalysis.Scaling.contDiffAt_scaleToI (n := ∞)
      (isUnit_frameStructure_add (htame x.2 hx.2))
      (isUnit_one_add_deviation (htame x.2 hx.2) hx.1)).comp_contDiffWithinAt x
        (contDiffWithinAt_fst.prodMk h3)
    exact (h1.mul contDiffWithinAt_const).add ((h4.mul h1).mul contDiffWithinAt_const)
  refine endIndex_eq_of_family (G := fun s θ => scaledFrame s (E θ)) hG (fun s hs => ⟨?_,
    fun θ hθ v hv => scaledFrame_pos (htame θ hθ) (hL θ hθ) hs hv, fun a ha b hb => ?_,
    fun a ha b hb => ?_⟩) (fun θ hθ => ?_) (fun θ hθ => (scaledFrame_one (htame θ hθ)).symm)
  · exact hG.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun θ hθ => ⟨hs, hθ⟩
  · simp only [scaledFrame_of_mem _ _ ha, scaledFrame_of_mem _ _ hb]
    exact ⟨hL 0 h0 a ha b hb, hL _ hπ a ha b hb⟩
  · simp only [scaledFrame_of_mem _ _ ha, scaledFrame_of_mem _ _ hb]
    exact htrans a ha b hb
  · refine ContinuousLinearMap.ext fun v => ?_
    rw [hE' θ hθ, scaledFrame_apply, FloerAnalysis.Scaling.scaleToI_zero]
    rfl

/-- The frame with the diagonal entries `exp (L j)`. -/
def expFrame (L : Fin d → ℂ) : (Fin d → ℂ) →L[ℝ] Fin d → ℂ :=
  ContinuousLinearMap.mul ℝ (Fin d → ℂ) fun j => Complex.exp (L j)

/-- The entries of a diagonal frame. -/
theorem expFrame_apply (L v : Fin d → ℂ) (j : Fin d) : expFrame L v j = Complex.exp (L j) * v j :=
  rfl

/-- Paths of diagonal frames are tame if no argument turns by a multiple of `π`. -/
theorem isTamePath_expFrame {L : ℝ → Fin d → ℂ} (hL : ContDiffOn ℝ ∞ L (Icc 0 Real.pi))
    (h : ∀ j, Real.sin ((L 0 j).im - (L Real.pi j).im) ≠ 0) :
    IsTamePath fun θ => expFrame (L θ) where
  contDiffOn := (ContinuousLinearMap.mul ℝ (Fin d → ℂ)).contDiff.comp_contDiffOn
    (contDiffOn_pi.2 fun j => (contDiffOn_pi.1 hL j).cexp)
  tame θ _ v hv := by
    have h1 : expFrame (L θ) (Complex.I • v) = Complex.I • expFrame (L θ) v :=
      funext fun j => mul_left_comm _ _ _
    rw [h1]
    refine FloerAnalysis.Continuation.standardForm_pos fun h2 => hv (funext fun j => ?_)
    exact (mul_eq_zero.1 (congrFun h2 j)).resolve_left (Complex.exp_ne_zero _)
  lagrangian a ha b hb := by
    have h1 (M : Fin d → ℂ) : Continuation.standardForm d (expFrame M a) (expFrame M b) = 0 := by
      rw [FloerAnalysis.Continuation.standardForm_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      simp only [expFrame_apply, Complex.mul_re, Complex.mul_im, ha k, hb k]
      ring
    exact ⟨h1 _, h1 _⟩
  transverse a ha b hb hab := funext fun j => by
    have h1 : Complex.exp (L 0 j) * a j = Complex.exp (L Real.pi j) * b j := congrFun hab j
    have h2 : Complex.exp (L 0 j - L Real.pi j) * a j = b j := by
      rw [Complex.exp_sub, div_mul_eq_mul_div, h1, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
    have h3 := congrArg Complex.im h2
    rw [Complex.mul_im, ha j, hb j, mul_zero, zero_add, Complex.exp_im, Complex.sub_im] at h3
    exact Complex.ext ((mul_eq_zero.1 h3).resolve_left
      (mul_ne_zero (Real.exp_pos _).ne' (h j))) (ha j)

/-- The arguments of the entries of a path of diagonal frames can be made linear. -/
theorem endIndex_expFrame_eq {L : ℝ → Fin d → ℂ} (hL : ContDiffOn ℝ ∞ L (Icc 0 Real.pi))
    (h : ∀ j, Real.sin ((L 0 j).im - (L Real.pi j).im) ≠ 0) :
    endIndex (twistTerm fun θ => expFrame (L θ)) =
      endIndex (twistTerm fun θ => expFrame fun j =>
        (((L 0 j).im + θ / Real.pi * ((L Real.pi j).im - (L 0 j).im) : ℝ) : ℂ) * Complex.I) := by
  let M (θ : ℝ) (j : Fin d) : ℂ :=
    (((L 0 j).im + θ / Real.pi * ((L Real.pi j).im - (L 0 j).im) : ℝ) : ℂ) * Complex.I
  have hM : ContDiff ℝ ∞ M := contDiff_pi.2 fun j => by
    have h1 : ContDiff ℝ ∞ fun θ : ℝ =>
        (L 0 j).im + θ / Real.pi * ((L Real.pi j).im - (L 0 j).im) := by fun_prop
    exact (Complex.ofRealCLM.contDiff.comp h1).mul contDiff_const
  have hLM : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => (1 - z.1) • L z.2 + z.1 • M z.2)
      (Icc 0 1 ×ˢ Icc 0 Real.pi) := by
    have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => L z.2) (Icc 0 1 ×ˢ Icc 0 Real.pi) :=
      hL.comp contDiffOn_snd fun z hz => hz.2
    have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => M z.2) (Icc 0 1 ×ˢ Icc 0 Real.pi) :=
      (hM.comp contDiff_snd).contDiffOn
    exact ((contDiffOn_const.sub contDiffOn_fst).smul h1).add (contDiffOn_fst.smul h2)
  refine endIndex_eq_of_family (G := fun s θ => expFrame ((1 - s) • L θ + s • M θ))
    ((ContinuousLinearMap.mul ℝ (Fin d → ℂ)).contDiff.comp_contDiffOn
      (contDiffOn_pi.2 fun j => (contDiffOn_pi.1 hLM j).cexp)) (fun s hs => isTamePath_expFrame
      (hLM.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun θ hθ => ⟨hs, hθ⟩) fun j => ?_)
    (fun θ _ => ?_) (fun θ _ => ?_)
  · convert h j using 2
    simp [M]
    ring
  · simp
  · simp [M]

/-- Diagonal frames are invertible. -/
theorem isInvertible_expFrame (L : Fin d → ℂ) : (expFrame L).IsInvertible := by
  refine .of_inverse (g := expFrame (-L)) ?_ ?_ <;>
    refine ContinuousLinearMap.ext fun v => funext fun j => ?_ <;>
      simp [expFrame_apply, ← mul_assoc, ← Complex.exp_add]

/-- The term of a path of diagonal frames whose arguments are linear. -/
theorem twistTerm_expFrame (a c : Fin d → ℝ) {θ : ℝ} (hθ : θ ∈ Icc 0 Real.pi) (v : Fin d → ℂ)
    (j : Fin d) :
    twistTerm (fun θ => expFrame fun j => ((a j + θ * c j : ℝ) : ℂ) * Complex.I) θ v j =
      -c j * v j := by
  let L (θ : ℝ) (j : Fin d) : ℂ := ((a j + θ * c j : ℝ) : ℂ) * Complex.I
  have h1 : HasDerivAt (fun θ j => Complex.exp (L θ j))
      (fun j => Complex.exp (L θ j) * (c j * Complex.I)) θ := hasDerivAt_pi.2 fun j => by
    have h2 : HasDerivAt (fun θ : ℝ => a j + θ * c j) (c j) θ := by
      simpa using ((hasDerivAt_id θ).mul_const (c j)).const_add (a j)
    exact (h2.ofReal_comp.mul_const Complex.I).cexp
  have h2 := ((ContinuousLinearMap.mul ℝ (Fin d → ℂ)).hasFDerivAt.comp_hasDerivAt θ
    h1).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc Real.pi_pos θ hθ)
  have h3 : derivWithin (fun θ => expFrame (L θ)) (Icc 0 Real.pi) θ v =
      expFrame (L θ) (fun j => c j * Complex.I * v j) := by
    refine (DFunLike.congr_fun h2 v).trans (funext fun j => ?_)
    exact mul_assoc _ _ _
  have h4 : twistTerm (fun θ => expFrame (L θ)) θ v = Complex.I • (expFrame (L θ)).inverse
      (derivWithin (fun θ => expFrame (L θ)) (Icc 0 Real.pi) θ v) :=
    rfl
  rw [h3, (isInvertible_expFrame _).inverse_apply_self] at h4
  refine (congrFun h4 j).trans ?_
  change Complex.I * (c j * Complex.I * v j) = _
  linear_combination (c j * v j) * Complex.I_mul_I

/-- In dimension zero everything is invertible, of index zero. -/
theorem isInvertibleEnd_zero (T : ℝ → (Fin 0 → ℂ) →L[ℝ] Fin 0 → ℂ) :
    IsInvertibleEnd T ∧ endIndex T = 0 := by
  have h1 (E : Type) [NormedAddCommGroup E] [Subsingleton E] (μ : MeasureTheory.Measure ℂ) :
      Subsingleton (MeasureTheory.Lp E 4 μ) :=
    ⟨fun f g => MeasureTheory.Lp.ext (.of_forall fun _ => Subsingleton.elim _ _)⟩
  have h2 := h1 (Fin 0 → ℂ)
  have h3 := h1 ((Fin 0 → ℂ) × (Fin 0 → ℂ) × (Fin 0 → ℂ))
  refine ⟨⟨continuousOn_const.congr fun _ _ => Subsingleton.elim _ 0,
    fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩, ?_⟩
  rw [endIndex, LinearMap.index_eq_finrank_sub, Module.finrank_zero_of_subsingleton,
    Module.finrank_zero_of_subsingleton]
  rfl

/-- **The index of a diagonal path** in two variables. -/
theorem endIndex_expFrame {L : ℝ → Fin 2 → ℂ} (hL : ContDiffOn ℝ ∞ L (Icc 0 Real.pi))
    (h : ∀ j, Real.sin ((L 0 j).im - (L Real.pi j).im) ≠ 0) :
    endIndex (twistTerm fun θ => expFrame (L θ)) =
      ∑ j, (⌊((L 0 j).im - (L Real.pi j).im) / Real.pi⌋ + 1) := by
  let C (j : Fin 2) : ℝ := ((L 0 j).im - (L Real.pi j).im) / Real.pi
  have hC (j : Fin 2) (n : ℤ) : C j ≠ n := fun h1 => h j (by
    rw [(div_eq_iff Real.pi_ne_zero).1 h1, Real.sin_int_mul_pi])
  obtain ⟨h1, h2⟩ := isInvertibleEnd_zero fun _ => 0
  obtain ⟨h3, h4⟩ := endIndex_consTerm (hC 1) h1
  obtain ⟨h5, h6⟩ := endIndex_consTerm (hC 0) h3
  have h7 := (h5.endIndex_congr (T' := twistTerm fun θ => expFrame fun j =>
    (((L 0 j).im + θ / Real.pi * ((L Real.pi j).im - (L 0 j).im) : ℝ) : ℂ) * Complex.I)
    fun θ hθ => ?_).2
  · rw [endIndex_expFrame_eq hL h, h7, h6, h4, h2, Fin.sum_univ_two]
    ring
  · refine ContinuousLinearMap.ext fun v => funext fun j => ?_
    have h8 := twistTerm_expFrame (fun j => (L 0 j).im) (fun j => -C j) hθ v j
    have h9 (θ : ℝ) (j : Fin 2) : (L 0 j).im + θ / Real.pi * ((L Real.pi j).im - (L 0 j).im) =
        (L 0 j).im + θ * -C j := by
      simp only [C]
      ring
    simp only [h9]
    rw [h8, Complex.ofReal_neg, neg_neg]
    fin_cases j
    · exact (Complex.real_smul).symm
    · exact (Complex.real_smul).symm

end ScaledHalfPlane

end
