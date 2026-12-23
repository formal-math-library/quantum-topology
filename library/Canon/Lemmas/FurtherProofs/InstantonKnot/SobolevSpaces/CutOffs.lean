/-
Operators of connections for all ways to switch from the complex version to the linearised equation.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Homotopy
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.PathTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.EndOperators
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.PathTransport

/-!
# Cut-offs of the operators of connections

The operator of a connection is the linearised equation late and complex linear early, and a cut-off
switches between them.  Every cut-off gives a Fredholm operator on the weighted Sobolev spaces, and
transport along a path of cut-offs carries framings to framings.  So the orientations do not depend
on the cut-off.

## Main results

* `FurtherProofs.InstantonKnot.Official.exists_isFraming_of_cutOff`: the operator of a cut-off has
  a framing.
* `FurtherProofs.InstantonKnot.Official.exists_isTransportSign_of_cutOffs`: transport along a path
  of cut-offs.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace NNReal BoundedContinuousFunction
open Set Filter Manifold Module UniformSpace InstantonWeb GaugeAnalysis Topology
open FarTopology.Excision.ParallelFrame (spinCLM)
open FarTopology.InstantonClosed.Cylinder
open InstantonFloer.Admissible hiding switchTime
open SingularInstanton (Border)
open SpectralFlow (SolvableOperator)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

/-- The time between `-R` and `R` which is the nearest to `p`. -/
private def nearTime (R : ℝ) (p : EReal) : ℝ := (max (-R : ℝ) (min p (R : ℝ)) : EReal).toReal

private theorem continuous_nearTime (R : ℝ) : Continuous (nearTime R) := by
  refine EReal.continuousOn_toReal.comp_continuous (by fun_prop) fun p => ?_
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
  exact ⟨((EReal.bot_lt_coe _).trans_le (le_max_left _ _)).ne',
    (max_lt (EReal.coe_lt_top _) ((min_le_right _ _).trans_lt (EReal.coe_lt_top _))).ne⟩

private theorem nearTime_coe (R p : ℝ) : nearTime R p = max (-R) (min p R) := by
  rw [nearTime, ← EReal.coe_strictMono.monotone.map_min, ← EReal.coe_strictMono.monotone.map_max,
    EReal.toReal_coe]

private theorem nearTime_bot (R : ℝ) : nearTime R ⊥ = -R := by simp [nearTime]

private theorem nearTime_top {R : ℝ} (h : 0 ≤ R) : nearTime R ⊤ = R := by
  rw [nearTime, min_eq_right le_top, max_eq_right (EReal.coe_le_coe_iff.2 (neg_le_self h)),
    EReal.toReal_coe]

section Paths

variable {c : ℝ → ℝ → ℝ} {R : ℝ}

/-- The values of a path of cut-offs at the first time, for the difference of the times as the
parameter of the path. -/
private def pathSwitch (c : ℝ → ℝ → ℝ) (R : ℝ) (z : EReal × EReal) : ℝ :=
  c (max 0 (min (nearTime (R + 2) z.2 - nearTime R z.1) 1)) (nearTime R z.1)

private theorem continuous_pathSwitch (hc : Continuous (Function.uncurry c)) :
    Continuous (pathSwitch c R) :=
  hc.comp ((continuous_const.max ((((continuous_nearTime _).comp continuous_snd).sub
    ((continuous_nearTime R).comp continuous_fst)).min continuous_const)).prodMk
      ((continuous_nearTime R).comp continuous_fst))

variable (h1 : ∀ x, ∀ t ≤ -R, c x t = 1) (h0 : ∀ x, ∀ t ≥ R, c x t = 0)

include h1 h0

private theorem nonneg_radius : 0 ≤ R := by
  by_contra hR
  exact one_ne_zero ((h1 0 0 (by linarith)).symm.trans (h0 0 0 (by linarith)))

private theorem pathSwitch_eq (p : ℝ) (q : EReal) {x : ℝ} (hx : |p| ≤ R →
    max 0 (min (nearTime (R + 2) q - p) 1) = x) : pathSwitch c R (p, q) = c x p := by
  have hR := nonneg_radius h1 h0
  rw [pathSwitch, nearTime_coe]
  rcases le_or_gt p (-R) with h | h
  · rw [min_eq_left (h.trans (neg_le_self hR)), max_eq_left h, h1 _ _ le_rfl, h1 _ _ h]
  rcases le_or_gt R p with h' | h'
  · rw [min_eq_right h', max_eq_right (neg_le_self hR), h0 _ _ le_rfl, h0 _ _ h']
  · rw [min_eq_left h'.le, max_eq_right h.le, hx (abs_le.2 ⟨h.le, h'.le⟩)]

private theorem pathSwitch_coe (p q : ℝ) : pathSwitch c R (p, q) = c (max 0 (min (q - p) 1)) p :=
  pathSwitch_eq h1 h0 p q fun h => by
    obtain ⟨h2, h3⟩ := abs_le.1 h
    rw [nearTime_coe]
    grind

private theorem pathSwitch_bot (p : ℝ) : pathSwitch c R (p, ⊥) = c 0 p :=
  pathSwitch_eq h1 h0 p ⊥ fun h => by
    obtain ⟨h2, h3⟩ := abs_le.1 h
    rw [nearTime_bot]
    grind

private theorem pathSwitch_top (p : ℝ) : pathSwitch c R (p, ⊤) = c 1 p :=
  pathSwitch_eq h1 h0 p ⊤ fun h => by
    obtain ⟨h2, h3⟩ := abs_le.1 h
    rw [nearTime_top (by linarith)]
    grind

omit h1 h0 in
private theorem isBddSmooth_cutOff {s : ℝ → ℝ} (hs : ContDiff ℝ ∞ s) (h1 : ∀ t ≤ -R, s t = 1)
    (h0 : ∀ t ≥ R, s t = 0) (j : ℕ) : IsBddSmooth j s := by
  have h2 : ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition (-t) :=
    Real.smoothTransition.contDiff.comp contDiff_neg
  have h3 : HasCompactSupport fun t => s t - Real.smoothTransition (-t) :=
    .intro (isCompact_Icc (a := -max R 1) (b := max R 1)) fun t ht => by
      rw [mem_Icc, not_and_or, not_le, not_le, lt_neg, max_lt_iff, max_lt_iff] at ht
      obtain ht | ht := ht
      · rw [h1 t (by linarith), Real.smoothTransition.one_of_one_le ht.2.le, sub_self]
      · rw [h0 t ht.1.le, Real.smoothTransition.zero_of_nonpos (by linarith), sub_self]
  simpa using (isBddSmooth_of_hasCompactSupport (hs.sub h2) h3 j).add
    (isBddSmooth_of_eventually_const h2 (p := 1) (q := 0)
      (fun t ht => Real.smoothTransition.one_of_one_le (by linarith))
      (fun t ht => Real.smoothTransition.zero_of_nonpos (by linarith)) j)

private theorem isBddSmooth_pathSwitch (hs : ∀ x, ContDiff ℝ ∞ (c x)) (p q : EReal) (j : ℕ) :
    IsBddSmooth j fun t : ℝ => pathSwitch c R (t + p, t + q) := by
  have h2 (r : ℝ) : IsBddSmooth j fun _ : ℝ => r :=
    isBddSmooth_of_eventually_const contDiff_const (fun _ _ => rfl) (fun _ _ => rfl) j
  have h3 (p x : ℝ) : IsBddSmooth j fun t => c x (t + p) := by
    simpa using (isBddSmooth_cutOff (hs x) (h1 x) (h0 x) j).comp_sub_const (-p)
  induction p with
  | bot => simpa [pathSwitch, nearTime_bot, h1 _ _ le_rfl] using h2 1
  | top => simpa [pathSwitch, nearTime_top (nonneg_radius h1 h0), h0 _ _ le_rfl] using h2 0
  | coe p =>
    induction q with
    | bot => simpa only [← EReal.coe_add, EReal.add_bot, pathSwitch_bot h1 h0] using h3 p 0
    | top => simpa only [← EReal.coe_add, EReal.coe_add_top, pathSwitch_top h1 h0] using h3 p 1
    | coe q =>
      simpa only [← EReal.coe_add, pathSwitch_coe h1 h0, add_sub_add_left_eq_sub] using h3 p _

end Paths

section Abstract

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T Q J : End ℝ S}
  {hT : SolvableOperator T} {θ : EReal × EReal → ℝ}

/-- The switched term is an affine function of the switch. -/
private theorem switchedTerm_eq_add_smul (T Q J : End ℝ S) (s : ℝ) : switchedTerm T Q J s =
    Q + s • (complexPart J Q - Q + (T - complexPart J T) + J) :=
  LinearMap.ext fun v => by
    simp only [switchedTerm, complexPart, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
    module

/-- **Terms which are switched to complex linear ones** by a function of two times slide. -/
private theorem exists_isSlidingTerm_of_isBddSmooth (hQ : IsBoundedTerm hT Q)
    (hJ : IsBoundedTerm hT J) (hR : IsBoundedTerm hT (T - complexPart J T)) (hc : Continuous θ)
    (hs : ∀ p q j, IsBddSmooth j fun t : ℝ => θ (t + p, t + q)) :
    ∃ B : C(EReal × EReal, Completion S →L[ℝ] Completion S),
      IsSlidingTerm hT (fun p q => switchedTerm T Q J (θ (p, q))) B ∧
        (Q.IsSymmetric → (∀ u v, ⟪J u, v⟫ = -⟪u, J v⟫) → ∀ p q (v : S),
          (B (p, q)).adjoint v = switchedTerm T Q (-J) (θ (p, q)) v) := by
  set U := complexPart J Q - Q + (T - complexPart J T) + J with hU_def
  have hU : IsBoundedTerm hT U :=
    (IsBoundedTerm.add (.sub (.smul (hQ.sub (hJ.comp (hQ.comp hJ))) _) hQ) hR).add hJ
  have hθ : ∃ M, ∀ z, |θ z| ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    exact ⟨M, fun z => hM z (mem_univ z)⟩
  let B : C(EReal × EReal, Completion S →L[ℝ] Completion S) :=
    ⟨fun z => hQ.extension + θ z • hU.extension, by fun_prop⟩
  have hB (z) (v : S) : B z v = switchedTerm T Q J (θ z) v := by
    simp only [switchedTerm_eq_add_smul, B, ContinuousMap.coe_mk, add_apply, smul_apply,
      IsBoundedTerm.extension_coe, LinearMap.add_apply, LinearMap.smul_apply, Completion.coe_add,
      Completion.coe_smul, ← hU_def]
  have h1 (p q : EReal) : IsOrderZero hT (fun t : ℝ => switchedTerm T Q J (θ (t + p, t + q)))
      (diagonal B p q) := by
    obtain ⟨C, hC⟩ := exists_isOrderZero_sum (hT := hT) (K := fun i : Bool => if i then U else Q)
      (by rintro (_ | _); exacts [hQ, hU]) (c := fun i t => if i then θ (t + p, t + q) else 1)
      (by rintro (_ | _) j; exacts [isBddSmooth_const 1 j, hs p q j])
    have h2 : (fun t : ℝ => ∑ i : Bool, (if i then θ (t + p, t + q) else 1 : ℝ) •
        (if i then U else Q)) = fun t : ℝ => switchedTerm T Q J (θ (t + p, t + q)) := by
      funext t
      rw [switchedTerm_eq_add_smul, ← hU_def]
      simp [add_comm]
    rw [h2] at hC
    have h3 : diagonal B p q = C := BoundedContinuousFunction.ext fun t =>
      ContinuousLinearMap.ext fun x => Completion.induction_on x
        (isClosed_eq (by fun_prop) (by fun_prop)) fun v => by
          rw [hC.apply_coe, diagonal_apply, hB]
    rwa [h3]
  have h4 {V : End ℝ S} (hV : IsBoundedTerm hT V) (n : ℕ) :
      ∃ C > 0, ∀ v, ‖hT.embed n (V v)‖ ≤ C * ‖hT.embed n v‖ := by
    obtain ⟨_, h⟩ := exists_isOrderZero_sum (fun _ : Unit => hV) (c := fun _ _ => 1)
      fun _ j => isBddSmooth_const 1 j
    obtain ⟨C, hC, h⟩ := h.exists_norm_embed_le n
    exact ⟨C, hC, by simpa using h 0⟩
  refine ⟨B, ⟨h1, fun n => ?_⟩, fun hQs hJs p q v => ?_⟩
  · obtain ⟨M, hM⟩ := hθ
    obtain ⟨C, hC, hCQ⟩ := h4 hQ n
    obtain ⟨D, hD, hDU⟩ := h4 hU n
    refine ⟨C + M * D, fun p q v => ?_⟩
    rw [switchedTerm_eq_add_smul, ← hU_def, LinearMap.add_apply, LinearMap.smul_apply, map_add,
      map_smul, add_mul, mul_assoc]
    refine (norm_add_le _ _).trans (add_le_add (hCQ v) ?_)
    rw [norm_smul]
    exact mul_le_mul (hM _) (hDU v) (norm_nonneg _) ((abs_nonneg _).trans (hM (p, q)))
  · refine (Completion.denseRange_coe (α := S)).eq_of_inner_left ℝ fun u => ?_
    have h5 : (Q - T).IsSymmetric := hQs.sub hT.isSymmetric
    have h6 : complexPart (-J) (Q - T) = complexPart J (Q - T) := LinearMap.ext fun u => by
      simp only [complexPart_apply, LinearMap.neg_apply, map_neg, neg_neg]
    rw [ContinuousLinearMap.adjoint_inner_left, hB, Completion.inner_coe, Completion.inner_coe]
    simp only [switchedTerm, h6, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply,
      inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, inner_neg_left,
      hJs, neg_neg, hQs v u, ((isSymmetric_complexPart hJs h5).sub h5) v u]

end Abstract

namespace Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {g : BifoldMetric A} {P : BifoldBundle A} [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M]
  [T2Space M] (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) (ξ : UnitField g) {w : Set M}
  (π : InstantonWeb.Perturbation A univ w) (L : SpinLift P (univ \ (∅ ∪ w))) {α : FrameOneForm A}
  (hα : P.IsConnection α) {θ : EReal × EReal → ℝ}

/-- The manifold carries the Borel sets. -/
private local instance : MeasurableSpace M := borel M

/-- The manifold carries the Borel sets. -/
private local instance : BorelSpace M := ⟨rfl⟩

/-- **The operators of a connection** for a switch which depends on two times slide. -/
private theorem exists_isSlidingFamily_of_isBddSmooth (hc : Continuous θ)
    (hs : ∀ p q j, IsBddSmooth j fun t : ℝ => θ (t + p, t + q)) :
    ∃ K, IsSlidingFamily (I := I) g ho hA hα K
      fun p q => pathOperator ξ π L (fun _ => α) fun t => θ (t + p, t + q) := by
  have h0 := (quaternionBundle (I := I) g ho hA hα).isConnection_zero
  obtain ⟨S, hS⟩ := exists_isTermOf (I := I) g ho hA π L hα
  obtain ⟨_, _, h₀⟩ := QuaternionBundle.exists_isDirac_hessian h0.1
  have hT := isDirac_neg h₀
  obtain ⟨K, hK, hK'⟩ := exists_isSlidingTerm_of_isBddSmooth (hT := hT.solvableOperator)
    (Q := S.hessianTerm h0) ((SliceTerm.isBoundedTerm_hessianTerm h0 h0).of_isDirac h₀ hT)
    (isBoundedTerm_fieldEnd ho hA ξ hα hT) (isBoundedTerm_neg_hessian ho hA ξ hα hT) hc hs
  refine ⟨K, hT.solvableOperator, _, _, hK, hK' (SliceTerm.isSymmetric_hessianTerm _)
    (inner_fieldEnd ho hA ξ hα), fun p q => isPathOperator_const ho hA ξ π L hα hS h0 ?_ hT _⟩
  rw [sub_self]
  exact funext fun p => PiLp.ext fun j => (toForm_apply ho hA _ p j).trans
    (Finset.sum_eq_zero fun μ _ => (congrArg _ (map_zero spinCLM)).trans (smul_zero _))

section CutOffs

variable {c : ℝ → ℝ → ℝ} {R : ℝ}

include ho hA hα

/-- The operators of a path of cut-offs slide. -/
private theorem exists_isSlidingFamily_of_cutOffs (hc : Continuous (Function.uncurry c))
    (hs : ∀ x, ContDiff ℝ ∞ (c x)) (h1 : ∀ x, ∀ t ≤ -R, c x t = 1) (h0 : ∀ x, ∀ t ≥ R, c x t = 0) :
    ∃ K D, IsSlidingFamily (I := I) g ho hA hα K D ∧
      ∀ x ∈ Icc (0 : ℝ) 1, D (0 : ℝ) x = pathOperator ξ π L (fun _ => α) (c x) := by
  obtain ⟨K, hK⟩ := exists_isSlidingFamily_of_isBddSmooth ho hA ξ π L hα
    (continuous_pathSwitch (R := R) hc) (isBddSmooth_pathSwitch h1 h0 hs)
  refine ⟨K, _, hK, fun x hx => congrArg _ (funext fun t => ?_)⟩
  rw [EReal.coe_zero, add_zero, ← EReal.coe_add, pathSwitch_coe h1 h0, add_sub_cancel_left,
    min_eq_left hx.2, max_eq_right hx.1]

variable [Nonempty M]

/-- **The operator of a connection with any cut-off** has a framing. -/
theorem exists_isFraming_of_cutOff {s : ℝ → ℝ} (hs : ContDiff ℝ ∞ s) (h1 : ∀ t ≤ -R, s t = 1)
    (h0 : ∀ t ≥ R, s t = 0) : ∃ b, IsFraming P (pathOperator ξ π L (fun _ => α) s) b := by
  obtain ⟨K, D, hK, h⟩ := exists_isSlidingFamily_of_cutOffs ho hA ξ π L hα (c := fun _ => s)
    (hs.continuous.comp continuous_snd) (fun _ => hs) (fun _ => h1) fun _ => h0
  exact h 0 (left_mem_Icc.2 zero_le_one) ▸ hK.exists_isFraming (0 : ℝ) (0 : ℝ)

/-- **Transport along a path of cut-offs** carries framings to framings, by exactly one sign for all
small weights. -/
theorem exists_isTransportSign_of_cutOffs (hc : Continuous (Function.uncurry c))
    (hs : ∀ x, ContDiff ℝ ∞ (c x)) (h1 : ∀ x, ∀ t ≤ -R, c x t = 1) (h0 : ∀ x, ∀ t ≥ R, c x t = 0)
    {b b' : Border (FramePairPath A) (FramePairPath A)}
    (hb : IsFraming P (pathOperator ξ π L (fun _ => α) (c 0)) b)
    (hb' : IsFraming P (pathOperator ξ π L (fun _ => α) (c 1)) b') : ∃ s : ℤ, IsUnit s ∧ ∀ s' : ℤ,
      IsTransportSign P (fun _ x => pathOperator ξ π L (fun _ => α) (c x)) (fun _ => b)
        (fun _ => b') s' ↔ s' = s := by
  obtain ⟨K, D, hK, h⟩ := exists_isSlidingFamily_of_cutOffs ho hA ξ π L hα hc hs h1 h0
  rw [← h 0 (left_mem_Icc.2 zero_le_one)] at hb
  rw [← h 1 (right_mem_Icc.2 zero_le_one)] at hb'
  obtain ⟨s, hs, h2⟩ := hK.exists_isTransportSign (p := fun _ => 0) continuous_const continuous_id
    hb hb'
  refine ⟨s, hs, fun s' => .trans ⟨fun h3 => ?_, fun h3 => ?_⟩ (h2 s')⟩ <;>
    refine h3.mono fun δ h4 => h4.mono fun _ =>
      FloerAnalysis.Orientation.transportSign_congr fun x hx u _ => ?_
  · exact congrFun (congrArg (InstantonFloer.Admissible.extend P δ) (h x hx)).symm u
  · exact congrFun (congrArg (InstantonFloer.Admissible.extend P δ) (h x hx)) u

end CutOffs

end Official

end FurtherProofs.InstantonKnot
