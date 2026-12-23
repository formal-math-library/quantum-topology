import Canon.Lemmas.BandInsulator.TopologicalIso
import Canon.Lemmas.FurtherNotions.FredholmK.Compression
import Canon.Lemmas.FurtherNotions.FredholmK.DirectSum
import Canon.Lemmas.FurtherNotions.FredholmK.Flatten
import Canon.Lemmas.FurtherNotions.FredholmK.FrameClass
import Canon.Lemmas.FurtherNotions.FredholmK.Turn
import Canon.Lemmas.FurtherNotions.FredholmK.TwistedOp

/-!
# The class of a compression

A second gradation and its compression to a frame that captures it have one class in the group of
Fredholm families.  They are joined on the sum of the bundle and the frame: the difference of the
two gradations is moved from the one summand to the other along a turned map.

## Main results

* `FurtherNotions.TwistedHilbertBundle.SecondGradation.cls_eq_frameClass`: the two classes agree.
-/

noncomputable section

open KTheory Matrix
open scoped InnerProductSpace InnerProduct

namespace FurtherNotions

/-- The sign of the map of a Hermitian matrix. -/
lemma cfc_clamp_euclid {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (h : ∀ v, ‖v‖ ^ 2 ≤ 2 * ‖euclid A v‖ ^ 2) :
    cfc clamp (euclid A) = euclid (FreeFermion.flat A) := by
  let f : Matrix n n ℂ ≃ₐ[ℝ] (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :=
    (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).toAlgEquiv.restrictScalars ℝ
  have hf : spectrum ℝ (euclid A) = spectrum ℝ A := AlgEquiv.spectrum_eq f A
  obtain ⟨p, hp⟩ : ∃ p : Polynomial ℝ, ∀ t ∈ spectrum ℝ A, p.eval t = clamp t :=
    ⟨_, fun t ht => FreeFermion.eval_specPoly _ (A.finite_real_spectrum.mem_toFinset.2 ht)⟩
  have hA' := isSelfAdjoint_euclid hA
  rw [FreeFermion.flat_eq_aeval hA fun t ht => (hp t ht).trans
      (clamp_eq_sign (one_le_of_mem_spectrum hA' h (hf ▸ ht))),
    ← cfc_congr fun t ht => hp t (hf ▸ ht), cfc_polynomial p _ hA']
  exact Polynomial.aeval_algHom_apply f A p

namespace TwistedHilbertBundle

variable {τ : EquivariantTwist} {n : Type} [Fintype n] [DecidableEq n] {H : TwistedHilbertBundle τ}
  {M : TwistFrame τ n} {s : τ.space → Matrix n n ℂ} {hs : M.IsSign s} {u : τ.space → n → H.fiber}

/-- The maps from the frame are equivariant. -/
lemma comb_op (h : H.IsBandHom M.fullBand s u) (e : τ.extension.carrier) (x : τ.space)
    (z : EuclideanSpace ℂ n) :
    comb (u (τ.liftAct e x)) (frameOp M e x z) = H.op e x (comb (u x) z) := by
  have hU : M.fullBand.U e x = M.U e x := by simp [TwistFrame.fullBand, TwistFrame.band]
  rw [comb_apply, comb_apply, map_sum, frameOp_apply]
  refine (sum_mulVec_smul _ _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [H.op_smul, h.equivariant, hU]
  cases τ.antiFlag e <;> rfl

/-- The maps from the frame carry its field to the gradation. -/
lemma comb_grading (h : H.IsBandHom M.fullBand s u) (x : τ.space) (z : EuclideanSpace ℂ n) :
    comb (u x) (euclid (s x) z) = H.grading x (comb (u x) z) := by
  rw [comb_apply, comb_apply]
  exact (h.grading_sum x _).symm

variable (hs u) in
/-- The turned map from the sum of a bundle and a frame to the bundle. -/
def turn (θ : ℝ) (x : τ.space) : (H.prod (frameBundle M hs)).fiber →L[ℂ] H.fiber :=
  turnMap (u x) θ

lemma turn_apply (θ : ℝ) (x : τ.space) (z : (H.prod (frameBundle M hs)).fiber) : turn hs u θ x z =
    (Real.cos θ : ℂ) • WithLp.fst z + (Real.sin θ : ℂ) • comb (u x) (WithLp.snd z) := rfl

/-- The turned map is equivariant. -/
lemma turn_op (h : H.IsBandMap M.fullBand s u) (θ : ℝ) (e : τ.extension.carrier) (x : τ.space)
    (z : (H.prod (frameBundle M hs)).fiber) :
    turn hs u θ (τ.act (τ.extension.ext.rightHom e) x) ((H.prod (frameBundle M hs)).op e x z) =
      H.op e x (turn hs u θ x z) := by
  rw [turn_apply, turn_apply, Complex.coe_smul, Complex.coe_smul, Complex.coe_smul,
    Complex.coe_smul, map_add, map_smul, map_smul]
  exact congrArg (_ + Real.sin θ • ·) (comb_op h.toIsBandHom e x _)

/-- The turned map carries the gradations along. -/
lemma turn_grading (h : H.IsBandMap M.fullBand s u) (θ : ℝ) (x : τ.space)
    (z : (H.prod (frameBundle M hs)).fiber) :
    turn hs u θ x ((H.prod (frameBundle M hs)).grading x z) = H.grading x (turn hs u θ x z) := by
  rw [turn_apply, turn_apply, map_add, map_smul, map_smul]
  exact congrArg (_ + (Real.sin θ : ℂ) • ·) (comb_grading h.toIsBandHom x _)

namespace SecondGradation

variable (η : H.SecondGradation) (h : H.IsBandMap M.fullBand s u)

variable (hs u) in
/-- The gradation of the sum of a bundle and a frame, changed by the difference of the two
gradations of the bundle, which is moved along the turned map. -/
def moved (θ : ℝ) (x : τ.space) :
    (H.prod (frameBundle M hs)).fiber →L[ℂ] (H.prod (frameBundle M hs)).fiber :=
  (H.prod (frameBundle M hs)).grading x + ((turn hs u θ x)†).comp ((η.diff x).comp (turn hs u θ x))

lemma moved_apply (θ : ℝ) (x : τ.space) (z : (H.prod (frameBundle M hs)).fiber) :
    η.moved hs u θ x z = (H.prod (frameBundle M hs)).grading x z +
      ((turn hs u θ x)†) (η.diff x (turn hs u θ x z)) := rfl

include h in
lemma continuous_moved {X : Type*} [TopologicalSpace X] {θ : X → ℝ} {f : X → τ.space}
    (hθ : Continuous θ) (hf : Continuous f) : Continuous fun p => η.moved hs u (θ p) (f p) := by
  have h₁ : Continuous fun p => turn hs u (θ p) (f p) :=
    continuous_turnMap (h.continuous.comp hf) hθ
  have h₂ : Continuous fun p => (turn hs u (θ p) (f p))† :=
    ContinuousLinearMap.adjoint.continuous.comp h₁
  have h₃ : Continuous fun p => η.diff (f p) := η.continuous_diff.comp hf
  have h₄ : Continuous fun p => (H.prod (frameBundle M hs)).grading (f p) :=
    (H.prod (frameBundle M hs)).grading.continuous.comp hf
  exact h₄.add (h₂.clm_comp (h₃.clm_comp h₁))

lemma isSelfAdjoint_moved (θ : ℝ) (x : τ.space) : IsSelfAdjoint (η.moved hs u θ x) :=
  ((H.prod (frameBundle M hs)).isSelfAdjoint_grading x).add
    ((η.isSelfAdjoint_diff x).adjoint_conj _)

include h in
lemma isField_moved (θ : ℝ) : (H.prod (frameBundle M hs)).IsField
    ⟨η.moved hs u θ, η.continuous_moved h continuous_const continuous_id⟩ where
  isSelfAdjoint x := η.isSelfAdjoint_moved θ x
  op_apply e x z := by
    show (H.prod (frameBundle M hs)).op e x (η.moved hs u θ x z) =
      ((τ.paritySign (τ.extension.ext.rightHom e) : ℤ) : ℂ) • η.moved hs u θ _ _
    rw [moved_apply, moved_apply, map_add, op_grading, smul_add, turn_op h,
      ← adjoint_op (turn_op h θ e x), η.op_diff, map_smul]

include h in
lemma norm_sq_le_moved (hη : η.IsCaptured u) (θ : ℝ) (x : τ.space)
    (z : (H.prod (frameBundle M hs)).fiber) : ‖z‖ ^ 2 ≤ 2 * ‖η.moved hs u θ x z‖ ^ 2 := by
  have h₁ (w : H.fiber) : ‖((turn hs u θ x)†) w‖ ^ 2 =
      Real.cos θ ^ 2 * ‖w‖ ^ 2 + Real.sin θ ^ 2 * ∑ j, ‖⟪u x j, w⟫_ℂ‖ ^ 2 :=
    norm_adjoint_turnMap_sq (u x) θ w
  have h₂ := Real.sin_sq_add_cos_sq θ
  refine norm_sq_le_compress (Γ := (H.prod (frameBundle M hs)).grading x) (W := turn hs u θ x)
    (k := η.diff x) (gradingAsSecond _ |>.norm_toFun x) (fun w => ?_) (fun w => ?_) (fun z => ?_) z
  · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), h₁]
    nlinarith [h.contraction x w, sq_nonneg (Real.sin θ)]
  · rw [h₁]
    nlinarith [hη x w, sq_nonneg (Real.sin θ), sq_nonneg (Real.cos θ), sq_nonneg ‖w‖]
  · rw [turn_grading h]
    exact η.re_inner_grading_diff x _

variable (hη : η.IsCaptured u)

variable (hs) in
/-- The sign of the changed gradation. -/
def movedSign (θ : ℝ) : (H.prod (frameBundle M hs)).SecondGradation :=
  (η.isField_moved h θ).flatten (η.norm_sq_le_moved h hη θ)

lemma isCompactOperator_neg_movedSign (hk : ∀ x, IsCompactOperator (η.diff x)) (θ : ℝ)
    (x : τ.space) : IsCompactOperator ((η.movedSign hs h hη θ).neg x) := by
  refine isCompactOperator_neg _ ((η.isField_moved h θ).isCompactOperator_flatten_sub
    (η.norm_sq_le_moved h hη θ) ?_)
  have e : η.moved hs u θ x - (H.prod (frameBundle M hs)).grading x =
      ((turn hs u θ x)†).comp ((η.diff x).comp (turn hs u θ x)) := add_sub_cancel_left _ _
  rw [ContinuousMap.coe_mk, e]
  exact ((hk x).comp_clm (turn hs u θ x)).clm_comp ((turn hs u θ x)†)

/-- At the one end the changed gradation has the class of the second gradation. -/
lemma cls_movedSign_zero (hk : ∀ x, IsCompactOperator (η.diff x)) :
    (η.movedSign hs h hη 0).cls (η.isCompactOperator_neg_movedSign h hη hk 0) =
      η.cls fun x => η.isCompactOperator_neg (hk x) := by
  have ht (x : τ.space) (z : WithLp 2 (H.fiber × EuclideanSpace ℂ n)) :
      turnMap (u x) 0 z = z.fst := by simp [turnMap_apply]
  rw [cls_eq_add (prodSplitting H (frameBundle M hs)) _ (fun x => η.isCompactOperator_neg (hk x))
    (η₂ := frameGradation hs hs) (fun _ => isCompactOperator_frameBundle hs _) (fun x => ?_)
    fun x => ?_]
  · exact (congrArg _ (frameClass_self hs)).trans (add_zero _)
  · refine map_cfc_clamp (η.isSelfAdjoint_moved 0 x) (η.isField.isSelfAdjoint x)
      (η.mul_self x) fun (z : WithLp 2 (H.fiber × EuclideanSpace ℂ n)) => ?_
    show H.grading x z.fst + WithLp.fst (((turnMap (u x) 0)†) (η.diff x (turnMap (u x) 0 z))) =
      η.toFun x z.fst
    simp [ht, adjoint_turnMap_apply, diff_apply]
  · refine map_cfc_clamp (η.isSelfAdjoint_moved 0 x)
      ((frameGradation hs hs).isField.isSelfAdjoint x) ((frameGradation hs hs).mul_self x)
      fun (z : WithLp 2 (H.fiber × EuclideanSpace ℂ n)) => ?_
    show euclid (s x) z.snd + WithLp.snd (((turnMap (u x) 0)†) (η.diff x (turnMap (u x) 0 z))) =
      euclid (s x) z.snd
    simp [adjoint_turnMap_apply]

include h hη in
/-- The map of the compressed field is bounded below. -/
lemma norm_sq_le_euclid_compress (x : τ.space) (v : EuclideanSpace ℂ n) :
    ‖v‖ ^ 2 ≤ 2 * ‖euclid (η.compress s u x) v‖ ^ 2 := by
  have h₁ := h.norm_compress_mulVec η hη x (z := v.ofLp) (one_mulVec _)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  show _ ≤ 2 * ∑ i, ‖(η.compress s u x *ᵥ v.ofLp) i‖ ^ 2
  linarith

/-- At the other end the changed gradation has the class of the compression. -/
lemma cls_movedSign_pi_div_two (hk : ∀ x, IsCompactOperator (η.diff x)) :
    (η.movedSign hs h hη (Real.pi / 2)).cls
      (η.isCompactOperator_neg_movedSign h hη hk (Real.pi / 2)) = frameClass hs
        (TwistFrame.isSign_of_fullBand (h.isGapped_compress η hη).isSign_flatField) := by
  have ht (x : τ.space) (z : WithLp 2 (H.fiber × EuclideanSpace ℂ n)) :
      turnMap (u x) (Real.pi / 2) z = comb (u x) z.snd := by simp [turnMap_apply]
  let ε := H.gradingAsSecond
  have hε (x : τ.space) : ε.neg x = 0 := ε.neg_eq_zero rfl
  rw [cls_eq_add (prodSplitting H (frameBundle M hs)) _ (η₁ := ε)
    (fun x => by rw [hε]; exact isCompactOperator_zero) (η₂ := frameGradation hs
      (TwistFrame.isSign_of_fullBand (h.isGapped_compress η hη).isSign_flatField))
    (fun _ => isCompactOperator_frameBundle hs _) (fun x => ?_) fun x => ?_]
  · exact (congrArg (· + _) (ε.cls_eq_zero hε)).trans (zero_add _)
  · refine map_cfc_clamp (η.isSelfAdjoint_moved _ x) (ε.isField.isSelfAdjoint x)
      (ε.mul_self x) fun (z : WithLp 2 (H.fiber × EuclideanSpace ℂ n)) => ?_
    show H.grading x z.fst + WithLp.fst (((turnMap (u x) (Real.pi / 2))†)
      (η.diff x (turnMap (u x) (Real.pi / 2) z))) = H.grading x z.fst
    simp [adjoint_turnMap_apply]
  · have hc := cfc_clamp_euclid (h.isHermitian_compress η x) (η.norm_sq_le_euclid_compress h hη x)
    have hf : M.fullBand.flatField (η.compress s u) x = FreeFermion.flat (η.compress s u x) := by
      show FreeFermion.flat (_ + (1 - 1)) * 1 = _
      rw [sub_self, add_zero, Matrix.mul_one]
    refine fun (z : WithLp 2 (H.fiber × EuclideanSpace ℂ n)) => (map_cfc_of_intertwine
      (η.isSelfAdjoint_moved _ x) (isSelfAdjoint_euclid (h.isHermitian_compress η x))
      (W := (WithLp.sndL 2 ℂ H.fiber (EuclideanSpace ℂ n)).restrictScalars ℝ)
      (fun (z : WithLp 2 (H.fiber × EuclideanSpace ℂ n)) => ?_) continuous_clamp z).trans ?_
    · show euclid (s x) z.snd + WithLp.snd (((turnMap (u x) (Real.pi / 2))†)
        (η.diff x (turnMap (u x) (Real.pi / 2) z))) = euclid (η.compress s u x) z.snd
      refine PiLp.ext fun i => ?_
      have hg := gram_mulVec (η.diff x) (u x) z.snd.ofLp i
      rw [← comb_apply, ← adjoint_comb_apply] at hg
      simp [ht, adjoint_turnMap_apply, euclid_apply, compress, add_mulVec, hg]
    · rw [hc, ← hf]
      rfl

/-- **A second gradation and its compression to a frame that captures it have one class.** -/
theorem cls_eq_frameClass (hk : ∀ x, IsCompactOperator (η.diff x)) :
    η.cls (fun x => η.isCompactOperator_neg (hk x)) = frameClass hs
      (TwistFrame.isSign_of_fullBand (h.isGapped_compress η hη).isSign_flatField) := by
  have hθ : Continuous fun p : unitInterval × τ.space => (p.1 : ℝ) * (Real.pi / 2) := by fun_prop
  have h₁ := cls_eq_of_path (fun t => η.movedSign hs h hη (t * (Real.pi / 2)))
    (continuous_cfc_operator (η.continuous_moved h hθ continuous_snd)
      (fun p => η.isSelfAdjoint_moved _ p.2) continuous_clamp)
    fun t => η.isCompactOperator_neg_movedSign h hη hk _
  simp only [Set.Icc.coe_zero, Set.Icc.coe_one, zero_mul, one_mul] at h₁
  exact (η.cls_movedSign_zero h hη hk).symm.trans (h₁.trans (η.cls_movedSign_pi_div_two h hη hk))

end SecondGradation

end TwistedHilbertBundle

end FurtherNotions

end
