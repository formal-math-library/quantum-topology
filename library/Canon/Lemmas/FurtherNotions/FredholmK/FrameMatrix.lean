import Canon.Lemmas.BandInsulator.TopologicalIso
import Canon.Lemmas.FurtherNotions.FredholmK.ChainRotation
import Canon.Lemmas.FurtherNotions.FredholmK.FrameClass
import Canon.Lemmas.FurtherNotions.FredholmK.SignClass

/-!
# Frames with two gradations are differences

A frame with two fields of involutions has the class in Karoubi's group of the difference of the two
gradations of a Fredholm family.

## Main results

* `FurtherNotions.exists_hasDifference`: every class in Karoubi's group is such a difference.
-/

noncomputable section

open KTheory Matrix Bundle
open FreeFermion (cj cjVec sgn)
open scoped InnerProductSpace unitInterval

namespace FurtherNotions

variable {τ : EquivariantTwist} {n : Type} [Fintype n] [DecidableEq n] {M : TwistFrame τ n}
  {s : τ.space → Matrix n n ℂ} {hs : M.IsSign s}

namespace TwistedHilbertBundle.SecondGradation

/-- The matrices of a second gradation on the bundle of a frame. -/
def matrix (ζ : (frameBundle M hs).SecondGradation) (x : τ.space) : Matrix n n ℂ :=
  (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm (ζ.toFun x)

lemma euclid_matrix (ζ : (frameBundle M hs).SecondGradation) (x : τ.space) :
    euclid (ζ.matrix x) = ζ.toFun x :=
  (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).apply_symm_apply (ζ.toFun x)

lemma matrix_frameGradation {a : τ.space → Matrix n n ℂ} (ha : M.IsSign a) :
    (frameGradation hs ha).matrix = a :=
  funext fun x => (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm_apply_apply (a x)

lemma continuous_matrix {X : Type*} [TopologicalSpace X] {f : X → τ.space}
    {ζ : X → (frameBundle M hs).SecondGradation} (h : Continuous fun p => (ζ p).toFun (f p)) :
    Continuous fun p => (ζ p).matrix (f p) :=
  LinearMap.continuous_of_finiteDimensional
    (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm.toAlgEquiv.toLinearMap |>.comp h

/-- The matrices of a second gradation are a field of involutions. -/
lemma isSign_matrix (ζ : (frameBundle M hs).SecondGradation) : M.IsSign ζ.matrix where
  odd := ⟨continuous_matrix (ζ := fun _ => ζ) (f := id) ζ.toFun.continuous, fun e x => by
    refine Matrix.ext_of_mulVec_single fun j => ?_
    have h₁ := ζ.isField.op_apply e x (EuclideanSpace.single j 1 : EuclideanSpace ℂ n)
    rw [← euclid_matrix, ← euclid_matrix] at h₁
    have h₂ : cjVec (τ.antiFlag e) (Pi.single j 1 : n → ℂ) = Pi.single j 1 := by
      cases τ.antiFlag e
      · rfl
      · simp [cjVec]
    have h₃ := congrArg WithLp.ofLp h₁
    change M.U e x *ᵥ cjVec (τ.antiFlag e) (ζ.matrix x *ᵥ Pi.single j 1) = sgn (τ.parity e) •
      (ζ.matrix (τ.liftAct e x) *ᵥ (M.U e x *ᵥ cjVec (τ.antiFlag e) (Pi.single j 1))) at h₃
    rw [← FreeFermion.cj_mulVec, h₂] at h₃
    rw [smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, h₃]⟩
  herm x := (map_star (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm (ζ.toFun x)).symm.trans
    (congrArg (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm (ζ.isField.isSelfAdjoint x).star_eq)
  sq x := (map_mul (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm (ζ.toFun x) _).symm.trans
    ((congrArg (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm (ζ.mul_self x)).trans (map_one _))

end TwistedHilbertBundle.SecondGradation

open TwistedHilbertBundle

/-- A frame with the second gradation that agrees with the first where the angle is acute is the
difference of the two gradations of a family. -/
theorem hasDifference_arcFamily (η : (frameBundle M hs).SecondGradation)
    (h : ∀ x, IsCompactOperator (η.neg x)) :
    TwistedFredholm.HasDifference ⟨(frameBundle M hs).chain, η.arcFamily h⟩
      (M.fullBand.triple hs.isOddField hs.sq_band η.cut.isSign_matrix.isOddField
        η.cut.isSign_matrix.sq_band) := by
  let ψ (x : τ.space) : M.fullBand.twisted.bundle.E x →ₗ[ℂ] Copies Site (EuclideanSpace ℂ n) :=
    (Copies.single (0, false)).toLinearMap.comp
      ((WithLp.linearEquiv 2 ℂ (n → ℂ)).symm.toLinearMap.comp (Submodule.subtype _))
  have hψ (x : τ.space) (v : M.fullBand.twisted.bundle.E x) :
      ψ x v = Copies.single (0, false) (WithLp.toLp 2 v.1) := rfl
  have h₀ (v : EuclideanSpace ℂ n) :
      (Copies.single (0, false) v : Copies Site (EuclideanSpace ℂ n)) (0, false) = v := by
    simp [Copies.single_apply]
  have hU (e : τ.extension.carrier) (x : τ.space) : M.fullBand.U e x = M.U e x := by
    simp [TwistFrame.fullBand, TwistFrame.band]
  refine ⟨ψ, fun x v w hvw => ?_, ?_, fun e x v => ?_, fun x v => ?_, fun x v => ?_,
    fun x (w : Copies Site (EuclideanSpace ℂ n)) hw => ?_⟩
  · have h₁ : WithLp.toLp 2 v.1 = WithLp.toLp 2 w.1 :=
      (h₀ _).symm.trans ((congrArg (Copies.eval (0, false)) hvw).trans (h₀ _))
    exact Subtype.ext (congrArg WithLp.ofLp h₁)
  · have hd := FreeFermion.rangeBundle_isInducing (P := M.fullBand.P)
      (hc := M.fullBand.P.continuous) (hP := M.fullBand.idem)
    exact (Copies.single (0, false)).continuous.comp ((PiLp.continuous_toLp 2 fun _ : n => ℂ).comp
      (continuous_snd.comp hd.continuous))
  · show (Copies.single (0, false) (WithLp.toLp 2 (M.fullBand.U e x *ᵥ cjVec (τ.antiFlag e) v.1)) :
      Copies Site (EuclideanSpace ℂ n)) = Copies.map (frameOp M e x) (Copies.single (0, false)
        (WithLp.toLp 2 v.1))
    rw [hU]
    ext1 i
    rw [Copies.map_apply, Copies.single_apply, Copies.single_apply]
    split_ifs
    · rfl
    · exact (map_zero _).symm
  · exact ((frameBundle M hs).chainGrading_single x (WithLp.toLp 2 v.1 : EuclideanSpace ℂ n)).symm
  · refine Eq.trans ?_
      (η.rotated_arcFamily_single h x (WithLp.toLp 2 v.1 : EuclideanSpace ℂ n)).symm
    rw [← η.cut.euclid_matrix]
    rfl
  · refine η.rotated_arcFamily_of_eq_zero h (ext_inner_left ℂ fun v : EuclideanSpace ℂ n => ?_)
    have hv : v.ofLp ∈ LinearMap.range (M.fullBand.P x).mulVecLin := ⟨v.ofLp, one_mulVec _⟩
    refine Eq.trans ?_ ((hw ⟨v.ofLp, hv⟩).trans (inner_zero_right v).symm)
    exact (lp.inner_single_left (𝕜 := ℂ) (G := fun _ : Site => EuclideanSpace ℂ n) (0, false) v
      w).symm

/-- The second gradation that agrees with the first where the angle is acute has the same class in
Karoubi's group. -/
lemma signClass_cut (η : (frameBundle M hs).SecondGradation) :
    signClass hs.bandSign η.isSign_matrix.bandSign =
      signClass hs.bandSign η.cut.isSign_matrix.bandSign := by
  obtain ⟨ζ, hc, h₀, h₁⟩ := η.exists_path_cut
  rw [← h₁]
  conv_lhs => rw [← h₀]
  exact signClass_path hs.bandSign (SecondGradation.continuous_matrix hc)
    fun t => (ζ t).isSign_matrix.bandSign

/-- **Every pair on a frame has the class of a pair that is the difference of the two gradations of
a family.** -/
theorem exists_hasDifference (Q : FramePair τ) : ∃ Q' : FramePair τ,
    KaroubiK.mk Q'.triple = KaroubiK.mk Q.triple ∧
      ∃ P : TwistedFredholm τ, P.HasDifference Q'.triple := by
  let η := frameGradation Q.first_isSign Q.second_isSign
  refine ⟨⟨_, Q.frame, _, _, Q.first_isSign, η.cut.isSign_matrix⟩, ?_, _,
    hasDifference_arcFamily η fun _ => isCompactOperator_frameBundle Q.first_isSign _⟩
  refine (signClass_cut η).symm.trans (signClass_congr _ _ Q.second_isSign.bandSign ?_)
  exact SecondGradation.matrix_frameGradation _

end FurtherNotions

end
