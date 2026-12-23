/-
A disc sliding along the first triangle of a long glued rectangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.System
import Canon.Lemmas.FloerTheory.RectangleSigns.Model.HeightSign
import Canon.Lemmas.FloerTheory.RectangleSigns.Neck.HeightConstant
import Canon.Lemmas.FloerTheory.RectangleSigns.Neck.MovedBlocks
import Canon.Lemmas.FloerTheory.RectangleSigns.Normalised.FirstPieces

/-!
# A disc sliding along the first triangle of a glued rectangle

Two triangles glued at a long neck, with a disc moved down by `2 U` and glued at the first corner of
the first triangle, give rectangles that change continuously with `U`.  Their borders, made of the
blocks of the three pieces, frame them for all late `U` at once, so a system of signs of rectangles
has one value on them.

## Main results

* `FloerTheory.RectangleSigns.exists_sgn_movedPair_eq`: the sign of a rectangle does not change as
  the disc slides.
* `FloerTheory.RectangleSigns.exists_isFraming_pushedPair`: two triangles frame a long rectangle.
-/

open MeasureTheory Set Filter Topology
open HeegaardFloer (strip stripTargets StripBorder)
open SingularInstanton FloerAnalysis FloerAnalysis.Punctured FloerAnalysis.Orientation
open FarFloer.Signs (Patching TriangleW TriangleE IsTrianglePotential IsTriangleStaticPotential
  incomingField sideShift movedTarget movedTarget_mem triangleSpaces triangleModelMap IsModelMap)
open scoped ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ}

/-- Evaluations where one piece of a neck is seen alone are read on it and not by the other. -/
theorem evalForms_cutPatching {T : NeckLength} {u W : ℝ} (h : IsNeckCut T u W) {k : Bool}
    {x : ℝ × ℝ} (hx : x ∈ puncturedStrip ({0} : Finset ℝ))
    (hxk : x.2 + glueShift (T : ℝ) k ∈ clearSide u W k) (l : (Fin d → ℂ) →L[ℝ] ℝ) :
    ((l.comp (pointEval (hC := isSpaced_zero) two_lt_four four_ne_top x)).comp
        (shiftSections (hC' := isSpaced_zero) (isShiftCut_cutRes h k)) :
          RectangleW d (neckHeight_le T) →L[ℝ] ℝ) =
      l.comp (pointEval two_lt_four four_ne_top (x.1, x.2 + glueShift (T : ℝ) k)) :=
  ContinuousLinearMap.ext fun w => congrArg l ((rep_cutPatching h hx hxk).2 w)

/-- The restrictions of the neck to its pieces are those of its middle cut. -/
theorem trianglePatching_res (T : NeckLength) :
    (trianglePatching d T).resW = shiftSections (isShiftCut_cutRes (isNeckCut_self T) false) ∧
      (trianglePatching d T).resW' =
        shiftSections (isShiftCut_cutRes (isNeckCut_self T) true) := by
  rw [← cutPatching_self]
  exact ⟨rfl, rfl⟩

/-- The vectors of a disc moved down by `2 U`. -/
def belowVectors {g : StripBorder d} (hψ : ∀ j, g.ψ j ∈ stripTargets d) (U : ℝ) :
    Fin g.m → TriangleE d :=
  fun j => (triangleSpaces d).tgt ⟨movedTarget (-1) U (g.ψ j), movedTarget_mem (hψ j) (-1) U⟩

/-- The evaluations of a disc moved down by `2 U`. -/
def belowForms {n : ℕ} (x : Fin n → ℝ × ℝ) (l : Fin n → (Fin d → ℂ) →L[ℝ] ℝ) (U : ℝ) :
    Fin n → TriangleW d →L[ℝ] ℝ :=
  fun i => (l i).comp (pointEval (hC := isSpaced_zero) two_lt_four four_ne_top
    ((x i).1, (x i).2 + sideShift (-1) U))

variable {g : StripBorder d} (hψ : ∀ j, g.ψ j ∈ stripTargets d) {x : Fin g.n → ℝ × ℝ}
  (l : Fin g.n → (Fin d → ℂ) →L[ℝ] ℝ)

/-- A point moved far down is away from the puncture. -/
theorem below_mem_zero {U w : ℝ} {y : ℝ × ℝ} (hy : y ∈ strip) (hw : |y.2| ≤ w) (hU : w + 4 ≤ U) :
    (y.1, y.2 + sideShift (-1) U) ∈ puncturedStrip ({0} : Finset ℝ) ∧
      1 ≤ |y.2 + sideShift (-1) U - 0| ∧ |y.2 + sideShift (-1) U| ≤ w + 2 * U := by
  have hs : sideShift (-1) U = -(2 * U) := by simp [sideShift]
  have h1 := le_abs_self y.2
  have h2 := neg_abs_le y.2
  refine ⟨FarFloer.Signs.mem_puncturedStrip_iff.2 ⟨⟨hy.1, mem_univ _⟩, fun c hc h0 => ?_⟩, ?_, ?_⟩
  · obtain rfl : c = 0 := by simpa using hc
    have := (Prod.ext_iff.1 h0).2
    simp only [hs] at this
    linarith
  · rw [hs, sub_zero, abs_of_nonpos (by linarith)]
    linarith
  · rw [hs, abs_le]
    constructor <;> linarith

/-- The moved vectors of a disc below a triangle are exact blocks at the neck. -/
theorem isBlock_belowVectors (T : NeckLength) {U w : ℝ} (hx : ∀ i, x i ∈ strip)
    (hw : ∀ i, |(x i).2| ≤ w) (hU : w + 4 ≤ U) (hU0 : 0 ≤ U) :
    (trianglePatching d T).IsBlock (belowVectors hψ U) (belowForms x l U)
      (fun j => (trianglePatching d T).cutE (belowVectors hψ U j))
      (fun i => (belowForms x l U i).comp (trianglePatching d T).resW) 0 := by
  rw [← cutPatching_self]
  have hT : (4 : ℝ) < T := T.2
  have hs : sideShift (-1) U = -(2 * U) := by simp [sideShift]
  have hz : ∀ i, ((x i).1, (x i).2 + sideShift (-1) U) ∈ puncturedStrip ({0} : Finset ℝ) ∧
      (x i).2 + sideShift (-1) U + glueShift (T : ℝ) false ∈ clearSide (T : ℝ) T false :=
    fun i => ⟨(below_mem_zero (hx i) (hw i) hU).1, by
      simp [clearSide, glueShift, hs]; linarith [le_abs_self (x i).2, hw i]⟩
  have hv : ∀ j, ‖shiftValue (isShiftCut_cutRes (isNeckCut_self T) false)
      (shiftValue (isShiftCut_cutIns (isNeckCut_self T) false) (belowVectors hψ U j)) -
        belowVectors hψ U j‖ ≤ 0 ∧
      ‖shiftValue (isShiftCut_cutRes (isNeckCut_self T) true)
        (shiftValue (isShiftCut_cutIns (isNeckCut_self T) false) (belowVectors hψ U j))‖ ≤ 0 :=
    fun j => by
    have h := norm_cutPatching_sub_le (isNeckCut_self T) false
      (e := belowVectors hψ U j) (v := 0) ?_
    · simpa using h
    filter_upwards [FarFloer.Signs.triangleTargetEmb_ae_eq (p := 4) four_ne_top
        ⟨movedTarget (-1) U (g.ψ j), movedTarget_mem (hψ j) (-1) U⟩,
      Lp.coeFn_zero (Fin d → ℂ) 4 (puncturedMeasure ({0} : Finset ℝ))] with y e₁ e₂ hy
    have h0 : 0 ≤ y.2 := by
      simp [clearSide, glueShift] at hy
      linarith
    rw [e₂]
    refine Eq.symm (e₁.trans ?_)
    have : Real.smoothTransition (-y.2) = 0 :=
      Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 h0)
    simp [movedTarget, this]
  refine ⟨fun j => by simp, fun j => (hv j).1, fun j => (hv j).2, fun i η => ?_, fun i η => ?_,
    fun i w => rfl⟩
  · exact congrArg (l i) ((rep_cutPatching (isNeckCut_self T) (hz i).1 (hz i).2).1 false η)
  · exact (congrArg (l i)
      ((rep_cutPatching (isNeckCut_self T) (hz i).1 (hz i).2).1 true η)).trans (map_zero _)

/-- The evaluation at a point moved far down varies continuously. -/
theorem continuousOn_pointEval_below {y : ℝ × ℝ} {w : ℝ} (hy : y ∈ strip) (hw : |y.2| ≤ w) :
    ContinuousOn (fun U : ℝ => (pointEval (hC := isSpaced_zero) two_lt_four four_ne_top
      (y.1, y.2 + sideShift (-1) U) : TriangleW d →L[ℝ] Fin d → ℂ)) (Ici (w + 4)) :=
  (continuousOn_triangleEval (d := d)).comp
    (f := fun U : ℝ => ((y.1, y.2 + sideShift (-1) U) : ℝ × ℝ))
    (continuousOn_const.prodMk (continuousOn_const.add
      (continuousOn_const.mul (continuousOn_const.mul continuousOn_id))))
    fun U hU => ⟨⟨hy.1, mem_univ _⟩, by simpa using (below_mem_zero hy hw hU).2.1⟩

variable {m₁ n₁ m₂ n₂ : ℕ} {e₁ : Fin m₁ → TriangleE d} {e₂ : Fin m₂ → TriangleE d}
  {ℓ₁ : Fin n₁ → TriangleW d →L[ℝ] ℝ} {ℓ₂ : Fin n₂ → TriangleW d →L[ℝ] ℝ}

/-- Long necks are fine for given pieces and a given bound on their inverses. -/
theorem exists_neck_constants (e₁ : Fin m₁ → TriangleE d) (e₂ : Fin m₂ → TriangleE d) {w : ℝ}
    (h₁ : ∀ i, IsSeenWithin w (ℓ₁ i)) (h₂ : ∀ i, IsSeenWithin w (ℓ₂ i)) {M₀ : ℝ} (hM : 0 ≤ M₀)
    (k : ℕ) :
    ∃ c θ L : ℝ, 0 ≤ θ ∧ 2 * c * M₀ * (θ + k * θ) ≤ 1 / 2 ∧ ∀ T : NeckLength, L ≤ (T : ℝ) →
      ((trianglePatching d T).IsBlock e₁ ℓ₁ (fun i => (trianglePatching d T).cutE (e₁ i))
          (fun i => (ℓ₁ i).comp (trianglePatching d T).resW) θ ∧
        (trianglePatching d T).swap.IsBlock e₂ ℓ₂ (fun i => (trianglePatching d T).cutE' (e₂ i))
          (fun i => (ℓ₂ i).comp (trianglePatching d T).resW') θ) ∧
      ∀ (B S₁ S₂ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
        (L : RectangleW d (neckHeight_le T) →L[ℝ] RectangleE d (2 * (T : ℝ)))
        (L₁ L₂ : TriangleW d →L[ℝ] TriangleE d),
        IsModelMap B L → IsModelMap S₁ L₁ → IsModelMap S₂ L₂ →
        (∀ x ∈ interior strip, x.2 ≤ 3 * (T : ℝ) / 2 → B x = S₁ x) →
        (∀ x ∈ interior strip, (T : ℝ) / 2 ≤ x.2 → B x = S₂ (x.1, x.2 - 2 * (T : ℝ))) →
          (trianglePatching d T).IsPatched L L₁ L₂ c θ := by
  obtain ⟨c, K, hc, hK, hP⟩ := exists_isPatched_cutPatching d
  obtain ⟨θ, hθ, hsmall⟩ := FarFloer.Signs.exists_pos_forall_mul_lt
    (K := 2 * c * M₀ * (1 + k)) (by positivity) (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨L, hblk⟩ := exists_isBlock_neckPatching (C := fun _ => ({0} : Finset ℝ))
    (fun _ => isSpaced_zero) four_ne_top e₁ e₂ h₁ h₂ hθ
  refine ⟨c, θ, max L (K / θ), hθ.le, by linarith [hsmall θ le_rfl],
    fun T hT => ⟨hblk T ((le_max_left _ _).trans hT) (isLongNeck_neckLength T)
      (isSpaced_pair (neckHeight_le T)) (gluePunctures_triangles (T : ℝ)), ?_⟩⟩
  intro B S₁ S₂ A A₁ A₂ hB hA₁ hA₂ g₁ g₂
  have hT0 : (4 : ℝ) < T := T.2
  rw [← cutPatching_self]
  refine (hP T T T (isNeckCut_self T) B S₁ S₂ A A₁ A₂ hB hA₁ hA₂ (fun x hx h => g₁ x hx ?_)
    fun x hx h => ?_).mono ?_
  · linarith
  · exact (g₂ x hx (by linarith)).trans (by simp [moveTime, sub_eq_add_neg])
  · have h := (le_max_right _ _).trans hT
    rw [div_le_iff₀ hθ] at h
    rw [div_le_iff₀ (by linarith)]
    linarith

variable {a' a b m c e : Fin d → ℝ} {S₁ S₂ D : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {R : ℝ}

/-- **Two triangles frame a long rectangle.** -/
theorem exists_isFraming_pushedPair (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c)
    (he : IsGeneric e) (hS₁ : IsTrianglePotential a b m S₁) (hS₂ : IsTrianglePotential m c e S₂)
    (k₁ : IsTriangleStaticPotential a b m R S₁) (k₂ : IsTriangleStaticPotential m c e R S₂)
    {w : ℝ} (h₁ : ∀ i, IsSeenWithin w (ℓ₁ i)) (h₂ : ∀ i, IsSeenWithin w (ℓ₂ i))
    {M₁ : Matrix (Fin n₁) (Fin m₁) ℝ} {M₂ : Matrix (Fin n₂) (Fin m₂) ℝ}
    (q₁ : (TriangleW d × (Fin m₁ → ℝ)) ≃L[ℝ] TriangleE d × (Fin n₁ → ℝ))
    (hq₁ : ∀ y, q₁ y = bordered (triangleModelMap d S₁) e₁ ℓ₁ M₁ y)
    (q₂ : (TriangleW d × (Fin m₂ → ℝ)) ≃L[ℝ] TriangleE d × (Fin n₂ → ℝ))
    (hq₂ : ∀ y, q₂ y = bordered (triangleModelMap d S₂) e₂ ℓ₂ M₂ y) :
    ∃ L : ℝ, ∀ T : NeckLength, L ≤ (T : ℝ) →
      let P := trianglePatching d T
      IsRectangleFraming
        ((pushBorder P.cutE P.resW e₁ ℓ₁ M₁).append (pushBorder P.cutE' P.resW' e₂ ℓ₂ M₂))
        (rectangleModelMap (neckHeight_le T) (gluedPotential (T : ℝ) S₁ S₂)) := by
  obtain ⟨cP, θ, L, hθ, hsm, hT⟩ := exists_neck_constants e₁ e₂ h₁ h₂ (le_max_left 0
    (max ‖q₁.symm.toContinuousLinearMap‖ ‖q₂.symm.toContinuousLinearMap‖)) (m₁ + m₂)
  refine ⟨max L (2 * R + 2), fun T hTL => ?_⟩
  obtain ⟨hb', hP⟩ := hT T ((le_max_left _ _).trans hTL)
  have hTR := (le_max_right _ _).trans hTL
  have hB := isRectanglePotential_gluedPotential k₁ k₂ hTR hS₁ hS₂
  push_cast at hsm
  exact (isFraming_pushBorder_append
    (hP _ _ _ _ _ _ (isLeadMap_rectangleModelMap hB)
      (FarFloer.Signs.coeFn_triangleModelMap hS₁) (FarFloer.Signs.coeFn_triangleModelMap hS₂)
      (fun _ _ hx => gluedPotential_eq_first k₁ k₂ hTR hx)
      fun _ _ hx => gluedPotential_eq_second k₁ k₂ hTR hx)
    (hB.isFredholm_index (isGenericEnds_vec ha hb hc he) _).1 hb'.1 hb'.2 q₁ q₂ hq₁ hq₂
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
    hθ hθ hsm).1

variable {sgn' : ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hH → ℤ}

/-- **The sliding disc.**  The border of a disc below two glued triangles, made of blocks, frames
the rectangle and has one sign at all late positions of the disc. -/
theorem exists_sgn_movedPair_eq (ha' : IsGeneric a') (hb : IsGeneric b) (hc : IsGeneric c)
    (he : IsGeneric e) (hR' : IsRectangleSignSystem ![a', b, c, e] sgn') (hD : IsPotential a' a D)
    (kD : IsStatic a' a R D) (hS₁ : IsTrianglePotential a b m S₁)
    (k₁ : IsTriangleStaticPotential a b m R S₁) (hS₂ : IsTrianglePotential m c e S₂)
    (k₂ : IsTriangleStaticPotential m c e R S₂) (hx : ∀ i, x i ∈ strip) {w : ℝ} (hw0 : 0 ≤ w)
    (hw : ∀ i, |(x i).2| ≤ w) (h₁ : ∀ i, IsSeenWithin w (ℓ₁ i))
    (h₂ : ∀ i, IsSeenWithin w (ℓ₂ i)) {M : Matrix (Fin (g.n + n₁)) (Fin (g.m + m₁)) ℝ}
    {M₀ U' : ℝ}
    (hinv : ∀ U ≥ U', ∃ q : (TriangleW d × (Fin (g.m + m₁) → ℝ)) ≃L[ℝ]
      TriangleE d × (Fin (g.n + n₁) → ℝ),
      (∀ y, q y = bordered (triangleModelMap d (incomingField D S₁ U))
        (Fin.append (belowVectors hψ U) e₁) (Fin.append (belowForms x l U) ℓ₁) M y) ∧
        ‖q.symm.toContinuousLinearMap‖ ≤ M₀)
    {M₂ : Matrix (Fin n₂) (Fin m₂) ℝ}
    (q₂ : (TriangleW d × (Fin m₂ → ℝ)) ≃L[ℝ] TriangleE d × (Fin n₂ → ℝ))
    (hq₂ : ∀ y, q₂ y = bordered (triangleModelMap d S₂) e₂ ℓ₂ M₂ y) :
    ∃ L : ℝ, ∀ T : NeckLength, L ≤ (T : ℝ) → ∀ U₀ U₁, L ≤ U₀ → U₀ ≤ U₁ →
      let P := trianglePatching d T
      let G : ℝ → RectangleBorder d (neckHeight_le T) := fun U =>
        (pushBorder P.cutE P.resW (Fin.append (belowVectors hψ U) e₁)
          (Fin.append (belowForms x l U) ℓ₁) M).append (pushBorder P.cutE' P.resW' e₂ ℓ₂ M₂)
      let B : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun U =>
        gluedPotential (T : ℝ) (incomingField D S₁ U) S₂
      IsRectangleFraming (G U₁) (rectangleModelMap (neckHeight_le T) (B U₁)) ∧
        sgn' (2 * (T : ℝ)) (neckHeight_le T) (B U₁) (G U₁) =
          sgn' (2 * (T : ℝ)) (neckHeight_le T) (B U₀) (G U₀) := by
  set C := max (max M₀ ‖q₂.symm.toContinuousLinearMap‖) 0
  obtain ⟨cP, θ, LN, hθ, hsm, hN⟩ :=
    exists_neck_constants e₁ e₂ h₁ h₂ (M₀ := C) (le_max_right _ _) (g.m + m₁ + m₂)
  push_cast at hsm
  obtain ⟨Lp, hpot⟩ := exists_isRectanglePotential_incoming a' a b m c e R
  refine ⟨max (max LN (2 * R + 2)) (max (max Lp U') (max R (w + 4))),
    fun T hTL U₀ U₁ hU hU01 => ?_⟩
  intro P G B
  obtain ⟨⟨hTN, hTR⟩, -⟩ : (LN ≤ (T : ℝ) ∧ 2 * R + 2 ≤ (T : ℝ)) ∧ True :=
    ⟨⟨(le_max_left _ _).trans ((le_max_left _ _).trans hTL),
      (le_max_right _ _).trans ((le_max_left _ _).trans hTL)⟩, trivial⟩
  obtain ⟨hUp, hU', hUR, hUw⟩ : Lp ≤ U₀ ∧ U' ≤ U₀ ∧ R ≤ U₀ ∧ w + 4 ≤ U₀ :=
    ⟨((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hU),
      ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hU),
      ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hU),
      ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hU)⟩
  obtain ⟨hbl, hP⟩ := hN T hTN
  let U : ℝ → ℝ := fun t => U₀ + t * (U₁ - U₀)
  have hUc : Continuous U := by fun_prop
  have hUge : ∀ t ∈ Icc (0 : ℝ) 1, U₀ ≤ U t := fun t ht =>
    le_add_of_nonneg_right (mul_nonneg ht.1 (by linarith))
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hpU : ∀ t ∈ Icc (0 : ℝ) 1, IsTrianglePotential a' b m (incomingField D S₁ (U t)) ∧
      IsRectanglePotential (2 * (T : ℝ)) ![a', b, c, e] (B (U t)) := fun t ht =>
    have h := hpot (U t) (hUp.trans (hUge t ht)) T hTR D S₁ S₂ hD kD hS₁ k₁ hS₂ k₂
    ⟨h.1, h.2.2⟩
  have hφ' := isGenericEnds_vec ha' hb hc he
  have hFred : ∀ t ∈ Icc (0 : ℝ) 1,
      ContinuousLinearMap.IsFredholm (rectangleModelMap (neckHeight_le T) (B (U t))) :=
    fun t ht => ((hpU t ht).2.isFredholm_index hφ' _).1
  have hBc : ContinuousOn (fun t => rectangleModelMap (neckHeight_le T) (B (U t))) (Icc 0 1) :=
    continuousOn_rectangleModelMap (fun t ht => (hpU t ht).2) fun t₀ ht₀ ε hε =>
      eventually_norm_incoming_sub_le hD kD k₁ hUc.continuousOn
        (fun t ht => hUR.trans (hUge t ht)) ht₀ _ hε
  have hPU : ∀ t ∈ Icc (0 : ℝ) 1, P.IsPatched (rectangleModelMap (neckHeight_le T) (B (U t)))
      (triangleModelMap d (incomingField D S₁ (U t))) (triangleModelMap d S₂) cP θ := fun t ht =>
    hP _ _ _ _ _ _ (isLeadMap_rectangleModelMap (hpU t ht).2)
      (FarFloer.Signs.coeFn_triangleModelMap (hpU t ht).1)
      (FarFloer.Signs.coeFn_triangleModelMap hS₂)
      (fun _ _ hx => (gluedPotential_incoming_eq k₁ k₂ hTR (hUR.trans (hUge t ht))).1 hx)
      fun _ _ hx => (gluedPotential_incoming_eq k₁ k₂ hTR (hUR.trans (hUge t ht))).2 hx
  have hbU : ∀ t ∈ Icc (0 : ℝ) 1, P.IsBlock (Fin.append (belowVectors hψ (U t)) e₁)
      (Fin.append (belowForms x l (U t)) ℓ₁)
      (fun j => P.cutE (Fin.append (belowVectors hψ (U t)) e₁ j))
      (fun i => (Fin.append (belowForms x l (U t)) ℓ₁ i).comp P.resW) θ := fun t ht => by
    have hg' := isBlock_belowVectors hψ l T hx hw (hUw.trans (hUge t ht))
      (by linarith [hUge t ht])
    have hg'' : P.IsBlock (belowVectors hψ (U t)) (belowForms x l (U t))
        (fun j => P.cutE (belowVectors hψ (U t) j))
        (fun i => (belowForms x l (U t) i).comp P.resW) θ :=
      ⟨fun j => (hg'.vec_cut j).trans hθ, fun j => (hg'.vec_res j).trans hθ,
        fun j => (hg'.vec_other j).trans hθ, hg'.form_cut, hg'.form_other, hg'.form_res⟩
    convert isBlock_append hg'' hbl.1 using 1
    · funext j
      induction j using Fin.addCases <;> simp [P]
    · funext i
      induction i using Fin.addCases <;> simp [P]
  have ha : ∀ t ∈ Icc (0 : ℝ) 1, ∃ q : (TriangleW d × (Fin (g.m + m₁) → ℝ)) ≃L[ℝ]
      TriangleE d × (Fin (g.n + n₁) → ℝ),
      (∀ y, q y = bordered (triangleModelMap d (incomingField D S₁ (U t)))
        (Fin.append (belowVectors hψ (U t)) e₁) (Fin.append (belowForms x l (U t)) ℓ₁) M y) ∧
        ‖q.symm.toContinuousLinearMap‖ ≤ C := fun t ht => by
    obtain ⟨q, hq, hqn⟩ := hinv (U t) (hU'.trans (hUge t ht))
    exact ⟨q, hq, hqn.trans ((le_max_left _ _).trans (le_max_left _ _))⟩
  have hC2 : ‖q₂.symm.toContinuousLinearMap‖ ≤ C :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hec : ContinuousOn (fun t j => P.cutE (Fin.append (belowVectors hψ (U t)) e₁ j))
      (Icc 0 1) := by
    refine continuousOn_pi.2 fun j => P.cutE.continuous.comp_continuousOn ?_
    induction j using Fin.addCases with
    | left j =>
      simp only [Fin.append_left]
      exact ((continuous_movedTarget (hψ j) (-1)).comp hUc).continuousOn
    | right j => simpa using continuousOn_const
  have hlc : ContinuousOn (fun t i => (Fin.append (belowForms x l (U t)) ℓ₁ i).comp P.resW)
      (Icc 0 1) := by
    refine continuousOn_pi.2 fun i => ContinuousOn.clm_comp ?_ continuousOn_const
    induction i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left]
      exact continuousOn_const.clm_comp ((continuousOn_pointEval_below (hx i) (hw i)).comp
        hUc.continuousOn fun t ht => hUw.trans (hUge t ht))
    | right i =>
      simp only [Fin.append_right]
      exact continuousOn_const
  have ho := isPathSign_rectanglePath (hR'.model _ _) (B := fun t => B (U t))
    (fun t ht => (hpU t ht).2) hBc
  replace hsm : 2 * cP * C * (θ + (((g.m + m₁ : ℕ) : ℝ) + m₂) * θ) ≤ 1 / 2 := by
    push_cast; exact hsm
  have hmove := sign_eq_of_moving_blocks (M := M) ho hFred hBc hPU hbU (fun t _ => hbl.2) ha
    ⟨q₂, hq₂, hC2⟩ hθ hθ hsm hec hlc continuousOn_const continuousOn_const
  obtain ⟨q, hq, hqn⟩ := ha 1 h1
  have hfr := (isFraming_pushBorder_append (hPU 1 h1) (hFred 1 h1) (hbU 1 h1) hbl.2 q q₂ hq hq₂
    hqn hC2 hθ hθ hsm).1
  rw [show U 1 = U₁ by simp [U]] at hfr hmove
  rw [show U 0 = U₀ by simp [U]] at hmove
  exact ⟨hfr, hmove⟩

end FloerTheory.RectangleSigns

end
