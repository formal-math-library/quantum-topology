/-
The derivative of the two-form on connections at connections of class `H^s`.
-/
import Canon.Lemmas.Geometry.Manifold.LoopGroup.PathDerivative

/-!
# The derivative of the two-form at regular connections

At a connection of class `H^s` with transport `h` write `α^h = h α h⁻¹` and `R α = ∫₀ᵗ α^h`.  In
the direction `u` the derivative of `(R v, w^h)` is `(∫₀ᵗ [R u, v^h], w^h) + (R v, [R u, w^h])`.

## Main definitions

* `LoopGauge.carried`: the carried direction `α^h`.
* `LoopGauge.carriedPrimitive`: its primitive `R α`.

## Main results

* `LoopGauge.fderiv_connForm_incl`: the derivative of the two-form.
-/

open Filter Function Topology Set MeasureTheory SobolevCircle QuasiHamiltonian
open scoped ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace LoopGauge

variable {A : Type*} [CStarAlgebra A] [FiniteDimensional ℝ A] {s : ℝ} {𝔤 : Submodule ℝ A}

/-- The direction `α` carried to the start by the transport of `b`, both of class `H^s`. -/
def carried (hs : 1 / 2 < s) (b α : Vec 𝔤 s) (t : ℝ) : A :=
  transport 1 hs (Vec.map 𝔤.subtypeL (Vec.incl (sub_le_self s zero_le_one) b)) t *
    Vec.vals hs (Vec.map 𝔤.subtypeL α) (t : AddCircle (1 : ℝ)) *
    star (transport 1 hs (Vec.map 𝔤.subtypeL (Vec.incl (sub_le_self s zero_le_one) b)) t)

/-- The primitive of the carried direction. -/
def carriedPrimitive (hs : 1 / 2 < s) (b α : Vec 𝔤 s) (t : ℝ) : A :=
  ∫ u in (0 : ℝ)..t, carried hs b α u

/-- The carried direction is continuous. -/
theorem continuous_carried (hs : 1 / 2 < s) (b α : Vec 𝔤 s) : Continuous (carried hs b α) :=
  ((continuous_transport hs _).mul
    ((map_continuous _).comp (AddCircle.continuous_mk' 1))).mul (continuous_transport hs _).star

/-- The primitive is differentiable. -/
theorem hasDerivAt_carriedPrimitive (hs : 1 / 2 < s) (b α : Vec 𝔤 s) (t : ℝ) :
    HasDerivAt (carriedPrimitive hs b α) (carried hs b α t) t :=
  intervalIntegral.integral_hasDerivAt_right ((continuous_carried hs b α).intervalIntegrable _ _)
    ((continuous_carried hs b α).stronglyMeasurableAtFilter _ _)
    (continuous_carried hs b α).continuousAt

/-- The primitive is continuous. -/
theorem continuous_carriedPrimitive (hs : 1 / 2 < s) (b α : Vec 𝔤 s) :
    Continuous (carriedPrimitive hs b α) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_carriedPrimitive hs b α t).continuousAt

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {ι : G →* A}
  (hι : Continuous ι) (hinj : Injective ι) (hu : ∀ g, ι g ∈ unitary A)
  (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι))
include hu h𝔤

/-- The carried direction has values in the Lie algebra. -/
theorem carried_mem (hι : Continuous ι) (hs : 1 / 2 < s) (b α : Vec 𝔤 s) (t : ℝ) :
    carried hs b α t ∈ 𝔤 := by
  obtain ⟨g, hg⟩ := transport_subtype_mem (T := 1) hι hu h𝔤 hs
    (Vec.incl (sub_le_self s zero_le_one) b) t
  rw [carried, hg, Vec.vals_map]
  exact conj_mem hu h𝔤 g (Subtype.prop _)

/-- The primitive has values in the Lie algebra. -/
theorem carriedPrimitive_mem (hι : Continuous ι) (hs : 1 / 2 < s) (b α : Vec 𝔤 s) (t : ℝ) :
    carriedPrimitive hs b α t ∈ 𝔤 := by
  let P : A →L[ℝ] A := ContinuousLinearMap.id ℝ A - 𝔤.subtypeL.comp (WittenVolume.proj 𝔤)
  have hP : ∀ x ∈ 𝔤, P x = 0 := fun x hx => by
    have h : ((WittenVolume.proj 𝔤 x : 𝔤) : A) = x :=
      congrArg Subtype.val (WittenVolume.proj_apply 𝔤 ⟨x, hx⟩)
    simp [P, h]
  have h : P (carriedPrimitive hs b α t) = 0 := by
    rw [carriedPrimitive,
      ← P.intervalIntegral_comp_comm ((continuous_carried hs b α).intervalIntegrable _ _)]
    simp [hP _ (carried_mem hu h𝔤 hι hs b α _)]
  simp only [P, _root_.sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero] at h
  exact h ▸ Subtype.prop _

include hι hinj
variable {B : A →L[ℝ] A →L[ℝ] ℝ} (hBs : ∀ c d, B c d = B d c)
  (hBinf : ∀ X ∈ 𝔤, ∀ c d, B (commutatorMap A X c) d + B c (commutatorMap A X d) = 0)
  (hBinv : ∀ g c d, B (ι g * c * star (ι g)) (ι g * d * star (ι g)) = B c d)
include hBs hBinf hBinv

/-- **The derivative of the two-form** at a connection of class `H^s`. -/
theorem fderiv_connForm_incl (hs : 1 / 2 < s) (b u v w : Vec 𝔤 s) :
    fderiv ℝ (connForm B hs) (Vec.incl (sub_le_self s zero_le_one) b)
        (Vec.incl (sub_le_self s zero_le_one) u) (Vec.incl (sub_le_self s zero_le_one) v)
        (Vec.incl (sub_le_self s zero_le_one) w) =
      2⁻¹ * ∫ t in (0 : ℝ)..1,
        (B (∫ r in (0 : ℝ)..t, commutatorMap A (carriedPrimitive hs b u r) (carried hs b v r))
            (carried hs b w t) +
          B (carriedPrimitive hs b v t)
            (commutatorMap A (carriedPrimitive hs b u t) (carried hs b w t)) -
          (B (∫ r in (0 : ℝ)..t, commutatorMap A (carriedPrimitive hs b u r) (carried hs b w r))
              (carried hs b v t) +
            B (carriedPrimitive hs b w t)
              (commutatorMap A (carriedPrimitive hs b u t) (carried hs b v t)))) := by
  set i : Vec 𝔤 s →L[ℝ] Vec 𝔤 (s - 1) := Vec.incl (sub_le_self s zero_le_one)
  set P : Vec 𝔤 s →L[ℝ] C(Icc (0 : ℝ) 1, A) := (pathVals hs).comp (Vec.map 𝔤.subtypeL)
  set h := transportPath hs (i b)
  set R := pathPrimitive (pathConj h (P u))
  have hC := contDiff_connForm hι hinj hu h𝔤 hBs hBinf hBinv hs
  have hval : ∀ (α : Vec 𝔤 s) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      IccExtend zero_le_one (pathConj h (P α)) t = carried hs b α t := fun α t ht => by
    rw [IccExtend_of_mem _ _ ht, pathConj_apply]
    rfl
  have hprim : ∀ (α : Vec 𝔤 s) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      IccExtend zero_le_one (pathPrimitive (pathConj h (P α))) t = carriedPrimitive hs b α t :=
    fun α t ht => by
      rw [IccExtend_of_mem _ _ ht, pathPrimitive_apply, carriedPrimitive]
      refine intervalIntegral.integral_congr fun r hr => hval α r ?_
      rw [uIcc_of_le ht.1] at hr
      exact ⟨hr.1, hr.2.trans ht.2⟩
  have hstar : star R = -R := ContinuousMap.ext fun t => by
    have h := star_eq_neg_of_mem hu h𝔤 (carriedPrimitive_mem hu h𝔤 hι hs b u t)
    rw [← hprim u t t.2, IccExtend_val] at h
    simpa using h
  have hT : HasFDerivAt (fun c => transportPath hs (i c))
      ((fderiv ℝ (transportPath hs) (i b)).comp i) b :=
    (((contDiff_transportPath hι hinj hu h𝔤 hs).differentiable (by simp) (i b)).hasFDerivAt).comp b
      i.hasFDerivAt
  have hTu : fderiv ℝ (transportPath hs) (i b) (i u) = R * h :=
    fderiv_transportPath_incl hι hinj hu h𝔤 hs b u
  have hX : ∀ f : C(Icc (0 : ℝ) 1, A), ∃ L : Vec 𝔤 s →L[ℝ] C(Icc (0 : ℝ) 1, A),
      HasFDerivAt (fun c => pathConj (transportPath hs (i c)) f) L b ∧
        L u = R * pathConj h f - pathConj h f * R := fun f => by
    have hm := (hT.mul' (hasFDerivAt_const f b)).mul' hT.star
    refine ⟨_, hm.congr_of_eventuallyEq (Eventually.of_forall fun c => ?_), ?_⟩
    · exact ContinuousMap.ext fun t => by simp
    · simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, starL'_apply, hTu, _root_.zero_apply, star_mul, hstar,
        smul_eq_mul, op_smul_eq_mul, mul_zero, zero_add]
      refine ContinuousMap.ext fun t => ?_
      simp [h, mul_assoc]
      abel
  obtain ⟨Lv, hLv, hLvu⟩ := hX (P v)
  obtain ⟨Lw, hLw, hLwu⟩ := hX (P w)
  have he : HasFDerivAt (fun c => connForm B hs (i c) (i v) (i w))
      ((fderiv ℝ (fun c => connForm B hs (i c) (i v) (i w)) b)) b :=
    ((((hC.comp i.contDiff).clm_apply contDiff_const).clm_apply
      contDiff_const).differentiable (by simp) b).hasFDerivAt
  have hPv : HasFDerivAt (fun c => pathPrimitive (pathConj (transportPath hs (i c)) (P v)))
      (pathPrimitive.comp Lv) b := (pathPrimitive (V := A)).hasFDerivAt.comp b hLv
  have hPw : HasFDerivAt (fun c => pathPrimitive (pathConj (transportPath hs (i c)) (P w)))
      (pathPrimitive.comp Lw) b := (pathPrimitive (V := A)).hasFDerivAt.comp b hLw
  have hform := (((pathPairing B).hasFDerivAt_of_bilinear hPv hLw).fun_sub
    ((pathPairing B).hasFDerivAt_of_bilinear hPw hLv)).const_mul (2⁻¹ : ℝ)
  have hder := congrArg (fun L : Vec 𝔤 s →L[ℝ] ℝ => L u)
    (he.unique (hform.congr_of_eventuallyEq (Eventually.of_forall fun c => by
      simp only [i]
      rw [connForm_incl hι hinj hu h𝔤 hBs hBinf hBinv hs c v w, pathForm_apply]
      rfl)))
  have hchain : fderiv ℝ (fun c => connForm B hs (i c) (i v) (i w)) b u =
      fderiv ℝ (connForm B hs) (i b) (i u) (i v) (i w) := by
    have hd := ((hC.differentiable (by simp) (i b)).hasFDerivAt.comp b i.hasFDerivAt)
    have h₂ := ((ContinuousLinearMap.apply ℝ ℝ (i w)).comp
      (ContinuousLinearMap.apply ℝ (Vec 𝔤 (s - 1) →L[ℝ] ℝ) (i v))).hasFDerivAt.comp b hd
    rw [show (fun c => connForm B hs (i c) (i v) (i w)) =
      ((ContinuousLinearMap.apply ℝ ℝ (i w)).comp
        (ContinuousLinearMap.apply ℝ (Vec 𝔤 (s - 1) →L[ℝ] ℝ) (i v))) ∘ (connForm B hs ∘ i) from
          rfl, h₂.fderiv]
    rfl
  rw [← hchain, hder]
  simp only [_root_.smul_apply, _root_.sub_apply, _root_.add_apply,
    ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, hLvu, hLwu]
  rw [pathPairing_apply, pathPairing_apply, pathPairing_apply, pathPairing_apply]
  have cB : ∀ f g : C(Icc (0 : ℝ) 1, A), IntervalIntegrable
      (fun u => B (IccExtend zero_le_one f u) (IccExtend zero_le_one g u)) volume 0 1 := fun f g =>
    ((B.continuous.comp f.continuous.Icc_extend').clm_apply
      g.continuous.Icc_extend').intervalIntegrable _ _
  refine congrArg (2⁻¹ * ·) ?_
  rw [← intervalIntegral.integral_add (cB _ _) (cB _ _),
    ← intervalIntegral.integral_add (cB _ _) (cB _ _),
    ← intervalIntegral.integral_sub ((cB _ _).add (cB _ _)) ((cB _ _).add (cB _ _))]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  have hcomm : ∀ α : Vec 𝔤 s, ∀ r ∈ Icc (0 : ℝ) 1,
      IccExtend zero_le_one (R * pathConj h (P α) - pathConj h (P α) * R) r =
        commutatorMap A (carriedPrimitive hs b u r) (carried hs b α r) := fun α r hr => by
    rw [← hprim u r hr, ← hval α r hr]
    simp [IccExtend_of_mem _ _ hr, commutatorMap, R]
  have hcommP : ∀ α : Vec 𝔤 s,
      IccExtend zero_le_one (pathPrimitive (R * pathConj h (P α) - pathConj h (P α) * R)) t =
        ∫ r in (0 : ℝ)..t, commutatorMap A (carriedPrimitive hs b u r) (carried hs b α r) :=
    fun α => by
      rw [IccExtend_of_mem _ _ ht, pathPrimitive_apply]
      refine intervalIntegral.integral_congr fun r hr => hcomm α r ?_
      rw [uIcc_of_le ht.1] at hr
      exact ⟨hr.1, hr.2.trans ht.2⟩
  rw [hcommP, hcommP, hcomm v t ht, hcomm w t ht]
  change B (IccExtend zero_le_one (pathPrimitive (pathConj h (P v))) t) _ +
      B _ (IccExtend zero_le_one (pathConj h (P w)) t) -
    (B (IccExtend zero_le_one (pathPrimitive (pathConj h (P w))) t) _ +
      B _ (IccExtend zero_le_one (pathConj h (P v)) t)) = _
  rw [hprim v t ht, hprim w t ht, hval v t ht, hval w t ht]
  simp only [commutatorMap, _root_.sub_apply]
  ring

end LoopGauge
