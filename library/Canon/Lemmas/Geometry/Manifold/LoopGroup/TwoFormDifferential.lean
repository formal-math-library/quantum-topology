/-
The differential of the two-form on Sobolev connections.
-/
import Canon.Lemmas.Geometry.Manifold.LoopGroup.TwoFormDerivative
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.LoopTransgression

/-!
# The differential of the two-form

The cyclic sum of the derivatives of the two-form on connections is minus the pullback of the
Cartan three-form `(u, v, w) ↦ ½ B (u, [v, w])` by the right logarithmic derivative of the
holonomy.

## Main results

* `LoopGauge.cyclic_fderiv_connForm`: `d ϖ = -Hol^* η`.
-/

open Filter Function Topology Set MeasureTheory SobolevCircle QuasiHamiltonian
open scoped ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace LoopGauge

variable {A : Type*} [CStarAlgebra A] [FiniteDimensional ℝ A] {s : ℝ} {𝔤 : Submodule ℝ A}

/-- The right logarithmic derivative of the holonomy. -/
def holonomyDerivRight (hs : 1 / 2 < s) (a : Vec 𝔤 (s - 1)) : Vec 𝔤 (s - 1) →L[ℝ] A :=
  ((ContinuousLinearMap.mul ℝ A).flip (star (transportPath hs a 1))).comp
    ((ContinuousMap.evalCLM ℝ (1 : Icc (0 : ℝ) 1)).comp (fderiv ℝ (transportPath hs) a))

/-- The values of the right logarithmic derivative. -/
@[simp] theorem holonomyDerivRight_apply (hs : 1 / 2 < s) (a α : Vec 𝔤 (s - 1)) :
    holonomyDerivRight hs a α =
      fderiv ℝ (transportPath hs) a α 1 * star (transportPath hs a 1) := rfl

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {ι : G →* A}
  (hι : Continuous ι) (hinj : Injective ι) (hu : ∀ g, ι g ∈ unitary A)
  (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι))
include hι hinj hu h𝔤

/-- At a connection of class `H^s` it is the primitive of the carried direction. -/
theorem holonomyDerivRight_incl (hs : 1 / 2 < s) (b α : Vec 𝔤 s) :
    holonomyDerivRight hs (Vec.incl (sub_le_self s zero_le_one) b)
        (Vec.incl (sub_le_self s zero_le_one) α) = carriedPrimitive hs b α 1 := by
  set h := transportPath hs (Vec.incl (sub_le_self s zero_le_one) b)
  rw [holonomyDerivRight_apply, fderiv_transportPath_incl hι hinj hu h𝔤 hs b α,
    ContinuousMap.mul_apply, mul_assoc]
  have hh : h 1 * star (h 1) = 1 := (Unitary.mem_iff.1 (transport_mem_unitary hs _ _)).2
  rw [hh, mul_one, pathPrimitive_apply, carriedPrimitive]
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [show ((1 : Icc (0 : ℝ) 1) : ℝ) = 1 from rfl, uIcc_of_le zero_le_one] at hr
  rw [IccExtend_of_mem _ _ hr, pathConj_apply]
  rfl

/-- It depends continuously on the connection. -/
theorem continuous_holonomyDerivRight (hs : 1 / 2 < s) :
    Continuous (holonomyDerivRight hs : Vec 𝔤 (s - 1) → _) :=
  (((ContinuousLinearMap.mul ℝ A).flip.continuous.comp
    ((continuous_eval_const (1 : Icc (0 : ℝ) 1)).comp
      (contDiff_transportPath hι hinj hu h𝔤 hs).continuous).star)).clm_comp
    (continuous_const.clm_comp
      ((contDiff_transportPath hι hinj hu h𝔤 hs).continuous_fderiv (by simp)))

variable {B : A →L[ℝ] A →L[ℝ] ℝ} (hBs : ∀ c d, B c d = B d c)
  (hBinf : ∀ X ∈ 𝔤, ∀ c d, B (commutatorMap A X c) d + B c (commutatorMap A X d) = 0)
  (hBinv : ∀ g c d, B (ι g * c * star (ι g)) (ι g * d * star (ι g)) = B c d)
include hBs hBinf hBinv

/-- The differential for data of class `H^s`. -/
theorem cyclic_fderiv_connForm_incl (hs : 1 / 2 < s) (b u v w : Vec 𝔤 s) :
    let i : Vec 𝔤 s →L[ℝ] Vec 𝔤 (s - 1) := Vec.incl (sub_le_self s zero_le_one)
    fderiv ℝ (connForm B hs) (i b) (i u) (i v) (i w) +
        fderiv ℝ (connForm B hs) (i b) (i v) (i w) (i u) +
        fderiv ℝ (connForm B hs) (i b) (i w) (i u) (i v) =
      -(2⁻¹ * B (holonomyDerivRight hs (i b) (i u)) (commutatorMap A
        (holonomyDerivRight hs (i b) (i v)) (holonomyDerivRight hs (i b) (i w)))) := by
  intro i
  simp only [i, fderiv_connForm_incl hι hinj hu h𝔤 hBs hBinf hBinv hs,
    holonomyDerivRight_incl hι hinj hu h𝔤 hs]
  set p : A →L[ℝ] 𝔤 := WittenVolume.proj 𝔤
  let br : 𝔤 →L[ℝ] 𝔤 →L[ℝ] 𝔤 := (ContinuousLinearMap.compL ℝ 𝔤 A 𝔤 p).comp
    ((commutatorMap A).bilinearComp 𝔤.subtypeL 𝔤.subtypeL)
  let B' : 𝔤 →L[ℝ] 𝔤 →L[ℝ] ℝ := B.bilinearComp 𝔤.subtypeL 𝔤.subtypeL
  have hp : ∀ x, x ∈ 𝔤 → ((p x : 𝔤) : A) = x := fun x hx =>
    congrArg Subtype.val (WittenVolume.proj_apply 𝔤 ⟨x, hx⟩)
  have hbr : ∀ X Y : 𝔤, (br X Y : A) = commutatorMap A (X : A) Y := fun X Y =>
    hp _ (by simpa [commutatorMap] using commutator_mem hu h𝔤 X.2 Y.2)
  have hR := carriedPrimitive_mem hu h𝔤 hι hs
  have hc := carried_mem hu h𝔤 hι hs
  let g : Vec 𝔤 s → ℝ → 𝔤 := fun α t => p (carriedPrimitive hs b α t)
  let d : Vec 𝔤 s → ℝ → 𝔤 := fun α t => p (carried hs b α t)
  let dd : Vec 𝔤 s → Vec 𝔤 s → ℝ → 𝔤 := fun α β t => br (g α t) (d β t)
  let gg : Vec 𝔤 s → Vec 𝔤 s → ℝ → 𝔤 := fun α β t => ∫ r in (0 : ℝ)..t, dd α β r
  have hg : ∀ α t, HasDerivAt (g α) (d α t) t := fun α t =>
    p.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_carriedPrimitive hs b α t)
  have cg : ∀ α, Continuous (g α) := fun α =>
    p.continuous.comp (continuous_carriedPrimitive hs b α)
  have cd : ∀ α, Continuous (d α) := fun α => p.continuous.comp (continuous_carried hs b α)
  have cdd : ∀ α β, Continuous (dd α β) := fun α β =>
    (br.continuous.comp (cg α)).clm_apply (cd β)
  have hgg : ∀ α β t, HasDerivAt (gg α β) (dd α β t) t := fun α β t =>
    intervalIntegral.integral_hasDerivAt_right ((cdd α β).intervalIntegrable _ _)
      ((cdd α β).stronglyMeasurableAtFilter _ _) (cdd α β).continuousAt
  have cgg : ∀ α β, Continuous (gg α β) := fun α β =>
    continuous_iff_continuousAt.2 fun t => (hgg α β t).continuousAt
  have hanti : ∀ X Y, br X Y = -br Y X := fun X Y => Subtype.ext (by
    simp [hbr, commutatorMap])
  have hB' : ∀ X Y, B' X Y = B' Y X := fun X Y => hBs _ _
  have hinv : ∀ X Y Z, B' (br X Y) Z + B' Y (br X Z) = 0 := fun X Y Z => by
    simp only [B', ContinuousLinearMap.bilinearComp_apply, Submodule.subtypeL_apply, hbr]
    exact hBinf X X.2 Y Z
  have hskew : ∀ α β t, gg α β t - gg β α t = br (g α t) (g β t) := fun α β t => by
    rw [← intervalIntegral.integral_sub ((cdd α β).intervalIntegrable _ _)
      ((cdd β α).intervalIntegrable _ _)]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => br (g α r) (g β r))
      (fun r _ => (br.hasDerivAt_of_bilinear (fun _ => hg α r) fun _ => hg β r).congr_deriv
        (by simp only [dd]; rw [hanti (d α r)]; abel))
      (((cdd α β).fun_sub (cdd β α)).intervalIntegrable _ _)]
    have h0 : ∀ α, g α 0 = 0 := fun α => by simp [g, carriedPrimitive]
    simp [h0]
  have hd : ∀ α β t, (dd α β t : A) =
      commutatorMap A (carriedPrimitive hs b α t) (carried hs b β t) := fun α β t => by
    simp only [dd, hbr, g, d, hp _ (hR b α t), hp _ (hc b β t)]
  have hggv : ∀ α β t, (gg α β t : A) =
      ∫ r in (0 : ℝ)..t, commutatorMap A (carriedPrimitive hs b α r) (carried hs b β r) :=
    fun α β t => by
      rw [show (gg α β t : A) = 𝔤.subtypeL (gg α β t) from rfl,
        ← 𝔤.subtypeL.intervalIntegral_comp_comm ((cdd α β).intervalIntegrable _ _)]
      exact intervalIntegral.integral_congr fun r _ => hd α β r
  have hT : ∀ t, HasDerivAt (fun t => -B' (g u t) (br (g v t) (g w t)))
      (-(B' (g u t) (br (d v t) (g w t) + br (g v t) (d w t)) +
        B' (d u t) (br (g v t) (g w t)))) t := fun t => by
    refine ((B'.hasDerivAt_of_bilinear (fun _ => hg u t) fun _ =>
      br.hasDerivAt_of_bilinear (fun _ => hg v t) fun _ => hg w t).neg).congr_deriv ?_
    rw [add_comm (br (g v t) (d w t))]
  let F : Vec 𝔤 s → Vec 𝔤 s → Vec 𝔤 s → ℝ → ℝ := fun α β γ t =>
    B' (gg α β t) (d γ t) + B' (g β t) (dd α γ t) -
      (B' (gg α γ t) (d β t) + B' (g γ t) (dd α β t))
  have hF : ∀ α β γ, ∀ t, B
        (∫ r in (0 : ℝ)..t, commutatorMap A (carriedPrimitive hs b α r) (carried hs b β r))
        (carried hs b γ t) +
      B (carriedPrimitive hs b β t)
        (commutatorMap A (carriedPrimitive hs b α t) (carried hs b γ t)) -
      (B (∫ r in (0 : ℝ)..t, commutatorMap A (carriedPrimitive hs b α r) (carried hs b γ r))
          (carried hs b β t) +
        B (carriedPrimitive hs b γ t)
          (commutatorMap A (carriedPrimitive hs b α t) (carried hs b β t))) = F α β γ t :=
    fun α β γ t => by
      simp only [F, B', ContinuousLinearMap.bilinearComp_apply, Submodule.subtypeL_apply, hggv,
        hd, g, d, hp _ (hR b _ _), hp _ (hc b _ _)]
  have cF : ∀ α β γ, Continuous (F α β γ) := fun α β γ =>
    (((B'.continuous.comp (cgg α β)).clm_apply (cd γ)).add
      ((B'.continuous.comp (cg β)).clm_apply (cdd α γ))).sub
    (((B'.continuous.comp (cgg α γ)).clm_apply (cd β)).add
      ((B'.continuous.comp (cg γ)).clm_apply (cdd α β)))
  simp only [hF]
  rw [← mul_add, ← mul_add, ← intervalIntegral.integral_add ((cF u v w).intervalIntegrable _ _)
      ((cF v w u).intervalIntegrable _ _),
    ← intervalIntegral.integral_add (((cF u v w).fun_add (cF v w u)).intervalIntegrable _ _)
      ((cF w u v).intervalIntegrable _ _), ← mul_neg]
  refine congrArg (2⁻¹ * ·) ?_
  have key : ∀ t, F u v w t + F v w u t + F w u v t =
      -(B' (g u t) (br (d v t) (g w t) + br (g v t) (d w t)) +
        B' (d u t) (br (g v t) (g w t))) := fun t =>
    cyclic_transgression hanti hB' hinv (x := g u) (y := g v) (z := g w) (dx := d u) (dy := d v)
      (dz := d w) (xy := gg u v) (xz := gg u w) (yz := gg v w) (yx := gg v u) (zx := gg w u)
      (zy := gg w v) (dxy := dd u v) (dxz := dd u w) (dyz := dd v w) (dyx := dd v u)
      (dzx := dd w u) (dzy := dd w v) (hg u) (hg v) (hg w) (hgg u v) (hgg u w) (hgg v w)
      (hgg v u) (hgg w u) (hgg w v) (hskew u v) (hskew v w) (hskew w u) t
  simp only [key]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hT t)
    (Continuous.intervalIntegrable (((B'.continuous.comp (cg u)).clm_apply
      (((br.continuous.comp (cd v)).clm_apply (cg w)).add
        ((br.continuous.comp (cg v)).clm_apply (cd w)))).add
      ((B'.continuous.comp (cd u)).clm_apply ((br.continuous.comp (cg v)).clm_apply (cg w)))).neg
      _ _)]
  have h0 : g u 0 = 0 := by simp [g, carriedPrimitive]
  simp only [h0, map_zero, _root_.zero_apply, neg_zero, sub_zero, B',
    ContinuousLinearMap.bilinearComp_apply, Submodule.subtypeL_apply, hbr, g, hp _ (hR b _ _)]

/-- **The differential of the two-form** is minus the pullback of the Cartan three-form. -/
theorem cyclic_fderiv_connForm (hs : 1 / 2 < s) (a u v w : Vec 𝔤 (s - 1)) :
    fderiv ℝ (connForm B hs) a u v w + fderiv ℝ (connForm B hs) a v w u +
        fderiv ℝ (connForm B hs) a w u v =
      -(2⁻¹ * B (holonomyDerivRight hs a u)
        (commutatorMap A (holonomyDerivRight hs a v) (holonomyDerivRight hs a w))) := by
  have hts : s - 1 ≤ s := sub_le_self s zero_le_one
  have hF := (contDiff_connForm hι hinj hu h𝔤 hBs hBinf hBinv hs).continuous_fderiv (by simp)
  have hD := continuous_holonomyDerivRight hι hinj hu h𝔤 hs (𝔤 := 𝔤)
  let X := Vec 𝔤 (s - 1) × Vec 𝔤 (s - 1) × Vec 𝔤 (s - 1) × Vec 𝔤 (s - 1)
  let L : X → ℝ := fun x => fderiv ℝ (connForm B hs) x.1 x.2.1 x.2.2.1 x.2.2.2 +
    fderiv ℝ (connForm B hs) x.1 x.2.2.1 x.2.2.2 x.2.1 +
    fderiv ℝ (connForm B hs) x.1 x.2.2.2 x.2.1 x.2.2.1
  let R : X → ℝ := fun x => -(2⁻¹ * B (holonomyDerivRight hs x.1 x.2.1)
    (commutatorMap A (holonomyDerivRight hs x.1 x.2.2.1) (holonomyDerivRight hs x.1 x.2.2.2)))
  have h1 : Continuous fun x : X => x.1 := continuous_fst
  have h2 : Continuous fun x : X => x.2.1 := continuous_fst.comp continuous_snd
  have h3 : Continuous fun x : X => x.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have h4 : Continuous fun x : X => x.2.2.2 :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  have cL : Continuous L :=
    (((((hF.comp h1).clm_apply h2).clm_apply h3).clm_apply h4).add
      ((((hF.comp h1).clm_apply h3).clm_apply h4).clm_apply h2)).add
      ((((hF.comp h1).clm_apply h4).clm_apply h2).clm_apply h3)
  have cR : Continuous R :=
    (continuous_const.mul ((B.continuous.comp ((hD.comp h1).clm_apply h2)).clm_apply
      (((commutatorMap A).continuous.comp ((hD.comp h1).clm_apply h3)).clm_apply
        ((hD.comp h1).clm_apply h4)))).neg
  let i : Vec 𝔤 s → Vec 𝔤 (s - 1) := Vec.incl hts
  have hi : DenseRange i := fun a => mem_closure_of_tendsto (Vec.tendsto_truncate a)
    (Eventually.of_forall fun N => ⟨Vec.truncate N a, Vec.incl_truncate hts N a⟩)
  have he := ((hi.prodMap (hi.prodMap (hi.prodMap hi)))).equalizer cL cR
    (funext fun x => cyclic_fderiv_connForm_incl hι hinj hu h𝔤 hBs hBinf hBinv hs x.1 x.2.1
      x.2.2.1 x.2.2.2)
  exact congrFun he (a, u, v, w)

end LoopGauge
