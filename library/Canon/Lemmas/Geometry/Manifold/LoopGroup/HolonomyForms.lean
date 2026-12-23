/-
Forms of a Lie group pulled back by the holonomy of Sobolev connections.
-/
import Canon.Geometry.Manifold.QuasiHamiltonian
import Canon.Lemmas.Analysis.AlternatingBilinear
import Canon.Lemmas.Geometry.Manifold.LoopGroup.HolonomyDifferential
import Canon.Lemmas.Geometry.Manifold.LoopGroup.LieAction
import Canon.Lemmas.Geometry.Manifold.LoopGroup.TwoFormDifferential
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.CartanForm
import Canon.Lemmas.Goldman.Ergodicity.OneParameter
import Canon.Lemmas.WittenVolume.LieDictionary

/-!
# Maurer–Cartan forms pulled back by the holonomy

Let `ι` be a faithful unitary representation of a compact Lie group `G` and `Hol` the map from
connections with values in the Lie algebra of the image to `G` that `ι` sends to the transport at
one.  Read through the differential of `ι` the Maurer–Cartan forms pulled back by `Hol` are the
translates of the derivative of the transport, the two-form on connections has minus the pullback
of the Cartan three-form as exterior derivative, its contraction with gauge directions is the
pairing and the pullback of `θ + θ̄`, and it is invariant under loops.

## Main results

* `LoopGauge.repDeriv_pullback_leftMaurerCartan`,
  `LoopGauge.repDeriv_pullback_rightMaurerCartan`: the Maurer–Cartan forms.
* `LoopGauge.connForm_gaugeDirection_pullback`: the contraction.
* `LoopGauge.extDeriv_toTwoForm_connForm`: the differential.
* `LoopGauge.pullback_actLie_toTwoForm_connForm`: the invariance.
-/

open Filter Function Topology Set SobolevCircle QuasiHamiltonian LieGroup LieGroup.ChartCalculus
open scoped ContDiff Manifold

noncomputable section

set_option maxSynthPendingDepth 3

universe u

namespace LoopGauge

variable {A : Type*} [CStarAlgebra A] [FiniteDimensional ℝ A] {s : ℝ} {𝔤 : Submodule ℝ A}
  {E G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [T2Space G] {ι : G →* A} (hι : Continuous ι) (hinj : Injective ι)
  (hu : ∀ g, ι g ∈ unitary A)
  (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι)) {hs : 1 / 2 < s}
  {Hol : Vec 𝔤 (s - 1) → G} (hHol : ∀ a, ι (Hol a) = transportPath hs a 1)

include hι hinj hu h𝔤 hHol

/-- The holonomy in the group is smooth. -/
theorem contMDiff_holonomy : ContMDiff 𝓘(ℝ, Vec 𝔤 (s - 1)) 𝓘(ℝ, E) ∞ Hol := fun a => by
  refine WittenVolume.contMDiffAt_of_contDiffAt_repComp (E := E) hι hinj
    (((contDiff_transport (T := 1) hι hinj hu h𝔤 hs
      ⟨zero_le_one, le_rfl⟩).contDiffAt).congr_of_eventuallyEq
        (Eventually.of_forall fun b => ?_))
  exact hHol b

/-- The left Maurer–Cartan form pulled back by the holonomy. -/
theorem repDeriv_pullback_leftMaurerCartan (a v : Vec 𝔤 (s - 1)) :
    repDeriv (E := E) ι (Manifold.pullback 𝓘(ℝ, Vec 𝔤 (s - 1)) 𝓘(ℝ, E) Hol
      (leftMaurerCartan 𝓘(ℝ, E)) a ![v]) = (holDeriv hs a v : A) := by
  have hsm := contMDiff_holonomy (E := E) hι hinj hu h𝔤 hHol a
  have hlog : (Manifold.pullback 𝓘(ℝ, Vec 𝔤 (s - 1)) 𝓘(ℝ, E) Hol
      (leftMaurerCartan 𝓘(ℝ, E)) a ![v] : E) = logDeriv 𝓘(ℝ, E) Hol a v := by
    rw [← mfderiv_inv_mul_comp 𝓘(ℝ, E) (hsm.mdifferentiableAt (by simp)) v,
      Manifold.pullback_apply]
    rfl
  have h := hasFDerivAt_rep_comp hι hsm
  have hT : HasFDerivAt (fun b => ι (Hol b))
      ((ContinuousMap.evalCLM ℝ (1 : Icc (0 : ℝ) 1)).comp (fderiv ℝ (transportPath hs) a)) a := by
    refine ((ContinuousMap.evalCLM ℝ (1 : Icc (0 : ℝ) 1)).hasFDerivAt.comp a
      ((contDiff_transportPath hι hinj hu h𝔤 hs).differentiable (by simp) a).hasFDerivAt
      ).congr_of_eventuallyEq (Eventually.of_forall fun b => ?_)
    exact hHol b
  have e := DFunLike.congr_fun (h.unique hT) v
  rw [coe_holDeriv hι hinj hu h𝔤, hlog]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
    ContinuousMap.evalCLM_apply] at e
  rw [← e, ← mul_assoc, ← hHol, (Unitary.mem_iff.1 (hu _)).1, one_mul]

/-- The right Maurer–Cartan form pulled back by the holonomy. -/
theorem repDeriv_pullback_rightMaurerCartan (a v : Vec 𝔤 (s - 1)) :
    repDeriv (E := E) ι (Manifold.pullback 𝓘(ℝ, Vec 𝔤 (s - 1)) 𝓘(ℝ, E) Hol
      (rightMaurerCartan 𝓘(ℝ, E)) a ![v]) = holonomyDerivRight hs a v := by
  rw [pullback_rightMaurerCartan_eq_chartAd (J := 𝓘(ℝ, Vec 𝔤 (s - 1))) Hol a v,
    repDeriv_chartAd hι, repDeriv_pullback_leftMaurerCartan (E := E) hι hinj hu h𝔤 hHol,
    ← star_apply_eq_inv hu, hHol, mul_holDeriv hι hinj hu h𝔤, holonomyDerivRight_apply]

variable {B : A →L[ℝ] A →L[ℝ] ℝ} (hBs : ∀ c d, B c d = B d c)
  (hBinf : ∀ X ∈ 𝔤, ∀ c d, B (commutatorMap A X c) d + B c (commutatorMap A X d) = 0)
  (hBinv : ∀ g c d, B (ι g * c * star (ι g)) (ι g * d * star (ι g)) = B c d)
  {m : OrthogonalStructure 𝓘(ℝ, E) G}
  (hBm : ∀ X Y : E, B (repDeriv ι X) (repDeriv ι Y) = m.formCLM X Y)
include hBs hBinf hBinv hBm

/-- **The contraction** with a gauge direction, on the manifold. -/
theorem connForm_gaugeDirection_pullback (a v : Vec 𝔤 (s - 1)) (ξ : Vec 𝔤 s) {η : E}
    (hη : repDeriv ι η = (evalZero hs ξ : A)) :
    connForm B hs a (gaugeDirection hs a ξ) v = -connPairing B hs v ξ +
      1 / 2 * m.formCLM (Manifold.pullback 𝓘(ℝ, Vec 𝔤 (s - 1)) 𝓘(ℝ, E) Hol
        (leftMaurerCartan 𝓘(ℝ, E) + rightMaurerCartan 𝓘(ℝ, E)) a ![v]) η := by
  obtain ⟨R, hR, -⟩ := exists_adEquiv hι hu h𝔤 hs a
  rw [connForm_gaugeDirection hι hinj hu h𝔤 hBs hBinf hBinv hs a hR, formCLM_comm, ← hBm, hη,
    hR, mul_holDeriv hι hinj hu h𝔤, ← holonomyDerivRight_apply,
    ← repDeriv_pullback_leftMaurerCartan (E := E) hι hinj hu h𝔤 hHol,
    ← repDeriv_pullback_rightMaurerCartan (E := E) hι hinj hu h𝔤 hHol, ← map_add, one_div]
  rfl

omit hBs hBinf in
/-- The Cartan three-form pulled back by the holonomy. -/
theorem pullback_cartanThreeForm_holonomy (a u v w : Vec 𝔤 (s - 1)) :
    Manifold.pullback 𝓘(ℝ, Vec 𝔤 (s - 1)) 𝓘(ℝ, E) Hol m.cartanThreeForm a ![u, v, w] =
      2⁻¹ * B (holonomyDerivRight hs a u)
        (commutatorMap A (holonomyDerivRight hs a v) (holonomyDerivRight hs a w)) := by
  have hbr : ∀ X Y : E, repDeriv ι (lieBracketCLM 𝓘(ℝ, E) G X Y) =
      commutatorMap A (repDeriv ι X) (repDeriv ι Y) := fun X Y => by
    rw [lieBracketCLM_eq_neg_structureForm, map_neg, repDeriv_structureForm hι]
    simp [commutatorMap]
  have hρ : ∀ z, holonomyDerivRight hs a z =
      ι (Hol a) * (holDeriv hs a z : A) * star (ι (Hol a)) := fun z => by
    rw [holonomyDerivRight_apply, hHol, mul_holDeriv hι hinj hu h𝔤]
  have hcomm : ∀ X Y : A, commutatorMap A (ι (Hol a) * X * star (ι (Hol a)))
      (ι (Hol a) * Y * star (ι (Hol a))) = ι (Hol a) * commutatorMap A X Y * star (ι (Hol a)) := by
    intro X Y
    have h1 : ∀ Z W : A, ι (Hol a) * Z * star (ι (Hol a)) *
        (ι (Hol a) * W * star (ι (Hol a))) = ι (Hol a) * (Z * W) * star (ι (Hol a)) := fun Z W => by
      simp only [mul_assoc]
      rw [← mul_assoc (star (ι (Hol a))) (ι (Hol a)), (Unitary.mem_iff.1 (hu _)).1, one_mul]
    simp only [commutatorMap, _root_.sub_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.mul_apply', h1, mul_sub, sub_mul]
  refine (pullback_cartanThreeForm_apply m (J := 𝓘(ℝ, Vec 𝔤 (s - 1))) Hol a u v w).trans ?_
  rw [← hBm, hbr,
    repDeriv_pullback_leftMaurerCartan (E := E) hι hinj hu h𝔤 hHol,
    repDeriv_pullback_leftMaurerCartan (E := E) hι hinj hu h𝔤 hHol,
    repDeriv_pullback_leftMaurerCartan (E := E) hι hinj hu h𝔤 hHol, hρ, hρ, hρ, hcomm, hBinv,
    one_div]

/-- **The differential** of the two-form is minus the pullback of the Cartan three-form. -/
theorem extDeriv_toTwoForm_connForm :
    Manifold.extDeriv 𝓘(ℝ, Vec 𝔤 (s - 1)) (M := Vec 𝔤 (s - 1))
        (fun a => ContinuousLinearMap.toTwoForm (connForm B hs a)) =
      -Manifold.pullback 𝓘(ℝ, Vec 𝔤 (s - 1)) 𝓘(ℝ, E) Hol m.cartanThreeForm := by
  funext a
  ext v
  rw [show v = ![v 0, v 1, v 2] by funext i; fin_cases i <;> rfl, Pi.neg_apply,
    ContinuousAlternatingMap.neg_apply]
  refine Eq.trans ?_ (congrArg Neg.neg
    (pullback_cartanThreeForm_holonomy hι hinj hu h𝔤 hHol hBinv hBm a (v 0) (v 1) (v 2))).symm
  refine (ContinuousLinearMap.extDeriv_toTwoForm
    ((contDiff_connForm hι hinj hu h𝔤 hBs hBinf hBinv hs).differentiable (by simp) a)
    (fun y p q => connForm_swap hι hinj hu h𝔤 hBs hBinf hBinv hs y p q) _ _ _).trans ?_
  exact cyclic_fderiv_connForm hι hinj hu h𝔤 hBs hBinf hBinv hs a _ _ _

omit [T2Space G] hHol hBm in
/-- **Invariance** under loops in the group. -/
theorem pullback_actLie_toTwoForm_connForm {w : Vec A s}
    (hwr : ∀ x : AddCircle (1 : ℝ), Vec.vals hs w x ∈ range ι) :
    Manifold.pullback 𝓘(ℝ, Vec 𝔤 (s - 1)) 𝓘(ℝ, Vec 𝔤 (s - 1)) (actLie 1 hs w)
        (fun a => ContinuousLinearMap.toTwoForm (connForm B hs a)) =
      fun a => ContinuousLinearMap.toTwoForm (connForm B hs a) := by
  funext a
  ext v
  have hd : HasFDerivAt (actLie 1 hs w) (conjLie (𝔤 := 𝔤) hs (abs_sub_one_le hs) w) a := by
    have h0 : ∀ b : Vec 𝔤 (s - 1), actLie 1 hs w b =
        conjLie hs (abs_sub_one_le hs) w b + actLie 1 hs w 0 := fun b => by
      simp [actLie, conjLie, conjVec, act, sub_eq_add_neg]
    exact ((conjLie (𝔤 := 𝔤) hs (abs_sub_one_le hs) w).hasFDerivAt.add_const
      (actLie 1 hs w 0)).congr_of_eventuallyEq (Eventually.of_forall h0)
  have hsw := connForm_swap hι hinj hu h𝔤 hBs hBinf hBinv hs
  refine (Manifold.pullback_apply _ _ _ _).trans ?_
  rw [mfderiv_eq_fderiv, hd.fderiv, show v = ![v 0, v 1] by funext i; fin_cases i <;> rfl]
  refine (congrArg (ContinuousLinearMap.toTwoForm (connForm B hs (actLie 1 hs w a)))
    (show _ = ![conjLie hs (abs_sub_one_le hs) w (v 0), conjLie hs (abs_sub_one_le hs) w (v 1)] by
      funext i; fin_cases i <;> rfl)).trans ?_
  rw [ContinuousLinearMap.toTwoForm_apply (hsw _)]
  exact (connForm_act hι hinj hu h𝔤 hBs hBinf hBinv hs hwr
    (map_subtype_actLie hι hinj hu h𝔤 hwr a) _ _).trans
    (ContinuousLinearMap.toTwoForm_apply (hsw _) _ _).symm

end LoopGauge
