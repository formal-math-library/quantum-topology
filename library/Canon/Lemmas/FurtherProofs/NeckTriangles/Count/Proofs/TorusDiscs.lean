/-
Injective holomorphic discs of the torus are regular.
-/
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.RegularDiscs
import Canon.Lemmas.FloerAnalysis.Stab.SplitTriangles
import Canon.Lemmas.FloerAnalysis.TR.DiscIndex
import Canon.Lemmas.FloerAnalysis.TR.Proofs.GenericRegularity
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.ImmersedDisc
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.TorusLimit
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.InjectiveDeriv

/-!
# Discs of the torus

An injective holomorphic disc of the torus between two circles of a system is a regular disc of the
first symmetric product: its derivative vanishes nowhere, so its translates are variations.

## Main results

* `FurtherProofs.NeckTriangles.torusDisc_equation`: a holomorphic disc of the torus solves the
  equation of the first symmetric product.
* `FurtherProofs.NeckTriangles.isRegularDisc_torusDisc`: the regular disc.
-/

open Set Metric Filter HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis.Stab FloerTheory.TorusTwist

variable {n : ℕ} {δ : Fin n → Circle → AngleTorus} {i j : Fin n} {a b : AngleTorus}
  {e : C(closedBall (0 : ℂ) 1, AngleTorus)} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The point of the symmetric product over a point of the torus. -/
theorem pointDiffeo_symm_eq (q : AngleTorus) :
    pointDiffeo.symm q = SymmetricProductSpace.mk fun _ : Fin 1 => q :=
  pointDiffeo.injective ((pointDiffeo.apply_symm_apply q).trans
    (pointDiffeo_mk fun _ : Fin 1 => q).symm)

/-- The derivative of an injective holomorphic disc of the torus vanishes nowhere. -/
theorem injective_mfderiv_torusDisc
    (hol : ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (diskExtension e) z)
    (hinj : Function.Injective e) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (diskExtension e) z) := by
  set q := e ⟨0, mem_closedBall_self zero_le_one⟩
  have hw : AngleTorus.proj ((q.1 : ℂ).arg + (q.2 : ℂ).arg * Complex.I) =
      AngleTorus.mk q.1 q.2 := by
    simp [AngleTorus.proj]
  obtain ⟨v, -, hv⟩ := TorusDisk.exists_lift e _ _ hw
  have hd : DifferentiableOn ℂ (diskExtension v) (ball 0 1) := fun z hz =>
    (OneHandle.differentiableAt_lift hv hz (hol z hz)).differentiableWithinAt
  have he : diskExtension e = AngleTorus.proj ∘ diskExtension v :=
    funext (TorusDisk.diskExtension_eq_proj hv)
  have hvi : InjOn (diskExtension v) (ball 0 1) := fun z hz w hw h => by
    have h1 := congrArg AngleTorus.proj h
    rw [← TorusDisk.diskExtension_eq_proj hv, ← TorusDisk.diskExtension_eq_proj hv, diskExtension,
      diskExtension, dif_pos (ball_subset_closedBall hz), dif_pos (ball_subset_closedBall hw)] at h1
    exact congrArg Subtype.val (hinj h1)
  have h0 := StableMappingClass.Moduli.deriv_ne_zero_of_injOn isOpen_ball hd hvi hz
  have hvd := (hd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hm := HasMFDerivAt.comp z (hasMFDerivAt_proj (diskExtension v z)).2
    (hvd.hasFDerivAt.restrictScalars ℝ).hasMFDerivAt
  rw [he, hm.mfderiv]
  intro (x : ℂ) (y : ℂ) h
  have h' : x * deriv (diskExtension v) z = y * deriv (diskExtension v) z := h
  exact mul_right_cancel₀ (M₀ := ℂ) h0 h'

/-- A holomorphic disc of the torus is one of the first symmetric product, with the same
derivative. -/
theorem torusDisc_equation
    (hol : ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (diskExtension e) z)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1)}
    (hu : ∀ z, u z = pointDiffeo.symm (e z)) :
    (∀ z ∈ ball (0 : ℂ) 1, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 1 → ℂ) ∞ (diskExtension u) z) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ∀ w : ℂ, dPoint (diskExtension u z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 1 → ℂ) (diskExtension u) z w) =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (diskExtension e) z w) ∧
      ∀ z ∈ ball (0 : ℂ) 1, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 1 → ℂ) (diskExtension u) z Complex.I =
        complexStructure (SymmetricProductSpace AngleTorus 1) (diskExtension u z)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 1 → ℂ) (diskExtension u) z (1 : ℂ)) := by
  have hext : diskExtension u = pointDiffeo.symm ∘ diskExtension e := funext fun z => by
    simp only [diskExtension, Function.comp_apply]
    split_ifs <;> exact hu _
  have hE := fun z hz => smooth_and_mfderiv_I_of_mdifferentiableAt isOpen_ball hol (z := z) hz
  have hus : ∀ z ∈ ball (0 : ℂ) 1, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 1 → ℂ) ∞ (diskExtension u) z :=
    fun z hz => hext ▸ pointDiffeo.symm.contMDiff.contMDiffAt.comp z (hE z hz).1
  have hd : ∀ z ∈ ball (0 : ℂ) 1, ∀ w : ℂ, dPoint (diskExtension u z)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 1 → ℂ) (diskExtension u) z w) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (diskExtension e) z w := fun z hz w => by
    have e₁ : diskExtension e = pointDiffeo ∘ diskExtension u := by
      rw [hext]
      exact funext fun z => (pointDiffeo.apply_symm_apply _).symm
    rw [e₁, mfderiv_comp z (pointDiffeo.mdifferentiable (by simp) _)
      ((hus z hz).mdifferentiableAt (by simp))]
    rfl
  refine ⟨hus, hd, fun z hz => injective_dPoint (diskExtension u z) ?_⟩
  exact (hd z hz _).trans ((hE z hz).2.trans ((congrArg _ (hd z hz _).symm).trans
    (mfderiv_pointDiffeo_smul _ _).symm))

/-- **Injective holomorphic discs of the torus are regular.** -/
theorem isRegularDisc_torusDisc (hδ : IsTorusSystem δ) (hij : i ≠ j) (hp : 2 < p) (hp' : p ≠ ⊤)
    (he : IsWhitneyDisk (range (δ i)) (range (δ j)) a b e)
    (hol : ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (diskExtension e) z)
    (hinj : Function.Injective e) {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1)}
    (hu : ∀ z, u z = pointDiffeo.symm (e z)) :
    TR.IsRegularDisc p (complexStructurePath (d := 1) (SymmetricProductSpace AngleTorus 1))
      (torus fun _ : Fin 1 => range (δ i)) (torus fun _ : Fin 1 => range (δ j))
      (pointDiffeo.symm a) (pointDiffeo.symm b) u := by
  have hn : 2 ≤ n := Fin.nontrivial_iff_two_le.1 ⟨i, j, hij⟩
  obtain ⟨Δ⟩ := (torusMultiDiagram hn hδ).nonempty_multiAnalyticData
  set A := Δ.pairData i j hij
  have hmem : ∀ (k : Fin n) {q : AngleTorus}, q ∈ range (δ k) →
      pointDiffeo.symm q ∈ torus fun _ : Fin 1 => range (δ k) := fun k q hq =>
    mem_torus_iff_pointDiffeo.2 (by rwa [pointDiffeo.apply_symm_apply])
  obtain ⟨h1, h2, h3, h4⟩ := id he
  have hW : IsWhitneyDisk (torus fun _ : Fin 1 => range (δ i)) (torus fun _ : Fin 1 => range (δ j))
      (pointDiffeo.symm a) (pointDiffeo.symm b) u :=
    ⟨fun z hz => (hu z).trans (congrArg _ (h1 z hz)),
      fun z hz => (hu z).trans (congrArg _ (h2 z hz)),
      fun z hz h => hu z ▸ hmem i (h3 z hz h), fun z hz h => hu z ▸ hmem j (h4 z hz h)⟩
  have ha : a ∈ range (δ i) ∩ range (δ j) := by
    rw [← h1 ⟨-Complex.I, by simp⟩ rfl]
    exact ⟨h3 _ (by simp) (by simp), h4 _ (by simp) (by simp)⟩
  have hb : b ∈ range (δ i) ∩ range (δ j) := by
    rw [← h2 ⟨Complex.I, by simp⟩ rfl]
    exact ⟨h3 _ (by simp) (by simp), h4 _ (by simp) (by simp)⟩
  -- the equation
  have hext : diskExtension u = pointDiffeo.symm ∘ diskExtension e := funext fun z => by
    simp only [diskExtension, Function.comp_apply]
    split_ifs <;> exact hu _
  obtain ⟨hus, hd, hI⟩ := torusDisc_equation hol hu
  set x : ((torusMultiDiagram hn hδ).pair i j hij).Generator :=
    ⟨pointDiffeo.symm a, hmem i ha.1, hmem j ha.2⟩
  set y : ((torusMultiDiagram hn hδ).pair i j hij).Generator :=
    ⟨pointDiffeo.symm b, hmem i hb.1, hmem j hb.2⟩
  have hdisc : TR.IsDisc A ⟨_, A.isPath_complexStructurePath⟩ x y u :=
    ⟨hW, fun z hz => (hus z hz).contMDiffWithinAt, hI⟩
  obtain ⟨hsm, hends⟩ := TR.hasSmoothDiscs A _ _ _ _ hdisc
  -- the disc on the strip
  have hopen : IsOpen {ζ : ℂ | ζ.re ∈ Ioo (0 : ℝ) 1} := isOpen_Ioo.preimage Complex.continuous_re
  have hder := fun (ζ : ℂ) (hζ : ζ.re ∈ Ioo (0 : ℝ) 1) =>
    hasDerivAt_stripMap (exp_pi_I_mul_add_I_ne_zero hζ.1.le hζ.2.le)
  have hstrip : DifferentiableOn ℂ stripMap {ζ : ℂ | ζ.re ∈ Ioo (0 : ℝ) 1} := fun ζ hζ =>
    (hder ζ hζ).differentiableAt.differentiableWithinAt
  refine NICE.isRegularDisc_complexStructure A hp hp'
    (TR.hasDiscIndex_of_smooth hp hp' (TR.hasSmoothDiscs A)) hdisc
    (isVariationFamily_translates hW (fun ζ hζ => ?_) (fun ζ hζ => ?_) hsm hends)
  · have h1 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun ζ => diskExtension e (stripMap ζ)) ζ := by
      refine ContMDiffAt.comp (I' := 𝓘(ℂ)) (g := diskExtension e) ζ ?_ ?_
      · exact (StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn isOpen_ball
          fun z hz => (hol z hz).mdifferentiableWithinAt).contMDiffAt
            (isOpen_ball.mem_nhds (StripDisc.stripMap_mem_ball hζ))
      · exact contMDiffAt_iff_contDiffAt.2 (hstrip.analyticAt (hopen.mem_nhds hζ)).contDiffAt
    exact ((TorusModel.contMDiff_mk _).comp ζ
      (TorusModel.contMDiffAt_const_pi h1)).congr_of_eventuallyEq
        (Eventually.of_forall fun η => (congrFun hext _).trans (pointDiffeo_symm_eq _))
  · have hz := StripDisc.stripMap_mem_ball hζ
    have hm := HasMFDerivAt.comp ζ ((hus _ hz).mdifferentiableAt (by simp)).hasMFDerivAt
      ((hder ζ hζ).hasFDerivAt.restrictScalars ℝ).hasMFDerivAt
    intro v w h
    have h' := congrArg (dPoint (diskExtension u (stripMap ζ)))
      ((ContinuousLinearMap.ext_iff.1 hm.mfderiv v).symm.trans
        (h.trans (ContinuousLinearMap.ext_iff.1 hm.mfderiv w)))
    exact mul_right_cancel₀ (M₀ := ℂ)
      (deriv_stripMap_ne_zero (exp_pi_I_mul_add_I_ne_zero hζ.1.le hζ.2.le))
      (injective_mfderiv_torusDisc hol hinj hz ((hd _ hz _).symm.trans (h'.trans (hd _ hz _))))

end FurtherProofs.NeckTriangles

end
