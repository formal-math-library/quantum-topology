/-
Tubes about the meridian circles in a tube.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CoreFinger
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.CoreLink
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.FramedSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.PositiveTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianPair.DiscLinking

/-!
# Meridian circles in a tube in space

Inside a tube `T` in space the slam-dunk has two circles round the core: the meridian circle over
the parameter `0` and the one over the parameter `1 / 2`.  Their tubes realise the framing zero,
and the circles are meridians of the core in every link which leaves the tube free.

## Main results

* `Canon.IsTubeSystem.hasTubeFramings_pairTube`: the tube of the first circle.
* `Canon.IsTubeSystem.hasTubeFramings_newTube`: the tube of the second circle.
* `Canon.IsTubeSystem.isMeridian_circle`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff ComplexConjugate

namespace Canon

open Link (onSolidTorus tubeCover)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {T : ℝ × ℂ → E3}

/-- The exchange on the positive real axis. -/
theorem _root_.HandleCalculus.exchangeCircles_ofReal_pos (z : Circle) {r : ℝ} (hr : 0 < r) :
    exchangeCircles (z, (r : ℂ)) = (1, (r : ℂ) * z) := by
  simp [exchangeCircles, Complex.arg_ofReal_of_nonneg hr.le, abs_of_pos hr]

/-- The exchange on the negative real axis. -/
theorem _root_.HandleCalculus.exchangeCircles_ofReal_neg (z : Circle) {r : ℝ} (hr : r < 0) :
    exchangeCircles (z, (r : ℂ)) = (Circle.exp Real.pi, ((-r : ℝ) : ℂ) * z) := by
  simp [exchangeCircles, Complex.arg_ofReal_of_neg hr, abs_of_neg hr]

/-- The squeezed unit lies in the positive part of the small disc. -/
theorem _root_.HandleCalculus.exists_squeeze_one :
    ∃ s : ℝ, 0 < s ∧ s < 1 / 4 ∧ BorromeanTubes.squeeze (1 / 4) (1 : ℂ) = s := by
  have h : BorromeanTubes.squeeze (1 / 4) (1 : ℂ) = ((1 / 4 * (√2)⁻¹ : ℝ) : ℂ) := by
    simp [BorromeanTubes.squeeze, OpenPartialHomeomorph.univUnitBall_apply, Complex.real_smul,
      one_add_one_eq_two]
  have hn := SlamDunk.norm_squeeze (1 : ℂ)
  have hpos : (0 : ℝ) < 1 / 4 * (√2)⁻¹ := by positivity
  refine ⟨_, hpos, ?_, h⟩
  rwa [h, Complex.norm_real, Real.norm_of_nonneg hpos.le] at hn

/-- The slice of the solid torus over the unit is the slice of the tube over zero. -/
theorem _root_.HandleCalculus.onSolidTorus_one (w : ℂ) : onSolidTorus T (1, w) = T (0, w) := by
  simp [onSolidTorus]

/-- The slice of the solid torus over minus one is the slice of the tube over one half. -/
theorem _root_.HandleCalculus.onSolidTorus_exp_pi (w : ℂ) :
    onSolidTorus T (Circle.exp Real.pi, w) = T (1 / 2, w) := by
  have h : ((Circle.exp Real.pi : Circle) : ℂ) = -1 := by simp
  rw [onSolidTorus, h, Complex.arg_neg_one]
  congr 2
  field_simp

namespace IsTubeSystem

/-- An injective local diffeomorphism of the solid torus carried into a tube gives a tube. -/
theorem comp_solidTorus (hT : IsTubeSystem fun _ : Fin 1 => T) {f : Circle × ℂ → Circle × ℂ}
    (hf : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ f)
    (hi : Injective f) :
    IsTubeSystem fun _ : Fin 1 => onSolidTorus T ∘ f ∘ tubeCover :=
  isTubeSystem_comp_tubeCover (τ := fun _ : Fin 1 => onSolidTorus T ∘ f)
    (fun _ q => (hf q).comp _ _ (hT.isLocalDiffeomorph_onSolidTorus 0 _))
    (fun _ => (hT.injective_onSolidTorus 0).comp hi) fun _ _ _ _ _ => Subsingleton.elim _ _

/-- The core of the tube of the first circle. -/
theorem pairTube_core (t : ℝ) :
    (onSolidTorus T ∘ SlamDunk.pairTube true ∘ tubeCover) (t, 0) = T (0, unitPoint t) := by
  show onSolidTorus T (exchangeCircles (_, 1 + BorromeanTubes.squeeze (1 / 4) (conj (0 : ℂ)))) = _
  rw [map_zero, BorromeanTubes.squeeze_zero, add_zero, ← Complex.ofReal_one,
    HandleCalculus.exchangeCircles_ofReal_pos _ one_pos, HandleCalculus.onSolidTorus_one]
  simp [tubeCover, unitPoint]

/-- The core of the tube of the second circle. -/
theorem newTube_core (t : ℝ) :
    (onSolidTorus T ∘ SlamDunk.newTube false ∘ tubeCover) (t, 0) = T (1 / 2, unitPoint t) := by
  show onSolidTorus T (exchangeCircles (_, BorromeanTubes.squeeze (1 / 4) (0 : ℂ) - 1)) = _
  rw [BorromeanTubes.squeeze_zero, zero_sub, show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by simp,
    HandleCalculus.exchangeCircles_ofReal_neg _ (by norm_num), HandleCalculus.onSolidTorus_exp_pi]
  simp [tubeCover, unitPoint]

variable (hT : IsTubeSystem fun _ : Fin 1 => T)
include hT

/-- The slice of the tube over a parameter is smooth. -/
theorem contDiff_slice (t : ℝ) (c : ℂ) : ContDiff ℝ ∞ fun z : ℂ => T (t, c * z) :=
  (hT.contDiff 0).comp (contDiff_const.prodMk (contDiff_const.mul contDiff_id))

/-- **The first circle has framing zero** by its tube. -/
theorem hasTubeFramings_pairTube :
    (hT.comp_solidTorus (SlamDunk.isLocalDiffeomorph_pairTube true)
      (SlamDunk.injective_pairTube true)).coreLink.HasTubeFramings
      (fun _ => onSolidTorus T ∘ SlamDunk.pairTube true ∘ tubeCover) fun _ => 0 := by
  set h := hT.comp_solidTorus (SlamDunk.isLocalDiffeomorph_pairTube true)
    (SlamDunk.injective_pairTube true)
  refine ⟨h.isOpenTubeFamily, fun b => ?_⟩
  have hd : AreDisjointLoops (h.coreLink.curve b)
      fun t => (onSolidTorus T ∘ SlamDunk.pairTube true ∘ tubeCover) (t, 1) := by
    simpa using h.isOpenTubeFamily.areDisjointLoops b (c := 1) one_ne_zero
  refine ⟨hd, linkingNumber_eq_of_eq_intCast _ ?_⟩
  obtain ⟨s, hs0, -, hs⟩ := HandleCalculus.exists_squeeze_one
  have hcore : h.coreLink.curve b = fun t => T (0, 1 * rimPoint t) := funext fun t => by
    rw [one_mul, rimPoint_eq, ← Circle.coe_exp]
    exact pairTube_core t
  have hpush : (fun t => (onSolidTorus T ∘ SlamDunk.pairTube true ∘ tubeCover) (t, 1)) =
      fun t => T (0, ((1 + s : ℝ) : ℂ) * unitPoint t) := funext fun t => by
    show onSolidTorus T
      (exchangeCircles (_, 1 + BorromeanTubes.squeeze (1 / 4) (conj (1 : ℂ)))) = _
    rw [map_one, hs, ← Complex.ofReal_one, ← Complex.ofReal_add,
      HandleCalculus.exchangeCircles_ofReal_pos _ (by linarith), HandleCalculus.onSolidTorus_one]
    simp [tubeCover, unitPoint]
  rw [hcore, hpush, Int.cast_zero]
  refine gaussLinkingIntegral_eq_zero_of_disc (η := fun z => T (0, 1 * z)) (hT.contDiff_slice 0 1)
    (((hT.contDiff 0).comp (contDiff_const.prodMk
      (contDiff_const.mul contDiff_unitPoint))).of_le (by simp))
    (fun t => by simp only [unitPoint_add_one]) fun z hz t e => ?_
  obtain ⟨-, h2, -⟩ := hT.eq_imp 0 0 _ _ e
  simp only [one_mul] at h2
  rw [h2, mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by linarith), unitPoint, Circle.norm_coe, mul_one] at hz
  linarith

/-- **The second circle has framing zero** by its tube. -/
theorem hasTubeFramings_newTube :
    (hT.comp_solidTorus (SlamDunk.isLocalDiffeomorph_newTube false)
      (SlamDunk.injective_newTube false)).coreLink.HasTubeFramings
      (fun _ => onSolidTorus T ∘ SlamDunk.newTube false ∘ tubeCover) fun _ => 0 := by
  set h := hT.comp_solidTorus (SlamDunk.isLocalDiffeomorph_newTube false)
    (SlamDunk.injective_newTube false)
  refine ⟨h.isOpenTubeFamily, fun b => ?_⟩
  have hd : AreDisjointLoops (h.coreLink.curve b)
      fun t => (onSolidTorus T ∘ SlamDunk.newTube false ∘ tubeCover) (t, 1) := by
    simpa using h.isOpenTubeFamily.areDisjointLoops b (c := 1) one_ne_zero
  refine ⟨hd, linkingNumber_eq_of_eq_intCast _ ?_⟩
  obtain ⟨s, hs0, hs1, hs⟩ := HandleCalculus.exists_squeeze_one
  have hcore : h.coreLink.curve b = fun t => T (1 / 2, unitPoint t) := funext fun t =>
    newTube_core t
  have hpush : (fun t => (onSolidTorus T ∘ SlamDunk.newTube false ∘ tubeCover) (t, 1)) =
      fun t => T (1 / 2, ((1 - s : ℝ) : ℂ) * rimPoint t) := funext fun t => by
    show onSolidTorus T (exchangeCircles (_, BorromeanTubes.squeeze (1 / 4) (1 : ℂ) - 1)) = _
    rw [hs, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      HandleCalculus.exchangeCircles_ofReal_neg _ (by linarith),
          HandleCalculus.onSolidTorus_exp_pi, rimPoint_eq]
    simp [tubeCover, Circle.coe_exp]
  rw [gaussLinkingIntegral_comm hd.symm, hcore, hpush, Int.cast_zero]
  refine gaussLinkingIntegral_eq_zero_of_disc (η := fun z => T (1 / 2, ((1 - s : ℝ) : ℂ) * z))
    (hT.contDiff_slice _ _)
    (((hT.contDiff 0).comp (contDiff_const.prodMk contDiff_unitPoint)).of_le (by simp))
    (fun t => by simp only [unitPoint_add_one]) fun z hz t e => ?_
  obtain ⟨-, h2, -⟩ := hT.eq_imp 0 0 _ _ e
  have h3 := congrArg norm h2
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), unitPoint,
    Circle.norm_coe] at h3
  nlinarith [mem_closedBall_zero_iff.1 hz, norm_nonneg z]

/-- The slices of a tube are meridian discs of its core beside what misses the tube. -/
theorem isMeridianDisc_slice {M : Link} {i : Fin M.numComponents} (t₀ : ℝ)
    (hcore : ∀ t, T (t, 0) = M.curve i t) (havoid : ∀ k ≠ i, ∀ p t, T p ≠ M.curve k t) :
    M.IsMeridianDisc i fun z => T (t₀, z) := by
  have hs : ContDiff ℝ ∞ fun z : ℂ => T (t₀, z) :=
    (hT.contDiff 0).comp (contDiff_const.prodMk contDiff_id)
  have hd : ∀ z v, fderiv ℝ (fun z : ℂ => T (t₀, z)) z v = fderiv ℝ T (t₀, z) (0, v) :=
    fun z v => by
      have h : HasFDerivAt (fun z : ℂ => T (t₀, z))
          ((fderiv ℝ T (t₀, z)).comp
            ((0 : ℂ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℂ))) z :=
        ((hT.contDiff 0).differentiable (by simp) (t₀, z)).hasFDerivAt.comp z
          ((hasFDerivAt_const t₀ z).prodMk (hasFDerivAt_id z))
      rw [h.fderiv]
      rfl
  refine ⟨hs, fun z _ v w e => ?_, fun z _ w _ e => (hT.eq_imp 0 0 _ _ e).2.1,
    ⟨t₀, hcore t₀, fun v e => ?_⟩, fun z _ hz hm => ?_⟩
  · rw [hd, hd] at e
    exact congrArg Prod.snd ((hT.bijective_fderiv 0 (t₀, z)).1 e)
  · have hc : HasDerivAt (M.curve i) (fderiv ℝ T (t₀, 0) (1, 0)) t₀ := by
      rw [← funext hcore]
      exact ((hT.contDiff 0).differentiable (by simp) (t₀, (0 : ℂ))).hasFDerivAt.comp_hasDerivAt
        t₀ ((hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ (0 : ℂ)))
    rw [hd, hc.deriv] at e
    simpa using congrArg Prod.fst ((hT.bijective_fderiv 0 (t₀, 0)).1 e)
  · obtain ⟨k, t, e⟩ := mem_iUnion.1 hm
    by_cases hk : k = i
    · subst hk
      exact hz ((hT.eq_imp 0 0 _ _ (e.symm.trans (hcore t).symm)).2.1)
    · exact havoid k hk _ t e.symm

/-- **Meridian circles of a tube** are meridians of its core. -/
theorem isMeridian_circle {M : Link} {i : Fin M.numComponents} (t₀ : ℝ)
    (hcore : ∀ t, T (t, 0) = M.curve i t) (havoid : ∀ k ≠ i, ∀ p t, T p ≠ M.curve k t) :
    M.IsMeridian i fun t => T (t₀, unitPoint t) := by
  refine ⟨_, hT.isMeridianDisc_slice t₀ hcore havoid, ?_⟩
  rw [← range_rimPoint, ← range_comp]
  exact congrArg range (funext fun t => congrArg (fun z => T (t₀, z))
    (show unitPoint t = rimPoint t by rw [rimPoint_eq, unitPoint, Circle.coe_exp]))

end IsTubeSystem

end Canon

end
