/-
The closed surface of genus two of a hole with a handle, with a tube.
-/
import Canon.Lemmas.Manifold.RegularLevelTube.Orientation
import Canon.Lemmas.Manifold.RegularLevelTube.Tube
import Canon.Lemmas.Port.Manifold.LocalDiffeomorph
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.ClosedUp
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.BandPairing
import Canon.Lemmas.SingularHomology.EulerUniverse

/-!
# The closed surface of a handle

The annulus with a handle is closed by an annulus to a surface of genus two in the product of an
annulus and an interval.  It has a tube, and on it the angle of the first coordinate has an odd
product with some map to the circle: the one that winds across the flat annulus on top.

## Main results

* `FurtherProofs.PropertyP.IsHandle.exists_tube`
-/

open scoped Manifold ContDiff Topology
open Set Manifold AlgebraicTopology

noncomputable section

namespace FurtherProofs.PropertyP

open Canon (IsAnnularBand)
open Canon.IsAnnularBand (dualMap)

/-- The flat annulus on top of the closed surface. -/
private def flatBand (q : ℝ × ℝ) : ℂ × ℝ :=
  (Complex.exp (Real.arctan q.2 + 2 * Real.pi * q.1 * Complex.I), 2)

private theorem norm_flatBand (q : ℝ × ℝ) : ‖(flatBand q).1‖ = Real.exp (Real.arctan q.2) := by
  simp [flatBand, Complex.norm_exp]

private theorem contDiff_flatBand : ContDiff ℝ ∞ flatBand := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => (Real.arctan q.2 : ℂ) + 2 * Real.pi * q.1 * Complex.I :=
    (Complex.ofRealCLM.contDiff.comp (Real.contDiff_arctan.comp contDiff_snd)).add
      ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst)).mul contDiff_const)
  exact h1.cexp.prodMk contDiff_const

private theorem injective_fderiv_flatBand (q : ℝ × ℝ) :
    Function.Injective (fderiv ℝ flatBand q) := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => (Real.arctan q.2 : ℂ) + 2 * Real.pi * q.1 * Complex.I)
      (Complex.ofRealCLM.comp ((1 / (1 + q.2 ^ 2)) • .snd ℝ ℝ ℝ) +
        (2 * Real.pi * Complex.I) • Complex.ofRealCLM.comp (.fst ℝ ℝ ℝ)) q := by
    refine (Complex.ofRealCLM.hasFDerivAt.comp q
      ((Real.hasDerivAt_arctan q.2).comp_hasFDerivAt q hasFDerivAt_snd)).add ?_
    convert ((Complex.ofRealCLM.hasFDerivAt.comp q (hasFDerivAt_fst (𝕜 := ℝ) (p := q))).const_smul
      (2 * Real.pi * Complex.I : ℂ)) using 1
    ext q
    simp
    ring
  have h2 : HasFDerivAt flatBand _ q := h1.cexp.prodMk (hasFDerivAt_const (2 : ℝ) q)
  rw [h2.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h3 := congrArg Prod.fst hv
  simp only [ContinuousLinearMap.prod_apply, smul_apply, smul_eq_mul,
    Prod.fst_zero, mul_eq_zero, Complex.exp_ne_zero, false_or] at h3
  have h4 : ∀ a b : ℝ, (a : ℂ) + b * Complex.I = 0 → a = 0 ∧ b = 0 := fun a b h => by
    simpa using And.intro (congrArg Complex.re h) (congrArg Complex.im h)
  obtain ⟨h5, h6⟩ := h4 (1 / (1 + q.2 ^ 2) * v.2) (2 * Real.pi * v.1) (by
    rw [← h3]
    simp
    ring)
  have h7 : (1 + q.2 ^ 2 : ℝ) ≠ 0 := by positivity
  exact Prod.ext (by simpa [Real.pi_ne_zero] using h6) (by simpa [h7] using h5)

/-- A lift of the flat annulus to a surface is a band, along which the angle has degree one. -/
private theorem isAnnularBand_of_flatBand {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {i : S → ℂ × ℝ}
    (hi : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ × ℝ) ∞ i) (hi' : Function.Injective i) {e : ℝ × ℝ → S}
    (he : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ e) (hie : ∀ q, i (e q) = flatBand q) :
    IsAnnularBand (𝓡 2) e where
  contMDiff := he
  periodic x s := hi' (by
    rw [hie, hie]
    refine Prod.ext ?_ rfl
    simp only [flatBand]
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨1, by push_cast; ring⟩)
  injective_mod p q hpq := by
    have h1 : flatBand p = flatBand q := by rw [← hie, ← hie, hpq]
    have h2 : p.2 = q.2 := by
      have h3 := norm_flatBand q
      rw [← h1, norm_flatBand] at h3
      exact Real.arctan_injective (Real.exp_injective h3)
    refine ⟨h2, ?_⟩
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (congrArg Prod.fst h1)
    refine ⟨-n, ?_⟩
    have h4 : 2 * Real.pi * p.1 = 2 * Real.pi * q.1 + n * (2 * Real.pi) := by
      simpa using congrArg Complex.im hn
    refine mul_left_cancel₀ Real.two_pi_pos.ne' ?_
    push_cast
    linarith
  bijective_mfderiv q := by
    have h1 := mfderiv_comp q (hi.mdifferentiableAt (x := e q) (by simp))
      (he.mdifferentiableAt (x := q) (by simp))
    rw [show i ∘ e = flatBand from funext hie, mfderiv_eq_fderiv] at h1
    have h2 : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e q) := by
      refine Function.Injective.of_comp (f := mfderiv (𝓡 2) 𝓘(ℝ, ℂ × ℝ) i (e q)) ?_
      have h3 := injective_fderiv_flatBand q
      rw [h1] at h3
      exact h3
    let L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e q
    exact ⟨h2, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap)
      (by simp)).1 h2⟩

/-- The flat annulus is part of the closed curve times a circle. -/
private theorem capHeight_two {x : ℝ} (hx : |x| ≤ 2) : capHeight (2, x) = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  simp only [capHeight]
  rw [capFactor_eq_zero_iff.2 rfl, expNegInvGlue.zero_of_nonpos (by linarith),
    expNegInvGlue.zero_of_nonpos (by linarith)]
  simp

/-- **The closed surface has a tube**, and an odd product with the angle. -/
theorem IsHandle.exists_tube {Φ : ℂ × ℝ → ℝ} (hΦ : IsHandle Φ) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S)
      (_ : IsManifold (𝓡 2) ∞ S) (_ : T2Space S) (_ : CompactSpace S) (_ : ConnectedSpace S)
      (j : S × ℝ → ℂ × ℝ) (ρ : ℝ), 0 < ρ ∧ eulerCharacteristic S = -2 ∧
      ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ × ℝ) ∞ j ∧ (∀ p, j p ∈ handleBox) ∧
      InjOn j (univ ×ˢ Ioo (-ρ) ρ) ∧
      (∀ s, ∀ u ∈ Ioo (-ρ) ρ, IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ × ℝ) ∞ j (s, u)) ∧
      (∀ s, ∀ u ∈ Ioo (-ρ) ρ, closedUp Φ (j (s, u)) = u) ∧
      (∀ y ∈ handleBox, |closedUp Φ y| < ρ → ∃ s, j (s, closedUp Φ y) = y) ∧
      ∃ (o : Manifold.Orientation (𝓡 2) S) (v : S → ℂ) (m : ℤ), ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ v ∧
        (∀ s, ‖v s‖ = 1) ∧ Odd m ∧
        circlePairing o v (fun s => (j (s, 0)).1 / ‖(j (s, 0)).1‖) = m := by
  let U : TopologicalSpace.Opens (ℂ × ℝ) := ⟨handleBox, isOpen_handleBox⟩
  have hU : ∀ x : U, (x : ℂ × ℝ).1 ≠ 0 := fun x => x.2.1
  let f : Fin 1 → U → ℝ := fun _ x => closedUp Φ x
  have hf : ∀ l, ContMDiff 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℝ) ∞ (f l) := fun _ =>
    hΦ.contDiffOn_closedUp.contMDiffOn.comp_contMDiff contMDiff_subtype_val hU
  have hval : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ (Subtype.val : U → ℂ × ℝ) :=
    U.isLocalDiffeomorph_val'
  have H : IsRegularZeroSet 𝓘(ℝ, ℂ × ℝ) 2 f := by
    refine ⟨hf, fun _ _ => BoundarylessManifold.isInteriorPoint, by
      simp [Module.finrank_prod, Complex.finrank_real_complex], fun x hx w => ?_⟩
    let D : ℂ × ℝ →L[ℝ] ℝ := mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℝ) (f 0) x
    have hD : D ≠ 0 := fun h0 => by
      have h1 : DifferentiableAt ℝ (closedUp Φ) x :=
        (hΦ.contDiffOn_closedUp.contDiffAt ((isOpen_ne_fun continuous_fst
          continuous_const).mem_nhds (hU x))).differentiableAt (by simp)
      have h2 := mfderiv_comp x h1.mdifferentiableAt ((hval x).mdifferentiableAt (by simp))
      refine hΦ.fderiv_closedUp_ne_zero (hU x) (hx 0) (ContinuousLinearMap.ext fun v => ?_)
      obtain ⟨w, rfl⟩ := ((hval x).mfderivToContinuousLinearEquiv (by simp)).surjective v
      rw [mfderiv_eq_fderiv] at h2
      exact (DFunLike.congr_fun (h2.symm.trans h0) w)
    obtain ⟨v, hv⟩ := LinearMap.surjective (f := D.toLinearMap) (fun e =>
      hD (ContinuousLinearMap.ext fun u => LinearMap.congr_fun e u)) (w 0)
    exact ⟨v, fun l => by fin_cases l; exact hv⟩
  let _ := H.chartedSpace
  have := H.isManifold
  have hK : IsCompact {x | ∀ l, |f l x| ≤ 1 / 8} := by
    have h1 : {x | ∀ l, |f l x| ≤ 1 / 8} =
        Subtype.val ⁻¹' {y : ℂ × ℝ | y.1 ≠ 0 ∧ |closedUp Φ y| ≤ 1 / 8} :=
      Set.ext fun x => by simp [f, hU x]
    rw [h1, Topology.IsInducing.subtypeVal.isCompact_preimage_iff]
    · exact hΦ.isCompact_closedUp
    · rintro y ⟨h2, h3⟩
      obtain ⟨h4, h5⟩ := hΦ.lt_of_le_closedUp h2 (abs_le.1 h3).1
      exact ⟨⟨y, h2, h4.trans (by norm_num), h5.trans (by norm_num)⟩, rfl⟩
  have := ChartedSpace.locallyCompactSpace (ℂ × ℝ) U
  obtain ⟨ρ, T, hρ, hρ1, hT, hT0, hTl, hTi, hTr, hTf⟩ := H.exists_tube (by norm_num) hK
    fun _ _ => BoundarylessManifold.isInteriorPoint
  have hS : CompactSpace (zeroSet f) :=
    isCompact_iff_compactSpace.1 (hK.of_isClosed_subset H.isClosed fun x hx l => by
      rw [hx l, abs_zero]
      norm_num)
  -- the surface of the definition
  let e : zeroSet f ≃ₜ {y : ℂ × ℝ | y.1 ≠ 0 ∧ closedUp Φ y = 0} :=
    { toFun := fun x => ⟨x.1, hU x.1, x.2 0⟩
      invFun := fun y => ⟨⟨y, y.2.1, (hΦ.lt_of_le_closedUp y.2.1 (by rw [y.2.2]; norm_num)).1.trans
        (by norm_num), (hΦ.lt_of_le_closedUp y.2.1 (by rw [y.2.2]; norm_num)).2.trans
        (by norm_num)⟩, fun _ => y.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have := isConnected_iff_connectedSpace.1 hΦ.isConnected
  have : ConnectedSpace (zeroSet f) := e.symm.surjective.connectedSpace e.symm.continuous
  let Ψ : (zeroSet f × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 2)⟯
      ((Fin 1 → ℝ) × zeroSet f) := (Diffeomorph.prodComm _ _ _ _ _).trans
    ((ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.toDiffeomorph.prodCongr
      (Diffeomorph.refl _ _ _))
  have hΨ : ∀ s, ∀ t ∈ Ioo (-ρ) ρ, ∀ l, |(Ψ (s, t)).1 l| < ρ := fun s t ht _ => abs_lt.2 ht
  refine ⟨zeroSet f, inferInstance, inferInstance, inferInstance, inferInstance, hS, this,
    fun p => T (Ψ p), ρ, hρ, (eulerCharacteristic_congr e).trans hΦ.eulerCharacteristic_eq, ?_,
    fun p => (T (Ψ p)).2, ?_, ?_, ?_, ?_, ?_⟩
  · exact hval.contMDiff.comp (hT.comp Ψ.contMDiff)
  · rintro ⟨s, t⟩ ⟨-, ht⟩ ⟨s', t'⟩ ⟨-, ht'⟩ h
    exact Ψ.injective (hTi (hΨ s t ht) (hΨ s' t' ht') (Subtype.ext h))
  · exact fun s t ht => ((Ψ.isLocalDiffeomorph (s, t)).comp 𝓘(ℝ, ℂ × ℝ) U
      (hTl _ (hΨ s t ht))).comp 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) (hval _)
  · exact fun s t ht => hTf _ (hΨ s t ht) 0
  · intro y hy h
    obtain ⟨⟨u, s⟩, hq, hqx⟩ := hTr.ge (show (⟨y, hy⟩ : U) ∈ {x | ∀ l, |f l x| < ρ} from fun _ => h)
    have h2 : Ψ (s, closedUp Φ y) = (u, s) := Prod.ext (funext fun l => by
      have h3 := hTf _ hq l
      rw [hqx] at h3
      exact h3) rfl
    exact ⟨s, by simp only [h2, hqx]⟩
  -- the orientation
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) (zeroSet f)
  obtain ⟨o, -⟩ := Manifold.Orientation.exists_preservesAt_cube_prod
    (.ofModel 𝓘(ℝ, ℂ × ℝ) (Module.finBasis ℝ (ℂ × ℝ)).orientation)
    (.ofModel 𝓘(ℝ, Fin 1 → ℝ) (Module.finBasis ℝ (Fin 1 → ℝ)).orientation) hρ
    (T := fun q => (T q : ℂ × ℝ)) (fun q hq => (hTl q hq).comp 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) (hval _))
  -- the band
  have hlog : ∀ q, |Real.log ‖(flatBand q).1‖| < 2 := fun q => by
    rw [norm_flatBand, Real.log_exp, abs_lt]
    constructor <;> linarith [Real.neg_pi_div_two_lt_arctan q.2, Real.arctan_lt_pi_div_two q.2,
      Real.pi_le_four]
  have h2 : ∀ q, closedUp Φ (flatBand q) = 0 := fun q => by
    rw [closedUp, hΦ.apply_eq (Complex.exp_ne_zero _) (.inr (by norm_num [flatBand])), sub_self,
      add_zero]
    exact capHeight_two (hlog q).le
  let b (q : ℝ × ℝ) : zeroSet f := ⟨⟨flatBand q, Complex.exp_ne_zero _,
    (hlog q).trans (by norm_num), by norm_num [flatBand]⟩, fun _ => h2 q⟩
  have hi : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ × ℝ) ∞ fun x : zeroSet f => (x : ℂ × ℝ) :=
    contMDiff_subtype_val.comp H.contMDiff_val
  have hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ b := contMDiffOn_univ.1 (H.contMDiffOn_of_comp_val
    (contMDiffOn_univ.2 fun q => (hval _).contMDiffAt_of_comp_o'
      (contDiff_flatBand.continuous.subtype_mk _).continuousAt (contDiff_flatBand.contMDiff q)))
  have hband := isAnnularBand_of_flatBand hi (fun x y h => Subtype.ext (Subtype.ext h)) hb
    fun _ => rfl
  let a (x : zeroSet f) : ℂ := (x : ℂ × ℝ).1 / ‖(x : ℂ × ℝ).1‖
  have ha : (fun s => ((T (Ψ (s, 0)) : U) : ℂ × ℝ).1 / ‖((T (Ψ (s, 0)) : U) : ℂ × ℝ).1‖) = a :=
    funext fun s => by
      have h3 : T (Ψ (s, 0)) = s := hT0 s
      rw [h3]
  have ha1 : ∀ x, ‖a x‖ = 1 := fun x => by simp [a, hU x.1]
  have has : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ a := by
    have h3 : ContDiffOn ℝ ∞ (fun y : ℂ × ℝ => (‖y.1‖ : ℂ)) {y | y.1 ≠ 0} :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_fst.norm ℝ fun y hy => hy)
    have h4 := contDiffOn_fst.mul (h3.inv fun y (hy : y.1 ≠ 0) => by simpa using hy)
    exact h4.contMDiffOn.comp_contMDiff hi fun x => hU x.1
  have had : HasDegree a (fun t => b (t, 0)) 1 :=
    ⟨id, continuous_id, fun t => by simp, fun t => by
      show (flatBand (t, 0)).1 / ‖(flatBand (t, 0)).1‖ = _
      rw [norm_flatBand]
      simp [flatBand]⟩
  have h3 := abs_circlePairing_dualMap o hband has ha1 had
  rw [Int.cast_one, abs_one] at h3
  have h4 : ∃ m : ℤ, Odd m ∧ circlePairing o (fun x => (dualMap b x : ℂ)) a = m := by
    rcases eq_or_eq_neg_of_abs_eq h3 with h4 | h4
    · exact ⟨1, odd_one, by simpa using h4⟩
    · exact ⟨-1, odd_one.neg, by simpa using h4⟩
  obtain ⟨m, hm, h4⟩ := h4
  exact ⟨o, fun x => (dualMap b x : ℂ), m, hband.contMDiff_dualMap, fun x => Circle.norm_coe _, hm,
    by rw [ha, h4]⟩

end FurtherProofs.PropertyP
