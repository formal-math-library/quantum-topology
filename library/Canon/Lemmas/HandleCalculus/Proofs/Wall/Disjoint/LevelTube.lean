/-
A regular level of a map to the circle with its collar.
-/
import Canon.Lemmas.Bordism.BoundarylessEnds
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Basic
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.RegularLevelTube.Orientation
import Canon.Lemmas.Manifold.RegularLevelTube.Tube
import Canon.Lemmas.Manifold.RegularValue
import Canon.Bordism.SingularBordismGroup

/-!
# Regular levels of maps to the circle

A smooth map of a closed oriented four-manifold to the circle has a regular value, whose level is
a closed oriented three-manifold with a collar in which the map is the exponential of the height,
and so has a connected one through each of its points.

## Main results

* `HandleCalculus.Wall.exists_levelCollar_of_regular`: the collar of a regular level.
* `HandleCalculus.Wall.exists_levelCollar`: a regular level with its collar.
* `HandleCalculus.Wall.isLocalDiffeomorphAt_of_collar`: charts of a level.
* `HandleCalculus.Wall.exists_connectedCollar`: the part through one point.
-/

open Set Function Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

variable {W : ClosedFour} {f : W.carrier → Circle}

/-- A map to the circle has a value at which the sine of the angle is regular. -/
private theorem exists_regularAngle (hf : ContMDiff (𝓡∂ 4) (𝓡 1) ∞ f) :
    ∃ θ₀ : Circle, ∀ x, f x = θ₀ →
      mfderiv (𝓡∂ 4) 𝓘(ℝ, ℝ) (fun y => (f y : ℂ).im) x ≠ 0 := by
  have : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have hh : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ fun y => (f y : ℂ).im :=
    Complex.imCLM.contDiff.contMDiff.comp (contMDiff_coe_sphere.comp hf)
  obtain ⟨c, hc, hreg⟩ := Manifold.exists_mem_Ioo_forall_mfderiv_ne_zero
    (fun _ => BoundarylessManifold.isInteriorPoint) hh (show (-1 : ℝ) < 1 by norm_num)
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀ : Circle, (θ₀ : ℂ).im = c := by
    refine ⟨Circle.exp (Real.arcsin c), ?_⟩
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_arcsin hc.1.le hc.2.le]
  exact ⟨θ₀, fun x hx => hreg x (by rw [hx, hθ₀])⟩

/-- **The level of a regular value of a map to the circle** is a closed oriented manifold with a
positive collar on which the map is the exponential of the height. -/
theorem exists_levelCollar_of_regular (hf : ContMDiff (𝓡∂ 4) (𝓡 1) ∞ f) {θ₀ : Circle}
    (hθ₀ : ∀ x, f x = θ₀ → mfderiv (𝓡∂ 4) 𝓘(ℝ, ℝ) (fun y => (f y : ℂ).im) x ≠ 0) :
    ∃ (δ : ℝ) (L : BordismB.ClosedOrientedManifold 3)
      (c : ℝ × L.carrier → W.carrier), 0 < δ ∧ δ < 1 ∧
      (∀ p : ℝ × L.carrier, |p.1| < δ →
        IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) ∞ c p ∧
        (Manifold.lineOrientation.prod L.orientation).PreservesAt W.orientation c p ∧
        f (c p) = θ₀ * Circle.exp p.1) ∧
      InjOn c {p | |p.1| < δ} ∧
      ∀ w t, |t| < δ → f w = θ₀ * Circle.exp t → ∃ x, c (t, x) = w := by
  obtain ⟨t₀, ht₀⟩ := Circle.exp_surjective θ₀
  let X : TopologicalSpace.Opens W.carrier :=
    ⟨f ⁻¹' (Manifold.circleExpPartialDiffeomorph ∞ t₀).target,
      (Manifold.circleExpPartialDiffeomorph ∞ t₀).open_target.preimage hf.continuous⟩
  let Φ := Manifold.circleExpPartialDiffeomorph ∞ t₀
  let g : X → ℝ := fun y => Φ.symm (f y) - t₀
  have hexp : ∀ y : X, f y = θ₀ * Circle.exp (g y) := fun y => by
    rw [← ht₀, ← Circle.exp_add, add_sub_cancel]
    exact (Φ.right_inv y.2).symm
  have hg : ∀ w (t : ℝ), |t| ≤ 1 → f w = θ₀ * Circle.exp t → ∃ h : w ∈ X, g ⟨w, h⟩ = t := by
    intro w t ht hw
    have hw' : f w = Circle.exp (t₀ + t) := by rw [hw, Circle.exp_add, ht₀]
    have hpi := Real.pi_gt_three
    rw [abs_le] at ht
    have hsrc : t₀ + t ∈ Φ.source := ⟨by linarith, by linarith⟩
    refine ⟨show f w ∈ Φ.target by rw [hw']; exact Φ.map_source hsrc, ?_⟩
    show Φ.symm (f w) - t₀ = t
    rw [hw', show Φ.symm (Circle.exp (t₀ + t)) = t₀ + t from Φ.left_inv hsrc, add_sub_cancel_left]
  have hgs : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ g := by
    refine ContMDiff.sub ?_ contMDiff_const
    exact Φ.contMDiffOn_invFun.comp_contMDiff (hf.comp contMDiff_subtype_val) fun y => y.2
  have := (𝓡∂ 4).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 4) W.carrier
  have := (𝓡∂ 4).locallyCompactSpace
  have : LocallyCompactSpace W.carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 4) W.carrier
  have : LocallyCompactSpace X := X.isOpen.locallyCompactSpace
  have hint : ∀ x : X, (𝓡∂ 4).IsInteriorPoint x := fun x =>
    ((Manifold.isLocalDiffeomorph_subtype_val (n := ∞) X x).isInteriorPoint_iff (by simp)).2
      BoundarylessManifold.isInteriorPoint
  let F : Fin 1 → X → ℝ := fun _ => g
  have hreg : Manifold.IsRegularZeroSet (𝓡∂ 4) 3 F := by
    refine ⟨fun _ => hgs, fun x _ => hint x, finrank_euclideanSpace_fin, fun x hx w => ?_⟩
    have hne : mfderiv (𝓡∂ 4) 𝓘(ℝ, ℝ) g x ≠ 0 := fun h0 => by
      refine hθ₀ x.1 ?_ ?_
      · rw [hexp x, show g x = 0 from hx 0, Circle.exp_zero, mul_one]
      have : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
      let S : ℝ → ℝ := fun t => ((θ₀ * Circle.exp t : Circle) : ℂ).im
      have hm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ fun t : ℝ => θ₀ * Circle.exp t :=
        contMDiff_const.mul contMDiff_circleExp
      have hS : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ S :=
        Complex.imCLM.contDiff.contMDiff.comp (contMDiff_coe_sphere.comp hm)
      have hh : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ fun y => (f y : ℂ).im :=
        Complex.imCLM.contDiff.contMDiff.comp (contMDiff_coe_sphere.comp hf)
      have he : (fun y => (f y : ℂ).im) ∘ (Subtype.val : X → W.carrier) = S ∘ g :=
        funext fun y => congrArg (fun z : Circle => (z : ℂ).im) (hexp y)
      have hv := Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡∂ 4) (n := ∞) X x
      have h1 := mfderiv_comp x (hh.mdifferentiableAt (x := x.1) (by simp))
        (hv.mdifferentiableAt (by simp))
      rw [he, mfderiv_comp x (hS.mdifferentiableAt (by simp)) (hgs.mdifferentiableAt (by simp)),
        h0, ContinuousLinearMap.comp_zero] at h1
      refine ContinuousLinearMap.ext fun v => ?_
      obtain ⟨u, rfl⟩ := (hv.mfderivToContinuousLinearEquiv (by simp)).surjective v
      exact (DFunLike.congr_fun h1 u).symm
    obtain ⟨v, hv⟩ : ∃ v, mfderiv (𝓡∂ 4) 𝓘(ℝ, ℝ) g x v ≠ 0 := by
      by_contra! h
      exact hne (ContinuousLinearMap.ext h)
    let d : ℝ := mfderiv (𝓡∂ 4) 𝓘(ℝ, ℝ) g x v
    refine ⟨(w 0 / d) • v, fun l => ?_⟩
    rw [Subsingleton.elim l 0]
    refine ((mfderiv (𝓡∂ 4) 𝓘(ℝ, ℝ) g x).map_smul (w 0 / d) v).trans ?_
    exact div_mul_cancel₀ (w 0) (show d ≠ 0 from hv)
  let _ := hreg.chartedSpace
  have := hreg.isManifold
  have hK : IsCompact {x : X | ∀ l, |F l x| ≤ 1} := by
    rw [Subtype.isCompact_iff]
    have : (Subtype.val '' {x : X | ∀ l, |F l x| ≤ 1} : Set W.carrier) =
        f ⁻¹' ((fun t => θ₀ * Circle.exp t) '' Icc (-1) 1) := by
      ext w
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨g y, abs_le.1 (hy 0), (hexp y).symm⟩
      · rintro ⟨t, ht, hw⟩
        obtain ⟨h, hgt⟩ := hg w t (abs_le.2 ht) hw.symm
        exact ⟨⟨w, h⟩, fun _ => (le_of_eq (congrArg abs hgt)).trans (abs_le.2 ht), rfl⟩
    rw [this]
    exact ((isCompact_Icc.image (by fun_prop)).isClosed.preimage hf.continuous).isCompact
  obtain ⟨η, T, hη, hη1, -, -, hTd, hTi, hTim, hTg⟩ :=
    hreg.exists_tube one_pos hK fun x _ => hint x
  have hZc : IsCompact (Manifold.zeroSet F) :=
    hK.of_isClosed_subset hreg.isClosed fun x hx l => by simp [hx l]
  have : CompactSpace (Manifold.zeroSet F) := isCompact_iff_compactSpace.1 hZc
  have : LocallyConnectedSpace (Manifold.zeroSet F) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) (Manifold.zeroSet F)
  let e : ℝ ≃L[ℝ] (Fin 1 → ℝ) := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm
  obtain ⟨w₁, hw₁, -⟩ := Manifold.Orientation.existsUnique_preserves_diffeomorph
    (n := ∞) (by simp) Manifold.lineOrientation e.toDiffeomorph
  obtain ⟨R, hR⟩ :=
    Manifold.Orientation.exists_preservesAt_cube_prod (W.orientation.restrictOpens X) w₁ hη hTd
  let L : BordismB.ClosedOrientedManifold 3 := { carrier := Manifold.zeroSet F, orientation := R }
  let c₀ : ℝ × L.carrier → X := fun p => T (e p.1, p.2)
  let Ψ : (ℝ × L.carrier) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 3)⟯
      ((Fin 1 → ℝ) × L.carrier) := e.toDiffeomorph.prodCongr (Diffeomorph.refl _ _ _)
  have hcube : ∀ p : ℝ × L.carrier, |p.1| < η → ∀ l, |(Ψ p).1 l| < η := fun p hp l => hp
  have hgc : ∀ p : ℝ × L.carrier, |p.1| < η → g (c₀ p) = p.1 := fun p hp =>
    hTg (Ψ p) (hcube p hp) 0
  refine ⟨η, L, fun p => (c₀ p).1, hη, hη1, fun p hp => ?_, ?_, fun w t ht hw => ?_⟩
  · have hd₀ : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) ∞ c₀ p :=
      IsLocalDiffeomorphAt.comp (𝓡∂ 4) X (Ψ.isLocalDiffeomorph p) (hTd _ (hcube p hp))
    have hv := Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡∂ 4) (n := ∞) X (c₀ p)
    have ho₀ : (Manifold.lineOrientation.prod R).PreservesAt (W.orientation.restrictOpens X) c₀ p :=
      Manifold.Orientation.PreservesAt.comp (g := T) (f := Ψ) (hR _ (hcube p hp))
        ((hw₁ p.1).prodMap (Manifold.Orientation.preservesAt_id R p.2)
          ((e.toDiffeomorph.mdifferentiable (by simp)) p.1) mdifferentiableAt_id)
        ((hTd _ (hcube p hp)).mdifferentiableAt (by simp))
        ((Ψ.mdifferentiable (by simp)) p)
    refine ⟨IsLocalDiffeomorphAt.comp _ _ hd₀ hv, Manifold.Orientation.PreservesAt.comp
      (W.orientation.restrictOpens_preserves X (c₀ p)) ho₀ (hv.mdifferentiableAt (by simp))
      (hd₀.mdifferentiableAt (by simp)), ?_⟩
    show f (c₀ p) = _
    rw [hexp, hgc p hp]
  · intro p hp q hq h
    exact Ψ.injective (hTi (hcube p hp) (hcube q hq) (Subtype.ext h))
  · obtain ⟨hX, hgt⟩ := hg w t (ht.le.trans hη1.le) hw
    obtain ⟨q, hq, hqw⟩ := hTim.symm.subset (show (⟨w, hX⟩ : X) ∈ {x | ∀ l, |F l x| < η} from
      fun _ => (le_of_eq (congrArg abs hgt)).trans_lt ht)
    refine ⟨q.2, ?_⟩
    have hq1 : e t = q.1 := funext fun l => by
      rw [← hTg q hq l, hqw]
      exact hgt.symm
    show (T (e t, q.2)).1 = w
    rw [hq1, hqw]

/-- **A map to the circle has a regular level**, a closed oriented manifold with a positive collar
on which the map is the exponential of the height. -/
theorem exists_levelCollar (hf : ContMDiff (𝓡∂ 4) (𝓡 1) ∞ f) :
    ∃ (θ₀ : Circle) (δ : ℝ) (L : BordismB.ClosedOrientedManifold 3)
      (c : ℝ × L.carrier → W.carrier), 0 < δ ∧ δ < 1 ∧
      (∀ p : ℝ × L.carrier, |p.1| < δ →
        IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) ∞ c p ∧
        (Manifold.lineOrientation.prod L.orientation).PreservesAt W.orientation c p ∧
        f (c p) = θ₀ * Circle.exp p.1) ∧
      InjOn c {p | |p.1| < δ} ∧
      ∀ w t, |t| < δ → f w = θ₀ * Circle.exp t → ∃ x, c (t, x) = w :=
  let ⟨θ₀, hθ₀⟩ := exists_regularAngle hf
  ⟨θ₀, exists_levelCollar_of_regular hf hθ₀⟩

/-- A map to a level which is an immersion in its collar is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_of_collar {δ : ℝ} (hδ : 0 < δ) {L : BordismB.ClosedOrientedManifold 3}
    {c : ℝ × L.carrier → W.carrier}
    (hc : ∀ p : ℝ × L.carrier, |p.1| < δ →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) ∞ c p)
    (hinj : InjOn c {p | |p.1| < δ}) {P : EuclideanSpace ℝ (Fin 3) → W.carrier}
    {x : EuclideanSpace ℝ (Fin 3) → L.carrier} {a : EuclideanSpace ℝ (Fin 3)}
    (hP : ∀ᶠ a' in 𝓝 a, ContMDiffAt (𝓡 3) (𝓡∂ 4) ∞ P a' ∧ c (0, x a') = P a')
    (hPd : Injective (mfderiv (𝓡 3) (𝓡∂ 4) P a)) : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ x a := by
  have hδ' : |(0 : ℝ)| < δ := by rwa [abs_zero]
  have hxc : ∀ᶠ a in 𝓝 a, ContMDiffAt (𝓡 3) (𝓡 3) ∞ x a := by
    filter_upwards [eventually_eventually_nhds.2 hP] with a hP
    obtain ⟨hPa, hxa⟩ := hP.self_of_nhds
    have hd := hc (0, x a) hδ'
    have hl : ContMDiffAt (𝓡∂ 4) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ hd.localInverse (P a) :=
      hxa ▸ hd.localInverse_contMDiffAt
    have h1 : ∀ᶠ a' in 𝓝 a, c (hd.localInverse (P a')) = P a' := by
      have h := hd.localInverse_eventuallyEq_right
      rw [hxa] at h
      exact hPa.continuousAt.eventually h
    have h2 : ∀ᶠ a' in 𝓝 a, |(hd.localInverse (P a')).1| < δ := by
      refine (continuous_fst.continuousAt.comp (hl.continuousAt.comp hPa.continuousAt)).eventually
        ((isOpen_lt continuous_abs continuous_const).mem_nhds ?_)
      show |(hd.localInverse (P a)).1| < δ
      rw [← hxa, hd.localInverse_left_inv hd.localInverse_mem_target]
      exact hδ'
    refine (contMDiffAt_snd.comp a (hl.comp a hPa)).congr_of_eventuallyEq ?_
    filter_upwards [h1, h2, hP] with a' ha1 ha2 ha3
    exact (congrArg Prod.snd (hinj ha2 (show |((0 : ℝ), x a').1| < δ from hδ')
      (ha1.trans ha3.2.symm))).symm
  have h1 := mfderiv_comp a (g := fun y => c (0, y)) (((hc (0, x a) hδ').contMDiffAt.comp (x a)
    (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp))
    (hxc.self_of_nhds.mdifferentiableAt (by simp))
  have h2 : (fun y => c (0, y)) ∘ x =ᶠ[𝓝 a] P := hP.mono fun a' h => h.2
  rw [h2.mfderiv_eq] at h1
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 3) (𝓡 3) x a
  have hD : Injective D := fun u v huv => hPd (by
    rw [h1]
    exact congrArg (mfderiv (𝓡 3) (𝓡∂ 4) (fun y => c (0, y)) (x a)) huv)
  exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint hxc
    ⟨hD, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).1 hD⟩

/-- **The connected level through a point** with its collar. -/
theorem exists_connectedCollar {θ₀ : Circle} {δ : ℝ} {L : BordismB.ClosedOrientedManifold 3}
    {c : ℝ × L.carrier → W.carrier}
    (hc : ∀ p : ℝ × L.carrier, |p.1| < δ →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) ∞ c p ∧
      (Manifold.lineOrientation.prod L.orientation).PreservesAt W.orientation c p ∧
      f (c p) = θ₀ * Circle.exp p.1)
    (hinj : InjOn c {p | |p.1| < δ}) (x₀ : L.carrier) :
    ∃ (N : BordismB.ClosedOrientedManifold 3) (b : ℝ × N.carrier → W.carrier)
      (j : N.carrier → L.carrier),
      ConnectedSpace N.carrier ∧ range j = connectedComponent x₀ ∧ IsOpenEmbedding j ∧
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ j ∧ (∀ t y, b (t, y) = c (t, j y)) ∧
      (∀ p : ℝ × N.carrier, |p.1| < δ →
        IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) ∞ b p ∧
        (Manifold.lineOrientation.prod N.orientation).PreservesAt W.orientation b p ∧
        f (b p) = θ₀ * Circle.exp p.1) ∧
      InjOn b {p | |p.1| < δ} := by
  have : LocallyConnectedSpace L.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) L.carrier
  let O : TopologicalSpace.Opens L.carrier := ⟨connectedComponent x₀, isOpen_connectedComponent⟩
  have : CompactSpace O := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : ConnectedSpace O := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  let N : BordismB.ClosedOrientedManifold 3 :=
    { carrier := O, orientation := L.orientation.restrictOpens O }
  have hv : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (Subtype.val : O → L.carrier) :=
    Manifold.isLocalDiffeomorph_subtype_val O
  refine ⟨N, fun p => c (p.1, (p.2 : L.carrier)), (Subtype.val : O → L.carrier),
    this, Subtype.range_coe, O.isOpen.isOpenEmbedding_subtypeVal, hv, fun t y => rfl,
    fun p hp => ?_, fun p hp q hq h => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hc (p.1, (p.2 : L.carrier)) hp
    have hm : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        (Prod.map id (Subtype.val : O → L.carrier)) p :=
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph p.1).prodMap (hv p.2)
    exact ⟨IsLocalDiffeomorphAt.comp _ _ hm h1, Manifold.Orientation.PreservesAt.comp h2
      ((Manifold.lineOrientation.preservesAt_id p.1).prodMap
        (L.orientation.restrictOpens_preserves O p.2) mdifferentiableAt_id
        ((hv p.2).mdifferentiableAt (by simp)))
      (h1.mdifferentiableAt (by simp)) (hm.mdifferentiableAt (by simp)), h3⟩
  · have := hinj (show ((p.1, (p.2 : L.carrier)) : ℝ × L.carrier) ∈ {p | |p.1| < δ} from hp)
      (show ((q.1, (q.2 : L.carrier)) : ℝ × L.carrier) ∈ {p | |p.1| < δ} from hq) h
    exact Prod.ext (Prod.ext_iff.1 this).1 (Subtype.ext (Prod.ext_iff.1 this).2)

end HandleCalculus.Wall

end
