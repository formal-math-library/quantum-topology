/-
The gauge action of the Sobolev loop group on connections, without coordinates.
-/
import Canon.Lemmas.Geometry.Manifold.LoopGroup.IntrinsicGaugeCover
import Canon.Lemmas.Geometry.Manifold.LoopGroup.Properness

/-!
# The gauge action on connections

The loops of class `H^s` act smoothly on the connections, the holonomy intertwines the action with
conjugation by the value at `0`, and the two-form on connections is invariant with contraction by
generating vectors given by the pairing and the pullback of `θ + θ̄`.  The based loops act
properly, with gauges and sections over the holonomy, and the constant loops split the evaluation
at `0`.

## Main definitions

* `LieGroup.SobolevLoop.gaugeMulAction`: the action.

## Main results

* `LieGroup.SobolevLoop.gaugeAction_one`, `LieGroup.SobolevLoop.gaugeAction_mul`: the axioms.
* `LieGroup.loopHolonomy_gaugeAction`: the holonomy is equivariant.
* `LieGroup.SobolevLoop.exists_gaugeCover`: sections and gauges.
* `LieGroup.SobolevLoop.isProperMap_gaugeAction`: properness.
* `LieGroup.pullback_gaugeAction_loopConnectionForm`,
  `LieGroup.loopConnectionForm_generatingVector`: invariance and contraction.
-/

open Filter Function Topology SobolevCircle Set LoopGauge
open scoped ContDiff Manifold Matrix.Norms.L2Operator

noncomputable section

set_option maxSynthPendingDepth 3

namespace LieGroup

open ChartCalculus

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [T2Space G] {s : ℝ} [hs : Fact (1 / 2 < s)]

namespace SobolevLoop

/-- The constant one acts trivially. -/
theorem gaugeAction_one (a : LoopConnection E s) : (1 : SobolevLoop E G s).gaugeAction a = a := by
  obtain ⟨n, ι, 𝔤, e, hι, hinj, hu, h𝔤, -, -, he, hAd⟩ :=
    exists_unitary_lieAlgebra (E := E) (G := G)
  refine (toLieVec e _).injective ?_
  rw [toLieVec_apply, toLieVec_apply, map_gaugeAction hι hinj hu h𝔤 he hAd,
    show (1 : SobolevLoop E G s).comp ι (contMDiff_rep hι) = Vec.const (1 : ℝ) 1 from
      Vec.ext_vals (T := (1 : ℝ)) hs.out fun x => by simp, actLie_one]

/-- The law of an action. -/
theorem gaugeAction_mul (γ δ : SobolevLoop E G s) (a : LoopConnection E s) :
    (γ * δ).gaugeAction a = γ.gaugeAction (δ.gaugeAction a) := by
  obtain ⟨n, ι, 𝔤, e, hι, hinj, hu, h𝔤, -, -, he, hAd⟩ :=
    exists_unitary_lieAlgebra (E := E) (G := G)
  refine (toLieVec e _).injective ?_
  simp only [toLieVec_apply, map_gaugeAction hι hinj hu h𝔤 he hAd]
  rw [show (γ * δ).comp ι (contMDiff_rep hι) = Vec.bilin (mulMap _) hs.out (abs_self_le hs.out)
      (γ.comp ι (contMDiff_rep hι)) (δ.comp ι (contMDiff_rep hι)) from
    Vec.ext_vals (T := (1 : ℝ)) hs.out fun x => by simp,
    actLie_mul hι hinj hu h𝔤 _ fun x => ⟨δ x, (vals_comp hs.out δ ι _ x).symm⟩]

/-- The gauge action as an action of the loop group. -/
@[instance_reducible]
def gaugeMulAction : MulAction (SobolevLoop E G s) (LoopConnection E s) where
  smul := gaugeAction
  one_smul := gaugeAction_one
  mul_smul := gaugeAction_mul

/-- The gauge action depends smoothly on the loop and the connection. -/
theorem contMDiff_uncurry_gaugeAction :
    ContMDiff (𝓘(ℝ, LoopAlgebra E s).prod 𝓘(ℝ, LoopConnection E s)) 𝓘(ℝ, LoopConnection E s) ∞
      fun p : SobolevLoop E G s × LoopConnection E s => p.1.gaugeAction p.2 := by
  obtain ⟨n, ι, 𝔤, e, hι, hinj, hu, h𝔤, -, -, he, hAd⟩ :=
    exists_unitary_lieAlgebra (E := E) (G := G)
  exact contMDiff_gaugeAction hι hinj hu h𝔤 he hAd

/-- **Sections and gauges** of the holonomy. -/
theorem exists_gaugeCover [ConnectedSpace G] :
    letI := gaugeMulAction (E := E) (G := G) (s := s)
    ∃ (U : LoopConnection E s → Set G) (σ : LoopConnection E s → G → LoopConnection E s)
      (g : LoopConnection E s → LoopConnection E s → SobolevLoop E G s),
      Manifold.IsGaugeCover 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, E) (basedSubgroup E G s)
        (fun a => loopHolonomy a 1) U σ g := by
  obtain ⟨n, ι, 𝔤, e, hι, hinj, hu, h𝔤, -, -, he, hAd⟩ :=
    exists_unitary_lieAlgebra (E := E) (G := G)
  let := gaugeMulAction (E := E) (G := G) (s := s)
  exact exists_isGaugeCover_loopConnection hι hinj hu h𝔤 he hAd fun _ _ => rfl

/-- The constant loops: a smooth section of the evaluation at `0`. -/
theorem exists_constLoop :
    ∃ c : G →* SobolevLoop E G s, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, LoopAlgebra E s) ∞ c ∧
      ∀ k x, c k x = k := by
  obtain ⟨d⟩ := nonempty_ambientCoordinates 𝓘(ℝ, E) G
  obtain ⟨Θ, -, hΘs, hΘv⟩ := exists_loopTransfer (s := s) d
  have hv : ∀ k x, (Θ.symm (d.constLoop (1 : ℝ) hs.out k)) x = k := fun k x => by
    rw [← hΘv, Θ.apply_symm_apply, d.toLoop_constLoop]
  exact ⟨
    { toFun := fun k => Θ.symm (d.constLoop (1 : ℝ) hs.out k)
      map_one' := SobolevLoop.ext fun x => by rw [hv, one_apply]
      map_mul' := fun k l => SobolevLoop.ext fun x => by rw [mul_apply, hv, hv, hv] },
    hΘs.comp (d.contMDiff_constLoop (1 : ℝ) hs.out), hv⟩

/-- The velocity is an isomorphism of the tangent space at one with the loop algebra. -/
theorem bijective_velocity :
    Bijective (velocity (E := E) (G := G) (s := s)) := by
  obtain ⟨n, ι, 𝔤, e, hι, hinj, hu, h𝔤, -, -, he, hAd⟩ :=
    exists_unitary_lieAlgebra (E := E) (G := G)
  obtain ⟨D, hD, -⟩ := exists_velocityEquiv (s := s) hι hinj hu h𝔤 he hAd
  rw [show ⇑(velocity (E := E) (G := G) (s := s)) = ⇑D from funext fun X => (hD X).symm]
  exact D.bijective

/-- **Based curves.** -/
theorem exists_basedCurve (X : TangentSpace 𝓘(ℝ, LoopAlgebra E s) (1 : SobolevLoop E G s))
    (hX : mfderiv 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, E)
      (evalHom (E := E) (G := G) (0 : AddCircle (1 : ℝ))) 1 X = 0) :
    ∃ γ : ℝ → SobolevLoop E G s, MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, LoopAlgebra E s) γ 0 ∧ γ 0 = 1 ∧
      (∀ᶠ t in 𝓝 0, γ t ∈ basedSubgroup E G s) ∧
      mfderiv 𝓘(ℝ) 𝓘(ℝ, LoopAlgebra E s) γ 0 (1 : ℝ) = X := by
  obtain ⟨n, ι, 𝔤, e, hι, hinj, -, h𝔤, -, -, -, -⟩ :=
    exists_unitary_lieAlgebra (E := E) (G := G)
  exact exists_basedCurve_sobolevLoop hι hinj h𝔤 X hX

/-- The based loops as the based unitary loops of a representation. -/
theorem exists_homeomorph_basedLoops {n : ℕ} {ι : G →* Matrix (Fin n) (Fin n) ℂ}
    (hι : Continuous ι) (hinj : Injective ι) :
    ∃ θ : basedSubgroup E G s ≃ₜ basedLoops (1 : ℝ) ι hs.out,
      ∀ γ, (θ γ : Vec (Matrix (Fin n) (Fin n) ℂ) s) =
        (γ : SobolevLoop E G s).comp ι (contMDiff_rep hι) := by
  obtain ⟨d⟩ := nonempty_ambientCoordinates 𝓘(ℝ, E) G
  obtain ⟨Θ, hΘ, hΘs, hΘv⟩ := exists_loopTransfer (s := s) d
  let Φ : d.sobolevLoops (1 : ℝ) hs.out → Vec (Matrix (Fin n) (Fin n) ℂ) s := fun u =>
    (Θ.symm u).comp ι (contMDiff_rep hι)
  have hΦ : ∀ u x, Vec.vals hs.out (Φ u) x = ι (d.toLoop (1 : ℝ) hs.out u x) := fun u x => by
    rw [vals_comp, ← hΘv, Θ.apply_symm_apply]
  obtain ⟨-, -, Ψ, hΨ, hl, hsurj⟩ := exists_loopLift d hι hinj hΦ
  have hmem : ∀ w : basedLoops (1 : ℝ) ι hs.out, Ψ w.1 ∈ d.sobolevLoops (1 : ℝ) hs.out :=
    fun w => by
      obtain ⟨u, hu⟩ := hsurj w.1 w.2.1
      rw [← hu, hl]
      exact u.2
  let back : basedLoops (1 : ℝ) ι hs.out → SobolevLoop E G s := fun w =>
    Θ.symm ⟨Ψ w.1, hmem w⟩
  have hback : ∀ w, (back w).comp ι (contMDiff_rep hι) = w.1 := fun w => by
    obtain ⟨u, hu⟩ := hsurj w.1 w.2.1
    refine Eq.trans (congrArg Φ (Subtype.ext ?_)) hu
    show Ψ w.1 = u.1
    rw [← hl u, hu]
  have hback0 : ∀ w, back w ∈ basedSubgroup E G s := fun w => hinj (by
    rw [map_one, evalHom_apply, ← vals_comp hs.out (back w) ι (contMDiff_rep hι), hback]
    exact w.2.2)
  have hto : ∀ γ : basedSubgroup E G s,
      (γ : SobolevLoop E G s).comp ι (contMDiff_rep hι) ∈ basedLoops (1 : ℝ) ι hs.out := fun γ =>
    ⟨fun x => ⟨_, (vals_comp hs.out _ ι _ x).symm⟩, by
      rw [vals_comp, show (γ : SobolevLoop E G s) (0 : AddCircle (1 : ℝ)) = 1 from γ.2, map_one]⟩
  have hc : ∀ γ : basedSubgroup E G s, back ⟨_, hto γ⟩ = γ := fun γ => SobolevLoop.ext fun x =>
    hinj (by
      rw [← vals_comp hs.out (back _) ι (contMDiff_rep hι), hback, vals_comp])
  exact ⟨
    { toFun := fun γ => ⟨_, hto γ⟩
      invFun := fun w => ⟨back w, hback0 w⟩
      left_inv := fun γ => Subtype.ext (hc γ)
      right_inv := fun w => Subtype.ext (hback w)
      continuous_toFun := ((contMDiff_comp (contMDiff_rep hι)).continuous.comp
        continuous_subtype_val).subtype_mk _
      continuous_invFun := (hΘs.continuous.comp
        ((hΨ.continuous.comp continuous_subtype_val).subtype_mk _)).subtype_mk _ },
    fun γ => rfl⟩

omit [FiniteDimensional ℝ E] in
/-- Properness is transported along homeomorphisms. -/
theorem isProperMap_of_conj {X X' Y Y' : Type*} [TopologicalSpace X] [TopologicalSpace X']
    [TopologicalSpace Y] [TopologicalSpace Y'] (θ : X ≃ₜ X') (K : Y ≃ₜ Y') {F : X' → Y' → Y'}
    (hF : IsProperMap fun q : X' × Y' => (F q.1 q.2, q.2)) {f : X → Y → Y}
    (hf : ∀ x y, K (f x y) = F (θ x) (K y)) : IsProperMap fun p : X × Y => (f p.1 p.2, p.2) := by
  have h := ((K.symm.prodCongr K.symm).isProperMap.comp hF).comp (θ.prodCongr K).isProperMap
  convert h using 1
  funext p
  refine Prod.ext (K.injective ?_) (K.symm_apply_apply p.2).symm
  exact (hf p.1 p.2).trans (K.apply_symm_apply _).symm

/-- **Properness** of the action of the based loops. -/
theorem isProperMap_gaugeAction :
    IsProperMap fun p : basedSubgroup E G s × LoopConnection E s =>
      ((p.1 : SobolevLoop E G s).gaugeAction p.2, p.2) := by
  obtain ⟨n, ι, 𝔤, e, hι, hinj, hu, h𝔤, -, -, he, hAd⟩ :=
    exists_unitary_lieAlgebra (E := E) (G := G)
  obtain ⟨θ, hθ⟩ := exists_homeomorph_basedLoops (E := E) (s := s) hι hinj
  refine isProperMap_of_conj θ (toLieVec e (s - 1)).toHomeomorph
    (F := fun w b => actLie (1 : ℝ) hs.out w.1 b)
    (isProperMap_actLie (T := (1 : ℝ)) hι hinj hu h𝔤 hs.out)
    (f := fun γ a => (γ : SobolevLoop E G s).gaugeAction a) fun γ a => ?_
  simp only [ContinuousLinearEquiv.coe_toHomeomorph, toLieVec_apply]
  rw [map_gaugeAction hι hinj hu h𝔤 he hAd, ← hθ]

end SobolevLoop

open SobolevLoop

/-- **Equivariance** of the holonomy. -/
theorem loopHolonomy_gaugeAction (γ : SobolevLoop E G s) (a : LoopConnection E s) :
    loopHolonomy (γ.gaugeAction a) 1 =
      γ (0 : AddCircle (1 : ℝ)) * loopHolonomy a 1 * (γ (0 : AddCircle (1 : ℝ)))⁻¹ := by
  obtain ⟨n, ι, 𝔤, e, hι, hinj, hu, h𝔤, -, -, he, hAd⟩ :=
    exists_unitary_lieAlgebra (E := E) (G := G)
  refine hinj ?_
  rw [map_mul, map_mul, rep_loopHolonomy hι hinj hu h𝔤 he, rep_loopHolonomy hι hinj hu h𝔤 he,
    map_gaugeAction hι hinj hu h𝔤 he hAd,
    transport_actLie_period hι hinj hu h𝔤 (fun x => ⟨γ x, (vals_comp hs.out γ ι _ x).symm⟩),
    vals_comp, ← star_apply_eq_inv hu]

variable (m : OrthogonalStructure 𝓘(ℝ, E) G)

/-- **Invariance** of the two-form. -/
theorem pullback_gaugeAction_loopConnectionForm (γ : SobolevLoop E G s) :
    Manifold.pullback 𝓘(ℝ, LoopConnection E s) 𝓘(ℝ, LoopConnection E s) γ.gaugeAction
      (loopConnectionForm (s := s) m) = loopConnectionForm m := by
  obtain ⟨n, ι, 𝔤, e, B, hι, hinj, hu, h𝔤, he, hAd, hBs, hBinf, hBinv, -, -, hϖ⟩ :=
    exists_loopRepresentation (s := s) m
  let K : LoopConnection E s →L[ℝ] Vec 𝔤 (s - 1) := Vec.map (e : E →L[ℝ] 𝔤)
  set w := γ.comp ι (contMDiff_rep hι)
  have hKd : MDifferentiable 𝓘(ℝ, LoopConnection E s) 𝓘(ℝ, Vec 𝔤 (s - 1)) K :=
    (K.contMDiff (n := ∞)).mdifferentiable (by simp)
  have hgd : MDifferentiable 𝓘(ℝ, LoopConnection E s) 𝓘(ℝ, LoopConnection E s) γ.gaugeAction :=
    (contMDiff_uncurry_gaugeAction.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable
      (by simp)
  have hwd : MDifferentiable 𝓘(ℝ, Vec 𝔤 (s - 1)) 𝓘(ℝ, Vec 𝔤 (s - 1))
      (actLie (1 : ℝ) hs.out w) :=
    (((contDiff_actLie (T := (1 : ℝ)) hs.out).comp
      (contDiff_const.prodMk contDiff_id)).contMDiff (n := ∞)).mdifferentiable (by simp)
  have hKg : K ∘ γ.gaugeAction = actLie (1 : ℝ) hs.out w ∘ K :=
    funext fun a => map_gaugeAction hι hinj hu h𝔤 he hAd γ a
  rw [hϖ]
  refine ((Manifold.pullback_comp_form hKd hgd _).symm.trans ?_)
  rw [hKg]
  refine (Manifold.pullback_comp_form hwd hKd _).trans ?_
  exact congrArg (Manifold.pullback 𝓘(ℝ, LoopConnection E s) 𝓘(ℝ, Vec 𝔤 (s - 1)) K)
    (pullback_actLie_toTwoForm_connForm hι hinj hu h𝔤 hBs hBinf hBinv
      fun x => ⟨γ x, (vals_comp hs.out γ ι _ x).symm⟩)

/-- **Contraction** of the two-form with a generating vector. -/
theorem loopConnectionForm_generatingVector (a v : LoopConnection E s)
    (ξ : TangentSpace 𝓘(ℝ, LoopAlgebra E s) (1 : SobolevLoop E G s)) :
    loopConnectionForm m a ![mfderiv 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, LoopConnection E s)
        (fun u : SobolevLoop E G s => u.gaugeAction a) 1 ξ, v] =
      -loopPairing m v (velocity ξ) + 1 / 2 * m.form
        (show E from Manifold.pullback 𝓘(ℝ, LoopConnection E s) 𝓘(ℝ, E)
          (fun b : LoopConnection E s => (loopHolonomy b 1 : G))
          (leftMaurerCartan 𝓘(ℝ, E) + rightMaurerCartan 𝓘(ℝ, E)) a ![v])
        (mfderiv 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, E) (evalHom (0 : AddCircle (1 : ℝ))) 1 ξ) := by
  obtain ⟨n, ι, 𝔤, e, B, hι, hinj, hu, h𝔤, he, hAd, hBs, hBinf, hBinv, hB, hhol, hϖ⟩ :=
    exists_loopRepresentation (s := s) m
  have : FiniteDimensional ℝ 𝔤 := inferInstance
  let K := toLieVec e (s - 1)
  let Hol : Vec 𝔤 (s - 1) → G := fun b => loopHolonomy (K.symm b) 1
  have hHol : ∀ b, ι (Hol b) = transportPath hs.out b 1 := fun b => by
    show ι (loopHolonomy (K.symm b) 1) = _
    rw [hhol, ← toLieVec_apply, K.apply_symm_apply]
    rfl
  obtain ⟨D, hD, hgen⟩ := exists_velocityEquiv (s := s) hι hinj hu h𝔤 he hAd
  have hη : (Vec.vals hs.out (velocity ξ) (0 : AddCircle (1 : ℝ)) : E) =
      mfderiv 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, E) (evalHom (0 : AddCircle (1 : ℝ))) 1 ξ :=
    existsUnique_velocity.choose_spec.1 ξ 0
  have h := connForm_gaugeDirection_pullback hι hinj hu h𝔤 hHol hBs hBinf hBinv
    (fun X Y => by rw [← he, ← he, hB]) (K a) (K v) (toLieVec e s (velocity ξ))
    (η := Vec.vals hs.out (velocity ξ) (0 : AddCircle (1 : ℝ))) (by
      rw [← he]
      simp [evalZero])
  rw [loopPairing_eq_connPairing m hB, hϖ]
  refine (pullback_continuousLinearMap_apply _ _ _ _ _).trans ?_
  rw [ContinuousLinearMap.toTwoForm_apply
    (connForm_swap hι hinj hu h𝔤 hBs hBinf hBinv hs.out _)]
  have hd : Vec.map (e : E →L[ℝ] 𝔤) (mfderiv 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, LoopConnection E s)
      (fun u : SobolevLoop E G s => u.gaugeAction a) 1 ξ : LoopConnection E s) =
      gaugeDirection hs.out (K a) (toLieVec e s (velocity ξ)) :=
    (hgen a ξ).trans (congrArg (gaugeDirection hs.out (K a))
      (congrArg (Vec.map (e : E →L[ℝ] 𝔤)) (hD ξ)))
  refine (congrArg (fun x : Vec 𝔤 (s - 1) => connForm B hs.out (K a) x (K v)) hd).trans ?_
  refine h.trans (congrArg₂ (fun x y => -connPairing B hs.out (K v) (toLieVec e s (velocity ξ)) +
    1 / 2 * m.form x y) ?_ hη)
  have hcomp : (fun b : LoopConnection E s => (loopHolonomy b 1 : G)) = Hol ∘ K :=
    funext fun b => congrArg (fun b => (loopHolonomy b 1 : G)) (K.symm_apply_apply b).symm
  have hKd : MDifferentiable 𝓘(ℝ, LoopConnection E s) 𝓘(ℝ, Vec 𝔤 (s - 1)) K :=
    (K.toContinuousLinearMap.contMDiff (n := ∞)).mdifferentiable (by simp)
  rw [hcomp]
  refine Eq.trans ?_ (Manifold.pullback_apply (V := E) _ _ _ _).symm
  refine (Manifold.pullback_apply (V := E) _ _ _ _).trans (congrArg _ (funext fun i => ?_))
  refine Eq.trans ?_ (mfderiv_comp_apply a
    ((contMDiff_holonomy hι hinj hu h𝔤 hHol).mdifferentiable (by simp) (K a)) (hKd a) _).symm
  rw [mfderiv_eq_fderiv (f := K), K.fderiv, Subsingleton.elim i 0]
  rfl

end LieGroup
