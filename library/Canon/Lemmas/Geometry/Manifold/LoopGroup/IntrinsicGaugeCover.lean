/-
The gauge cover of the holonomy for the intrinsic loop group.
-/
import Canon.Lemmas.Geometry.Manifold.LoopGroup.GaugeCover
import Canon.Lemmas.Geometry.Manifold.LoopGroup.IntrinsicBridge
import Canon.Lemmas.Geometry.Manifold.LoopGroup.IntrinsicForm

/-!
# The intrinsic gauge cover

The based loops act on the connections with the fibres of the holonomy as orbits, with smooth
sections and gauges; the velocity is an isomorphism of the tangent space at one with the loop
algebra, the generating vectors are the gauge directions of the velocities, and the vectors whose
velocity vanishes at zero are velocities of curves of based loops.

## Main results

* `LoopGauge.exists_loopTransfer`: the loops in coordinates.
* `LoopGauge.exists_isGaugeCover_loopConnection`: the gauge cover.
* `LoopGauge.exists_velocityEquiv`: the velocity and the generating vectors.
* `LoopGauge.exists_basedCurve_sobolevLoop`: curves of based loops.
-/

open Filter Function Topology SobolevCircle Set LieGroup LieGroup.ChartCalculus
open scoped ContDiff Manifold Matrix.Norms.L2Operator

noncomputable section

set_option maxSynthPendingDepth 3

namespace LoopGauge

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [T2Space G] {s : ℝ} [hs : Fact (1 / 2 < s)]

/-- The loops in coordinates. -/
theorem exists_loopTransfer (c : LieGroup.AmbientCoordinates 𝓘(ℝ, E) G) :
    ∃ Θ : SobolevLoop E G s ≃* c.sobolevLoops (1 : ℝ) hs.out,
      ContMDiff 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, LoopAlgebra E s) ∞ Θ ∧
      ContMDiff 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, LoopAlgebra E s) ∞ Θ.symm ∧
        ∀ γ x, c.toLoop (1 : ℝ) hs.out (Θ γ) x = γ x := by
  let θ := SobolevLoop.coordinatesEquiv (s := s) c
  have hv := SobolevLoop.toLoop_coordinatesEquiv (s := s) c
  let Θ : SobolevLoop E G s ≃* c.sobolevLoops (1 : ℝ) hs.out :=
    { θ with
      map_mul' := fun γ δ => c.ext_toLoop (1 : ℝ) hs.out fun x => by
        show c.toLoop (1 : ℝ) hs.out (θ (γ * δ)) x =
          c.toLoop (1 : ℝ) hs.out (c.mulLoop (1 : ℝ) hs.out (θ γ) (θ δ)) x
        rw [c.toLoop_mulLoop, hv, hv, hv, SobolevLoop.mul_apply] }
  refine ⟨Θ, Manifold.contMDiff_slice_of_comp_val (c.sliceData (1 : ℝ) hs.out) ?_,
    SobolevLoop.contMDiff_iff_forall_comp.2 fun k f hf => ?_, hv⟩
  · have hlin : ContDiff ℝ ∞ fun w : Vec (Fin c.n → ℝ) s => fun j : Fin c.n =>
        ∑ i, (Module.finBasis ℝ (Fin c.n → ℝ) i) j • w i :=
      contDiff_pi.2 fun j => ContDiff.sum fun i _ =>
        (contDiff_apply ℝ (Space s) i).const_smul ((Module.finBasis ℝ (Fin c.n → ℝ) i) j)
    refine (hlin.contMDiff.comp (SobolevLoop.contMDiff_comp c.contMDiff_e)).congr fun γ => ?_
    refine Space.tupleFun_injective (T := (1 : ℝ)) hs.out
      (ContinuousMap.ext fun x => funext fun j => ?_)
    have hcoord : ∀ i, Space.toFun hs.out (γ.comp c.e c.contMDiff_e i) x =
        Vec.coordEquiv (Fin c.n → ℝ) (c.e (γ x)) i := fun i => by
      rw [← Vec.coord_vals, SobolevLoop.vals_comp]
    rw [← c.e_toLoop, show c.toLoop (1 : ℝ) hs.out (Θ γ) x = γ x from hv γ x, comp_apply,
      ← congrFun (Vec.sum_coord_smul (c.e (γ x))) j]
    simp [Space.tupleFun, hcoord, map_sum, mul_comm]
  · obtain ⟨P, hP, hPf⟩ := SobolevLoop.exists_contDiff_comp_eq (s := s) c hf
    exact (hP.contMDiff.comp (Manifold.contMDiff_slice_val (c.sliceData (1 : ℝ) hs.out))).congr
      fun u => by
        rw [comp_apply, ← hPf (Θ.symm u)]
        exact congrArg (fun v : c.sobolevLoops (1 : ℝ) hs.out => P v.1) (Θ.apply_symm_apply u)

variable {n : ℕ} {ι : G →* Matrix (Fin n) (Fin n) ℂ}
  {𝔤 : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ)} {e : E ≃L[ℝ] 𝔤}
  (hι : Continuous ι) (hinj : Injective ι)
  (hu : ∀ g, ι g ∈ unitary (Matrix (Fin n) (Fin n) ℂ))
  (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι))
  (he : ∀ v, (e v : Matrix (Fin n) (Fin n) ℂ) = repDeriv (E := E) ι v)
  (hAd : ∀ g v, (e (chartAd 𝓘(ℝ, E) g v) : Matrix (Fin n) (Fin n) ℂ) = ι g * e v * star (ι g))

include hι hinj hu h𝔤 he hAd

/-- **The gauge cover.** -/
theorem exists_isGaugeCover_loopConnection [ConnectedSpace G]
    [MulAction (SobolevLoop E G s) (LoopConnection E s)]
    (hsmul : ∀ (γ : SobolevLoop E G s) (a : LoopConnection E s), γ • a = γ.gaugeAction a) :
    ∃ (U : LoopConnection E s → Set G) (σ : LoopConnection E s → G → LoopConnection E s)
      (g : LoopConnection E s → LoopConnection E s → SobolevLoop E G s),
      Manifold.IsGaugeCover 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, E) (SobolevLoop.basedSubgroup E G s)
        (fun a => loopHolonomy a 1) U σ g := by
  obtain ⟨c⟩ := nonempty_ambientCoordinates 𝓘(ℝ, E) G
  obtain ⟨Θ, hΘ, hΘs, hΘv⟩ := exists_loopTransfer (s := s) c
  set M := Matrix (Fin n) (Fin n) ℂ
  let K := toLieVec e (s - 1)
  let Φ : c.sobolevLoops (1 : ℝ) hs.out → Vec M s := fun u =>
    (Θ.symm u).comp ι (contMDiff_rep hι)
  have hΦ : ∀ u x, Vec.vals hs.out (Φ u) x = ι (c.toLoop (1 : ℝ) hs.out u x) := fun u x => by
    rw [SobolevLoop.vals_comp, ← hΘv, Θ.apply_symm_apply]
  have hact : ∀ u b, K ((Θ.symm u) • K.symm b) = actLie (1 : ℝ) hs.out (Φ u) b := fun u b => by
    rw [hsmul, toLieVec_apply, map_gaugeAction hι hinj hu h𝔤 he hAd, ← toLieVec_apply,
      K.apply_symm_apply]
  let : MulAction (c.sobolevLoops (1 : ℝ) hs.out) (Vec 𝔤 (s - 1)) :=
    { smul := fun u b => K ((Θ.symm u) • K.symm b)
      one_smul := fun b => by
        show K ((Θ.symm 1) • K.symm b) = b
        rw [map_one, one_smul, K.apply_symm_apply]
      mul_smul := fun u v b => by
        show K ((Θ.symm (u * v)) • K.symm b) =
          K ((Θ.symm u) • K.symm (K ((Θ.symm v) • K.symm b)))
        rw [map_mul, mul_smul, K.symm_apply_apply] }
  have hHol : ∀ b, ι ((fun b => (loopHolonomy (K.symm b) 1 : G)) b) =
      transportPath hs.out b 1 := fun b => by
    show ι (loopHolonomy (K.symm b) 1) = _
    rw [rep_loopHolonomy hι hinj hu h𝔤 he, ← toLieVec_apply, K.apply_symm_apply]
    rfl
  obtain ⟨U, σ, g, hc⟩ := exists_isGaugeCover c hι hinj hu h𝔤 hΦ hHol hact
  have hmem : ∀ γ : SobolevLoop E G s, γ ∈ SobolevLoop.basedSubgroup E G s ↔
      Θ γ ∈ (c.evalHom (1 : ℝ) hs.out 0).ker := fun γ => by
    show γ 0 = 1 ↔ c.toLoop (1 : ℝ) hs.out (Θ γ) 0 = 1
    rw [hΘv]
  have hsm : ∀ (u : c.sobolevLoops (1 : ℝ) hs.out) b, u • b = K ((Θ.symm u) • K.symm b) :=
    fun u b => rfl
  refine ⟨fun i => U (K i), fun i k => K.symm (σ (K i) k), fun i a => Θ.symm (g (K i) (K a)),
    { isOpen := fun i => hc.isOpen _
      exists_mem := fun k => ?_
      contMDiff_hol := contMDiff_loopHolonomy
      hol_smul := fun γ hγ a => ?_
      eq_one_of_smul := fun γ hγ a ha => ?_
      contMDiffOn_section := fun i =>
        K.symm.toContinuousLinearMap.contMDiff.comp_contMDiffOn (hc.contMDiffOn_section _)
      hol_section := fun i k hk => hc.hol_section _ k hk
      contMDiffOn_gauge := fun i => ?_
      gauge_mem := fun i a ha => ?_
      gauge_smul := fun i a ha => ?_ }⟩
  · obtain ⟨i, hi⟩ := hc.exists_mem k
    exact ⟨K.symm i, by rwa [K.apply_symm_apply]⟩
  · have h := hc.hol_smul (Θ γ) ((hmem γ).1 hγ) (K a)
    simpa [hsm] using h
  · refine Θ.injective ((hc.eq_one_of_smul (Θ γ) ((hmem γ).1 hγ) (K a) ?_).trans (map_one Θ).symm)
    simp [hsm, ha]
  · refine hΘs.comp_contMDiffOn ((hc.contMDiffOn_gauge (K i)).comp
      K.toContinuousLinearMap.contMDiff.contMDiffOn fun a ha => ?_)
    simpa using ha
  · exact (hmem _).2 (by
      rw [Θ.apply_symm_apply]
      exact hc.gauge_mem _ _ (by simpa using ha))
  · have h := hc.gauge_smul (K i) (K a) (by simpa using ha)
    refine K.injective ?_
    simpa [hsm] using h

/-- **The velocity** is an isomorphism, and it carries the generating vectors to the gauge
directions. -/
theorem exists_velocityEquiv :
    ∃ D : LoopAlgebra E s ≃L[ℝ] LoopAlgebra E s,
      (∀ X, D X = (SobolevLoop.velocity (G := G) X : LoopAlgebra E s)) ∧
      ∀ (a : LoopConnection E s) (X : LoopAlgebra E s), Vec.map (e : E →L[ℝ] 𝔤)
        (mfderiv 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, LoopConnection E s)
            (fun γ : SobolevLoop E G s => γ.gaugeAction a) 1 X
          : LoopConnection E s) =
        gaugeDirection hs.out (Vec.map (e : E →L[ℝ] 𝔤) a) (Vec.map (e : E →L[ℝ] 𝔤) (D X)) := by
  obtain ⟨c⟩ := nonempty_ambientCoordinates 𝓘(ℝ, E) G
  obtain ⟨Θ, hΘ, hΘs, hΘv⟩ := exists_loopTransfer (s := s) c
  set M := Matrix (Fin n) (Fin n) ℂ
  let Φ : c.sobolevLoops (1 : ℝ) hs.out → Vec M s := fun u =>
    (Θ.symm u).comp ι (contMDiff_rep hι)
  have hΦ : ∀ u x, Vec.vals hs.out (Φ u) x = ι (c.toLoop (1 : ℝ) hs.out u x) := fun u x => by
    rw [SobolevLoop.vals_comp, ← hΘv, Θ.apply_symm_apply]
  obtain ⟨D', hD, -, hgen⟩ := exists_loopDifferential c hι hinj h𝔤 hΦ he
  let θ : SobolevLoop E G s ≃ₘ⟮𝓘(ℝ, LoopAlgebra E s), 𝓘(ℝ, LoopAlgebra E s)⟯
      c.sobolevLoops (1 : ℝ) hs.out :=
    ⟨Θ.toEquiv, hΘ, hΘs⟩
  let T : LoopAlgebra E s ≃L[ℝ] LoopAlgebra E s := θ.mfderivToContinuousLinearEquiv (by simp) 1
  have hT : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {P : Type} [TopologicalSpace P]
      [ChartedSpace F P] (f : c.sobolevLoops (1 : ℝ) hs.out → P),
      ContMDiff 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, F) ∞ f → ∀ X,
          (mfderiv 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, F) (f ∘ Θ) 1 X : F) =
        mfderiv 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, F) f 1 (T X) := fun f hf X =>
    mfderiv_comp_apply_of_eq 1 (hf.mdifferentiableAt (by simp)) (hΘ.mdifferentiableAt (by simp))
      (map_one Θ) X
  let D : LoopAlgebra E s ≃L[ℝ] LoopAlgebra E s := (T.trans D').trans (toLieVec e s).symm
  have hDv : ∀ X, D X = (SobolevLoop.velocity (G := G) X : LoopAlgebra E s) := fun X => by
    refine (toLieVec e s).injective (Eq.trans ((toLieVec e s).apply_symm_apply _) ?_)
    refine Vec.ext_vals (T := (1 : ℝ)) hs.out fun x => Subtype.ext ?_
    have h1 : (Vec.vals hs.out (D' (T X)) x : M) =
        repDeriv (E := E) ι (mfderiv 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, E) (c.evalHom (1 : ℝ) hs.out x) 1
            (T X)) := by
      refine Eq.trans ?_ (vals_mfderiv_apply c hι hinj hΦ x (T X))
      exact (by simp : (Vec.vals hs.out (D' (T X)) x : M) =
        Vec.vals hs.out (Vec.map 𝔤.subtypeL (D' (T X))) x).trans
          (congrArg (fun w : Vec M s => Vec.vals hs.out w x) (hD (T X)))
    have h2 := hT _ (c.contMDiff_evalHom (1 : ℝ) hs.out x) X
    rw [show c.evalHom (1 : ℝ) hs.out x ∘ Θ = SobolevLoop.evalHom (E := E) (G := G) x from
      funext fun γ => hΘv γ x] at h2
    have h3 : (e (Vec.vals hs.out (SobolevLoop.velocity (G := G) X) x) : M) =
        repDeriv (E := E) ι (mfderiv 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, E)
            (SobolevLoop.evalHom (E := E) (G := G) x) 1 X) :=
      (congrArg (fun v : E => (e v : M))
        (SobolevLoop.existsUnique_velocity.choose_spec.1 X x)).trans (he _)
    refine (h1.trans ((congrArg (repDeriv (E := E) ι) h2.symm).trans h3.symm)).trans ?_
    rw [toLieVec_apply, Vec.vals_map]
    rfl
  refine ⟨D, hDv, fun a X => ?_⟩
  let K := toLieVec e (s - 1)
  have hfun : (fun γ : SobolevLoop E G s => γ.gaugeAction a) =
      (K.symm ∘ fun u => actLie (1 : ℝ) hs.out (Φ u) (K a)) ∘ Θ := funext fun γ => K.injective (by
    rw [comp_apply, comp_apply, K.apply_symm_apply, toLieVec_apply,
      map_gaugeAction hι hinj hu h𝔤 he hAd]
    simp [Φ, K])
  obtain ⟨hΦs, -, -⟩ := exists_loopLift c hι hinj hΦ
  have hA : ContMDiff 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, Vec 𝔤 (s - 1)) ∞
      fun u => actLie (1 : ℝ) hs.out (Φ u) (K a) :=
    (((contDiff_actLie (T := (1 : ℝ)) hs.out).comp
      (contDiff_id.prodMk contDiff_const)).contMDiff.comp hΦs).congr fun u => rfl
  have hsm : ContMDiff 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, LoopConnection E s) ∞
      (K.symm ∘ fun u => actLie (1 : ℝ) hs.out (Φ u) (K a)) :=
    K.symm.toContinuousLinearMap.contMDiff.comp hA
  refine (congrArg (fun f : SobolevLoop E G s → LoopConnection E s =>
    Vec.map (e : E →L[ℝ] 𝔤) (mfderiv 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, LoopConnection E s) f 1 X :
        LoopConnection E s))
      hfun).trans ?_
  refine (congrArg (Vec.map (e : E →L[ℝ] 𝔤)) ((hT _ hsm X).trans
    ((mfderiv_comp_apply 1
      (K.symm.toContinuousLinearMap.contMDiff.mdifferentiableAt (n := ∞) (by simp))
      (hA.mdifferentiableAt (by simp)) (T X)).trans
        (DFunLike.congr_fun K.symm.toContinuousLinearMap.hasMFDerivAt.mfderiv _)))).trans ?_
  exact (K.apply_symm_apply _).trans ((hgen (K a) (T X)).trans
    (congrArg (gaugeDirection hs.out (K a)) ((toLieVec e s).apply_symm_apply _).symm))

omit hu he hAd in
/-- **Based curves.** -/
theorem exists_basedCurve_sobolevLoop (X : TangentSpace 𝓘(ℝ, LoopAlgebra E s)
    (1 : SobolevLoop E G s))
    (hX : mfderiv 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, E) (SobolevLoop.evalHom (E := E) (G := G)
        (0 : AddCircle (1 : ℝ))) 1 X =
      0) :
    ∃ γ : ℝ → SobolevLoop E G s, MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, LoopAlgebra E s) γ 0 ∧ γ 0 = 1 ∧
      (∀ᶠ t in 𝓝 0, γ t ∈ SobolevLoop.basedSubgroup E G s) ∧
      mfderiv 𝓘(ℝ) 𝓘(ℝ, LoopAlgebra E s) γ 0 (1 : ℝ) = X := by
  obtain ⟨c⟩ := nonempty_ambientCoordinates 𝓘(ℝ, E) G
  obtain ⟨Θ, hΘ, hΘs, hΘv⟩ := exists_loopTransfer (s := s) c
  let Φ : c.sobolevLoops (1 : ℝ) hs.out → Vec (Matrix (Fin n) (Fin n) ℂ) s := fun u =>
    (Θ.symm u).comp ι (contMDiff_rep hι)
  have hΦ : ∀ u x, Vec.vals hs.out (Φ u) x = ι (c.toLoop (1 : ℝ) hs.out u x) := fun u x => by
    rw [SobolevLoop.vals_comp, ← hΘv, Θ.apply_symm_apply]
  have hΘd : MDifferentiableAt 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, LoopAlgebra E s) Θ 1 :=
      hΘ.mdifferentiableAt (by simp)
  have hev : c.evalHom (1 : ℝ) hs.out 0 ∘ Θ =
      SobolevLoop.evalHom (E := E) (G := G) (0 : AddCircle (1 : ℝ)) := funext fun γ => hΘv γ 0
  have h := mfderiv_comp_apply_of_eq (g := c.evalHom (1 : ℝ) hs.out 0) (f := Θ) 1
    ((c.contMDiff_evalHom (1 : ℝ) hs.out 0).mdifferentiableAt (by simp)) hΘd (map_one Θ) X
  rw [hev, hX] at h
  obtain ⟨γ, hγ, hγ0, hγΩ, hγv⟩ := exists_basedCurve c hι hinj h𝔤 hΦ _ h.symm
  have hd : MDifferentiableAt 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, LoopAlgebra E s) Θ.symm (γ 0) :=
      hΘs.mdifferentiableAt (by simp)
  refine ⟨Θ.symm ∘ γ, hd.comp 0 hγ, by rw [comp_apply, hγ0, map_one], hγΩ.mono fun t ht => ?_, ?_⟩
  · show (Θ.symm (γ t)) 0 = 1
    rw [← hΘv, Θ.apply_symm_apply]
    exact ht
  · have h1 := mfderiv_comp_apply_of_eq (g := Θ.symm) (f := γ) 0
      (hΘs.mdifferentiableAt (by simp)) hγ hγ0 (1 : ℝ)
    have h2 := mfderiv_comp_apply_of_eq (g := Θ.symm) (f := Θ) 1
      (hΘs.mdifferentiableAt (by simp)) hΘd (map_one Θ) X
    rw [show ⇑Θ.symm ∘ ⇑Θ = id from funext Θ.symm_apply_apply, mfderiv_id] at h2
    exact h1.trans ((congrArg (mfderiv 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, LoopAlgebra E s) Θ.symm 1)
        hγv).trans h2.symm)

end LoopGauge
