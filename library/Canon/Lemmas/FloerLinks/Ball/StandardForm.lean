/-
Standard forms of link cobordisms between parametrised 4-balls.
-/
import Canon.Lemmas.FloerLinks.Ball.ParamDiffeo
import Canon.Lemmas.FloerLinks.Ball.Shell
import Canon.Lemmas.FoamCategories.Ball.ShellTwist
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.OutwardTransfer

/-!
# Standard balls and standard cobordisms

Every link of `ℝ³` lies in the boundary of a standard ball, and every link cobordism between the
links seen in the standard charts of two balls is placed in the shell: it is the standard form of
some morphism of linked balls.

## Main results

* `FloerLinks.Ball.exists_standard_chart`: the standard ball.
* `FloerLinks.Ball.exists_isStandard`: the standard morphism of a cobordism.
-/

open scoped Manifold ContDiff Topology
open Set Metric Module Manifold Function FoamCat

noncomputable section

namespace FloerLinks.Ball

variable {W W' : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [TopologicalSpace W'] [ChartedSpace (EuclideanHalfSpace 4) W']
  [IsManifold (𝓡∂ 4) ∞ W']

/-- A diffeomorphism of 4-manifolds carries collars to collars. -/
theorem isCollaredAlong_mapImmersion {A bd : Set W} {n : ℕ}
    {γ : Fin n → ℝ → W} {s : ℝ} {S : OrientedSurface (𝓡∂ 4) W}
    (h : IsCollaredAlong A bd γ s S) (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 4) ∞ (γ i))
    (T : W ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ W') (hT : ∀ x, Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) T x)) :
    IsCollaredAlong (T '' A) (T '' bd) (fun i t => T (γ i t)) s
      (S.mapImmersion T T.contMDiff T.injective hT) := by
  obtain ⟨ε, c, hε, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  set D : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ) := univ ×ˢ Ico 0 ε
  refine ⟨ε, T ∘ c, hε, T.contMDiff.comp_contMDiffOn h1,
    fun q hq q' hq' e => h2 hq hq' (T.injective e), fun q hq => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hu : UniqueMDiffWithinAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) D q :=
      (uniqueMDiffWithinAt_univ _).prod (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
        (uniqueDiffOn_Ico 0 ε q.2 hq.2))
    rw [mfderiv_comp_mfderivWithin q ((T.mdifferentiable (by simp)) _)
      ((h1 q hq).mdifferentiableWithinAt (by simp)) hu]
    exact (T.mfderivToContinuousLinearEquiv (by simp) _).bijective.comp (h3 q hq)
  · rw [image_comp, h4]
  · rw [image_comp]
    exact image_mono h5
  · rintro _ ⟨x, hx, rfl⟩
    rw [image_comp]
    have e := T.toHomeomorph.isEmbedding.map_nhdsWithin_eq A x
    exact e ▸ Filter.image_mem_map (h6 x hx)
  · show T '' S.carrier ∩ (T ∘ c) '' D = _
    rw [image_comp]
    refine (image_inter (f := (T : W → W')) T.injective).symm.trans ?_
    rw [h7, ← image_comp]
    refine congrArg _ (Set.ext fun q => and_congr_right fun _ => ?_)
    exact exists_congr fun i => exists_congr fun t => T.injective.eq_iff.symm
  · intro p i t e
    have hq : (p, (0 : ℝ)) ∈ D := ⟨mem_univ _, le_rfl, hε⟩
    refine ⟨_, h8 p i t (T.injective e), ?_⟩
    have hu : UniqueMDiffWithinAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) D (p, 0) :=
      (uniqueMDiffWithinAt_univ _).prod (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
        (uniqueDiffOn_Ico 0 ε 0 hq.2))
    have e' : c (p, 0) = γ i t := T.injective e
    rw [Prod.map_apply, Prod.mk.injEq]
    constructor
    · rw [mfderiv_comp_mfderivWithin (p, 0) ((T.mdifferentiable (by simp)) _)
        ((h1 _ hq).mdifferentiableWithinAt (by simp)) hu, ← e']
      simp only [tangentMap]
      erw [← e']
      exact congrArg (Bundle.TotalSpace.mk _) ((mfderiv (𝓡∂ 4) (𝓡∂ 4) T (c (p, 0))).map_smul s _)
    · show _ = (⟨T (γ i t), mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 4) (T ∘ γ i) t (1 : ℝ)⟩ : TangentBundle (𝓡∂ 4) W')
      rw [mfderiv_comp t ((T.mdifferentiable (by simp)) _) ((hγ i).mdifferentiableAt (by simp))]
      rfl

/-- Every link of `ℝ³` lies in the boundary of a standard ball. -/
theorem exists_standard_chart {a : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) a) :
    ∃ (X : BallLink) (φ : EuclideanSpace ℝ (Fin 4) → X.space) (l : LinkChart X)
      (h : a = X.numComponents), l.IsStandard φ ∧ ∀ i t, l.link (Fin.cast h i) t = L i t :=
  have hc : (BallLink.unitBall L).IsChart (UnitBall.retract (EuclideanSpace.single 3 1))
      UnitBall.chart :=
    ⟨UnitBall.pole_mem_boundary, UnitBall.pole_notMem_link L, UnitBall.contMDiff_chart,
      UnitBall.chart_injective, UnitBall.mfderiv_chart_injective, UnitBall.range_chart,
      fun x _ hν => UnitBall.exists_positive_chart_basis x hν⟩
  ⟨BallLink.unitBall L, UnitBall.retract, ⟨_, _, hc, L, ⟨_, hc⟩, fun _ _ => rfl⟩, rfl,
    ⟨UnitBall.isBallParametrization_pt, rfl, fun x => (UnitBall.retract_stereoInv x).symm⟩,
    fun _ _ => rfl⟩

variable {X Y : BallLink} {c : LinkChart X} {c' : LinkChart Y}
  {φ : EuclideanSpace ℝ (Fin 4) → X.space} {φ' : EuclideanSpace ℝ (Fin 4) → Y.space}

/-- The diffeomorphism of a standard chart carries the link to the link. -/
theorem paramDiffeo_link (h : c.IsStandard φ) (i : Fin X.numComponents) (t : ℝ) :
    paramDiffeo h.1 (UnitBall.link c.link i t) = X.link i t :=
  (paramDiffeo_apply h.1 _).trans ((h.2.2 _).symm.trans (c.isLinkInChart'.2 i t))

/-- The diffeomorphism of a standard chart carries the carrier of the link to that of the link. -/
theorem image_paramDiffeo_link (h : c.IsStandard φ) :
    paramDiffeo h.1 '' (UnitBall.link c.link).carrier = X.link.carrier := by
  unfold Knot.Link.carrier
  rw [image_iUnion]
  refine iUnion_congr fun i => ?_
  rw [← range_comp]
  exact congrArg range (funext (paramDiffeo_link h i))

/-- **Every link cobordism between standard charts is placed in a shell.** -/
theorem exists_isStandard (h : c.IsStandard φ) (h' : c'.IsStandard φ')
    (S : Knot.LinkCobordism c.link c'.link) :
    ∃ f : BallCobordism X Y, f.IsStandard φ φ' S := by
  obtain ⟨g, -, -, hg, hA, hτ, hK, hK', hmem, hframes⟩ := exists_isStandard_unitBall S
  let A : UnitBall.Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X.space := paramDiffeo h.1
  let B : UnitBall.Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space := paramDiffeo h'.1
  have hBd : ∀ y, Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) B y) := fun y =>
    (B.mfderivToContinuousLinearEquiv (by simp) y).injective
  have hBi : Injective (B : UnitBall.Pt → Y.space) := B.injective
  let e : X.space → Y.space := fun x => B (g.embedding (A.symm x))
  have heA : ∀ z, e (A z) = B (g.embedding z) := fun z => by
    show B (g.embedding (A.symm (A z))) = _
    rw [A.symm_apply_apply]
  have hint : (𝓡∂ 4).interior X.space = A '' (𝓡∂ 4).interior UnitBall.Pt :=
    (A.image_interior (by simp)).symm
  have hregion : (e '' (𝓡∂ 4).interior X.space)ᶜ =
      B '' (g.embedding '' (𝓡∂ 4).interior UnitBall.Pt)ᶜ := by
    rw [hint, image_image, image_compl_eq (f := (B : UnitBall.Pt → Y.space)) B.bijective,
      image_image]
    simp only [heA]
  have hinner : e '' (𝓡∂ 4).boundary X.space =
      B '' (g.embedding '' (𝓡∂ 4).boundary UnitBall.Pt) := by
    rw [← A.image_boundary (by simp), image_image, image_image]
    simp only [heA]
  have hlink : e '' X.link.carrier = B '' (g.embedding '' (UnitBall.link c.link).carrier) := by
    rw [← image_paramDiffeo_link h, image_image, image_image]
    exact image_congr fun z _ => heA z
  have hAs : X.orientation.Preserves UnitBall.orientation A.symm :=
    (preserves_paramDiffeo h.1).diffeomorph_symm
  let f : BallCobordism X Y :=
    { embedding := e
      contMDiff_embedding' := B.contMDiff.comp (g.contMDiff_embedding'.comp A.symm.contMDiff)
      injective_embedding' := B.injective.comp (g.injective_embedding'.comp A.symm.injective)
      preserves_embedding' := fun x =>
        Orientation.PreservesAt.comp (preserves_paramDiffeo h'.1 _)
          (Orientation.PreservesAt.comp (g.preserves_embedding' _) (hAs x)
            ((g.contMDiff_embedding' _).mdifferentiableAt (by simp))
            ((A.symm.contMDiff x).mdifferentiableAt (by simp)))
          ((B.contMDiff _).mdifferentiableAt (by simp))
          ((g.contMDiff_embedding'.comp A.symm.contMDiff) x |>.mdifferentiableAt (by simp))
      range_subset_interior' := by
        rintro _ ⟨x, rfl⟩
        rw [← B.image_interior (by simp)]
        exact mem_image_of_mem _ (g.range_subset_interior' (mem_range_self _))
      surface := g.surface.mapImmersion B B.contMDiff B.injective hBd
      surface_subset' := by
        rw [hregion]
        exact image_mono g.surface_subset'
      boundary_eq' := by
        show B '' g.surface.boundary = _
        rw [g.boundary_eq', image_union, hlink, ← image_paramDiffeo_link h']
      collar_outer' := by
        have h₀ := isCollaredAlong_mapImmersion g.collar_outer'
          (fun i => (UnitBall.link c'.link).contMDiff i) B hBd
        rw [← hregion, B.image_boundary (by simp)] at h₀
        exact (show (fun i t => B (UnitBall.link c'.link i t)) = fun i t => Y.link i t from
          funext fun i => funext (paramDiffeo_link h' i)) ▸ h₀
      collar_inner' := by
        have h₀ := isCollaredAlong_mapImmersion g.collar_inner'
          (fun i => g.contMDiff_embedding'.comp ((UnitBall.link c.link).contMDiff i)) B hBd
        rw [← hregion, ← hinner] at h₀
        exact (show (fun i t => B (g.embedding (UnitBall.link c.link i t))) =
            fun i t => e (X.link i t) from
          funext fun i => funext fun t => (paramDiffeo_link h i t ▸ heA _).symm) ▸ h₀ }
  -- the radial coordinates of `Y`
  set Θ₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ → UnitBall.Pt := fun q =>
    UnitBall.retract (((1 + q.2) / 2) • (q.1 : EuclideanSpace ℝ (Fin 4))) with hΘ₀
  set Θ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ → Y.space := fun q =>
    φ' (((1 + q.2) / 2) • (q.1 : EuclideanSpace ℝ (Fin 4))) with hΘ
  have hΘB : ∀ p, ∀ t ∈ Icc (0 : ℝ) 1, Θ (p, t) = B (Θ₀ (p, t)) := fun p t ht =>
    (paramDiffeo_retract h'.1 (by
      rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (by linarith [ht.1])]
      linarith [ht.2])).symm
  obtain ⟨a1, a2, a3, a4, a5, a6, ε, hε, a7⟩ := hA
  have hchart : f.IsAnnulusChart Θ := by
    set D : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ) := univ ×ˢ Icc 0 1
    have hEq : EqOn Θ (B ∘ Θ₀) D := fun q hq => hΘB q.1 q.2 hq.2
    refine ⟨(B.contMDiff.comp_contMDiffOn a1).congr hEq, (fun q hq q' hq' e =>
      a2 hq hq' (B.injective ((hEq hq).symm.trans (e.trans (hEq hq'))))), fun q hq => ?_, ?_, ?_,
      ?_, ε, hε, fun p t ht => ⟨fun hlt => ?_, fun hgt => ?_⟩⟩
    · have hu : UniqueMDiffWithinAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) D q :=
        (uniqueMDiffWithinAt_univ _).prod (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
          (uniqueDiffOn_Icc zero_lt_one q.2 hq.2))
      have hd := mfderiv_comp_mfderivWithin q ((B.mdifferentiable (by simp)) (Θ₀ q))
        ((a1 q hq).mdifferentiableWithinAt (by simp)) hu
      have hd' : (mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) Θ D q : _ → _) =
          mfderiv (𝓡∂ 4) (𝓡∂ 4) B (Θ₀ q) ∘
            mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) Θ₀ D q :=
        congrArg DFunLike.coe ((mfderivWithin_congr hEq (hEq hq)).trans hd)
      rw [hd']
      exact (B.mfderivToContinuousLinearEquiv (by simp) _).bijective.comp (a3 q hq)
    · rw [image_congr hEq, image_comp, a4, hregion]
    · have hB' : Y.orientation.Preserves UnitBall.orientation B.symm :=
        (preserves_paramDiffeo h'.1).diffeomorph_symm
      have hbd := a5.of_diffeomorph rfl
        (⟨B.symm.toEquiv, B.symm.contMDiff.of_le (by simp), B.contMDiff.of_le (by simp)⟩ :
          Y.space ≃ₘ^1⟮𝓡∂ 4, 𝓡∂ 4⟯ UnitBall.Pt) hB'
      rw [show (fun p => Θ (p, 1)) = B ∘ fun p => Θ₀ (p, 1) from
        funext fun p => hΘB p 1 ⟨zero_le_one, le_rfl⟩]
      exact hbd
    · rw [image_congr (fun q hq => hEq ⟨mem_univ _, by
        rw [mem_singleton_iff.1 hq.2]; exact ⟨le_rfl, zero_le_one⟩⟩), image_comp, a6, hinner]
    · show Θ (p, t) ∈ B '' g.surface.carrier ↔ Θ (p, 0) ∈ e '' X.link.carrier
      rw [hlink, hΘB p t ht, hΘB p 0 ⟨le_rfl, zero_le_one⟩, hBi.mem_set_image,
        hBi.mem_set_image]
      exact (a7 p t ht).1 hlt
    · show Θ (p, t) ∈ B '' g.surface.carrier ↔ Θ (p, 1) ∈ Y.link.carrier
      rw [← image_paramDiffeo_link h', hΘB p t ht, hΘB p 1 ⟨zero_le_one, le_rfl⟩,
        hBi.mem_set_image, hBi.mem_set_image]
      exact (a7 p t ht).2 hgt
  refine ⟨f, h.1, h'.1, fun x hx => ?_, hchart, ?_, fun i s => ?_, fun i s => ?_, fun x t ht => ?_,
    fun V χ hχ v hv ht => ?_⟩
  · show e (φ x) = _
    rw [← paramDiffeo_retract h.1 (mem_closedBall_zero_iff.1 hx), heA, hg x hx]
    refine paramDiffeo_retract h'.1 ?_
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith [mem_closedBall_zero_iff.1 hx]
  · obtain ⟨q, hq, hq'⟩ := hτ
    refine ⟨q, hq, fun t ht hmemf => hq' t ht (hBi.mem_set_image.1 ?_)⟩
    rw [← hΘB q t ht]
    exact hmemf
  · show Θ (Knot.stereoInv (c.link i s), 0) = e (X.link i s)
    rw [hΘB _ 0 ⟨le_rfl, zero_le_one⟩, hK i s, ← paramDiffeo_link h i s]
    exact (heA _).symm
  · show Θ (Knot.stereoInv (c'.link i s), 1) = Y.link i s
    rw [hΘB _ 1 ⟨zero_le_one, le_rfl⟩, hK' i s]
    exact paramDiffeo_link h' i s
  · show _ ↔ Θ (Knot.stereoInv x, t) ∈ B '' g.surface.carrier
    rw [hΘB _ t ht, hBi.mem_set_image]
    exact hmem x t ht
  · intro F
    let F₀ : ℝ × ℝ → UnitBall.Pt := fun w => Θ₀ (Knot.stereoInv (χ w).1, (χ w).2)
    have hχd : DifferentiableAt ℝ χ v := hχ.differentiableAt hv
    have hO : IsOpen {r | r ∈ V ∧ (χ r).2 ∈ Ioo (0 : ℝ) 1} :=
      (continuous_snd.comp_continuousOn hχ.2.1.continuousOn).isOpen_inter_preimage hχ.1 isOpen_Ioo
    have heq : F =ᶠ[𝓝 v] B ∘ F₀ :=
      Filter.eventually_of_mem (hO.mem_nhds ⟨hv, ht⟩) fun r hr => hΘB _ _ ⟨hr.2.1.le, hr.2.2.le⟩
    have hF₀ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) F₀ v :=
      ((UnitBall.contMDiffOn_retract.comp
        (Lasagna.RadialProduct.contDiff_radial.comp_contDiffOn (hχ.2.1.mono
          (show {r | r ∈ V ∧ (χ r).2 ∈ Ioo (0 : ℝ) 1} ⊆ V from fun r hr => hr.1))).contMDiffOn
        fun r hr => radial_mem_closedBall hr.2.1.le hr.2.2.le) v ⟨hv, ht⟩ |>.contMDiffAt
          (hO.mem_nhds ⟨hv, ht⟩)).mdifferentiableAt (by simp)
    refine ⟨_, hframes V χ hχ v hv ht, ?_⟩
    have hdF : ∀ w, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) F v w =
        mfderiv (𝓡∂ 4) (𝓡∂ 4) B (F₀ v) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) F₀ v w) := fun w => by
      rw [heq.mfderiv_eq, mfderiv_comp v ((B.mdifferentiable (by simp)) _) hF₀]
      rfl
    rw [Prod.map_apply, Prod.mk.injEq]
    exact ⟨Bundle.TotalSpace.ext heq.self_of_nhds.symm (heq_of_eq (hdF _).symm),
      Bundle.TotalSpace.ext heq.self_of_nhds.symm (heq_of_eq (hdF _).symm)⟩

end FloerLinks.Ball

end
