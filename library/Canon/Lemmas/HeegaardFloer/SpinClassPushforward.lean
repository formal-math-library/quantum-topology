/-
Spin^c structures of generators carried along diffeomorphisms.
-/
import Canon.HeegaardFloer.TorsionStructure
import Canon.HeegaardFloer.SpinClass
import Canon.Lemmas.Bordism.GradientField
import Canon.Lemmas.Manifold.ChartTransport

/-!
# `Spin^c` structures and diffeomorphisms

A diffeomorphism of three-manifolds carries fields without zeros, the relation of being
homologous, gradient-like fields of compatible Morse functions, trajectories and chart balls to
those of the image.  So it carries `s_z(x)` to the structure of the image of `x`, and the relation
`FloerAnalysis.IsCarriedBy` is that of a bijection of classes.

## Main results

* `FloerAnalysis.IsCarriedBy.symm`, `FloerAnalysis.exists_isCarriedBy`,
  `FloerAnalysis.IsCarriedBy.eq`: the bijection.
* `FloerAnalysis.isGeneratorSpinClass_image_iff`: the structures of generators.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold HeegaardFloer

noncomputable section

namespace FloerAnalysis

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {Y' : Type} [TopologicalSpace Y']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y')

omit [IsManifold (𝓡 3) ∞ Y] [IsManifold (𝓡 3) ∞ Y'] in
/-- A diffeomorphism as an injective function. -/
theorem injective_coe : Function.Injective (Φ : Y → Y') := Φ.injective

omit [IsManifold (𝓡 3) ∞ Y] [IsManifold (𝓡 3) ∞ Y'] in
/-- A diffeomorphism as a surjective function. -/
theorem surjective_coe : Function.Surjective (Φ : Y → Y') := Φ.surjective

omit [IsManifold (𝓡 3) ∞ Y] [IsManifold (𝓡 3) ∞ Y'] in
/-- The image of a field at the image of a point. -/
theorem pushField_diffeomorph_apply (u : ∀ q : Y, TangentSpace (𝓡 3) q) (q : Y) :
    pushField (𝓡 3) (𝓡 3) Φ u (Φ q) = mfderiv (𝓡 3) (𝓡 3) Φ q (u q) :=
  pushField_apply (injective_coe Φ) u q

omit [IsManifold (𝓡 3) ∞ Y] [IsManifold (𝓡 3) ∞ Y'] in
/-- The image of a field vanishes exactly at the images of its zeros. -/
theorem pushField_diffeomorph_eq_zero_iff (u : ∀ q : Y, TangentSpace (𝓡 3) q) (q : Y) :
    pushField (𝓡 3) (𝓡 3) Φ u (Φ q) = 0 ↔ u q = 0 := by
  rw [pushField_diffeomorph_apply]
  exact (Φ.mfderivToContinuousLinearEquiv (by simp) q).map_eq_zero_iff

/-- The image of a field is continuous where the field is. -/
theorem continuousOn_pushField_diffeomorph {T : Type*} [TopologicalSpace T] {s : Set (T × Y')}
    {F : T → ∀ q : Y, TangentSpace (𝓡 3) q}
    (hF : ContinuousOn (fun p : T × Y => (⟨p.2, F p.1 p.2⟩ : TangentBundle (𝓡 3) Y))
      ((fun p : T × Y => (p.1, Φ p.2)) ⁻¹' s)) :
    ContinuousOn (fun p : T × Y' =>
      (⟨p.2, pushField (𝓡 3) (𝓡 3) Φ (F p.1) p.2⟩ : TangentBundle (𝓡 3) Y')) s := by
  have h1 : ContinuousOn (fun p : T × Y' => tangentMap (𝓡 3) (𝓡 3) Φ
      (⟨Φ.symm p.2, F p.1 (Φ.symm p.2)⟩ : TangentBundle (𝓡 3) Y)) s :=
    (Φ.contMDiff.continuous_tangentMap (by simp)).comp_continuousOn
      (hF.comp (f := fun p : T × Y' => (p.1, Φ.symm p.2))
        (continuous_fst.prodMk (Φ.symm.continuous.comp continuous_snd)).continuousOn
        fun p hp => by simpa using hp)
  refine h1.congr fun p _ => ?_
  obtain ⟨q, hq⟩ := (surjective_coe Φ) p.2
  dsimp only
  rw [← hq, Φ.symm_apply_apply, pushField_diffeomorph_apply]
  rfl

/-- The image of a field without zeros is one. -/
theorem isRelativeVectorField_pushField {u : ∀ q : Y, TangentSpace (𝓡 3) q}
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u) :
    SmoothEulerStructure.IsRelativeVectorField (𝓡 3) (pushField (𝓡 3) (𝓡 3) Φ u) := by
  refine ⟨?_, fun q' => ?_, fun q' hq' => ?_⟩
  · have h := continuousOn_pushField_diffeomorph Φ (s := univ) (F := fun _ : Unit => u)
      (hu.1.comp continuous_snd).continuousOn
    exact (continuousOn_univ.1 h).comp (continuous_const.prodMk continuous_id :
      Continuous fun q' : Y' => ((), q'))
  · obtain ⟨q, rfl⟩ := (surjective_coe Φ) q'
    exact fun h => hu.2.1 q ((pushField_diffeomorph_eq_zero_iff Φ u q).1 h)
  · simp [ModelWithCorners.Boundaryless.boundary_eq_empty] at hq'

/-- Homologous fields have homologous images. -/
theorem homologous_pushField {u v : ∀ q : Y, TangentSpace (𝓡 3) q}
    (h : SmoothEulerStructure.Homologous (𝓡 3) u v) :
    SmoothEulerStructure.Homologous (𝓡 3) (pushField (𝓡 3) (𝓡 3) Φ u)
      (pushField (𝓡 3) (𝓡 3) Φ v) := by
  intro x'
  obtain ⟨x, rfl⟩ := (surjective_coe Φ) x'
  obtain ⟨F, hF, hne, h01⟩ := h x
  have hA : connectedComponent (Φ x) \ {Φ x} = Φ '' (connectedComponent x \ {x}) := by
    rw [← connectedComponentIn_univ, ← connectedComponentIn_univ, image_sdiff (injective_coe Φ),
      image_singleton,
      show Φ '' connectedComponentIn univ x = connectedComponentIn (Φ '' univ) (Φ x) from
        Φ.toHomeomorph.image_connectedComponentIn (mem_univ x), image_univ,
      (surjective_coe Φ).range_eq]
  rw [hA]
  refine ⟨fun t => pushField (𝓡 3) (𝓡 3) Φ (F t), continuousOn_pushField_diffeomorph Φ
    (hF.mono ?_), ?_, ?_⟩
  · rintro ⟨t, q⟩ ⟨ht, hq⟩
    exact ⟨ht, (injective_coe Φ).mem_set_image.1 hq⟩
  · rintro t ht _ ⟨q, hq, rfl⟩
    refine ⟨fun h0 => (hne t ht q hq).1 ((pushField_diffeomorph_eq_zero_iff Φ (F t) q).1 h0),
      fun hb => ?_⟩
    simp [ModelWithCorners.Boundaryless.boundary_eq_empty] at hb
  · rintro _ ⟨q, hq, rfl⟩
    simp only [pushField_diffeomorph_apply]
    exact ⟨congrArg _ (h01 q hq).1, congrArg _ (h01 q hq).2⟩

/-- The class of the image of any field of the class `s` is the class to which `Φ` carries `s`. -/
theorem mk_pushField_eq_of_isCarriedBy {s : Manifold.VectorFieldClass (𝓡 3) Y}
    {s' : Manifold.VectorFieldClass (𝓡 3) Y'} (h : IsCarriedBy Φ s s')
    {v : ∀ q : Y, TangentSpace (𝓡 3) q}
    (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v)
    (hvs : Manifold.VectorFieldClass.mk v hv = s) :
    Manifold.VectorFieldClass.mk _ (isRelativeVectorField_pushField Φ hv) = s' := by
  obtain ⟨u, hu, u', hu', rfl, rfl, huu'⟩ := h
  have e : u' = pushField (𝓡 3) (𝓡 3) Φ u := funext fun q' => by
    obtain ⟨q, rfl⟩ := (surjective_coe Φ) q'
    rw [pushField_diffeomorph_apply]
    exact huu' q
  subst e
  exact Quotient.sound (homologous_pushField Φ (Quotient.exact hvs))

omit [IsManifold (𝓡 3) ∞ Y] [IsManifold (𝓡 3) ∞ Y'] in
/-- The differentials of a diffeomorphism and of its inverse. -/
theorem mfderiv_symm_mfderiv (q : Y) (w : TangentSpace (𝓡 3) q) :
    (mfderiv (𝓡 3) (𝓡 3) Φ.symm (Φ q) (mfderiv (𝓡 3) (𝓡 3) Φ q w) :
      EuclideanSpace ℝ (Fin 3)) = w := by
  have h := mfderiv_comp_apply (f := Φ) (g := Φ.symm) q (Φ.symm.mdifferentiable (by simp) _)
    (Φ.mdifferentiable (by simp) q) w
  rw [show (Φ.symm ∘ Φ : Y → Y) = id from funext Φ.symm_apply_apply, mfderiv_id] at h
  exact h.symm

/-- Carrying a structure back. -/
theorem IsCarriedBy.symm {s : Manifold.VectorFieldClass (𝓡 3) Y}
    {s' : Manifold.VectorFieldClass (𝓡 3) Y'} (h : IsCarriedBy Φ s s') :
    IsCarriedBy Φ.symm s' s := by
  obtain ⟨u, hu, u', hu', hs, hs', huu'⟩ := h
  refine ⟨u', hu', u, hu, hs', hs, fun q' => ?_⟩
  obtain ⟨q, rfl⟩ := (surjective_coe Φ) q'
  rw [huu' q, mfderiv_symm_mfderiv, Φ.symm_apply_apply]

/-- Every structure is carried to one. -/
theorem exists_isCarriedBy (s : Manifold.VectorFieldClass (𝓡 3) Y) :
    ∃ s', IsCarriedBy Φ s s' := by
  induction s using Quotient.ind with
  | _ u => exact ⟨_, u.1, u.2, _, isRelativeVectorField_pushField Φ u.2, rfl, rfl,
      pushField_diffeomorph_apply Φ u.1⟩

/-- A structure is carried to only one. -/
theorem IsCarriedBy.eq {s : Manifold.VectorFieldClass (𝓡 3) Y}
    {s₁ s₂ : Manifold.VectorFieldClass (𝓡 3) Y'} (h₁ : IsCarriedBy Φ s s₁)
    (h₂ : IsCarriedBy Φ s s₂) : s₁ = s₂ := by
  obtain ⟨u, hu, -, -, hs, -, -⟩ := id h₁
  exact (mk_pushField_eq_of_isCarriedBy Φ h₁ hu hs).symm.trans
    (mk_pushField_eq_of_isCarriedBy Φ h₂ hu hs)

omit [IsManifold (𝓡 3) ∞ Y] [IsManifold (𝓡 3) ∞ Y'] in
/-- The image of a trajectory is a trajectory of the image field. -/
theorem isMIntegralCurve_pushField {w : ∀ q : Y, TangentSpace (𝓡 3) q} {γ : ℝ → Y}
    (h : IsMIntegralCurve γ w) :
    IsMIntegralCurve (Φ ∘ γ) (pushField (𝓡 3) (𝓡 3) Φ w) := by
  intro t
  have := ((Φ.mdifferentiable (by simp) (γ t)).hasMFDerivAt).comp t (h t)
  refine this.congr_mfderiv ?_
  ext
  rw [Function.comp_apply, pushField_diffeomorph_apply]
  exact congrArg (mfderiv (𝓡 3) (𝓡 3) Φ (γ t)) (one_smul ℝ (w (γ t))) |>.trans (one_smul ℝ _).symm

/-- A standard zero is carried to a standard zero of the same index. -/
theorem hasStandardZero_pushField {w : ∀ q : Y, TangentSpace (𝓡 3) q} {p : Y} {k : ℕ}
    (h : IsGeneratorSpinClass.HasStandardZero w p k) :
    IsGeneratorSpinClass.HasStandardZero (pushField (𝓡 3) (𝓡 3) Φ w) (Φ p) k := by
  obtain ⟨e, he, hp, hp0, hw⟩ := h
  refine ⟨chartMap Φ.toHomeomorph e, chartMap_mem_maximalAtlas (I := 𝓡 3) Φ le_rfl he,
    ?_, by simp [hp0], fun q' hq' => ?_⟩
  · rw [chartMap_source]
    exact mem_image_of_mem _ hp
  rw [chartMap_source] at hq'
  obtain ⟨q, hq, rfl⟩ := hq'
  have hd : MDifferentiableAt (𝓡 3) (𝓡 3) e q :=
    ((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hq)).mdifferentiableAt
      (by simp)
  show (mfderiv (𝓡 3) (𝓡 3) (e ∘ Φ.symm) (Φ q) (pushField (𝓡 3) (𝓡 3) Φ w (Φ q)) :
    EuclideanSpace ℝ (Fin 3)) = _
  rw [mfderiv_comp_apply (Φ q) ((Φ.symm_apply_apply q).symm ▸ hd)
    (Φ.symm.mdifferentiable (by simp) _), pushField_diffeomorph_apply, mfderiv_symm_mfderiv,
    show ((chartMap Φ.toHomeomorph e : OpenPartialHomeomorph Y' _) (Φ.toHomeomorph q)) = e q from
      congrArg e (Φ.symm_apply_apply q)]
  exact (congrArg (fun p => (mfderiv (𝓡 3) (𝓡 3) e p (w q) : EuclideanSpace ℝ (Fin 3)))
    (Φ.symm_apply_apply q)).trans (hw q hq)

/-- A chart ball is carried to a chart ball. -/
theorem isChartBall_image {B : Set Y} (h : IsGeneratorSpinClass.IsChartBall B) :
    IsGeneratorSpinClass.IsChartBall (Φ '' B) := by
  obtain ⟨e, he, c, r, hr, hsub, rfl⟩ := h
  exact ⟨chartMap Φ.toHomeomorph e, chartMap_mem_maximalAtlas (I := 𝓡 3) Φ le_rfl he, c, r, hr,
    (chartMap_target Φ.toHomeomorph e).symm ▸ hsub, by rw [image_image]; rfl⟩

variable {g : ℕ}

/-- A compatible gradient-like field is carried to one of the image diagram. -/
theorem isCompatibleField_pushField {H₁ H₂ : Set Y} {α β : Fin g → Circle → Y}
    {w : ∀ q : Y, TangentSpace (𝓡 3) q}
    (h : IsGeneratorSpinClass.IsCompatibleField H₁ H₂ α β w) :
    IsGeneratorSpinClass.IsCompatibleField (Φ '' H₁) (Φ '' H₂) (fun i => Φ ∘ α i)
      (fun j => Φ ∘ β j) (pushField (𝓡 3) (𝓡 3) Φ w) := by
  obtain ⟨hw, a₀, b₀, a, b, f, c, ha, hb, hai, hbi, ha₀, hb₀, hz, ⟨hs₀, hs₁, hs₂, hs₃⟩, hf, hinc,
    ⟨hc, hlt, hgt⟩, hα, hβ⟩ := h
  refine ⟨?_, Φ a₀, Φ b₀, Φ ∘ a, Φ ∘ b, f ∘ Φ.symm, c, ?_, ?_, (injective_coe Φ).comp hai,
    (injective_coe Φ).comp hbi, ?_, ?_, fun q' => ?_, ⟨hasStandardZero_pushField Φ hs₀,
      fun i => hasStandardZero_pushField Φ (hs₁ i), fun j => hasStandardZero_pushField Φ (hs₂ j),
      hasStandardZero_pushField Φ hs₃⟩, hf.comp Φ.symm.contMDiff, fun q' hq' => ?_,
    ⟨?_, ?_, ?_⟩, fun i => ?_, fun j => ?_⟩
  · have h' := (contMDiffOn_pushField (injective_coe Φ) Φ.isLocalDiffeomorph isOpen_univ
      hw.contMDiffOn)
    rw [image_univ, (surjective_coe Φ).range_eq] at h'
    exact contMDiffOn_univ.1 h'
  · rw [range_comp, ← image_insert_eq, ← image_sdiff (injective_coe Φ)]
    exact image_mono ha
  · rw [range_comp, ← image_insert_eq, ← image_sdiff (injective_coe Φ)]
    exact image_mono hb
  · rwa [range_comp, (injective_coe Φ).mem_set_image]
  · rwa [range_comp, (injective_coe Φ).mem_set_image]
  · obtain ⟨q, rfl⟩ := (surjective_coe Φ) q'
    rw [pushField_diffeomorph_eq_zero_iff, hz, range_comp, range_comp, ← image_insert_eq,
      ← image_insert_eq, ← image_union, (injective_coe Φ).mem_set_image]
  · obtain ⟨q, rfl⟩ := (surjective_coe Φ) q'
    have hq : w q ≠ 0 := fun h0 => hq' ((pushField_diffeomorph_eq_zero_iff Φ w q).2 h0)
    rw [mfderiv_comp_apply (Φ q) (hf.mdifferentiable (by simp) _)
      (Φ.symm.mdifferentiable (by simp) _), pushField_diffeomorph_apply, mfderiv_symm_mfderiv]
    convert hinc q hq using 3
    rw [Φ.symm_apply_apply]
  · rw [← image_inter (injective_coe Φ)]
    rintro _ ⟨q, hq, rfl⟩
    simpa using hc q hq
  · rw [← image_sdiff (injective_coe Φ)]
    rintro _ ⟨q, hq, rfl⟩
    simpa using hlt q hq
  · rw [← image_sdiff (injective_coe Φ)]
    rintro _ ⟨q, hq, rfl⟩
    simpa using hgt q hq
  all_goals
    rw [range_comp]
  · rw [hα i]
    exact image_setOf_trajectory Φ H₁ H₂ w (a i) atBot
  · rw [hβ j]
    exact image_setOf_trajectory Φ H₁ H₂ w (b j) atTop
where
  /-- The points of the surface on trajectories towards a zero, carried along. -/
  image_setOf_trajectory (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y') (H₁ H₂ : Set Y)
      (w : ∀ q : Y, TangentSpace (𝓡 3) q) (p : Y) (l : Filter ℝ) :
      Φ '' {q ∈ H₁ ∩ H₂ | ∃ γ : ℝ → Y, IsMIntegralCurve γ w ∧ γ 0 = q ∧ Tendsto γ l (𝓝 p)} =
        {q' ∈ Φ '' H₁ ∩ Φ '' H₂ | ∃ γ : ℝ → Y', IsMIntegralCurve γ (pushField (𝓡 3) (𝓡 3) Φ w) ∧
          γ 0 = q' ∧ Tendsto γ l (𝓝 (Φ p))} := by
    ext q'
    obtain ⟨q, rfl⟩ := (surjective_coe Φ) q'
    rw [(injective_coe Φ).mem_set_image, mem_ofPred_eq, mem_ofPred_eq, ← image_inter (injective_coe Φ),
      (injective_coe Φ).mem_set_image]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨γ, hγ, rfl, hl⟩
      exact ⟨_, isMIntegralCurve_pushField Φ hγ, rfl, (Φ.continuous.tendsto p).comp hl⟩
    · rintro ⟨γ, hγ, h0, hl⟩
      have hback : pushField (𝓡 3) (𝓡 3) Φ.symm (pushField (𝓡 3) (𝓡 3) Φ w) = w :=
        funext fun r => by
          obtain ⟨r', rfl⟩ := surjective_coe Φ.symm r
          obtain ⟨r, rfl⟩ := surjective_coe Φ r'
          rw [pushField_diffeomorph_apply, pushField_diffeomorph_apply, mfderiv_symm_mfderiv,
            Φ.symm_apply_apply]
      refine ⟨Φ.symm ∘ γ, hback ▸ isMIntegralCurve_pushField Φ.symm hγ, ?_, ?_⟩
      · rw [Function.comp_apply, h0, Φ.symm_apply_apply]
      · simpa [Function.comp_def] using (Φ.symm.continuous.tendsto (Φ p)).comp hl

/-- The structure of a generator is carried to that of its image. -/
theorem IsGeneratorSpinClass.image {H₁ H₂ : Set Y} {α β : Fin g → Circle → Y} {z : Y}
    {x : Fin g → Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
    {s' : Manifold.VectorFieldClass (𝓡 3) Y'}
    (h : HeegaardFloer.IsGeneratorSpinClass H₁ H₂ α β z x s) (hs : IsCarriedBy Φ s s') :
    HeegaardFloer.IsGeneratorSpinClass (Φ '' H₁) (Φ '' H₂) (fun i => Φ ∘ α i)
      (fun j => Φ ∘ β j) (Φ z) (Φ ∘ x) s' := by
  obtain ⟨w, hw, B₀, B, γ₀, γ, hB₀, hB, hd₀, hd, ⟨hγ₀, hz, hin₀⟩, hγ, v, hv, hvw, hvs⟩ := h
  have hcl : ∀ {B : Set Y} {γ : ℝ → Y}, closure (range γ) ⊆ interior B →
      closure (range (Φ ∘ γ)) ⊆ interior (Φ '' B) := fun {B γ} h => by
    rw [range_comp]
    exact ((Φ.toHomeomorph.image_closure _).symm.subset.trans (image_mono h)).trans
      (Φ.toHomeomorph.image_interior B).subset
  refine ⟨_, isCompatibleField_pushField Φ hw, Φ '' B₀, fun k => Φ '' B k, Φ ∘ γ₀,
    fun k => Φ ∘ γ k, isChartBall_image Φ hB₀, fun k => isChartBall_image Φ (hB k),
    fun k => (disjoint_image_iff (injective_coe Φ)).2 (hd₀ k),
    fun k l hkl => (disjoint_image_iff (injective_coe Φ)).2 (hd hkl),
    ⟨isMIntegralCurve_pushField Φ hγ₀, congrArg Φ hz, hcl hin₀⟩,
    fun k => ⟨isMIntegralCurve_pushField Φ (hγ k).1, congrArg Φ (hγ k).2.1, hcl (hγ k).2.2⟩,
    _, isRelativeVectorField_pushField Φ hv, fun q' hq' => ?_,
    mk_pushField_eq_of_isCarriedBy Φ hs hv hvs⟩
  obtain ⟨q, rfl⟩ := (surjective_coe Φ) q'
  rw [← image_iUnion, ← image_union, (injective_coe Φ).mem_set_image] at hq'
  rw [pushField_diffeomorph_apply, pushField_diffeomorph_apply, hvw q hq']

/-- The structure of a generator is `s` exactly when that of its image is the carried one. -/
theorem isGeneratorSpinClass_image_iff {H₁ H₂ : Set Y} {α β : Fin g → Circle → Y} {z : Y}
    {x : Fin g → Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
    {s' : Manifold.VectorFieldClass (𝓡 3) Y'} (hs : IsCarriedBy Φ s s') :
    HeegaardFloer.IsGeneratorSpinClass (Φ '' H₁) (Φ '' H₂) (fun i => Φ ∘ α i)
      (fun j => Φ ∘ β j) (Φ z) (Φ ∘ x) s' ↔
      HeegaardFloer.IsGeneratorSpinClass H₁ H₂ α β z x s := by
  refine ⟨fun h => ?_, fun h => IsGeneratorSpinClass.image Φ h hs⟩
  have h' := IsGeneratorSpinClass.image Φ.symm h (IsCarriedBy.symm Φ hs)
  simpa [Function.comp_def, image_image] using h'

end FloerAnalysis

end
