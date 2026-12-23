/-
The amplitudes of finite gauge theory in every dimension: uniqueness, equivalent bordisms,
diffeomorphisms and gluing.
-/
import Canon.Lemmas.Bordism.FundamentalCycleGluing
import Canon.Lemmas.Bordism.FundamentalCycleUnique
import Canon.Lemmas.Bordism.GluingBundleIntegral
import Canon.Lemmas.FiniteGauge.BundleIntegralHomeomorph
import Canon.Lemmas.FiniteGauge.CylinderDegree

/-!
# Amplitudes compose under gluing

Let `α` be a cocycle of degree `d + 1` of a finite group.  Every bordism of dimension `d + 1` has
exactly one amplitude, equivalent bordisms have the same one, the amplitude of the bordism of a
diffeomorphism is the transport of states along it, and the amplitude of a gluing of two bordisms
is the composite of their amplitudes.

## Main results

* `Published2.FiniteGauge.eq_of_isAmplitude`: uniqueness.
* `Published2.FiniteGauge.isAmplitude_of_equiv`: equivalent bordisms.
* `Published2.FiniteGauge.apply_eq_of_isAmplitude_ofDiffeo`: the bordism of a diffeomorphism.
* `Published2.FiniteGauge.isAmplitude_comp`: gluing.
-/

open AlgebraicTopology BordismB CategoryTheory groupCohomology FiniteGauge
open scoped Manifold ContDiff

namespace Published2.FiniteGauge

variable {G : Type*} [Group G] [Finite G] {d : ℕ} {α : (Fin (d + 1) → G) → Circle}
  {hα : IsMulCocycleOf (1 : G →* MulAut Circle) α} {S S' S'' : ClosedOrientedManifold d}

/-- Two states with the same values on the fundamental cycles are equal. -/
theorem state_ext {f g : StateSpace α hα S}
    (h : ∀ τ y, Manifold.IsFundamentalCycle S.orientation y → f τ y = g τ y) : f = g :=
  Subtype.ext (funext fun τ => funext fun y => by
    by_cases hy : Manifold.IsFundamentalCycle S.orientation y
    · exact h τ y hy
    · exact (f.2.1 τ y hy).trans (g.2.1 τ y hy).symm)

/-- A bordism has at most one amplitude. -/
theorem eq_of_isAmplitude {W : BordismB S S'} {Φ Ψ : StateSpace α hα S →ₗ[ℂ] StateSpace α hα S'}
    (hΦ : IsAmplitude α hα W Φ) (hΨ : IsAmplitude α hα W Ψ) : Φ = Ψ := by
  refine LinearMap.ext fun f => state_ext fun τ y' hy' => ?_
  obtain ⟨y, hy⟩ := S.exists_isFundamentalCycle
  obtain ⟨w, hw, hb⟩ := W.exists_isFundamentalCycle_boundary_eq hy hy'
  exact (hΦ f τ w y y' hw hy hy' hb).trans (hΨ f τ w y y' hw hy hy' hb).symm

/-- **Equivalent bordisms have the same amplitudes.** -/
theorem isAmplitude_of_equiv {W W' : BordismB S S'} (hW : W.Equiv W')
    {Φ : StateSpace α hα S →ₗ[ℂ] StateSpace α hα S'} (h : IsAmplitude α hα W Φ) :
    IsAmplitude α hα W' Φ := by
  obtain ⟨φ, hφ, ⟨ε, hε, hin⟩, ⟨ε', hε', hout⟩⟩ := hW.symm
  have h0 : (Manifold.halfLineMk 0).1 0 = 0 := by
    have h := Manifold.halfLineCoord_mk 0
    rwa [max_self] at h
  have hin0 : ∀ x : S.carrier, φ (W'.inEnd x) = W.inEnd x := fun x =>
    hin (Manifold.halfLineMk 0, x) (h0.trans_lt hε)
  have hout0 : ∀ x : S'.carrier, φ (W'.outEnd x) = W.outEnd x := fun x =>
    hout (Manifold.halfLineMk 0, x) (h0.trans_lt hε')
  intro f τ' w' y y' hw' hy hy' hb'
  obtain ⟨hw, hb⟩ := isFundamentalCycle_push_of_equiv φ hφ hin0 hout0 hw' hb'
  rw [h f τ' _ y y' hw hy hy' hb]
  let e : W.carrier ≃ₜ W'.carrier := φ.symm.toHomeomorph
  have hes : (e.symm : C(W'.carrier, W.carrier)) = ⟨φ, φ.continuous⟩ := rfl
  have hout' : (e.symm : C(W'.carrier, W.carrier)).comp W'.outEnd = W.outEnd :=
    ContinuousMap.ext hout0
  have hin' : (e.symm : C(W'.carrier, W.carrier)).comp W'.inEnd = W.inEnd :=
    ContinuousMap.ext hin0
  rw [← bundleIntegral_comap_homeomorph e (Set.range W'.outEnd)
    {ρ' : PathTransport W'.carrier G | ρ'.comap W'.outEnd = τ'}
    (fun ρ' => (chainPhase (ρ'.cochain α) w' : ℂ) * f (ρ'.comap W'.inEnd) y)
    (fun ρ' k _ _ hk =>
      amplitude_integrand_gauge_of_eq_one hα W' f w' y y' hy hy' hb' ρ' k hk)]
  have hB : e ⁻¹' Set.range W'.outEnd = Set.range W.outEnd := by
    rw [← hout', ContinuousMap.coe_comp, Set.range_comp]
    exact e.toEquiv.symm.image_eq_preimage_symm _ |>.symm
  have hC : {ρ : PathTransport W.carrier G | ρ.comap (e.symm : C(W'.carrier, W.carrier)) ∈
      {ρ' : PathTransport W'.carrier G | ρ'.comap W'.outEnd = τ'}} =
      {ρ | ρ.comap W.outEnd = τ'} := by
    ext ρ
    change (ρ.comap (e.symm : C(W'.carrier, W.carrier))).comap W'.outEnd = τ' ↔ _
    rw [PathTransport.comap_comap, hout']
    rfl
  rw [hB, hC]
  refine congrArg _ (funext fun ρ => ?_)
  rw [PathTransport.comap_comap, hin', chainPhase_singularChainPush]
  rfl

/-- **The amplitude of the bordism of a diffeomorphism** `f` from `S` to `S'`, the cylinder over
`S` whose outgoing end is read through `f`, transports states along `f`: the value at a path
transport `τ'` and a fundamental cycle `y'` of `S'` is the value of the state at the pull-back of
`τ'` and the image of `y'` under the inverse of `f`. -/
theorem apply_eq_of_isAmplitude_ofDiffeo (f : S.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ S'.carrier)
    (hf : S.orientation.Preserves S'.orientation f)
    {Φ : StateSpace α hα S →ₗ[ℂ] StateSpace α hα S'} (h : IsAmplitude α hα (ofDiffeo f hf) Φ)
    (φ : StateSpace α hα S) (τ' : PathTransport S'.carrier G) {y' : singularChain S'.carrier d}
    (hy' : Manifold.IsFundamentalCycle S'.orientation y') :
    Φ φ τ' y' = φ (τ'.comap ⟨f, f.continuous⟩)
      (singularChainPush d ⟨f.symm, f.symm.continuous⟩ y') := by
  obtain ⟨y, hy⟩ := S.exists_isFundamentalCycle
  obtain ⟨w, hw, hb⟩ := (ofDiffeo f hf).exists_isFundamentalCycle_boundary_eq hy hy'
  rw [h φ τ' w y y' hw hy hy' hb]
  let fc : C(S.carrier, S'.carrier) := ⟨f, f.continuous⟩
  let fs : C(S'.carrier, S.carrier) := ⟨f.symm, f.symm.continuous⟩
  have hfs : fs.comp fc = ContinuousMap.id S.carrier := ContinuousMap.ext f.symm_apply_apply
  have hsf : fc.comp fs = ContinuousMap.id S'.carrier := ContinuousMap.ext f.apply_symm_apply
  have hrange : Set.range (ofDiffeo f hf).outEnd = Set.range (cylinder S).outEnd := by
    change Set.range ((cylinder S).outEnd ∘ f.symm) = _
    exact f.symm.surjective.range_comp _
  have hset : {ρ : PathTransport (cylinder S).carrier G |
        ρ.comap ((cylinder S).outEnd.comp fs) = τ'} =
      {ρ | ρ.comap (cylinder S).outEnd = τ'.comap fc} := by
    ext ρ
    change ρ.comap ((cylinder S).outEnd.comp fs) = τ' ↔ ρ.comap (cylinder S).outEnd = τ'.comap fc
    rw [← PathTransport.comap_comap]
    constructor
    · intro e
      rw [← e, PathTransport.comap_comap, hfs, PathTransport.comap_id]
    · intro e
      rw [e, PathTransport.comap_comap, hsf, PathTransport.comap_id]
  have hb' : singularChainBoundary (cylinder S).carrier (d + 1) w =
      singularChainPush d (cylinder S).outEnd (singularChainPush d fs y') -
        singularChainPush d (cylinder S).inEnd y := by
    rw [← singularChainPush_comp]
    exact hb
  have key := bundleIntegral_cylinder_cochain hα S φ (τ'.comap fc) w y _ hy
    (hy'.push_diffeomorph f.symm (preserves_symm f hf)) hb'
  rw [← hset] at key
  rw [hrange]
  exact key

omit [Finite G] in
/-- The action of a flat bundle on the second of two glued bordisms, under a gauge transformation
that is `1` on the outgoing end: it is divided by the value of the prism cochain on the cycle of
the seam. -/
theorem chainPhase_gauge_of_eq_one (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α)
    (W : BordismB S S') (w : singularChain W.carrier (d + 1)) (y : singularChain S.carrier d)
    (y' : singularChain S'.carrier d) (hy' : Manifold.IsFundamentalCycle S'.orientation y')
    (hb : singularChainBoundary W.carrier (d + 1) w =
      singularChainPush d W.outEnd y' - singularChainPush d W.inEnd y)
    (ρ : PathTransport W.carrier G) (k : W.carrier → G) (hk : ∀ z, k (W.outEnd z) = 1) :
    (chainPhase ((ρ.gauge k).cochain α) w : ℂ) = (chainPhase (ρ.cochain α) w : ℂ) /
      (chainPhase ((ρ.comap W.inEnd).prism α (k ∘ W.inEnd)) y : ℂ) := by
  have e₁ : (ρ.prism α k) ∘ singularSimplexMap d W.inEnd =
      (ρ.comap W.inEnd).prism α (k ∘ W.inEnd) := rfl
  have e₂ : (ρ.prism α k) ∘ singularSimplexMap d W.outEnd =
      (ρ.comap W.outEnd).prism α (fun _ => 1) := by
    change (ρ.comap W.outEnd).prism α (k ∘ W.outEnd) = _
    rw [show k ∘ W.outEnd = fun _ => 1 from funext hk]
  rw [ρ.cochain_gauge hα k, chainPhase_add_left, chainPhase_singularCoboundary, hb,
    chainPhase_sub_right, chainPhase_singularChainPush, chainPhase_singularChainPush, e₁, e₂,
    chainPhase_prism_fun_one hα _ (Manifold.IsFundamentalCycle.boundary_eq_zero hy'), one_div,
    Circle.coe_mul, Circle.coe_inv, div_eq_mul_inv]

/-- **The gluing law.**  The composite of an amplitude of `W₁` and an amplitude of `W₂` is an
amplitude of every gluing of `W₁` and `W₂`. -/
theorem isAmplitude_comp {W₁ : BordismB S S'} {W₂ : BordismB S' S''} {X : BordismB S S''}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier} (hX : IsGluing W₁ W₂ X j₁ j₂)
    {Φ₁ : StateSpace α hα S →ₗ[ℂ] StateSpace α hα S'}
    {Φ₂ : StateSpace α hα S' →ₗ[ℂ] StateSpace α hα S''} (h₁ : IsAmplitude α hα W₁ Φ₁)
    (h₂ : IsAmplitude α hα W₂ Φ₂) : IsAmplitude α hα X (Φ₂ ∘ₗ Φ₁) := by
  intro f τ w y y'' hw hy hy'' hb
  obtain ⟨y', hy'⟩ := S'.exists_isFundamentalCycle
  obtain ⟨w₁, hw₁, hb₁⟩ := W₁.exists_isFundamentalCycle_boundary_eq hy hy'
  obtain ⟨w₂, hw₂, hb₂⟩ := W₂.exists_isFundamentalCycle_boundary_eq hy' hy''
  obtain ⟨hwX, hbX⟩ := hX.isFundamentalCycle hw₁ hw₂ hb₁ hb₂
  obtain ⟨b, hb'⟩ := X.exists_boundary_eq_sub hwX hw (hbX.trans hb.symm)
  -- the action of a bundle on the gluing is the product of the actions on the pieces
  have hphase : ∀ ρ : PathTransport X.carrier G, chainPhase (ρ.cochain α) w =
      chainPhase ((ρ.comap hX.left).cochain α) w₁ *
        chainPhase ((ρ.comap hX.right).cochain α) w₂ := by
    intro ρ
    have e : w = HAdd.hAdd (β := singularChain X.carrier (d + 1))
        (singularChainPush (d + 1) hX.left w₁ + singularChainPush (d + 1) hX.right w₂)
        (singularChainBoundary X.carrier (d + 1 + 1) b) := by
      rw [hb']
      exact (add_sub_cancel _ _).symm
    have e₁ : (ρ.cochain α) ∘ singularSimplexMap (d + 1) hX.left = (ρ.comap hX.left).cochain α :=
      rfl
    have e₂ : (ρ.cochain α) ∘ singularSimplexMap (d + 1) hX.right =
        (ρ.comap hX.right).cochain α := rfl
    rw [e, chainPhase_add_right, chainPhase_add_right, chainPhase_singularChainPush,
      chainPhase_singularChainPush, e₁, e₂, chainPhase_cochain_boundary hα, mul_one]
  have hin : ∀ ρ : PathTransport X.carrier G,
      ρ.comap X.inEnd = (ρ.comap hX.left).comap W₁.inEnd := by
    intro ρ
    rw [← PathTransport.comap_comp]
    exact congrArg _ (ContinuousMap.ext fun x => (hX.inCollar_zero x).symm)
  -- the integrand on the two pieces
  let F : PathTransport W₁.carrier G → PathTransport W₂.carrier G → ℂ := fun ρ₁ ρ₂ =>
    (chainPhase (ρ₂.cochain α) w₂ : ℂ) *
      ((chainPhase (ρ₁.cochain α) w₁ : ℂ) * f (ρ₁.comap W₁.inEnd) y)
  have hF : ∀ (ρ₁ : PathTransport W₁.carrier G) (ρ₂ : PathTransport W₂.carrier G)
      (k₁ : W₁.carrier → G) (k₂ : W₂.carrier → G),
      ρ₁.comap W₁.outEnd = ρ₂.comap W₂.inEnd → ρ₂.comap W₂.outEnd = τ →
      (∀ y, k₁ (W₁.outEnd y) = k₂ (W₂.inEnd y)) → (∀ z, k₂ (W₂.outEnd z) = 1) →
      F (ρ₁.gauge k₁) (ρ₂.gauge k₂) = F ρ₁ ρ₂ := by
    intro ρ₁ ρ₂ k₁ k₂ h₁₂ _ hk hk₂
    change (chainPhase ((ρ₂.gauge k₂).cochain α) w₂ : ℂ) *
        ((chainPhase ((ρ₁.gauge k₁).cochain α) w₁ : ℂ) *
          f ((ρ₁.gauge k₁).comap W₁.inEnd) y) = _
    rw [amplitude_integrand_gauge_eq_prism_mul hα W₁ f w₁ y y' hy hb₁ ρ₁ k₁,
      chainPhase_gauge_of_eq_one hα W₂ w₂ y' y'' hy'' hb₂ ρ₂ k₂ hk₂, h₁₂,
      show k₁ ∘ W₁.outEnd = k₂ ∘ W₂.inEnd from funext hk]
    have hne : ((chainPhase ((ρ₂.comap W₂.inEnd).prism α (k₂ ∘ W₂.inEnd)) y' : Circle) : ℂ) ≠
        0 := Circle.coe_ne_zero _
    change _ = (chainPhase (ρ₂.cochain α) w₂ : ℂ) *
      ((chainPhase (ρ₁.cochain α) w₁ : ℂ) * f (ρ₁.comap W₁.inEnd) y)
    field_simp
  have key := hX.bundleIntegral_eq_bundleIntegral_bundleIntegral τ F hF
  rw [LinearMap.comp_apply, h₂ (Φ₁ f) τ w₂ y' y'' hw₂ hy' hy'' hb₂]
  have hL : ∀ ρ₂ : PathTransport W₂.carrier G,
      (chainPhase (ρ₂.cochain α) w₂ : ℂ) * (Φ₁ f) (ρ₂.comap W₂.inEnd) y' =
        bundleIntegral (Set.range W₁.outEnd) {ρ₁ | ρ₁.comap W₁.outEnd = ρ₂.comap W₂.inEnd}
          fun ρ₁ => F ρ₁ ρ₂ := by
    intro ρ₂
    rw [h₁ f (ρ₂.comap W₂.inEnd) w₁ y y' hw₁ hy hy' hb₁, mul_comm, ← bundleIntegral_mul_const]
    exact congrArg _ (funext fun ρ₁ => mul_comm _ _)
  simp only [hL]
  rw [← key]
  refine congrArg _ (funext fun ρ => ?_)
  change (chainPhase ((ρ.comap hX.right).cochain α) w₂ : ℂ) *
    ((chainPhase ((ρ.comap hX.left).cochain α) w₁ : ℂ) *
      f ((ρ.comap hX.left).comap W₁.inEnd) y) = _
  rw [hphase ρ, hin ρ, Circle.coe_mul]
  ring

section Amplitude

variable (α hα)

/-- The amplitude of a bordism, the only linear map of the state spaces of its ends that satisfies
`FiniteGauge.IsAmplitude`. -/
noncomputable def amplitude (W : BordismB S S') : StateSpace α hα S →ₗ[ℂ] StateSpace α hα S' :=
  (exists_isAmplitude_bordism W).choose

theorem isAmplitude_amplitude (W : BordismB S S') : IsAmplitude α hα W (amplitude α hα W) :=
  (exists_isAmplitude_bordism W).choose_spec

/-- The amplitude of a class of bordisms, which is the amplitude of every bordism in the class. -/
noncomputable def classAmplitude (f : S ⟶ S') : StateSpace α hα S →ₗ[ℂ] StateSpace α hα S' :=
  Quotient.lift (amplitude α hα) (fun W _ h =>
    eq_of_isAmplitude (isAmplitude_of_equiv h (isAmplitude_amplitude α hα W))
      (isAmplitude_amplitude α hα _)) f

variable {α hα}

/-- The amplitude of a class is the map that satisfies `FiniteGauge.IsAmplitude` for a bordism of
the class. -/
theorem classAmplitude_mk_eq {W : BordismB S S'}
    {Φ : StateSpace α hα S →ₗ[ℂ] StateSpace α hα S'} (h : IsAmplitude α hα W Φ) :
    classAmplitude α hα (Hom.mk W) = Φ :=
  eq_of_isAmplitude (isAmplitude_amplitude α hα W) h

/-- The amplitude of an identity is the identity. -/
theorem classAmplitude_id (S : ClosedOrientedManifold d) :
    classAmplitude α hα (𝟙 S) = LinearMap.id :=
  classAmplitude_mk_eq (isAmplitude_cylinder_id S)

/-- The amplitude of a composite is the composite of the amplitudes. -/
theorem classAmplitude_comp (f : S ⟶ S') (g : S' ⟶ S'') :
    classAmplitude α hα (f ≫ g) = classAmplitude α hα g ∘ₗ classAmplitude α hα f := by
  obtain ⟨W₁, W₂, X, j₁, j₂, rfl, rfl, hX, h⟩ := Hom.isComp_comp f g
  exact (congrArg (classAmplitude α hα) hX.symm).trans (classAmplitude_mk_eq
    (isAmplitude_comp h (isAmplitude_amplitude α hα W₁) (isAmplitude_amplitude α hα W₂)))

end Amplitude

end Published2.FiniteGauge
