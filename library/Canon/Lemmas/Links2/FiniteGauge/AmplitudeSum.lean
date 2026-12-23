/-
The amplitudes of finite gauge theory on disjoint unions, in every dimension.
-/
import Canon.Bordism.Monoidal
import Canon.Lemmas.Links2.FiniteGauge.AmplitudeLaws
import Canon.Lemmas.Links2.FiniteGauge.ProductState
import Canon.Published2.FiniteGauge.StateUnit

/-!
# Amplitudes and products of states

The amplitude of a disjoint union of two bordisms sends the product of two states to the product
of their images.  The bordisms attached to the canonical diffeomorphisms of disjoint unions
rearrange the factors of a product of states.

## Main results

* `Published2.FiniteGauge.apply_productState_of_isAmplitude_sum`: the disjoint union of two
  bordisms.
* `Published2.FiniteGauge.classAmplitude_tensor_productState`: the disjoint union of two classes.
* `Published2.FiniteGauge.classAmplitude_sumAssoc`, `classAmplitude_sumComm`,
  `classAmplitude_emptySum`, `classAmplitude_sumEmpty`: the canonical diffeomorphisms.
-/

open AlgebraicTopology BordismB CategoryTheory FiniteGauge
open scoped Manifold ContDiff

namespace Published2.FiniteGauge

section Push

variable {X X' X'' Z Z' : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace X'']
  [TopologicalSpace Z] [TopologicalSpace Z']

/-- The image of a chain of a disjoint union is the sum of the images of its two parts. -/
theorem singularChainPush_sumChainEquiv (n : ℕ) (g : C(X ⊕ X', Z)) (f : C(X, Z)) (f' : C(X', Z))
    (h : ∀ x, g (Sum.inl x) = f x) (h' : ∀ x, g (Sum.inr x) = f' x) (y : singularChain X n)
    (y' : singularChain X' n) :
    singularChainPush n g (sumChainEquiv n (y, y')) =
      HAdd.hAdd (β := singularChain Z n) (singularChainPush n f y) (singularChainPush n f' y') := by
  have e : g.comp ContinuousMap.sumInl = f := ContinuousMap.ext h
  have e' : g.comp ContinuousMap.sumInr = f' := ContinuousMap.ext h'
  change singularChainPush n g (sumChainMap n (y, y')) = _
  rw [sumChainMap_apply, map_add, ← singularChainPush_comp, e, ← singularChainPush_comp, e']

/-- A map of disjoint unions that respects the summands acts on chains summand by summand. -/
theorem singularChainPush_sumMap (n : ℕ) (g : C(X ⊕ X', Z ⊕ Z')) (f : C(X, Z)) (f' : C(X', Z'))
    (h : ∀ x, g (Sum.inl x) = Sum.inl (f x)) (h' : ∀ x, g (Sum.inr x) = Sum.inr (f' x))
    (y : singularChain X n) (y' : singularChain X' n) :
    singularChainPush n g (sumChainEquiv n (y, y')) =
      sumChainEquiv n (singularChainPush n f y, singularChainPush n f' y') := by
  refine (singularChainPush_sumChainEquiv n g (ContinuousMap.sumInl.comp f)
    (ContinuousMap.sumInr.comp f') h h' y y').trans ?_
  rw [singularChainPush_comp, singularChainPush_comp]
  rfl

/-- A pair of chains whose second part is zero is the image of the first part. -/
theorem sumChainEquiv_zero_right (n : ℕ) (y : singularChain X n) :
    sumChainEquiv n (y, (0 : singularChain X' n)) =
      singularChainPush n (ContinuousMap.sumInl : C(X, X ⊕ X')) y := by
  change sumChainMap n (y, 0) = _
  rw [sumChainMap_apply, map_zero, add_zero]

/-- A pair of chains whose first part is zero is the image of the second part. -/
theorem sumChainEquiv_zero_left (n : ℕ) (y : singularChain X' n) :
    sumChainEquiv n ((0 : singularChain X n), y) =
      singularChainPush n (ContinuousMap.sumInr : C(X', X ⊕ X')) y := by
  change sumChainMap n (0, y) = _
  rw [sumChainMap_apply, map_zero, zero_add]

/-- The map that changes the brackets of a disjoint union of three spaces changes the brackets of
the chains. -/
theorem singularChainPush_sumAssoc_symm (n : ℕ) (g : C(X ⊕ (X' ⊕ X''), (X ⊕ X') ⊕ X''))
    (h : ∀ x, g x = (Equiv.sumAssoc X X' X'').symm x) (y : singularChain X n)
    (y' : singularChain X' n) (y'' : singularChain X'' n) :
    singularChainPush n g (sumChainEquiv n (y, sumChainEquiv n (y', y''))) =
      sumChainEquiv n (sumChainEquiv n (y, y'), y'') := by
  have e := singularChainPush_sumChainEquiv n g
    (ContinuousMap.sumInl.comp ContinuousMap.sumInl) (g.comp ContinuousMap.sumInr)
    (fun _ => h _) (fun _ => rfl) y (sumChainEquiv n (y', y''))
  have e' := singularChainPush_sumChainEquiv n (g.comp ContinuousMap.sumInr)
    (ContinuousMap.sumInl.comp ContinuousMap.sumInr) ContinuousMap.sumInr (fun _ => h _)
    (fun _ => h _) y' y''
  change _ = sumChainMap n (sumChainMap n (y, y'), y'')
  rw [e, e', singularChainPush_comp, singularChainPush_comp, sumChainMap_apply, sumChainMap_apply,
    map_add]
  exact (add_assoc _ _ _).symm

end Push

variable {G : Type*} [Group G] [Finite G] {d : ℕ} {α : (Fin (d + 1) → G) → Circle}
  {hα : groupCohomology.IsMulCocycleOf (1 : G →* MulAut Circle) α}
  {S₁ S₂ S₃ S₁' S₂' : ClosedOrientedManifold d}

/-- **The amplitude of a disjoint union** of two bordisms sends the product of two states to the
product of their images under the amplitudes of the bordisms. -/
theorem apply_productState_of_isAmplitude_sum {W₁ : BordismB S₁ S₁'} {W₂ : BordismB S₂ S₂'}
    {Φ₁ : StateSpace α hα S₁ →ₗ[ℂ] StateSpace α hα S₁'}
    {Φ₂ : StateSpace α hα S₂ →ₗ[ℂ] StateSpace α hα S₂'}
    {Ψ : StateSpace α hα (S₁.sum S₂) →ₗ[ℂ] StateSpace α hα (S₁'.sum S₂')}
    (h₁ : IsAmplitude α hα W₁ Φ₁) (h₂ : IsAmplitude α hα W₂ Φ₂) (h : IsAmplitude α hα (W₁.sum W₂) Ψ)
    (f₁ : StateSpace α hα S₁) (f₂ : StateSpace α hα S₂) :
    Ψ (productState f₁ f₂) = productState (Φ₁ f₁) (Φ₂ f₂) := by
  refine state_ext fun τ' y' hy' => ?_
  obtain ⟨⟨y₁', y₂'⟩, rfl⟩ := (sumChainEquiv d).surjective y'
  obtain ⟨hy₁', hy₂'⟩ := isFundamentalCycle_sumChainEquiv.1 hy'
  obtain ⟨y₁, hy₁⟩ := S₁.exists_isFundamentalCycle
  obtain ⟨y₂, hy₂⟩ := S₂.exists_isFundamentalCycle
  obtain ⟨w₁, hw₁, hb₁⟩ := W₁.exists_isFundamentalCycle_boundary_eq hy₁ hy₁'
  obtain ⟨w₂, hw₂, hb₂⟩ := W₂.exists_isFundamentalCycle_boundary_eq hy₂ hy₂'
  have hb : singularChainBoundary (W₁.sum W₂).carrier (d + 1) (sumChainEquiv (d + 1) (w₁, w₂)) =
      singularChainPush d (W₁.sum W₂).outEnd (sumChainEquiv d (y₁', y₂')) -
        singularChainPush d (W₁.sum W₂).inEnd (sumChainEquiv d (y₁, y₂)) := by
    refine (singularChainBoundary_sumChainEquiv w₁ w₂).trans ?_
    have e := singularChainPush_sumMap d (W₁.sum W₂).outEnd W₁.outEnd W₂.outEnd
      (fun _ => rfl) (fun _ => rfl) y₁' y₂'
    have e' := singularChainPush_sumMap d (W₁.sum W₂).inEnd W₁.inEnd W₂.inEnd
      (fun _ => rfl) (fun _ => rfl) y₁ y₂
    refine Eq.trans ?_ (congrArg₂ (· - ·) e e').symm
    rw [hb₁, hb₂]
    exact map_sub (sumChainEquiv d)
      (singularChainPush d W₁.outEnd y₁', singularChainPush d W₂.outEnd y₂')
      (singularChainPush d W₁.inEnd y₁, singularChainPush d W₂.inEnd y₂)
  refine (h (productState f₁ f₂) τ' (sumChainEquiv (d + 1) (w₁, w₂)) (sumChainEquiv d (y₁, y₂))
    (sumChainEquiv d (y₁', y₂')) (hw₁.sum hw₂) (hy₁.sum hy₂) hy' hb).trans ?_
  have A₁ := h₁ f₁ (τ'.comap (ContinuousMap.sumInl : C(S₁'.carrier, (S₁'.sum S₂').carrier)))
    w₁ y₁ y₁' hw₁ hy₁ hy₁' hb₁
  have A₂ := h₂ f₂ (τ'.comap (ContinuousMap.sumInr : C(S₂'.carrier, (S₁'.sum S₂').carrier)))
    w₂ y₂ y₂' hw₂ hy₂ hy₂' hb₂
  refine Eq.trans ?_ ((congrArg₂ (· * ·) A₁ A₂).symm.trans
    (productState_apply (Φ₁ f₁) (Φ₂ f₂) τ' y₁' y₂').symm)
  refine Eq.trans ?_ (bundleIntegral_sum (Set.range W₁.outEnd) (Set.range W₂.outEnd) _ _
    (fun ρ => (chainPhase (ρ.cochain α) w₁ : ℂ) * f₁ (ρ.comap W₁.inEnd) y₁)
    (fun ρ => (chainPhase (ρ.cochain α) w₂ : ℂ) * f₂ (ρ.comap W₂.inEnd) y₂)
    (fun ρ k _ _ hk => amplitude_integrand_gauge_of_eq_one hα W₁ f₁ w₁ y₁ y₁' hy₁ hy₁' hb₁ ρ k hk)
    (fun ρ k _ _ hk => amplitude_integrand_gauge_of_eq_one hα W₂ f₂ w₂ y₂ y₂' hy₂ hy₂' hb₂ ρ k hk)
    (W₁.finite_quotient_gaugeSetoid_outEnd _) (W₂.finite_quotient_gaugeSetoid_outEnd _))
  -- the end, the bundles and the integrand of the disjoint union
  have hB : Set.range (W₁.sum W₂).outEnd =
      Sum.inl '' Set.range W₁.outEnd ∪ Sum.inr '' Set.range W₂.outEnd := by
    ext z
    constructor
    · rintro ⟨x | x, rfl⟩
      · exact Or.inl ⟨_, ⟨x, rfl⟩, rfl⟩
      · exact Or.inr ⟨_, ⟨x, rfl⟩, rfl⟩
    · rintro (⟨_, ⟨x, rfl⟩, rfl⟩ | ⟨_, ⟨x, rfl⟩, rfl⟩)
      · exact ⟨Sum.inl x, rfl⟩
      · exact ⟨Sum.inr x, rfl⟩
  have hC : {ρ : PathTransport (W₁.sum W₂).carrier G | ρ.comap (W₁.sum W₂).outEnd = τ'} =
      {ρ : PathTransport (W₁.carrier ⊕ W₂.carrier) G |
        ρ.comap ⟨Sum.inl, continuous_inl⟩ ∈ {ρ₁ : PathTransport W₁.carrier G |
          ρ₁.comap W₁.outEnd =
            τ'.comap (ContinuousMap.sumInl : C(S₁'.carrier, (S₁'.sum S₂').carrier))} ∧
        ρ.comap ⟨Sum.inr, continuous_inr⟩ ∈ {ρ₂ : PathTransport W₂.carrier G |
          ρ₂.comap W₂.outEnd =
            τ'.comap (ContinuousMap.sumInr : C(S₂'.carrier, (S₁'.sum S₂').carrier))}} := by
    ext ρ
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro ⟨e₁, e₂⟩
      exact (PathTransport.eq_sum_comap (ρ.comap (W₁.sum W₂).outEnd)).trans
        ((congrArg₂ PathTransport.sum e₁ e₂).trans (PathTransport.eq_sum_comap τ').symm)
  rw [hB, hC]
  refine congrArg _ (funext fun ρ => ?_)
  refine (congrArg₂ (fun (z : Circle) (u : ℂ) => (z : ℂ) * u) (chainPhase_cochain_sum ρ w₁ w₂)
    (productState_apply f₁ f₂ (ρ.comap (W₁.sum W₂).inEnd) y₁ y₂)).trans ?_
  rw [Circle.coe_mul, mul_mul_mul_comm]
  rfl

/-- The amplitude of a disjoint union of two classes of bordisms sends the product of two states to
the product of their images. -/
theorem classAmplitude_tensor_productState (f : S₁ ⟶ S₁') (g : S₂ ⟶ S₂') (φ₁ : StateSpace α hα S₁)
    (φ₂ : StateSpace α hα S₂) :
    classAmplitude α hα (Hom.tensor f g) (productState φ₁ φ₂) =
      productState (classAmplitude α hα f φ₁) (classAmplitude α hα g φ₂) := by
  obtain ⟨W, rfl⟩ := Hom.exists_rep f
  obtain ⟨W', rfl⟩ := Hom.exists_rep g
  exact apply_productState_of_isAmplitude_sum (isAmplitude_amplitude α hα W)
    (isAmplitude_amplitude α hα W') (isAmplitude_amplitude α hα _) φ₁ φ₂

/-- The value of a state, moved along a diffeomorphism, on a fundamental cycle. -/
theorem classAmplitude_ofDiffeo_apply (f : S₁.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ S₁'.carrier)
    (hf : S₁.orientation.Preserves S₁'.orientation f) (φ : StateSpace α hα S₁)
    (τ' : PathTransport S₁'.carrier G) {y' : singularChain S₁'.carrier d}
    (hy' : Manifold.IsFundamentalCycle S₁'.orientation y') :
    classAmplitude α hα (Hom.ofDiffeo f hf) φ τ' y' = φ (τ'.comap ⟨f, f.continuous⟩)
      (singularChainPush d ⟨f.symm, f.symm.continuous⟩ y') :=
  apply_eq_of_isAmplitude_ofDiffeo f hf (isAmplitude_amplitude α hα _) φ τ' hy'

section Diffeomorphisms

open ClosedOrientedManifold

/-- The diffeomorphism that exchanges two summands exchanges the factors of a product of states. -/
theorem classAmplitude_sumComm (φ₁ : StateSpace α hα S₁) (φ₂ : StateSpace α hα S₂) :
    classAmplitude α hα (Hom.ofDiffeo (sumComm S₁ S₂) (preserves_sumComm S₁ S₂))
      (productState φ₁ φ₂) = productState φ₂ φ₁ := by
  refine state_ext fun τ' y' hy' => ?_
  obtain ⟨⟨y₂, y₁⟩, rfl⟩ := (sumChainEquiv d).surjective y'
  refine (classAmplitude_ofDiffeo_apply _ _ _ τ' hy').trans ?_
  have e : singularChainPush d ⟨(sumComm S₁ S₂).symm, (sumComm S₁ S₂).symm.continuous⟩
      (sumChainEquiv d (y₂, y₁)) = sumChainEquiv d (y₁, y₂) :=
    (singularChainPush_sumChainEquiv d _ ContinuousMap.sumInr ContinuousMap.sumInl (fun _ => rfl)
      (fun _ => rfl) y₂ y₁).trans (add_comm _ _)
  rw [e]
  refine (productState_apply φ₁ φ₂ _ y₁ y₂).trans ?_
  refine Eq.trans ?_ (productState_apply φ₂ φ₁ τ' y₂ y₁).symm
  exact mul_comm _ _

/-- The associativity diffeomorphism changes the brackets of a product of states. -/
theorem classAmplitude_sumAssoc (φ₁ : StateSpace α hα S₁) (φ₂ : StateSpace α hα S₂)
    (φ₃ : StateSpace α hα S₃) :
    classAmplitude α hα (Hom.ofDiffeo (sumAssoc S₁ S₂ S₃) (preserves_sumAssoc S₁ S₂ S₃))
      (productState (productState φ₁ φ₂) φ₃) = productState φ₁ (productState φ₂ φ₃) := by
  refine state_ext fun τ' y' hy' => ?_
  obtain ⟨⟨y₁, y₂₃⟩, rfl⟩ := (sumChainEquiv d).surjective y'
  obtain ⟨⟨y₂, y₃⟩, rfl⟩ := (sumChainEquiv d).surjective y₂₃
  refine (classAmplitude_ofDiffeo_apply _ _ _ τ' hy').trans ?_
  have e : singularChainPush d
      ⟨(sumAssoc S₁ S₂ S₃).symm, (sumAssoc S₁ S₂ S₃).symm.continuous⟩
      (sumChainEquiv d (y₁, sumChainEquiv d (y₂, y₃))) =
        sumChainEquiv d (sumChainEquiv d (y₁, y₂), y₃) :=
    singularChainPush_sumAssoc_symm d _ (fun _ => rfl) y₁ y₂ y₃
  rw [e]
  refine (productState_apply (productState φ₁ φ₂) φ₃ _ (sumChainEquiv d (y₁, y₂)) y₃).trans ?_
  refine Eq.trans ?_ (productState_apply φ₁ (productState φ₂ φ₃) τ' y₁
    (sumChainEquiv d (y₂, y₃))).symm
  refine (congrArg (· * _) (productState_apply φ₁ φ₂ _ y₁ y₂)).trans ?_
  refine Eq.trans ?_ (congrArg (_ * ·) (productState_apply φ₂ φ₃ _ y₂ y₃).symm)
  exact mul_assoc _ _ _

/-- The diffeomorphism `∅ ⊔ S ≃ S` sends the product of a constant function and a state to the
multiple of the state. -/
theorem classAmplitude_emptySum (z : ℂ) (φ : StateSpace α hα S₁) :
    classAmplitude α hα (Hom.ofDiffeo (emptySum S₁) (preserves_emptySum S₁))
      (productState (stateUnitEquiv α hα (empty d) z) φ) = z • φ := by
  refine state_ext fun τ' y' hy' => (classAmplitude_ofDiffeo_apply _ _ _ τ' hy').trans ?_
  have e : singularChainPush d ⟨(emptySum S₁).symm, (emptySum S₁).symm.continuous⟩ y' =
      sumChainEquiv d ((0 : singularChain (empty d).carrier d), y') :=
    (sumChainEquiv_zero_left d y').symm
  rw [e]
  exact productState_apply (stateUnitEquiv α hα (empty d) z) φ _ 0 y'

/-- The diffeomorphism `S ⊔ ∅ ≃ S` sends the product of a state and a constant function to the
multiple of the state. -/
theorem classAmplitude_sumEmpty (φ : StateSpace α hα S₁) (z : ℂ) :
    classAmplitude α hα (Hom.ofDiffeo (sumEmpty S₁) (preserves_sumEmpty S₁))
      (productState φ (stateUnitEquiv α hα (empty d) z)) = z • φ := by
  refine state_ext fun τ' y' hy' => (classAmplitude_ofDiffeo_apply _ _ _ τ' hy').trans ?_
  have e : singularChainPush d ⟨(sumEmpty S₁).symm, (sumEmpty S₁).symm.continuous⟩ y' =
      sumChainEquiv d (y', (0 : singularChain (empty d).carrier d)) :=
    (sumChainEquiv_zero_right d y').symm
  rw [e]
  exact (productState_apply φ (stateUnitEquiv α hα (empty d) z) _ y' 0).trans (mul_comm _ _)

end Diffeomorphisms

end Published2.FiniteGauge
