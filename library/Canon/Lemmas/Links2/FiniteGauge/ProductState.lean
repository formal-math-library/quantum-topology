import Canon.Lemmas.Covering.TransportPrismMul
import Canon.Lemmas.FiniteGauge.BundleIntegralSum
import Canon.Published2.FiniteGauge.ProductState

/-!
# Products of states span the states of a disjoint union

For the inner products of the state spaces, products of states satisfy
`⟪f f', g g'⟫ = ⟪f, g⟫ ⟪f', g'⟫`, and every state of the disjoint union is a sum of products.
-/

namespace Published2.FiniteGauge

open _root_.FiniteGauge AlgebraicTopology BordismB
open scoped ComplexConjugate InnerProductSpace Manifold

variable {G : Type*} [Group G] [Finite G] {d : ℕ} {α : (Fin (d + 1) → G) → Circle}
  {hα : groupCohomology.IsMulCocycleOf (1 : G →* MulAut Circle) α} {Y Y' : ClosedOrientedManifold d}

private theorem conj_circle_mul_mul (z : Circle) (u v : ℂ) :
    conj (z * u) * (z * v) = conj u * v := by
  have h : conj (z : ℂ) * z = 1 := by
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
  rw [map_mul, mul_mul_mul_comm, h, one_mul]

/-- The product of the values of two states does not depend on the fundamental cycle. -/
theorem conj_mul_eq_of_isFundamentalCycle (f f' : StateSpace α hα Y) (τ : PathTransport Y.carrier G)
    {y y' : singularChain Y.carrier d} (hy : Manifold.IsFundamentalCycle Y.orientation y)
    (hy' : Manifold.IsFundamentalCycle Y.orientation y') :
    conj (f τ y') * f' τ y' = conj (f τ y) * f' τ y := by
  obtain ⟨a, ha⟩ := Manifold.IsFundamentalCycle.exists_boundary_eq_sub hy hy'
  have h₁ := f.2.2.2 τ y a hy
  have h₂ := f'.2.2.2 τ y a hy
  rw [ha, add_sub_cancel] at h₁ h₂
  rw [h₁, h₂, conj_circle_mul_mul]

/-- The inner product of two states, on any fundamental cycle. -/
theorem inner_eq_bundleIntegral (f f' : StateSpace α hα Y) {y : singularChain Y.carrier d}
    (hy : Manifold.IsFundamentalCycle Y.orientation y) :
    ⟪f, f'⟫_ℂ = bundleIntegral ∅ Set.univ fun τ => conj (f τ y) * f' τ y :=
  congrArg (bundleIntegral ∅ Set.univ) (funext fun τ =>
    conj_mul_eq_of_isFundamentalCycle f f' τ hy (isFundamentalCycle_stateCycle Y))

/-- The product of the values of two states does not change under gauge transformations. -/
theorem conj_mul_gauge (f f' : StateSpace α hα Y) (τ : PathTransport Y.carrier G)
    (h : Y.carrier → G) {y : singularChain Y.carrier d}
    (hy : Manifold.IsFundamentalCycle Y.orientation y) :
    conj (f (τ.gauge h) y) * f' (τ.gauge h) y = conj (f τ y) * f' τ y := by
  have h₁ := f.2.2.1 τ h y hy
  have h₂ := f'.2.2.1 τ h y hy
  rw [h₁, h₂, conj_circle_mul_mul]

/-- The value of a product of states at the sum of two chains. -/
theorem productState_apply (f : StateSpace α hα Y) (f' : StateSpace α hα Y')
    (τ : PathTransport (Y.carrier ⊕ Y'.carrier) G) (y : singularChain Y.carrier d)
    (y' : singularChain Y'.carrier d) :
    productState f f' τ (sumChainEquiv d (y, y')) =
      f (τ.comap ContinuousMap.sumInl) y * f' (τ.comap ContinuousMap.sumInr) y' := by
  change f _ ((sumChainEquiv d).symm _).1 * f' _ ((sumChainEquiv d).symm _).2 = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

/-- The inner product of two products of states is the product of the inner products. -/
theorem inner_productState (f g : StateSpace α hα Y) (f' g' : StateSpace α hα Y') :
    ⟪productState f f', productState g g'⟫_ℂ = ⟪f, g⟫_ℂ * ⟪f', g'⟫_ℂ := by
  have hy := isFundamentalCycle_stateCycle Y
  have hy' := isFundamentalCycle_stateCycle Y'
  have hs : Manifold.IsFundamentalCycle (Y.sum Y').orientation
      (sumChainEquiv d (stateCycle Y, stateCycle Y')) := hy.sum hy'
  rw [inner_eq_bundleIntegral _ _ hy, inner_eq_bundleIntegral _ _ hy',
    inner_eq_bundleIntegral _ _ hs]
  have h := bundleIntegral_sum ∅ ∅ Set.univ Set.univ
    (fun τ => conj (f τ (stateCycle Y)) * g τ (stateCycle Y))
    (fun τ => conj (f' τ (stateCycle Y')) * g' τ (stateCycle Y'))
    (fun τ k _ _ _ => conj_mul_gauge f g τ k hy) (fun τ k _ _ _ => conj_mul_gauge f' g' τ k hy')
    (finite_quotient_gaugeSetoid_closedOrientedManifold Y)
    (finite_quotient_gaugeSetoid_closedOrientedManifold Y')
  simp only [Set.image_empty, Set.union_self, Set.mem_univ, and_self, Set.ofPred_true] at h
  rw [← h]
  refine congrArg (bundleIntegral ∅ Set.univ) (funext fun τ => ?_)
  refine (congrArg₂ (fun u v : ℂ => conj u * v) (productState_apply f f' τ _ _)
    (productState_apply g g' τ _ _)).trans ?_
  rw [map_mul, mul_mul_mul_comm]
  rfl

private theorem apply_gauge_sum (g : StateSpace α hα (Y.sum Y')) (τ : PathTransport Y.carrier G)
    (τ' : PathTransport Y'.carrier G) (h : Y.carrier → G) (h' : Y'.carrier → G)
    {y : singularChain Y.carrier d} {y' : singularChain Y'.carrier d}
    (hy : Manifold.IsFundamentalCycle Y.orientation y)
    (hy' : Manifold.IsFundamentalCycle Y'.orientation y') :
    g (PathTransport.sum (τ.gauge h) (τ'.gauge h')) (sumChainEquiv d (y, y')) =
      chainPhase (τ.prism α h) y * chainPhase (τ'.prism α h') y' *
        g (PathTransport.sum τ τ') (sumChainEquiv d (y, y')) := by
  have h₁ := g.2.2.1 (PathTransport.sum τ τ') (Sum.elim h h') _
    (isFundamentalCycle_sumChainEquiv.2 ⟨hy, hy'⟩)
  have h₂ := chainPhase_prism_sum (α := α) (PathTransport.sum τ τ') (Sum.elim h h') y y'
  have h₃ := PathTransport.sum_gauge τ τ' (Sum.elim h h')
  rw [PathTransport.sum_comap_sumInl, PathTransport.sum_comap_sumInr] at h₂
  rw [← Circle.coe_mul]
  refine (congrArg (fun ρ => g ρ (sumChainEquiv d (y, y'))) h₃.symm).trans (h₁.trans ?_)
  exact congrArg (fun z : Circle => (z : ℂ) * _) h₂


private theorem apply_add_boundary_sum (g : StateSpace α hα (Y.sum Y'))
    (τ : PathTransport Y.carrier G) (τ' : PathTransport Y'.carrier G)
    {y : singularChain Y.carrier d} {y' : singularChain Y'.carrier d}
    (hy : Manifold.IsFundamentalCycle Y.orientation y)
    (hy' : Manifold.IsFundamentalCycle Y'.orientation y') (a : singularChain Y.carrier (d + 1))
    (a' : singularChain Y'.carrier (d + 1)) :
    g (PathTransport.sum τ τ') (sumChainEquiv d
        (HAdd.hAdd (β := singularChain Y.carrier d) y (singularChainBoundary Y.carrier (d + 1) a),
          HAdd.hAdd (β := singularChain Y'.carrier d) y'
            (singularChainBoundary Y'.carrier (d + 1) a'))) =
      chainPhase (τ.cochain α) a * chainPhase (τ'.cochain α) a' *
        g (PathTransport.sum τ τ') (sumChainEquiv d (y, y')) := by
  have h₁ := g.2.2.2 (PathTransport.sum τ τ') _ (sumChainEquiv (d + 1) (a, a'))
    (isFundamentalCycle_sumChainEquiv.2 ⟨hy, hy'⟩)
  have h₂ := chainPhase_cochain_sum (α := α) (PathTransport.sum τ τ') a a'
  have h₃ := singularChainBoundary_sumChainEquiv a a'
  rw [PathTransport.sum_comap_sumInl, PathTransport.sum_comap_sumInr] at h₂
  rw [← Circle.coe_mul]
  refine (congrArg (g (PathTransport.sum τ τ')) ?_).trans (h₁.trans ?_)
  · refine (map_add (sumChainEquiv d) (y, y') (singularChainBoundary Y.carrier (d + 1) a,
      singularChainBoundary Y'.carrier (d + 1) a')).trans ?_
    exact congrArg (HAdd.hAdd (sumChainEquiv d (y, y'))) h₃.symm
  · exact congrArg (fun z : Circle => (z : ℂ) * _) h₂

omit [Finite G] in
private theorem chainPhase_prism_one (τ : PathTransport Y.carrier G) {y : singularChain Y.carrier d}
    (hα : groupCohomology.IsMulCocycleOf (1 : G →* MulAut Circle) α)
    (hy : Manifold.IsFundamentalCycle Y.orientation y) :
    chainPhase (τ.prism α fun _ => 1) y = 1 :=
  τ.linearCombination_prism_one hα hy.boundary_eq_zero

/-- The state of `Y` whose value at a transport `τ` and a chain `y` is the value of a state of the
disjoint union of `Y` and `Y'` at the pairs of `τ` and `τ'` and of `y` and `y'`. -/
private noncomputable def slice (g : StateSpace α hα (Y.sum Y')) (τ' : PathTransport Y'.carrier G)
    (y' : singularChain Y'.carrier d) : StateSpace α hα Y :=
  ⟨fun τ y => g (PathTransport.sum τ τ') (sumChainEquiv d (y, y')), by
    by_cases hy' : Manifold.IsFundamentalCycle Y'.orientation y'
    · refine ⟨fun τ y hy => ?_, fun τ h y hy => ?_, fun τ y a hy => ?_⟩
      · exact g.2.1 _ _ fun h => hy (isFundamentalCycle_sumChainEquiv.1 h).1
      · have h₁ := apply_gauge_sum g τ τ' h (fun _ => 1) hy hy'
        rwa [chainPhase_prism_one τ' hα hy', Circle.coe_one, mul_one, τ'.gauge_one] at h₁
      · have h₁ := apply_add_boundary_sum g τ τ' hy hy' a 0
        rw [chainPhase_zero_right, Circle.coe_one, mul_one, map_zero] at h₁
        exact (congrArg (fun z => g _ (sumChainEquiv d (_, z))) (add_zero y').symm).trans h₁
    · have h : (fun τ y => g (PathTransport.sum τ τ') (sumChainEquiv d (y, y'))) =
          (0 : PathTransport Y.carrier G → singularChain Y.carrier d → ℂ) :=
        funext fun τ => funext fun y =>
          g.2.1 _ _ fun h => hy' (isFundamentalCycle_sumChainEquiv.1 h).2
      exact h ▸ (stateSubmodule α Y).zero_mem⟩

/-- The state space of a closed manifold has finite dimension. -/
instance finiteDimensional_stateSpace : FiniteDimensional ℂ (StateSpace α hα Y) := by
  have := finite_quotient_gaugeSetoid_closedOrientedManifold (G := G) Y
  let L : StateSpace α hα Y →ₗ[ℂ] (Quotient (gaugeSetoid (∅ : Set Y.carrier)
      (Set.univ : Set (PathTransport Y.carrier G))) → ℂ) :=
    { toFun f c := f c.out.1 (stateCycle Y)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  exact FiniteDimensional.of_injective L <| (injective_iff_map_eq_zero L).2 fun f hf =>
    eq_zero_of_forall_out_apply_eq_zero (isFundamentalCycle_stateCycle Y) (congrFun hf)

private theorem ext_state {f f' : StateSpace α hα Y} (h : ∀ τ y,
    Manifold.IsFundamentalCycle Y.orientation y → f τ y = f' τ y) : f = f' := by
  refine Subtype.ext (funext fun τ => funext fun y => ?_)
  by_cases hy : Manifold.IsFundamentalCycle Y.orientation y
  · exact h τ y hy
  · exact (f.2.1 τ y hy).trans (f'.2.1 τ y hy).symm

/-- The state of `Y'` whose value at a transport and a chain is the value of a linear form at the
slice of a state of the disjoint union. -/
private noncomputable def contract (l : StateSpace α hα Y →ₗ[ℂ] ℂ)
    (g : StateSpace α hα (Y.sum Y')) : StateSpace α hα Y' :=
  ⟨fun τ' y' => l (slice g τ' y'), by
    refine ⟨fun τ' y' hy' => ?_, fun τ' h' y' hy' => ?_, fun τ' y' a' hy' => ?_⟩
    · have h : slice g τ' y' = 0 := ext_state fun τ y _ =>
        g.2.1 _ _ fun h => hy' (isFundamentalCycle_sumChainEquiv.1 h).2
      exact (congrArg l h).trans (map_zero l)
    · have h : slice g (τ'.gauge h') y' = (chainPhase (τ'.prism α h') y' : ℂ) • slice g τ' y' :=
        ext_state fun τ y hy => by
          have h₁ := apply_gauge_sum g τ τ' (fun _ => 1) h' hy hy'
          rwa [chainPhase_prism_one τ hα hy, Circle.coe_one, one_mul, τ.gauge_one] at h₁
      exact (congrArg l h).trans (map_smul l _ _)
    · have h : slice g τ' (HAdd.hAdd (β := singularChain Y'.carrier d) y'
          (singularChainBoundary Y'.carrier (d + 1) a')) =
            (chainPhase (τ'.cochain α) a' : ℂ) • slice g τ' y' :=
        ext_state fun τ y hy => by
          have h₁ := apply_add_boundary_sum g τ τ' hy hy' 0 a'
          rw [chainPhase_zero_right, Circle.coe_one, one_mul, map_zero] at h₁
          exact (congrArg (fun z => g _ (sumChainEquiv d (z, _))) (add_zero y).symm).trans h₁
      exact (congrArg l h).trans (map_smul l _ _)⟩

/-- The value of a state at a transport and a chain, as a linear form. -/
private noncomputable def value (τ : PathTransport Y.carrier G) (y : singularChain Y.carrier d) :
    StateSpace α hα Y →ₗ[ℂ] ℂ where
  toFun f := f τ y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Every state of a disjoint union is a sum of products of states. -/
theorem exists_eq_sum_productState {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℂ (StateSpace α hα Y)) (g : StateSpace α hα (Y.sum Y')) :
    ∃ c : ι → StateSpace α hα Y', g = ∑ i, productState (b i) (c i) := by
  refine ⟨fun i => contract (b.coord i) g, ext_state fun τ y _ => ?_⟩
  obtain ⟨⟨y, y'⟩, rfl⟩ := (sumChainEquiv d).surjective y
  change value τ _ g = value τ _ _
  set τ₁ : PathTransport Y.carrier G :=
    PathTransport.comap τ (ContinuousMap.sumInl : C(Y.carrier, Y.carrier ⊕ Y'.carrier))
  set τ₂ : PathTransport Y'.carrier G :=
    PathTransport.comap τ (ContinuousMap.sumInr : C(Y'.carrier, Y.carrier ⊕ Y'.carrier))
  have h₁ : value τ (sumChainEquiv d (y, y')) g = value τ₁ y (slice g τ₂ y') :=
    congrArg (fun ρ => g ρ (sumChainEquiv d (y, y')))
      (PathTransport.eq_sum_comap (X := Y.carrier) (Y := Y'.carrier) τ)
  have h₂ : ∀ i, value τ (sumChainEquiv d (y, y')) (productState (b i) (contract (b.coord i) g)) =
      b.coord i (slice g τ₂ y') * value τ₁ y (b i) := fun i =>
    (productState_apply (b i) (contract (b.coord i) g) τ y y').trans (mul_comm _ _)
  rw [map_sum, Finset.sum_congr rfl fun i _ => h₂ i, h₁]
  conv_lhs => rw [← b.sum_repr (slice g τ₂ y'), map_sum]
  simp

end Published2.FiniteGauge
