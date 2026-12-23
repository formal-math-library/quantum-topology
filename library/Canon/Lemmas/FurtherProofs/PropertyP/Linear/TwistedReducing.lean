/-
The twisted functions on a framed manifold reduce the operators of Dirac type with symmetry.
-/
import Canon.Lemmas.Manifold.FrameIdentification.Diffeomorph
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Symmetry
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.TwistedSpaces
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Volume
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.FormalAdjoint

/-!
# Twisted functions reduce operators with symmetry

A finite group acts on a framed manifold, preserving the frame, and by isometries `r g` and `s g`
on the values of functions.  If a symbol of Dirac type is compatible with the actions, it commutes
with averaging over the group, and averaging is the orthogonal projection onto the twisted
functions.  So the twisted functions reduce the operator.

## Main definitions

* `FurtherProofs.PropertyP.IsIsometricAction r V₀`: an action by isometries which preserves `V₀`.
* `FurtherProofs.PropertyP.IsTwistedSymbol γ r V₀ s W₀`: a symbol compatible with two actions.
* `FurtherProofs.PropertyP.twistAverage r V₀ f`: the average of the function `f`.

## Main results

* `FurtherProofs.PropertyP.mem_twistedJets_iff`: a jet is twisted if its value is.
* `FurtherProofs.PropertyP.isReducing_twistedLp`: twisted functions reduce the operator.
-/

open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace Quaternion
open Set Manifold MeasureTheory Module Filter
open SeibergWitten (jetValue coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

variable {G : Type*} [Group G]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- An action of the group on values by isometries which preserves the subspace `V₀`. -/
structure IsIsometricAction (r : G → V →L[ℝ] V) (V₀ : Submodule ℝ V) : Prop where
  map_mul (g h : G) (v : V) : r (g * h) v = r g (r h v)
  norm_map (g : G) (v : V) : ‖r g v‖ = ‖v‖
  map_mem (g : G) (v : V) : v ∈ V₀ → r g v ∈ V₀

variable {r : G → V →L[ℝ] V} {V₀ : Submodule ℝ V}

namespace IsIsometricAction

variable (h : IsIsometricAction r V₀)
include h

omit [FiniteDimensional ℝ V] in
theorem inv_apply_apply (g : G) (v : V) : r g⁻¹ (r g v) = v := by
  have h1 : r 1 v - v = 0 := norm_eq_zero.1 (by
    rw [← h.norm_map 1, map_sub, ← h.map_mul, mul_one, sub_self, norm_zero])
  rw [← h.map_mul, inv_mul_cancel, sub_eq_zero.1 h1]

omit [FiniteDimensional ℝ V] in
theorem inner_map_left (g : G) (v w : V) : ⟪r g v, w⟫ = ⟪v, r g⁻¹ w⟫ := by
  have h1 := (LinearIsometry.mk (r g).toLinearMap (h.norm_map g)).inner_map_map v (r g⁻¹ w)
  have h2 := h.inv_apply_apply g⁻¹ w
  rw [inv_inv] at h2
  rw [← h1]
  show _ = ⟪r g v, r g (r g⁻¹ w)⟫
  rw [h2]

/-- The orthogonal projection onto the subspace commutes with the action. -/
theorem starProjection_map (g : G) (v : V) :
    V₀.starProjection (r g v) = r g (V₀.starProjection v) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (h.map_mem g _ (V₀.starProjection_apply_mem v)) fun w hw => ?_
  rw [← map_sub, h.inner_map_left]
  exact (Submodule.mem_orthogonal' V₀ _).1 (V₀.sub_starProjection_mem_orthogonal v) _
    (h.map_mem _ w hw)

end IsIsometricAction

variable {M : Type*} [MulAction G M] [Fintype G]

/-- The average of a function over the group, projected onto the subspace `V₀` of the values. -/
def twistAverage (r : G → V →L[ℝ] V) (V₀ : Submodule ℝ V) (f : M → V) (x : M) : V :=
  (Fintype.card G : ℝ)⁻¹ • ∑ g : G, V₀.starProjection (r g⁻¹ (f (g • x)))

/-- The average is twisted. -/
theorem isCarried_twistAverage (h : IsIsometricAction r V₀) (f : M → V) :
    IsCarried r V₀ (twistAverage r V₀ f) where
  mem x := V₀.smul_mem _ (V₀.sum_mem fun g _ => V₀.starProjection_apply_mem _)
  smul g x := by
    rw [twistAverage, twistAverage, map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun k => ?_
    rw [← h.starProjection_map, ← h.map_mul, Equiv.coe_mulRight, mul_inv_rev, mul_inv_cancel_left,
      mul_smul]

/-- Averaging with conjugate actions commutes with linear maps between them. -/
theorem twistAverage_map {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {s : G → W →L[ℝ] W} {W₀ : Submodule ℝ W} {L : V →L[ℝ] W}
    (hL : ∀ g v, L (r g v) = s g (L v))
    (hL₀ : ∀ v, L (V₀.starProjection v) = W₀.starProjection (L v)) (f : M → V) (x : M) :
    L (twistAverage r V₀ f x) = twistAverage s W₀ (fun y => L (f y)) x := by
  simp only [twistAverage, map_smul, map_sum, hL₀, hL]

/-- Averaging is additive. -/
theorem twistAverage_sum {κ : Type*} (t : Finset κ) (f : κ → M → V) (x : M) :
    ∑ k ∈ t, twistAverage r V₀ (f k) x = twistAverage r V₀ (fun y => ∑ k ∈ t, f k y) x := by
  simp only [twistAverage, ← Finset.smul_sum, map_sum]
  rw [Finset.sum_comm]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x} {q : G → ℍ[ℝ]}

/-- The diffeomorphism given by an element of the group. -/
def IsTwist.diffeomorph (ht : IsTwist e q) (g : G) : M ≃ₘ^∞⟮I, I⟯ M where
  toEquiv := MulAction.toPerm g
  contMDiff_toFun := ht.contMDiff_smul g
  contMDiff_invFun := ht.contMDiff_smul g⁻¹

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [Fintype ι]

/-- Averages of square integrable functions. -/
theorem IsTwist.memLp_twistAverage (ht : IsTwist e q) {f : M → V} (hf : MemLp f 2 (frameVolume e)) :
    MemLp (twistAverage r V₀ f) 2 (frameVolume e) :=
  (memLp_finsetSum Finset.univ fun g _ => (V₀.starProjection ∘L r g⁻¹).comp_memLp'
    (hf.comp_measurePreserving (ht.measurePreserving g))).const_smul (Fintype.card G : ℝ)⁻¹

/-- **Averages of weak derivatives.** -/
theorem IsTwist.isWeakFrameDeriv_twistAverage (ht : IsTwist e q)
    {he : IsLocalFrameOn I E ∞ e univ} {i : ι} {f g : M → V} (hfg : IsWeakFrameDeriv he i f g) :
    IsWeakFrameDeriv he i (twistAverage r V₀ f) (twistAverage r V₀ g) :=
  (isWeakFrameDeriv_finsetSum Finset.univ fun k _ =>
    (isWeakFrameDeriv_comp_diffeomorph (F := ht.diffeomorph k) (fun x i => ht.mfderiv_smul k i x)
      hfg).clm_comp (V₀.starProjection ∘L r k⁻¹)).const_smul (Fintype.card G : ℝ)⁻¹

/-- Averaging does not change the inner products with twisted functions. -/
theorem IsTwist.integral_inner_twistAverage (ht : IsTwist e q) (h : IsIsometricAction r V₀)
    {f w : M → V} (hw : IsCarried r V₀ w)
    (hint : Integrable (fun x => ⟪f x, w x⟫) (frameVolume e)) :
    ∫ x, ⟪twistAverage r V₀ f x, w x⟫ ∂frameVolume e = ∫ x, ⟪f x, w x⟫ ∂frameVolume e := by
  have h1 : ∀ g : G, ∫ x, ⟪f (g • x), w (g • x)⟫ ∂frameVolume e = ∫ x, ⟪f x, w x⟫ ∂frameVolume e :=
    fun g => (ht.measurePreserving g).integral_comp
      (ht.diffeomorph g).toHomeomorph.measurableEmbedding fun x => ⟪f x, w x⟫
  have hi : ∀ g : G, Integrable (fun x => ⟪f (g • x), w (g • x)⟫) (frameVolume e) := fun g =>
    (ht.measurePreserving g).integrable_comp_of_integrable (g := fun x => ⟪f x, w x⟫) hint
  have h2 : ∀ x, ⟪twistAverage r V₀ f x, w x⟫ =
      (Fintype.card G : ℝ)⁻¹ * ∑ g : G, ⟪f (g • x), w (g • x)⟫ := fun x => by
    rw [twistAverage, real_inner_smul_left, sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Submodule.inner_starProjection_left_eq_right, V₀.starProjection_eq_self_iff.2 (hw.mem x),
      h.inner_map_left, inv_inv, hw.smul]
  have hc : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [h2]
  rw [integral_const_mul, integral_finsetSum _ fun g _ => hi g,
    Finset.sum_congr rfl fun g _ => h1 g, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    inv_mul_cancel_left₀ hc]

/-- **Averaging is the orthogonal projection onto the twisted functions.** -/
theorem IsTwist.sub_mem_orthogonal (ht : IsTwist e q) (h : IsIsometricAction r V₀)
    {f f' : Lp V 2 (frameVolume e)} (hf' : f' =ᵐ[frameVolume e] twistAverage r V₀ f) :
    f - f' ∈ (twistedLp r V₀ 2 (frameVolume e))ᗮ := by
  refine (Submodule.mem_orthogonal' _ _).2 ?_
  rintro w ⟨w', hw, hw'⟩
  have hint : Integrable (fun x => ⟪f x, w' x⟫) (frameVolume e) :=
    (L2.integrable_inner f w).congr (by filter_upwards [hw] with x hx; rw [hx])
  have h1 := ht.integral_inner_twistAverage h hw' hint
  rw [inner_sub_left, sub_eq_zero, L2.inner_def, L2.inner_def]
  refine (integral_congr_ae ?_).trans (h1.symm.trans (integral_congr_ae ?_))
  · filter_upwards [hw] with x hx
    rw [hx]
  · filter_upwards [hf', hw] with x h4 h5
    rw [h4, h5]

/-- The average of a jet is a twisted jet. -/
theorem IsTwist.exists_average_jet (ht : IsTwist e q) (h : IsIsometricAction r V₀)
    {he : IsLocalFrameOn I E ∞ e univ} (J : ↥(frameSobolevJets V he)) :
    ∃ J' ∈ twistedJets r V₀ he, ∀ᵐ x ∂frameVolume e,
      J'.1 x = (twistAverage r V₀ (jetValue he V J) x,
        fun i => twistAverage r V₀ (jetDeriv he V i J) x) := by
  set F : M → V × (ι → V) := fun x => (twistAverage r V₀ (jetValue he V J) x,
    fun i => twistAverage r V₀ (jetDeriv he V i J) x)
  have hF : MemLp F 2 (frameVolume e) := memLp_prod_iff.mpr ⟨ht.memLp_twistAverage (Lp.memLp _),
    memLp_pi_iff.mpr fun i => ht.memLp_twistAverage (Lp.memLp _)⟩
  have hFd : ∀ i, IsWeakFrameDeriv he i (fun x => (F x).1) fun x => (F x).2 i := fun i =>
    ht.isWeakFrameDeriv_twistAverage ((J.2 i).congr (coeFn_jetValue he J).symm
      (coeFn_jetDeriv i J).symm)
  refine ⟨sobolevJetOf he F hF hFd, ⟨F, sobolevJetOf_ae he F hF hFd, fun x => ?_, fun g x => ?_⟩,
    sobolevJetOf_ae he F hF hFd⟩
  · exact mem_jetSubspace.2 ⟨(isCarried_twistAverage h _).mem x,
      fun i => (isCarried_twistAverage h _).mem x⟩
  · rw [jetAction_apply]
    exact Prod.ext ((isCarried_twistAverage h _).smul g x)
      (funext fun i => (isCarried_twistAverage h _).smul g x)

omit [Fintype G] [SigmaCompactSpace M] in
/-- The value of a twisted jet is twisted. -/
theorem jetValue_mem_twistedLp {he : IsLocalFrameOn I E ∞ e univ}
    {J : ↥(frameSobolevJets V he)} (hJ : J ∈ twistedJets r V₀ he) :
    jetValue he V J ∈ twistedLp r V₀ 2 (frameVolume e) := by
  obtain ⟨F, hF, hF'⟩ := hJ
  refine ⟨fun x => (F x).1, ?_, fun x => (mem_jetSubspace.1 (hF'.mem x)).1, fun g x => ?_⟩
  · filter_upwards [coeFn_jetValue he J, hF] with x h1 h2
    rw [h1]
    exact congrArg Prod.fst h2
  · exact congrArg Prod.fst (hF'.smul g x)

variable [T2Space M]

/-- **A jet is twisted if its value is.** -/
theorem mem_twistedJets_iff (ht : IsTwist e q) (h : IsIsometricAction r V₀)
    {he : IsLocalFrameOn I E ∞ e univ} (J : ↥(frameSobolevJets V he)) :
    J ∈ twistedJets r V₀ he ↔ jetValue he V J ∈ twistedLp r V₀ 2 (frameVolume e) := by
  refine ⟨jetValue_mem_twistedLp, fun hJ => ?_⟩
  obtain ⟨J', hJ', hval⟩ := ht.exists_average_jet h J
  have h1 : jetValue he V J' =ᵐ[frameVolume e] twistAverage r V₀ (jetValue he V J) := by
    filter_upwards [coeFn_jetValue he J', hval] with x h1 h2
    rw [h1, h2]
  have h2 := ht.sub_mem_orthogonal h h1
  have h3 : jetValue he V J' ∈ twistedLp r V₀ 2 (frameVolume e) :=
    ⟨_, h1, isCarried_twistAverage h _⟩
  have h4 : jetValue he V J - jetValue he V J' = 0 := inner_self_eq_zero.1
    ((Submodule.mem_orthogonal _ _).1 h2 _ (Submodule.sub_mem _ hJ h3))
  rwa [injective_jetValue he (sub_eq_zero.1 h4)]

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {s : G → W →L[ℝ] W} {W₀ : Submodule ℝ W} {γ : ι → V →L[ℝ] W} [DecidableEq ι]

/-- A symbol of Dirac type which commutes with actions on the two spaces of values by isometries,
and maps the two preserved subspaces to each other. -/
structure IsTwistedSymbol (γ : ι → V →L[ℝ] W) (r : G → V →L[ℝ] V) (V₀ : Submodule ℝ V)
    (s : G → W →L[ℝ] W) (W₀ : Submodule ℝ W) : Prop where
  isDiracSymbol : IsDiracSymbol γ
  source : IsIsometricAction r V₀
  target : IsIsometricAction s W₀
  map_map (i : ι) (g : G) (v : V) : γ i (r g v) = s g (γ i v)
  mem_iff (i : ι) (v : V) : γ i v ∈ W₀ ↔ v ∈ V₀

variable [FiniteDimensional ℝ W]

omit [Fintype G] [Fintype ι] in
/-- The symbol of the adjoint operator. -/
theorem IsTwistedSymbol.adjoint (h : IsTwistedSymbol γ r V₀ s W₀) :
    IsTwistedSymbol (fun i => -ContinuousLinearMap.adjoint (γ i)) s W₀ r V₀ where
  isDiracSymbol := h.isDiracSymbol.adjoint
  source := h.target
  target := h.source
  map_map i g w := by
    obtain ⟨v, rfl⟩ := h.isDiracSymbol.surjective i w
    rw [← h.map_map, _root_.neg_apply, _root_.neg_apply, h.isDiracSymbol.adjoint_apply_apply,
      h.isDiracSymbol.adjoint_apply_apply, map_neg]
  mem_iff i w := by
    obtain ⟨v, rfl⟩ := h.isDiracSymbol.surjective i w
    rw [_root_.neg_apply, h.isDiracSymbol.adjoint_apply_apply, neg_mem_iff, h.mem_iff]

omit [Fintype G] [Fintype ι] in
/-- The symbol commutes with the projections onto the subspaces. -/
theorem IsTwistedSymbol.map_starProjection (h : IsTwistedSymbol γ r V₀ s W₀) (i : ι) (v : V) :
    γ i (V₀.starProjection v) = W₀.starProjection (γ i v) := by
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    ((h.mem_iff i _).2 (V₀.starProjection_apply_mem v)) fun w hw => ?_).symm
  obtain ⟨u, rfl⟩ := h.isDiracSymbol.surjective i w
  rw [← map_sub, h.isDiracSymbol.inner_map_map]
  exact (Submodule.mem_orthogonal' V₀ _).1 (V₀.sub_starProjection_mem_orthogonal v) _
    ((h.mem_iff i u).1 hw)

omit [T2Space M] in
/-- **The twisted functions reduce the principal part** of an operator with symmetry. -/
theorem isReducing_twistedLp (ht : IsTwist e q) (h : IsTwistedSymbol γ r V₀ s W₀)
    {he : IsLocalFrameOn I E ∞ e univ} :
    IsReducing (jetValue he V) (diracOperator he γ 0) (twistedLp r V₀ 2 (frameVolume e))
      (twistedLp s W₀ 2 (frameVolume e)) := by
  intro J
  obtain ⟨J', hJ', hval⟩ := ht.exists_average_jet h.source J
  have h1 : jetValue he V J' =ᵐ[frameVolume e] twistAverage r V₀ (jetValue he V J) := by
    filter_upwards [coeFn_jetValue he J', hval] with x h1 h2
    rw [h1, h2]
  have h2 : diracOperator he γ 0 J' =ᵐ[frameVolume e]
      twistAverage s W₀ (diracOperator he γ 0 J) := by
    have h3 : ∀ᵐ x ∂frameVolume e, diracOperator he γ 0 J x = ∑ i, γ i (jetDeriv he V i J x) := by
      filter_upwards [coeFn_diracOperator_zero (γ := γ) J,
        ae_all_iff.2 fun i => coeFn_jetDeriv (he := he) i J] with x h4 h5
      rw [h4]
      exact Finset.sum_congr rfl fun i _ => by rw [h5]
    filter_upwards [coeFn_diracOperator_zero (γ := γ) J', hval, ht.ae_smul
      (p := fun x => diracOperator he γ 0 J x = ∑ i, γ i (jetDeriv he V i J x)) h3] with x h4 h5 h6
    rw [h4, h5]
    simp only [twistAverage_map (fun g v => h.map_map _ g v) (h.map_starProjection _),
      twistAverage_sum]
    simp only [twistAverage, h6]
  exact ⟨J', ⟨_, h1, isCarried_twistAverage h.source _⟩, ht.sub_mem_orthogonal h.source h1,
    ⟨_, h2, isCarried_twistAverage h.target _⟩, ht.sub_mem_orthogonal h.target h2⟩

end FurtherProofs.PropertyP
