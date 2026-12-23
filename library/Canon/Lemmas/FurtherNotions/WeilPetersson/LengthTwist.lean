/-
The Weil–Petersson form in lengths and twists.
-/
import Canon.Lemmas.FurtherTheory.LambdaChart
import Canon.Lemmas.FurtherNotions.WeilPetersson.LambdaForm
import Canon.FurtherNotions.WeilPetersson.Form

/-!
# Wolpert's theorem

The Weil–Petersson form comes from the Petersson product of quadratic differentials.  On a surface
with punctures it is `-1/2` times the sum `∑ dℓᵢ ∧ dτᵢ` for the lengths and twists of every pants
decomposition: both are known in the lambda lengths of an ideal triangulation.  The tangent vectors
are the velocities of the maps into the Teichmüller space along which the lengths of all closed
curves are differentiable.

## Main results

* `FurtherNotions.WeilPetersson.weilPeterssonPullback_eq_sideForm`: the sum in lambda lengths.
* `FurtherNotions.WeilPetersson.weilPeterssonPullback_chart`: the sum in the chart of lambda lengths.
* `FurtherNotions.WeilPetersson.differentiableAt_signedLength`: lambda lengths are differentiable along
  such maps.
* `FurtherNotions.WeilPetersson.isForm_weilPeterssonPullback`: Wolpert's theorem.

## See more

* S. Wolpert, *On the Weil–Petersson geometry of the moduli space of curves*, Amer. J. Math. 107
  (1985).
-/

open Topology

namespace FurtherNotions.WeilPetersson

open Teichmuller Teichmuller.Penner

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {j : S → Sbar} {g n : ℕ}
  {F K κ : Type*} [Fintype κ] {V U : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- The sum `∑ dℓᵢ ∧ dτᵢ` along a composite map. -/
theorem weilPeterssonPullback_comp {c : κ → C(Circle, S)} {τ : κ → FiniteAreaSpace S → ℝ}
    {X : V → FiniteAreaSpace S} {f : U → V} {f' : U →L[ℝ] V} {y : U} (hf : HasFDerivAt f f' y)
    (hX : ∀ i, DifferentiableAt ℝ (fun u => FiniteAreaSpace.lengthFunction (c i) (X u)) (f y) ∧
      DifferentiableAt ℝ (fun u => τ i (X u)) (f y)) (v w : U) :
    weilPeterssonPullback c τ (X ∘ f) y v w = weilPeterssonPullback c τ X (f y) (f' v) (f' w) := by
  have key : ∀ h : V → ℝ, DifferentiableAt ℝ h (f y) →
      fderiv ℝ (fun u => h (f u)) y = (fderiv ℝ h (f y)).comp f' := fun h hh =>
    (hh.hasFDerivAt.comp y hf).fderiv
  simp only [weilPeterssonPullback, Function.comp_apply, key _ (hX _).1, key _ (hX _).2,
    ContinuousLinearMap.comp_apply]

/-- A map into the Teichmüller space along which all lengths are differentiable has differentiable
lambda lengths, for horocycles of length one. -/
theorem differentiableAt_signedLength [Finite K] (hS : Surface.IsPuncturedSurface j g n)
    (T : Surface.IdealTriangulation S F K) {X : V → FiniteAreaSpace S} {y : V}
    (hX : ∀ c, DifferentiableAt ℝ (fun u => FiniteAreaSpace.lengthFunction c (X u)) y) :
    DifferentiableAt ℝ (fun u e => DecoratedSpace.signedLength
      (⟨X u, fun _ => ⟨1, one_pos⟩⟩ : DecoratedSpace j) (T.edgeSet e) / 2) y := by
  have := Fintype.ofFinite K
  obtain ⟨-, -, han, -⟩ := exists_homeomorph_lambdaLength hS T
  refine differentiableAt_pi.2 fun e => ?_
  set x : V → DecoratedSpace j := fun u => ⟨X u, fun _ => ⟨1, one_pos⟩⟩
  have hx : ContinuousAt x y := by
    have h1 : IsInducing fun x : DecoratedSpace j => (x.forget, x.horocycleLength) := ⟨rfl⟩
    have h2 : IsInducing fun (x : FiniteAreaSpace S) c => FiniteAreaSpace.lengthFunction c x :=
      ⟨rfl⟩
    exact h1.continuousAt_iff.2 ((h2.continuousAt_iff.2 (continuousAt_pi.2 fun c =>
      (hX c).continuousAt)).prodMk continuousAt_const)
  obtain ⟨k, m, c, q, G, hG, he⟩ := han e (x y)
  have h : DifferentiableAt ℝ
      (fun u => Real.exp (DecoratedSpace.signedLength (x u) (T.edgeSet e) / 2)) y :=
    .congr_of_eventuallyEq (.comp y hG.differentiableAt ((differentiableAt_pi.2 fun i =>
      hX (c i)).prodMk (differentiableAt_const fun _ => (1 : ℝ)))) (hx.eventually he)
  simpa using h.log (Real.exp_pos _).ne'

variable [Fintype F] [Fintype K]

/-- **The sum `∑ dℓᵢ ∧ dτᵢ` in the logarithms of lambda lengths.** -/
theorem weilPeterssonPullback_eq_sideForm (hS : Surface.IsPuncturedSurface j g n)
    (T : Surface.IdealTriangulation S F K) {c : κ → C(Circle, S)} (hc : IsPantsSystem c)
    {aR aL : κ → C(Circle, S)} {τ : κ → FiniteAreaSpace S → ℝ}
    (hτ : ∀ i, IsOrientedTwistFunction j T c i (aR i) (aL i) (τ i))
    {X : V → FiniteAreaSpace S} {y : V} {ξ : V → K → ℝ} {D : V →L[ℝ] K → ℝ}
    (hξ : HasFDerivAt ξ D y) (hX : ∀ᶠ u in 𝓝 y, ∃ x : DecoratedSpace j, X u = x.forget ∧
      ∀ e, DecoratedSpace.signedLength x (T.edgeSet e) / 2 = ξ u e) (v w : V) :
    weilPeterssonPullback c (fun i => twistLength (c i) (τ i)) X y v w =
      -2 * sideForm T.side (D v) (D w) := by
  obtain ⟨-, -, -, h⟩ := FurtherTheory.exists_twistFunction_and_formula_of_pants hS T c hc
  obtain ⟨X₀, hX₀, hform⟩ := h aR aL τ hτ
  set η : V → K → ℝ := fun u e => √2 * Real.exp (ξ u e)
  have hη : HasFDerivAt η (ContinuousLinearMap.pi fun e =>
      η y e • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K => ℝ) e).comp D) y := by
    refine hasFDerivAt_pi.2 fun e => ?_
    refine (((hasFDerivAt_pi'.1 hξ e).exp).const_mul (√2)).congr_fderiv ?_
    ext u
    simp [η, mul_assoc]
  have hlam : ∀ {x : DecoratedSpace j} {u : V},
      (∀ e, DecoratedSpace.signedLength x (T.edgeSet e) / 2 = ξ u e) →
      ∀ e, √(2 * Real.exp (x.signedLength (T.edgeSet e))) = η u e := fun hx e => by
    rw [Real.sqrt_mul zero_le_two, ← Real.exp_half, hx]
  have hgerm : X =ᶠ[𝓝 y] X₀ ∘ η := hX.mono fun u ⟨x, hx, he⟩ => by
    rw [hx, ← hX₀]
    exact congrArg X₀ (funext (hlam he))
  obtain ⟨x, -, he⟩ := hX.self_of_nhds
  obtain ⟨hd, hform⟩ := hform x
  simp only [hlam he] at hd hform
  have hpos : ∀ e, η y e ≠ 0 := fun e => by positivity
  rw [FurtherTheory.weilPeterssonPullback_congr c _ hgerm, weilPeterssonPullback_comp hη hd, hform,
    sideForm]
  simp [hpos]

/-- **The sum `∑ dℓᵢ ∧ dτᵢ` in the chart of lambda lengths** of the decorated space. -/
theorem weilPeterssonPullback_chart (hS : Surface.IsPuncturedSurface j g n)
    (T : Surface.IdealTriangulation S F K) {c : κ → C(Circle, S)} (hc : IsPantsSystem c)
    {aR aL : κ → C(Circle, S)} {τ : κ → FiniteAreaSpace S → ℝ}
    (hτ : ∀ i, IsOrientedTwistFunction j T c i (aR i) (aL i) (τ i))
    {Ψ : OpenPartialHomeomorph (DecoratedSpace j) (K → ℝ)} (hs : Ψ.source = Set.univ)
    (hΨ : ∀ x e, Ψ x e = x.lambdaLength (T.edgeSet e)) (x : DecoratedSpace j) (v w : K → ℝ) :
    weilPeterssonPullback c (fun i => twistLength (c i) (τ i)) (fun y => (Ψ.symm y).forget)
      (Ψ x) v w = -2 * sideForm T.side (v / Ψ x) (w / Ψ x) := by
  have hpos (x : DecoratedSpace j) (e : K) : 0 < Ψ x e := by
    rw [hΨ]
    exact mul_pos (Real.sqrt_pos.2 two_pos) (Real.exp_pos _)
  have hξ : HasFDerivAt (fun (u : K → ℝ) e => Real.log (u e) - Real.log (√2))
      (ContinuousLinearMap.pi fun e =>
        (Ψ x e)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K => ℝ) e) (Ψ x) :=
    hasFDerivAt_pi.2 fun e => ((hasFDerivAt_apply e (Ψ x)).log (hpos x e).ne').sub_const _
  rw [weilPeterssonPullback_eq_sideForm hS T hc hτ hξ]
  · congr 2 <;> ext e <;> simp [div_eq_inv_mul]
  · filter_upwards [Ψ.open_target.mem_nhds (Ψ.map_source (hs ▸ Set.mem_univ x))] with u hu
    refine ⟨Ψ.symm u, rfl, fun e => ?_⟩
    have h : u e = √2 * Real.exp ((Ψ.symm u).signedLength (T.edgeSet e) / 2) :=
      (congrFun (Ψ.right_inv hu) e).symm.trans (hΨ _ e)
    rw [h, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, add_sub_cancel_left]

/-- **Wolpert's theorem.**  On a surface with punctures the Weil–Petersson form, defined by the
Petersson product of quadratic differentials, is `-2` times `∑ dℓᵢ ∧ dτᵢ`, for every pants
decomposition `c` and all its twist coordinates `τ`. -/
theorem isForm_weilPeterssonPullback (hS : Surface.IsPuncturedSurface j g n)
    (T : Surface.IdealTriangulation S F K) {c : κ → C(Circle, S)} (hc : IsPantsSystem c)
    {aR aL : κ → C(Circle, S)} {τ : κ → FiniteAreaSpace S → ℝ}
    (hτ : ∀ i, IsOrientedTwistFunction j T c i (aR i) (aL i) (τ i))
    {X : V → FiniteAreaSpace S} {y : V}
    (hX : ∀ c, DifferentiableAt ℝ (fun u => FiniteAreaSpace.lengthFunction c (X u)) y) :
    IsForm (FurtherTheory.positiveCharts T) X y fun v w =>
      -2 * weilPeterssonPullback c (fun i => twistLength (c i) (τ i)) X y v w := by
  have hξ := (differentiableAt_signedLength hS T hX).hasFDerivAt
  have hx : ∀ᶠ u in 𝓝 y, ∃ x : DecoratedSpace j, X u = x.forget ∧
      ∀ e, DecoratedSpace.signedLength x (T.edgeSet e) / 2 = DecoratedSpace.signedLength
        (⟨X u, fun _ => ⟨1, one_pos⟩⟩ : DecoratedSpace j) (T.edgeSet e) / 2 :=
    .of_forall fun u => ⟨_, rfl, fun _ => rfl⟩
  refine ⟨FurtherTheory.isOrientedAtlas_positiveCharts hS T, ?_⟩
  have h4 (a : ℝ) : -2 * (-2 * a) = 4 * a := by ring
  simpa only [weilPeterssonPullback_eq_sideForm hS T hc hτ hξ hx, h4] using
    exists_dual_sideForm hS T hξ hx

end FurtherNotions.WeilPetersson
