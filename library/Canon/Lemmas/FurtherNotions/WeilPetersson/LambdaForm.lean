/-
The Weil–Petersson form in lambda lengths.
-/
import Canon.Lemmas.FurtherTheory.PositiveCharts
import Canon.Lemmas.FurtherNotions.WeilPetersson.CoMetric
import Canon.Lemmas.FurtherNotions.WeilPetersson.Crossings
import Canon.Lemmas.FurtherNotions.WeilPetersson.Lengths
import Canon.Lemmas.FurtherNotions.WeilPetersson.PoincareSeries
import Canon.Lemmas.FurtherNotions.WeilPetersson.Spanning
import Canon.Lemmas.FurtherNotions.WeilPetersson.Unfolding
import Canon.Lemmas.Teichmuller.Penner.WPFaceOrder
import Canon.Lemmas.Teichmuller.Penner.WPLiftFaces

/-!
# The Weil–Petersson form in lambda lengths

The Weil–Petersson form comes from the Petersson product of quadratic differentials.  In the
logarithms of the lambda lengths of an ideal triangulation it is the sum over the triangles of the
wedges of their sides.

The proof goes through closed geodesics.  The twist along a closed geodesic `g` changes the lengths
of the others by the imaginary parts of the periods of the quadratic differential of `g`, so this
differential is, up to a factor, dual to the twist.  Its product with any other quadratic
differential is the period of that one along `g`.  So the form of a twist and another vector is the
derivative of the length of `g`, which is also the value of the sum of wedges.  Every vector is a
sum of twists and a vector that changes no length.

## Main results

* `FurtherNotions.WeilPetersson.exists_dual_sideForm`: the form in the logarithms of lambda lengths.
* `FurtherNotions.WeilPetersson.exists_dual_of_forget`: the form in lambda lengths.

## See more

* S. Wolpert, Ann. of Math. 117 (1983), 207–234.
* R. Penner, J. Differential Geom. 35 (1992), 559–608.
-/

open UpperHalfPlane MeasureTheory Topology Filter
open scoped MatrixGroups ModularForm ComplexConjugate ContDiff

noncomputable section

namespace FurtherNotions.WeilPetersson

open Teichmuller Teichmuller.Penner FareySet FareySet.IdealTriangulation FareySet.Developing

section CoMetric

variable {S : Type*} [TopologicalSpace S] {p : ℍ → S}

/-- The Petersson product with a combination of bounded quadratic differentials. -/
theorem coMetric_smul_sum (hp : IsFiniteAreaUniformization p) {φ : QuadraticDifferential p}
    {C : ℝ} (hφ : ∀ z, ‖φ z‖ * z.im ^ 2 ≤ C) {m : ℕ} {ψ : Fin m → QuadraticDifferential p}
    (hψ : ∀ k, ∃ C, ∀ z, ‖ψ k z‖ * z.im ^ 2 ≤ C) (a : ℂ) (t : Fin m → ℝ) :
    coMetric p φ (a • ∑ k, (t k : ℂ) • ψ k) = conj a * ∑ k, t k * coMetric p φ (ψ k) := by
  choose C' hψ using hψ
  simp only [coMetric_eq]
  rw [Finset.mul_sum]
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun k _ =>
    (((integrableOn_petersson hp hφ (hψ k)).const_mul (t k : ℂ)).const_mul (conj a))]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp [petersson, Finset.sum_mul, Finset.mul_sum, mul_assoc]

end CoMetric

/-- **The holonomy of a model** gives matrices for its deck transformations. -/
theorem isMatrixSystem_slHolonomy {G C E S Sbar ι : Type*} [Group G]
    [CircularOrder C] [MulAction G C] [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
    [TopologicalSpace S] [TopologicalSpace Sbar] {p : E → S} {cusp : C → Filter E}
    {T : FareySet.IdealTriangulation G p cusp ι} {B : BaseFace T} {j : S → Sbar}
    {ρ : G → (ι → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} {hdet : ∀ g y, (ρ g y).det = 1} {y : ι → ℝ}
    {Φ : E ≃ₜ ℍ} {Δ : Subgroup SL(2, ℝ)} (hM : IsDeckModel T B j hdet y Φ Δ) :
    IsMatrixSystem (slHolonomy hdet y) (deckGroup (p ∘ Φ.symm)) where
  mem a := (mem_deckGroup_iff hM).2 ⟨a, .inl rfl⟩
  exists_eq _ h := (mem_deckGroup_iff hM).1 h
  mul a b := eq_or_eq_neg_of_forall_smul fun z => by rw [hM.holonomy_mul_smul, mul_smul]
  eq_one a h := by
    refine hM.eq_of_smul_eq (z := I) ?_
    rw [← Φ.apply_symm_apply I, ← hM.map_smul 1, one_smul]
    rcases h with h | h <;> simp [h, neg_smul_eq]

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {j : S → Sbar} {g₀ k₀ : ℕ}
  {F K : Type*} [Fintype F] [Fintype K]

/-- **The Weil–Petersson form in the logarithms of lambda lengths**: the duals of the tangent
vectors and the imaginary parts of their products, which are four times the values of the form of
the triangulation. -/
theorem exists_dual_sideForm (hS : Surface.IsPuncturedSurface j g₀ k₀)
    (Tri : Surface.IdealTriangulation S F K) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : V → FiniteAreaSpace S} {y : V} {ξ : V → K → ℝ} {D : V →L[ℝ] K → ℝ}
    (hξ : HasFDerivAt ξ D y) (hX : ∀ᶠ u in 𝓝 y, ∃ x : DecoratedSpace j, X u = x.forget ∧
      ∀ e, DecoratedSpace.signedLength x (Tri.edgeSet e) / 2 = ξ u e) :
    ∃ (p : ℍ → S) (hp : IsFiniteAreaUniformization p) (ψ : V → QuadraticDifferential p),
      FiniteAreaSpace.mk p hp = X y ∧
      (∀ e ∈ FurtherTheory.positiveCharts Tri, ∀ z : ℍ, p z ∈ e.source →
        IsOrientationPreservingAt (e ∘ p ∘ ofComplex) z) ∧
      (∀ v, IsDual X y v p (ψ v)) ∧
      ∀ v w, 4 * sideForm Tri.side (D v) (D w) = (coMetric p (ψ w) (ψ v)).im := by
  classical
  have : ConnectedSpace S := hS.isOfType.connectedSpace
  obtain ⟨G, C, E, _, _, _, _, _, _, p, cusp, T, m, T₀, π, ε, hlo, hπ, hL, hedge, hε⟩ :=
    exists_lift_with_faces Tri
  obtain ⟨B⟩ := nonempty_baseFace (T := T)
  have hin : ∀ u v, T.IsEdge s(u, v) → ∃ w, sbtw u w v := fun u v h => by
    obtain ⟨i, hi⟩ := T.isEdge_iff_exists.1 h
    exact T.isInnerEdge_of_isOfType hS.isOfType i u v hi
  obtain ⟨ρ, hdet, hsm, hsgn⟩ := exists_holonomy B hin
  -- the model at the point
  set y₀ := ξ y
  obtain ⟨Φ, x, hx, hxe⟩ := exists_isVectorModel_pennerVec (j := j) hS T hπ hL B
    (lam := fun i => Real.exp (y₀ i)) fun i => Real.exp_pos _
  obtain ⟨Δ, hΔ, hmem⟩ := exists_isUniformization_developed T Φ hx.map_smul hx.exists_matrix
  have hM : IsDeckModel T B j hdet y₀ Φ Δ :=
    ⟨⟨x, hx⟩, hΔ, fun g => (hmem _).2 ⟨g, mobVec_holonomy hdet hsgn g y₀⟩,
      holonomy_smul_eq hdet hsgn hx, fun N hN => by
        obtain ⟨g, hg⟩ := (hmem N).1 hN
        refine ⟨g, fun z => ?_⟩
        rw [← Φ.apply_symm_apply z, ← hx.map_smul g N hg, holonomy_smul_eq hdet hsgn hx]
        rfl⟩
  obtain ⟨hq, hforget⟩ := hx.forget_eq
  set q := p ∘ Φ.symm
  have hpoint : ∀ {u : K → ℝ} {x x' : DecoratedSpace j},
      (∀ e, DecoratedSpace.signedLength x (Tri.edgeSet e) / 2 = u e) →
      (∀ e, Real.exp (DecoratedSpace.signedLength x' (T₀.edgeSet e) / 2) = Real.exp (u e)) →
      x = x' := fun h h' => eq_of_signedLength_eq hS T hπ hL fun e => by
    have h1 := h e
    have h2 := Real.exp_injective (h' e)
    rw [← hedge] at h1
    linarith
  have hord : PreservesFaceOrder Tri q := hx.preservesFaceOrder
    (fun a b c h => vecDet3_pos_of_sbtw (T := T) (u := pennerVec T (fun i => Real.exp (y₀ i)) B)
      (fun _ _ _ he hc => vecDet3_pennerVec_pos T (fun i => Real.exp_pos _) B he hc) h)
    hπ hL ε hε
  -- the decomposition of the vectors
  choose n g t Y k hY hsum hk hk' using fun v =>
    exists_eq_sum_twist_add hdet hsm hsgn hS hin hlo y₀ (D v)
  have hcont : ∀ φ : QuadraticDifferential q, Continuous φ := fun φ =>
    (ModularFormClass.holo φ).continuous
  let P : G → QuadraticDifferential q →ₗ[ℂ] ℂ := fun a =>
    { toFun φ := period (slHolonomy hdet y₀ a) φ
      map_add' φ φ' := period_add (hcont φ) (hcont φ')
      map_smul' c φ := period_smul _ c φ }
  have hN := isMatrixSystem_slHolonomy hM
  have := discreteTopology_deckGroup hΔ.2.2.1
  have hΘ : ∀ a, ∃ Θ : QuadraticDifferential q, (∀ y, 2 < |ρ a y 0 0 + ρ a y 1 1|) →
      ∀ z : ℍ, HasSum (fun k => 1 / killing (axisAt ρ a y₀ k) z ^ 2) (Θ z) := fun a => by
    by_cases ha : 2 < |ρ a y₀ 0 0 + ρ a y₀ 1 1|
    · obtain ⟨Θ, -, h, -⟩ := exists_quadraticDifferential hN (g := a) ha
      exact ⟨Θ, fun _ => h⟩
    · exact ⟨0, fun h => absurd (h y₀) ha⟩
  choose Θ hΘ using hΘ
  have hunfold : ∀ a, (∀ y, 2 < |ρ a y 0 0 + ρ a y 1 1|) → ∀ (φ : QuadraticDifferential q) (C : ℝ),
      (∀ z, ‖φ z‖ * z.im ^ 2 ≤ C) → coMetric q φ (Θ a) = Real.pi / 2 * P a φ := fun a ha φ C h =>
    coMetric_eq_period hq hN (ha y₀) h (hΘ a ha)
  have hcross : ∀ a b, (∀ y, 2 < |ρ a y 0 0 + ρ a y 1 1|) → (∀ y, 2 < |ρ b y 0 0 + ρ b y 1 1|) →
      ∀ d : C, (P a (Θ b)).im = 2 * Real.pi * Matrix.trace (axisMat (ρ a y₀) *
        shift (axisAt ρ b y₀) (axisSide T B ρ b) d (a • d)) := fun a b ha hb d =>
    im_period_eq hdet (fun g i k => (hsm g i k).continuous) hsgn hb hin (ha y₀) rfl (hΘ b hb) d
  obtain ⟨d⟩ : Nonempty C := ⟨B.1.1⟩
  set c₀ : ℂ := ((2 / Real.pi : ℝ) : ℂ) with hc₀
  let ψ : V → QuadraticDifferential q := fun v => c₀ • ∑ i, (t v i : ℂ) • Θ (g v i)
  have hPψ : ∀ a v, P a (ψ v) = c₀ * ∑ i, t v i * P a (Θ (g v i)) := fun a v => by
    simp [ψ]
  -- the lengths change as under the field
  have him : ∀ a, (∀ y, 2 < |ρ a y 0 0 + ρ a y 1 1|) → ∀ v,
      (P a (ψ v)).im / 2 = fderiv ℝ (axisLength ρ a) y₀ (D v) := fun a ha v => by
    have e : (P a (ψ v)).im / 2 = 1 / Real.pi * ∑ i, t v i * (P a (Θ (g v i))).im := by
      rw [hPψ, hc₀, Complex.im_ofReal_mul, Complex.im_sum]
      simp only [Complex.im_ofReal_mul]
      ring
    rw [e, hsum, map_add, map_sum, hk v a ha, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcross a _ ha (hY v i).1 d, map_smul, smul_eq_mul,
      (hY v i).2.fderiv_axisLength hdet hsm hsgn hin ha (hY v i).1 d]
    field_simp
  have hqX : FiniteAreaSpace.mk q hq = X y := by
    obtain ⟨x', hx', he⟩ := hX.self_of_nhds
    rw [hx', ← hforget, hpoint he hxe]
  refine ⟨q, hq, ψ, hqX, (FurtherTheory.preservesFaceOrder_iff hS Tri hq).1 hord, fun v => ?_,
    fun v w => ?_⟩
  · obtain ⟨C', hC'⟩ := exists_bound hq hS (ψ v)
    refine isDual_of_period ⟨hq, hqX⟩ hC' fun c r L hL0 hc => ?_
    obtain ⟨a, ha, hyp, hlen⟩ := exists_deck_of_geodesic hM hsgn hS hπ hL hL0 hc
    refine ⟨slHolonomy hdet y₀ a, (mem_deckGroup_iff hM).2 ⟨a, .inl rfl⟩, ha, ?_⟩
    rw [show period (slHolonomy hdet y₀ a) (ψ v) = P a (ψ v) from rfl, him a hyp]
    have h1 : HasFDerivAt (fun u => FiniteAreaSpace.lengthFunction c (X u))
        ((fderiv ℝ (axisLength ρ a) y₀).comp D) y := by
      refine (((contDiff_axisLength hsm hyp).differentiable (by simp) y₀).hasFDerivAt.comp y
        hξ).congr_of_eventuallyEq (hX.mono fun u hu => ?_)
      obtain ⟨x', hx', he⟩ := hu
      dsimp only
      rw [hx', hlen (ξ u) x' fun e => by rw [hedge, he]]
      rfl
    exact h1.hasLineDerivAt v
  · obtain ⟨C', hC'⟩ := exists_bound hq hS (ψ w)
    have e : (coMetric q (ψ w) (ψ v)).im = 2 * ∑ i, t v i * ((P (g v i) (ψ w)).im / 2) := by
      rw [coMetric_smul_sum hq hC' fun i => exists_bound hq hS _]
      simp only [hunfold _ (hY v _).1 _ _ hC']
      rw [hc₀, Complex.conj_ofReal, Complex.im_ofReal_mul, Complex.im_sum, Finset.mul_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.im_ofReal_mul, show (Real.pi / 2 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.im_ofReal_mul]
      field_simp
    have hlin := LinearMap.congr_fun (congrArg (sideBilin Tri.side) (hsum v)) (D w)
    simp only [map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul] at hlin
    have hv : ∀ u u', sideBilin Tri.side u u' = sideForm Tri.side u u' := fun _ _ => rfl
    simp only [hv] at hlin
    rw [hlin, hk', add_zero, e, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hY v i).2.sideForm_eq_fderiv hdet hsm hsgn hin hlo (hY v i).1, him _ (hY v i).1]
    ring

/-- **The Weil–Petersson form in lambda lengths** with a common factor `s`. -/
theorem exists_dual_of_forget (hS : Surface.IsPuncturedSurface j g₀ k₀)
    (Tri : Surface.IdealTriangulation S F K) {s : ℝ} (hs : 0 < s)
    {X : (K → ℝ) → FiniteAreaSpace S}
    (hX : ∀ x : DecoratedSpace j,
      X (fun e => s * Real.exp (DecoratedSpace.signedLength x (Tri.edgeSet e) / 2)) = x.forget)
    {y : K → ℝ} (hy : ∀ e, 0 < y e) :
    ∃ (p : ℍ → S) (hp : IsFiniteAreaUniformization p) (ψ : (K → ℝ) → QuadraticDifferential p),
      FiniteAreaSpace.mk p hp = X y ∧
      (∀ e ∈ FurtherTheory.positiveCharts Tri, ∀ z : ℍ, p z ∈ e.source →
        IsOrientationPreservingAt (e ∘ p ∘ ofComplex) z) ∧
      (∀ v, IsDual X y v p (ψ v)) ∧
      ∀ v w, 4 * sideForm Tri.side (v / y) (w / y) = (coMetric p (ψ w) (ψ v)).im := by
  obtain ⟨-, -, -, Ψ, hΨ⟩ := exists_homeomorph_lambdaLength (j := j) hS Tri
  have hD : HasFDerivAt (fun (u : K → ℝ) e => Real.log (u e / s))
      (ContinuousLinearMap.pi fun e =>
        (y e)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K => ℝ) e) y := by
    refine hasFDerivAt_pi.2 fun e => ?_
    have h := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K => ℝ) e).hasFDerivAt
      (x := y)).const_mul s⁻¹).log (mul_ne_zero (by positivity) (hy e).ne')
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
    · ext w
      have := (hy e).ne'
      simp only [_root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      field_simp
    · simp only [ContinuousLinearMap.proj_apply, div_eq_inv_mul]
  have h := exists_dual_sideForm (j := j) hS Tri hD (X := X) ?_
  · have e : ∀ v : K → ℝ, (ContinuousLinearMap.pi fun e =>
        (y e)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K => ℝ) e) v = v / y := fun v =>
      funext fun e => by simp [div_eq_inv_mul]
    simpa only [e] using h
  · have hpos : ∀ᶠ u in 𝓝 y, ∀ e, 0 < u e := eventually_all.2 fun e =>
      ((continuous_apply e).tendsto y).eventually_const_lt (hy e)
    filter_upwards [hpos] with u hu
    refine ⟨Ψ.symm fun e => ⟨u e / s, div_pos (hu e) hs⟩, ?_, fun e => ?_⟩
    · rw [← hX]
      congr 1
      funext e
      rw [← hΨ, Ψ.apply_symm_apply, mul_div_cancel₀ _ hs.ne']
    · have h := hΨ (Ψ.symm fun e => ⟨u e / s, div_pos (hu e) hs⟩) e
      rw [Ψ.apply_symm_apply] at h
      rw [← Real.log_exp (DecoratedSpace.signedLength _ _ / 2), ← h]

end FurtherNotions.WeilPetersson
