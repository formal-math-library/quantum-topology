/-
Tubes whose core runs through given pieces at constant speed.
-/
import Canon.Lemmas.ContactOpenBook.Tubes
import Canon.Lemmas.Knot.CircleReparam
import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Manifold.ModelSpaceOrientation
import Canon.Lemmas.Manifold.Orientation.SignDet
import Canon.Lemmas.FurtherProofs.ContactClass.PieceCoordinates
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Tubes with a given parameter on pieces of the core

The zero set of a complex function without critical zeros on a closed oriented three-manifold is a
link.  Let pieces of it be parametrised by intervals, as the axes of oriented boxes.  Then the link
can be parametrised so that it runs through each piece at constant speed.

## Main results

* `FurtherProofs.ContactClass.exists_tube_reparam`: other parameters of a tube.
* `FurtherProofs.ContactClass.exists_circleParam`: a parameter of the circle in which a function
  has constant derivative where its derivative is not small.
* `FurtherProofs.ContactClass.deriv_core_pos`: the core of an oriented tube runs forward through
  an oriented box.
* `FurtherProofs.ContactClass.exists_tube_core`: the tubes.
-/

open Set Function
open scoped Manifold ContDiff Topology ComplexConjugate Real

noncomputable section

namespace FurtherProofs.ContactClass

/-- The tubes of a link can be run through with other increasing parameters of the circles. -/
theorem exists_tube_reparam {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {n : ℕ}
    {L : Knot.Link (𝓡 3) M n} (T : Knot.Tube L) {o : Manifold.Orientation (𝓡 3) M}
    (hT : T.PreservesOrientation o) {h : Fin n → ℝ → ℝ} (hh : ∀ i, ContDiff ℝ ∞ (h i))
    (h0 : ∀ i t, 0 < deriv (h i) t) (hp : ∀ i t, h i (t + 2 * π) = h i t + 2 * π) :
    ∃ T' : Knot.Tube (L.reparam h hh h0 hp), T'.PreservesOrientation o ∧
      ∀ i t w, T' i (t, w) = T i (h i t, w) := by
  let F (i : Fin n) (p : ℝ × ℂ) : ℝ × ℂ := (h i p.1, p.2)
  have hF (i : Fin n) : ContDiff ℝ ∞ (F i) := ((hh i).comp contDiff_fst).prodMk contDiff_snd
  have hF' (i : Fin n) (p : ℝ × ℂ) : HasFDerivAt (F i) ((deriv (h i) p.1 •
      ContinuousLinearMap.fst ℝ ℝ ℂ).prod (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
    (((hh i).differentiable (by simp) p.1).hasDerivAt.comp_hasFDerivAt p
      hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have hs (i : Fin n) : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T i ∘ F i) :=
    (T.contMDiff_self i).comp (hF i).contMDiff
  have hi (i : Fin n) (p : ℝ × ℂ) : Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i ∘ F i) p) := by
    rw [(((T.contMDiff_self i _).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
      (hF' i p).hasMFDerivAt).mfderiv]
    exact (T.mfderiv_self_injective i _).comp fun v w e => Prod.ext
      (mul_left_cancel₀ (h0 i p.1).ne' (congrArg Prod.fst e :)) (congrArg Prod.snd e :)
  refine ⟨{
    toFun := fun i => T i ∘ F i
    contMDiff' := fun i => by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact hs i
    periodic' := fun i t w => (congrArg (fun u => T i (u, w)) (hp i t)).trans (T.periodic i _ _)
    mfderiv_injective' := fun i p => by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact hi i p
    injective' := fun i j s t w w' e => by
      obtain ⟨rfl, hw, m, hm⟩ := T.injective (show T i (h i s, w) = T j (h j t, w') from e)
      refine ⟨rfl, hw, m, ?_⟩
      have h1 := (strictMono_of_deriv_pos (h0 i)).injective (a₁ := s) (a₂ := t + m * (2 * π)) (by
        rw [Knot.Link.add_int_mul_two_pi_of_add_two_pi (hp i)]
        linarith)
      linarith
    core' := fun i t => T.core i _ }, fun i p => ?_, fun i t w => rfl⟩
  refine (hT i (F i p)).comp ?_ ((T.contMDiff_self i _).mdifferentiableAt (by simp))
    (hF' i p).differentiableAt.mdifferentiableAt
  refine (Manifold.exists_linearEquiv_mfderiv_map_eq_iff _ p _ _).2 (Or.inl ⟨?_, rfl⟩)
  rw [(hF' i p).fderiv, Manifold3.det_eq_det_matrix, Matrix.det_fin_three]
  simp [Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
    Manifold3.realComplexBasis_two, Manifold3.realComplexBasis_repr_zero,
    Manifold3.realComplexBasis_repr_one, Manifold3.realComplexBasis_repr_two, h0 i p.1]

/-- A smooth positive function that is the identity on `[m, ∞)`. -/
theorem exists_pos_eq_self {m : ℝ} (hm : 0 < m) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ t, 0 < ψ t) ∧ ∀ t, m ≤ t → ψ t = t := by
  let σ (t : ℝ) : ℝ := Real.smoothTransition (2 * t / m - 1)
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff.comp (by fun_prop)
  refine ⟨fun t => (1 - σ t) * 1 + σ t * t, by fun_prop, fun t => ?_, fun t ht => ?_⟩
  · rcases le_or_gt t 0 with h | h
    · have : σ t = 0 := Real.smoothTransition.zero_of_nonpos (by
        have := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos zero_le_two h) hm.le
        linarith)
      simp [this]
    · exact convex_Ioi (0 : ℝ) one_pos h (sub_nonneg.2 (Real.smoothTransition.le_one _))
        (Real.smoothTransition.nonneg _) (sub_add_cancel _ _)
  · have : σ t = 1 := Real.smoothTransition.one_of_one_le (by
      rw [le_sub_iff_add_le, le_div_iff₀ hm]
      linarith)
    simp [this]

/-- **A parameter of constant speed.**  Let `δ` be the derivative of a function along the circle.
The circle has a parameter in which this function has a constant derivative `c > 0` wherever `δ` is
at least `m > 0`. -/
theorem exists_circleParam {δ : ℝ → ℝ} (hδ : ContDiff ℝ ∞ δ) (hp : Periodic δ (2 * π)) {m : ℝ}
    (hm : 0 < m) : ∃ (h : ℝ → ℝ) (c : ℝ), 0 < c ∧ ContDiff ℝ ∞ h ∧
      (∀ x, h (x + 2 * π) = h x + 2 * π) ∧ (∀ x, 0 < deriv h x) ∧
        ∀ x, m ≤ δ (h x) → deriv h x * δ (h x) = c := by
  obtain ⟨ψ, hψ, hψ0, hψm⟩ := exists_pos_eq_self hm
  let ν := ψ ∘ δ
  have hν : ContDiff ℝ ∞ ν := hψ.comp hδ
  have hνp : Periodic ν (2 * π) := hp.comp ψ
  let I := ∫ y in 0..2 * π, ν y
  have hI : 0 < I := intervalIntegral.intervalIntegral_pos_of_pos
    (hν.continuous.intervalIntegrable _ _) (fun _ => hψ0 _) Real.two_pi_pos
  let θ (y : ℝ) : ℝ := 2 * π / I * ∫ y in 0..y, ν y
  have hθ (y : ℝ) : HasDerivAt θ (2 * π / I * ν y) y :=
    (hν.continuous.integral_hasStrictDerivAt 0 y).hasDerivAt.const_mul _
  have hθ0 (y : ℝ) : 0 < 2 * π / I * ν y := mul_pos (by positivity) (hψ0 _)
  have hθs : ContDiff ℝ ∞ θ := contDiff_infty_iff_deriv.2
    ⟨fun y => (hθ y).differentiableAt, by
      rw [show deriv θ = fun y => 2 * π / I * ν y from funext fun y => (hθ y).deriv]
      exact contDiff_const.mul hν⟩
  have hθp (y : ℝ) : θ (y + 2 * π) = θ y + 2 * π := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hν.continuous.intervalIntegrable (μ := MeasureTheory.volume) 0 y)
      (hν.continuous.intervalIntegrable y (y + 2 * π))
    rw [hνp.intervalIntegral_add_eq y 0, zero_add] at h1
    simp only [θ, ← h1, mul_add]
    rw [div_mul_cancel₀ _ hI.ne']
  have hθm : StrictMono θ := strictMono_of_deriv_pos fun y => by
    rw [(hθ y).deriv]
    exact hθ0 y
  let e : ℝ ≃ₜ ℝ := (hθm.orderIsoOfSurjective θ
    (Knot.CircleReparam.lift_surjective hθs.continuous hθm hθp)).toHomeomorph
  have he (x : ℝ) : θ (e.symm x) = x := e.apply_symm_apply x
  have hes : ContDiff ℝ ∞ e.symm := e.contDiff_symm_deriv (fun y => (hθ0 y).ne') hθ hθs
  have hed (x : ℝ) : 2 * π / I * ν (e.symm x) * deriv e.symm x = 1 := by
    have h1 := (hθ (e.symm x)).comp x (hes.differentiable (by simp) x).hasDerivAt
    rw [show θ ∘ e.symm = id from funext he] at h1
    exact h1.unique (hasDerivAt_id x)
  refine ⟨e.symm, I / (2 * π), by positivity, hes, fun x => hθm.injective ?_, fun x => ?_,
    fun x hx => ?_⟩
  · rw [he, hθp, he]
  · exact pos_of_mul_pos_right (one_pos.trans_eq (hed x).symm) (hθ0 _).le
  · have h1 := hed x
    rw [show ν (e.symm x) = δ (e.symm x) from hψm _ hx] at h1
    field_simp at h1 ⊢
    linarith

/-- A linear map of `ℝ × ℂ` that keeps the orientation and the axis, and turns the plane by less
than a right angle, keeps the direction of the axis. -/
theorem fst_apply_pos_of_carriesOrientation {D : ℝ × ℂ →L[ℝ] ℝ × ℂ}
    {o : _root_.Orientation ℝ (ℝ × ℂ) (Fin (Module.finrank ℝ (ℝ × ℂ)))}
    (h : Manifold.CarriesOrientation o o D) (h1 : (D (1, 0)).2 = 0)
    (h2 : ∀ w : ℂ, w ≠ 0 → 0 < ((D (0, w)).2 * conj w).re) : 0 < (D (1, 0)).1 := by
  let A : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
    ((D (1, 0)).1 • ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ ℂ)
  have hA : Manifold.CarriesOrientation o o A := by
    refine carriesOrientation_of_re_pos h (Prod.ext (by simp [A]) (by simp [A, h1]))
      (g := ContinuousLinearMap.snd ℝ ℝ ℂ) h1 h2 fun w hw => ?_
    change 0 < (w * conj w).re
    rw [Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_pos.2 hw
  have h3 := (Manifold.carriesOrientation_iff_sign_det o o o A).1 hA
  rw [if_pos rfl, one_mul] at h3
  have h4 : LinearMap.det (A : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) = (D (1, 0)).1 := by
    change LinearMap.det (((D (1, 0)).1 • LinearMap.id (R := ℝ) (M := ℝ)).prodMap
      (LinearMap.id (R := ℝ) (M := ℂ))) = _
    simp [LinearMap.det_prodMap]
  rw [h4] at h3
  exact sign_eq_one_iff.1 h3.symm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The core of an oriented tube runs forward through an oriented piece. -/
theorem deriv_core_pos {o : Manifold.Orientation (𝓡 3) M} {n : ℕ} {L : Knot.Link (𝓡 3) M n}
    {T : Knot.Tube L} (hT : T.PreservesOrientation o) {Φ : M → ℝ × ℂ}
    (hΦ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ Φ)
    (hG : ∀ i t w, ∃ c : ℝ, 0 < c ∧ (Φ (T i (t, w))).2 = c • w) {e : ℝ × ℂ → M} {p : ℝ × ℂ}
    (he : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) e p)
    (ho : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt o e p)
    (hΦe : ∀ᶠ r in 𝓝 p, Φ (e r) = r) {i : Fin n} {t : ℝ} (h : L i t = e p) :
    0 < deriv (fun t => (Φ (L i t)).1) t := by
  let std := Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex
  have h1 : o.PreservesAt std Φ (T i (t, 0)) := by
    rw [T.core, h]
    exact ho.of_comp_right ((std.preservesAt_id p).congr_of_eventuallyEq
      (hΦe.mono fun _ => Eq.symm)) (hΦ.mdifferentiable (by simp) _) he
  have h2 : std.PreservesAt std (Φ ∘ T i) (t, 0) := h1.comp (hT i _)
    (hΦ.mdifferentiable (by simp) _) ((T.contMDiff_self i).mdifferentiable (by simp) _)
  let D : ℝ × ℂ →L[ℝ] ℝ × ℂ := mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (Φ ∘ T i) (t, 0)
  have hD : HasFDerivAt (Φ ∘ T i) D (t, 0) :=
    ((hΦ.comp (T.contMDiff_self i)).mdifferentiable (by simp) _).hasMFDerivAt.hasFDerivAt
  obtain ⟨A, hA, -⟩ := id h2
  have hDs : Surjective D := fun v => ⟨A.symm v, (hA _).symm.trans (A.apply_symm_apply v)⟩
  have h3 := apply_axis_of_nonneg (φ := fun r => (Φ (T i r)).2)
    (D := ContinuousLinearMap.snd ℝ ℝ ℂ ∘L D) (hasFDerivAt_snd.comp _ hD)
    (Prod.snd_surjective.comp hDs)
    (.of_forall fun r => (hG i r.1 r.2).imp fun _ h => ⟨h.1.le, h.2⟩)
  have h4 := fst_apply_pos_of_carriesOrientation (D := D) h2 h3.1 h3.2
  have h5 := (hasFDerivAt_fst.comp (t, (0 : ℂ)) hD).comp_hasDerivAt t
    (f := fun t => (t, (0 : ℂ))) ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ)))
  have h6 (t : ℝ) : (Φ (L i t)).1 = ((Prod.fst ∘ Φ ∘ T i) ∘ fun t => (t, (0 : ℂ))) t := by
    simp [T.core]
  rw [funext h6, h5.deriv]
  exact h4

omit [IsManifold (𝓡 3) ∞ M] in
/-- A left inverse near a point of a local diffeomorphism is a right inverse. -/
theorem eventually_apply_eq {e : ℝ × ℂ → M} {Φ : M → ℝ × ℂ} {p : ℝ × ℂ}
    (he : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ e p) (h : ∀ᶠ r in 𝓝 p, Φ (e r) = r) :
    ∀ᶠ x in 𝓝 (e p), e (Φ x) = x := by
  have h1 : Filter.Tendsto he.localInverse (𝓝 (e p)) (𝓝 p) := by
    simpa only [he.localInverse_left_inv he.localInverse_mem_target] using
      he.localInverse_contMDiffAt.continuousAt.tendsto
  filter_upwards [h1.eventually h, he.localInverse_eventuallyEq_right] with x hx hx'
  have hx' : e (he.localInverse x) = x := hx'
  rw [hx'] at hx
  rw [hx, hx']

/-- A function with constant derivative near a point is affine there. -/
theorem eventually_eq_add_mul {f : ℝ → ℝ} {x c : ℝ} (h : ∀ᶠ y in 𝓝 x, HasDerivAt f c y) :
    ∀ᶠ y in 𝓝 x, f y = f x + c * (y - x) := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.1 h
  have h1 (y : ℝ) : HasDerivAt (fun y => f x + c * (y - x)) c y := by
    simpa using (((hasDerivAt_id y).sub_const x).const_mul c).const_add (f x)
  exact Filter.eventually_of_mem (Metric.ball_mem_nhds x hε)
    (Metric.isOpen_ball.eqOn_of_deriv_eq (convex_ball x ε).isPreconnected
      (fun y hy => (h y hy).differentiableAt.differentiableWithinAt)
      (fun y _ => (h1 y).differentiableAt.differentiableWithinAt)
      (fun y hy => (h y hy).deriv.trans (h1 y).deriv.symm) (Metric.mem_ball_self hε) (by simp))

/-- **Tubes whose core runs through the pieces at constant speed.**  Let the second coordinate of
`Φ` have no critical zeros, and let `Φ` invert the oriented boxes `e k` near given intervals of
their axes.  Then the zeros form a link which runs through each of these intervals at constant
speed. -/
theorem exists_tube_core [CompactSpace M] [T2Space M] (o : Manifold.Orientation (𝓡 3) M)
    {Φ : M → ℝ × ℂ} (hΦ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ Φ)
    (hreg : ∀ x, (Φ x).2 = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun x => (Φ x).2) x))
    {κ : Type*} [Finite κ] {e : κ → ℝ × ℂ → M} {a b : κ → ℝ} (hab : ∀ k, a k ≤ b k)
    (he : ∀ k, ∀ u ∈ Icc (a k) (b k), IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (e k) (u, 0))
    (ho : ∀ k, ∀ u ∈ Icc (a k) (b k), (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt o (e k) (u, 0))
    (hΦe : ∀ k, ∀ u ∈ Icc (a k) (b k), ∀ᶠ r in 𝓝 (u, (0 : ℂ)), Φ (e k r) = r) :
    ∃ (n : ℕ) (L : Knot.Link (𝓡 3) M n) (T : Knot.Tube L), L.carrier = {x | (Φ x).2 = 0} ∧
      T.PreservesOrientation o ∧ (∀ i t w, ∃ c : ℝ, 0 < c ∧ (Φ (T i (t, w))).2 = c • w) ∧
        ∀ k, ∃ (i : Fin n) (t c : ℝ), 0 < c ∧
          ∀ u ∈ Icc (a k) (b k), L i (t + c * u) = e k (u, 0) := by
  obtain ⟨n, L, T, hL, hT, hG⟩ := ContactOpenBook.exists_link_tube_of_regular o
    (s := fun x => (Φ x).2) (contDiff_snd.contMDiff.comp hΦ) hreg
  let γ (i : Fin n) (t : ℝ) : ℝ := (Φ (L i t)).1
  have hγ (i : Fin n) : ContDiff ℝ ∞ (γ i) :=
    (contDiff_fst.contMDiff.comp (hΦ.comp (L.contMDiff i))).contDiff
  have hγd (i : Fin n) : ContDiff ℝ ∞ (deriv (γ i)) := (contDiff_infty_iff_deriv.1 (hγ i)).2
  have hγp (i : Fin n) : Periodic (γ i) (2 * π) := fun t => by simp only [γ, L.periodic i t]
  have hγdp (i : Fin n) : Periodic (deriv (γ i)) (2 * π) := fun t => by
    rw [← deriv_comp_add_const]
    exact congrArg (fun f => deriv f t) (funext (hγp i))
  let A : Set M := ⋃ k, (fun u => e k (u, 0)) '' Icc (a k) (b k)
  have hec (k : κ) : ContinuousOn (fun u => e k (u, 0)) (Icc (a k) (b k)) := fun u hu =>
    ((he k u hu).contMDiffAt.continuousAt.comp (f := fun u => (u, (0 : ℂ)))
      (by fun_prop)).continuousWithinAt
  have hA : IsCompact A := isCompact_iUnion fun k => isCompact_Icc.image_of_continuousOn (hec k)
  have hm (i : Fin n) : ∃ m > 0, ∀ t, L i t ∈ A → m < deriv (γ i) t := by
    obtain ⟨m, hm, h⟩ := (isCompact_Icc.inter_right (hA.isClosed.preimage
      (L.contMDiff i).continuous) : IsCompact (Icc 0 (2 * π) ∩ L i ⁻¹' A)).exists_forall_le'
        (hγd i).continuous.continuousOn (a := 0) (by
          rintro t ⟨-, ht⟩
          obtain ⟨k, u, hu, h⟩ := mem_iUnion.1 ht
          exact deriv_core_pos hT hΦ hG ((he k u hu).mdifferentiableAt (by simp)) (ho k u hu)
            (hΦe k u hu) h.symm)
    refine ⟨m / 2, half_pos hm, fun t ht => ?_⟩
    have hp : Periodic (fun t => (L i t, deriv (γ i) t)) (2 * π) := fun t =>
      Prod.ext (L.periodic i t) (hγdp i t)
    obtain ⟨y, hy, h1⟩ := hp.exists_mem_Ico₀ Real.two_pi_pos t
    rw [Prod.mk.injEq] at h1
    rw [h1.2]
    exact (half_lt_self hm).trans_le (h y ⟨Ico_subset_Icc_self hy, by rwa [mem_preimage, ← h1.1]⟩)
  choose m hm0 hm using hm
  choose h c hc hh hhp hhd hhc using fun i => exists_circleParam (hγd i) (hγdp i) (hm0 i)
  obtain ⟨T', hT', hTT'⟩ := exists_tube_reparam T hT hh hhd hhp
  refine ⟨n, L.reparam h hh hhd hhp, T', ?_, hT', fun i t w => ?_, fun k => ?_⟩
  · rw [Knot.Link.carrier_reparam, hL]
  · rw [hTT']
    exact hG i _ w
  · have hk := hΦe k (a k) (left_mem_Icc.2 (hab k))
    have ha : e k (a k, 0) ∈ L.carrier := by
      rw [hL, mem_ofPred_eq, hk.self_of_nhds]
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 ha
    obtain ⟨x, rfl⟩ := Knot.CircleReparam.lift_surjective (hh i).continuous
      (strictMono_of_deriv_pos (hhd i)) (hhp i) t
    let ξ (u : ℝ) : ℝ := x - (c i)⁻¹ * a k + (c i)⁻¹ * u
    have hξ : Continuous ξ := by fun_prop
    have key : Icc (a k) (b k) ⊆ {u | L i (h i (ξ u)) = e k (u, 0)} := by
      refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ (by simpa [ξ] using ht) fun u hu => ?_
      · have h1 : ContinuousOn (fun u => L i (h i (ξ u))) (Icc (a k) (b k)) :=
          ((L.contMDiff i).continuous.comp ((hh i).continuous.comp hξ)).continuousOn
        have h2 := (h1.prodMk (hec k)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_diagonal
        rwa [inter_comm] at h2
      · obtain ⟨hu, huI⟩ := hu
        have hu : L i (h i (ξ u)) = e k (u, 0) := hu
        have huI : u ∈ Icc (a k) (b k) := Ico_subset_Icc_self huI
        have hA' : L i (h i (ξ u)) ∈ A := mem_iUnion.2 ⟨k, u, huI, hu.symm⟩
        -- near the point the first coordinate grows at constant speed along the core
        have h1 : ∀ᶠ y in 𝓝 (ξ u), HasDerivAt (fun y => γ i (h i y)) (c i) y := by
          filter_upwards [((hγd i).continuous.comp (hh i).continuous).continuousAt.eventually
            (lt_mem_nhds (hm i _ hA'))] with y hy
          rw [← hhc i y hy.le, mul_comm]
          exact ((hγ i).differentiable (by simp) _).hasDerivAt.comp y
            ((hh i).differentiable (by simp) y).hasDerivAt
        have h2 := eventually_apply_eq (he k u huI) (hΦe k u huI)
        rw [← hu] at h2
        filter_upwards [mem_nhdsWithin_of_mem_nhds (hξ.continuousAt.eventually
          ((eventually_eq_add_mul h1).and (((L.contMDiff i).continuous.comp
            (hh i).continuous).continuousAt.eventually h2)))] with v hv
        obtain ⟨h3, h4⟩ := hv
        have h4 : e k (Φ (L i (h i (ξ v)))) = L i (h i (ξ v)) := h4
        have h5 : Φ (L i (h i (ξ v))) = (v, 0) := by
          refine Prod.ext (h3.trans ?_) (hL.le (mem_iUnion.2 ⟨i, mem_range_self _⟩))
          simp only [γ, hu, (hΦe k u huI).self_of_nhds, ξ]
          field_simp [(hc i).ne']
          ring
        rw [h5] at h4
        exact h4.symm
    exact ⟨i, x - (c i)⁻¹ * a k, (c i)⁻¹, inv_pos.2 (hc i), fun u hu => key hu⟩

end FurtherProofs.ContactClass
