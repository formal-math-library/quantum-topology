/-
Zeros of holomorphic vector fields along projective lines.
-/
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Induction

/-!
# Zeros along projective lines

Let `m` be a projective line in a complex manifold, such that the holomorphic fields of tangent
vectors along it that vanish at both ends `0` and `∞` are the multiples of `b ∂/∂b`.  If a
holomorphic vector field vanishes to the order `l` at both ends, its leading term at the end `0`
takes the tuples that contain the direction of the line to multiples of this direction, and those
that contain it twice to zero.

## Main definitions

* `LaszloRigidity.IsLineField`: holomorphic fields of tangent vectors along a line;
* `LaszloRigidity.IsStandardLine`: the lines.

## Main results

* `LaszloRigidity.IsStandardLine.exists_leadingTerm_eq`: tuples with the direction of the line;
* `LaszloRigidity.IsStandardLine.leadingTerm_eq_zero`: tuples with the direction twice.
-/

open Complex Filter FurtherTheory.Faithful Function Module Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace LaszloRigidity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The velocity of a map from the complex numbers, as a vector of the model space. -/
def velocity (m : ℂ → M) (b : ℂ) : E :=
  mfderiv 𝓘(ℝ, ℂ) I m b (1 : ℂ)

/-- Holomorphic tangent vectors `τ b` at the points `m b` of a projective line and `τ' b` at the
points `m' b`, where `m' b⁻¹ = m b`. -/
structure IsLineField (J : M → E → E) (m m' : ℂ → M) (τ τ' : ℂ → E) : Prop where
  left : IsHolomorphicAlong I J m τ
  right : IsHolomorphicAlong I J m' τ'
  inv : ∀ b ≠ 0, τ' b⁻¹ = τ b

/-- The points `m b` and `m' 0` are a projective line along which the holomorphic tangent vectors
span the tangent spaces and those that vanish at both ends are the multiples of `b ∂/∂b`. -/
structure IsStandardLine (J : M → E → E) (m m' : ℂ → M) : Prop where
  left : IsHolomorphicInto I J m
  right : IsHolomorphicInto I J m'
  inv : ∀ b ≠ 0, m' b⁻¹ = m b
  dComplex_eq_zero : ∀ b (f : M → ℂ), (∀ᶠ x in 𝓝 (m b), IsHolomorphicFunctionAt I J f x) →
    (∀ τ τ', IsLineField I J m m' τ τ' → dComplex I f (m b) (τ b) = 0) → dComplex I f (m b) = 0
  dComplex_eq_zero' : ∀ f : M → ℂ, (∀ᶠ x in 𝓝 (m' 0), IsHolomorphicFunctionAt I J f x) →
    (∀ τ τ', IsLineField I J m m' τ τ' → dComplex I f (m' 0) (τ' 0) = 0) → dComplex I f (m' 0) = 0
  velocity_ne_zero : velocity I m 0 ≠ 0
  exists_eq : ∀ τ τ', IsLineField I J m m' τ τ' → τ 0 = 0 → τ' 0 = 0 →
    ∃ c : ℂ, ∀ b, τ b = complexMul J (m b) (c * b) (velocity I m b)

variable {I} {J : M → E → E} {X : M → E} {m m' : ℂ → M}

/-- The derivative of a holomorphic function along a differentiable map. -/
theorem exists_hasFDerivAt_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : V → M}
    {a : V} (hF : MDifferentiableAt 𝓘(ℝ, V) I F a) {f : M → ℂ}
    (hf : IsHolomorphicFunctionAt I J f (F a)) : ∃ L : V →L[ℝ] ℂ,
      HasFDerivAt (fun b => f (F b)) L a ∧
        ∀ w, L w = dComplex I f (F a) (mfderiv 𝓘(ℝ, V) I F a w) :=
  ⟨_, hasMFDerivAt_iff_hasFDerivAt.1
    ((hf.1.mdifferentiableAt (by simp)).hasMFDerivAt.comp a hF.hasMFDerivAt), fun _ => rfl⟩

/-- There are holomorphic coordinates. -/
theorem exists_chart [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] {x : M}
    (hJ : HasHolomorphicFunctionsAt I J x) : ∃ (N : ℕ) (z : OpenPartialHomeomorph M (Fin N → ℂ)),
      x ∈ z.source ∧ IsHolomorphicChart I J z :=
  have ⟨z, h⟩ := exists_isHolomorphicChart hJ (finrank_eq_two_mul hJ)
  ⟨_, z, h⟩

variable {N : ℕ} {z : OpenPartialHomeomorph M (Fin N → ℂ)} {b : ℂ}

/-- Holomorphic functions along a holomorphic map from the complex numbers. -/
theorem hasDerivAt_comp (hm : IsHolomorphicInto I J m) (hz : IsHolomorphicChart I J z)
    (hb : m b ∈ z.source) {f : M → ℂ} (hf : ∀ᶠ x in 𝓝 (m b), IsHolomorphicFunctionAt I J f x) :
    HasDerivAt (fun b => f (m b)) (dComplex I f (m b) (velocity I m b)) b := by
  have h1 : DifferentiableAt ℂ (fun b => f (m b)) b := hm.2 f b hf
  obtain ⟨L, hL, hL'⟩ := exists_hasFDerivAt_comp (hm.mdifferentiableAt hz hb) hf.self_of_nhds
  have h2 : dComplex I f (m b) (velocity I m b) = deriv (fun b => f (m b)) b := by
    rw [velocity, ← hL', ← fderiv_apply_one_eq_deriv, hL.unique (h1.hasFDerivAt.restrictScalars ℝ)]
    rfl
  exact h2 ▸ h1.hasDerivAt

/-- A holomorphic map from the complex numbers in coordinates. -/
theorem hasDerivAt_chart (hm : IsHolomorphicInto I J m) (hz : IsHolomorphicChart I J z)
    (hb : m b ∈ z.source) :
    HasDerivAt (fun b => z (m b)) (vectorIn I z (m b) (velocity I m b)) b :=
  hasDerivAt_pi.2 fun i => hasDerivAt_comp hm hz hb (hz.eventually hb i)

/-- The velocity of a holomorphic map is a holomorphic field along it. -/
theorem isHolomorphicAlong_velocity [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
    (hJ : ∀ x, HasHolomorphicFunctionsAt I J x) (hm : IsHolomorphicInto I J m) :
    IsHolomorphicAlong I J m (velocity I m) := by
  intro f b hf
  obtain ⟨N, z, hb, hz⟩ := exists_chart (hJ (m b))
  have h1 := hm.1.continuousAt.eventually (hf.eventually_nhds.and (z.open_source.eventually_mem hb))
  have h2 : deriv (fun b => f (m b)) =ᶠ[𝓝 b] fun b => dComplex I f (m b) (velocity I m b) := by
    filter_upwards [h1] with c hc using (hasDerivAt_comp hm hz hc.2 hc.1).deriv
  have h3 : AnalyticAt ℂ (fun b => f (m b)) b := analyticAt_iff_eventually_differentiableAt.2
    (h1.mono fun c hc => hm.2 f c hc.1)
  exact h3.deriv.differentiableAt.congr_of_eventuallyEq h2.symm

/-- The multiples of a holomorphic field by a holomorphic function. -/
theorem isHolomorphicAlong_complexMul {τ : ℂ → E} (hm : IsHolomorphicInto I J m)
    (hτ : IsHolomorphicAlong I J m τ) {c : ℂ → ℂ} (hc : Differentiable ℂ c) :
    IsHolomorphicAlong I J m fun b => complexMul J (m b) (c b) (τ b) := by
  intro f b hf
  refine ((hc b).mul (hτ f b hf)).congr_of_eventuallyEq ?_
  filter_upwards [hm.1.continuousAt.eventually hf] with a ha
  rw [complexMul, map_add, map_smul, map_smul, ha.2, real_smul, real_smul]
  exact (by ring : _ = ((c a).re + (c a).im * Complex.I) * _).trans
    (congrArg (· * _) (re_add_im (c a)))

/-- When only the zero differential of a holomorphic function kills a family of tangent vectors, the
family spans the coordinate space. -/
theorem span_vectorIn_eq_top {x : M} (hz : IsHolomorphicChart I J z) (hx : x ∈ z.source) {ι : Type*}
    {σ : ι → E} (hσ : ∀ f : M → ℂ, (∀ᶠ y in 𝓝 x, IsHolomorphicFunctionAt I J f y) →
      (∀ i, dComplex I f x (σ i) = 0) → dComplex I f x = 0) :
    Submodule.span ℂ (range fun i => vectorIn I z x (σ i)) = ⊤ := by
  by_contra hne
  obtain ⟨φ, hφ, hφ0⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  have hφd : DifferentiableAt ℝ φ (z x) :=
    φ.toContinuousLinearMap.differentiableAt.restrictScalars ℝ
  have h1 : ∀ v, dComplex I (fun y => φ (z y)) x v = φ (vectorIn I z x v) := fun v => by
    rw [dComplex_comp (fun a => (hz.holomorphic x hx a).1) hφd]
    exact congrArg (fun L : (Fin N → ℂ) →L[ℝ] ℂ => L (vectorIn I z x v))
      (φ.toContinuousLinearMap.restrictScalars ℝ).fderiv
  have h2 := hσ (fun y => φ (z y))
    (hz.eventually_comp hx (F := φ) (φ.toContinuousLinearMap.analyticAt _)) fun i =>
      (h1 _).trans (hφ0 (Submodule.subset_span ⟨i, rfl⟩))
  refine hφ (LinearMap.ext fun w => ?_)
  obtain ⟨v, hv⟩ := hz.exists_dComplex_eq hx w
  rw [← show vectorIn I z x v = w from funext hv, ← h1, h2]
  rfl

/-- A zero has every smaller order. -/
theorem hasZeroOfOrder_of_le {x : M} {k l : ℕ} (h : HasZeroOfOrder I J X l x) (hk : k ≤ l) :
    HasZeroOfOrder I J X k x :=
  have ⟨N, z, hz, hx, h0⟩ := h
  ⟨N, z, hz, hx, fun j hj => h0 j (hj.trans_le hk)⟩

section

variable (hX : IsHolomorphicField I J X) {l : ℕ}

include hX

/-- A zero of higher order has leading term zero. -/
theorem leadingTerm_eq_zero_of_lt {x : M} {k : ℕ} (h : HasZeroOfOrder I J X l x) (hk : k < l)
    (v : Fin k → E) : leadingTerm I J X k x v = 0 := by
  obtain ⟨N, z, hz, hx, h0⟩ := id h
  refine hz.vectorIn_injective hx ?_
  rw [(hasZeroOfOrder_of_le h hk.le).vectorIn_leadingTerm hX hz hx, h0 k hk]
  exact (funext fun a => map_zero _).symm

/-- **The derivative of leading terms** along a holomorphic map whose values are zeros of order `l`,
at a zero of order `l + 1`. -/
theorem hasDerivAt_leadingTerm (hm : IsHolomorphicInto I J m) (hz : IsHolomorphicChart I J z)
    (hb : m b ∈ z.source) (h : ∀ a, HasZeroOfOrder I J X l (m a))
    (h1 : HasZeroOfOrder I J X (l + 1) (m b)) {σ : Fin l → ℂ → E}
    (hσ : ∀ i, IsHolomorphicAlong I J m (σ i)) :
    HasDerivAt (fun a => vectorIn I z (m a) (leadingTerm I J X l (m a) fun i => σ i a))
      (vectorIn I z (m b) (leadingTerm I J X (l + 1) (m b)
        (Fin.cons (velocity I m b) fun i => σ i b))) b := by
  classical
  have h2 : (fun a => vectorIn I z (m a) (leadingTerm I J X l (m a) fun i => σ i a)) =ᶠ[𝓝 b]
      fun a => iteratedFDeriv ℂ l (fieldIn I z X) (z (m a))
        fun i => vectorIn I z (m a) (σ i a) := by
    filter_upwards [hm.1.continuousAt.eventually (z.open_source.eventually_mem hb)] with a ha
    exact (h a).vectorIn_leadingTerm hX hz ha _
  have h3 : ∀ i, DifferentiableAt ℂ (fun a => vectorIn I z (m a) (σ i a)) b := fun i =>
    differentiableAt_pi.2 fun j => hσ i _ b (hz.eventually hb j)
  have h4 : DifferentiableAt ℂ (iteratedFDeriv ℂ l (fieldIn I z X)) (z (m b)) :=
    (((hX.analyticAt hz hb).contDiffAt (n := ω)).iteratedFDeriv_right (m := 1)
      (by simp)).differentiableAt (by simp)
  have h5 := ((h4.hasFDerivAt.comp_hasDerivAt b (hasDerivAt_chart hm hz hb)).hasFDerivAt
    |>.continuousMultilinearMap_apply fun i => (h3 i).hasFDerivAt).hasDerivAt
  refine (h5.congr_of_eventuallyEq h2).congr_deriv ?_
  rw [h1.vectorIn_leadingTerm hX hz hb, iteratedFDeriv_succ_apply_left]
  have h6 : iteratedFDeriv ℂ l (fieldIn I z X) (z (m b)) = 0 :=
    h1.iteratedFDeriv_eq_zero hX hz hb l.lt_succ_self
  simp [h6]
  rfl

end

/-- The derivative at `0` of the multiples of `b ∂/∂b`. -/
theorem hasDerivAt_complexMul_velocity (hm : IsHolomorphicInto I J m)
    (hz : IsHolomorphicChart I J z) (hb : m 0 ∈ z.source) (c : ℂ) :
    HasDerivAt (fun b => vectorIn I z (m b) (complexMul J (m b) (c * b) (velocity I m b)))
      (c • vectorIn I z (m 0) (velocity I m 0)) 0 := by
  have h1 := hm.1.continuousAt.eventually (z.open_source.eventually_mem hb)
  have h2 : AnalyticAt ℂ (fun b => z (m b)) 0 := analyticAt_iff_eventually_differentiableAt.2
    (h1.mono fun b hb => (hasDerivAt_chart hm hz hb).differentiableAt)
  have h3 : (fun b => vectorIn I z (m b) (complexMul J (m b) (c * b) (velocity I m b))) =ᶠ[𝓝 0]
      fun b => (c * b) • deriv (fun b => z (m b)) b := by
    filter_upwards [h1] with b hb
    rw [hz.vectorIn_complexMul hb, (hasDerivAt_chart hm hz hb).deriv]
  refine ((((hasDerivAt_id (0 : ℂ)).const_mul c).smul
    h2.deriv.differentiableAt.hasDerivAt).congr_of_eventuallyEq h3).congr_deriv ?_
  simp [(hasDerivAt_chart hm hz hb).deriv]

namespace IsLineField

/-- The velocity of a line is a field along it that vanishes at the end `∞`. -/
theorem velocity [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
    (hJ : ∀ x, HasHolomorphicFunctionsAt I J x) (hm : IsHolomorphicInto I J m)
    (hm' : IsHolomorphicInto I J m') (h : ∀ b ≠ 0, m' b⁻¹ = m b) :
    IsLineField I J m m' (velocity I m)
      fun b => complexMul J (m' b) (-b ^ 2) (LaszloRigidity.velocity I m' b) where
  left := isHolomorphicAlong_velocity hJ hm
  right := isHolomorphicAlong_complexMul hm' (isHolomorphicAlong_velocity hJ hm') (by fun_prop)
  inv b hb := by
    obtain ⟨N, z, hbz, hz⟩ := exists_chart (hJ (m b))
    have hbz' : m' b⁻¹ ∈ z.source := (h b hb).symm ▸ hbz
    have h1 := (hasDerivAt_chart hm' hz hbz').scomp b (hasDerivAt_inv hb)
    have h2 : (fun b => z (m b)) =ᶠ[𝓝 b] (fun b => z (m' b)) ∘ Inv.inv := by
      filter_upwards [eventually_ne_nhds hb] with a ha
      rw [comp_apply, h a ha]
    have h3 := (hasDerivAt_chart hm hz hbz).unique (h1.congr_of_eventuallyEq h2)
    refine hz.vectorIn_injective hbz (Eq.trans ?_ h3.symm)
    rw [← h b hb, hz.vectorIn_complexMul hbz', inv_pow]

/-- The leading terms of a vector field on fields along a line, all of whose points are zeros. -/
theorem leadingTerm (hX : IsHolomorphicField I J X) (hm : IsHolomorphicInto I J m)
    (hm' : IsHolomorphicInto I J m') (h : ∀ b ≠ 0, m' b⁻¹ = m b) {l : ℕ}
    (h0 : ∀ b, HasZeroOfOrder I J X l (m b)) (h0' : ∀ b, HasZeroOfOrder I J X l (m' b))
    {σ σ' : Fin l → ℂ → E} (hσ : ∀ i, IsLineField I J m m' (σ i) (σ' i)) :
    IsLineField I J m m' (fun b => leadingTerm I J X l (m b) fun i => σ i b)
      fun b => FurtherTheory.Faithful.leadingTerm I J X l (m' b) fun i => σ' i b where
  left := isHolomorphicAlong_leadingTerm hX hm h0 fun i => (hσ i).left
  right := isHolomorphicAlong_leadingTerm hX hm' h0' fun i => (hσ i).right
  inv b hb := by simp only [h b hb, (hσ _).inv b hb]

end IsLineField

namespace IsStandardLine

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  (hJ : ∀ x, HasHolomorphicFunctionsAt I J x) (h : IsStandardLine I J m m')
  (hX : IsHolomorphicField I J X) {l : ℕ} (h0 : HasZeroOfOrder I J X (l + 1) (m 0))
  (h0' : HasZeroOfOrder I J X (l + 1) (m' 0))

include hJ h hX h0 h0'

/-- A field that vanishes to the order `l + 1` at both ends of a line vanishes to the order `l`
along it. -/
theorem hasZeroOfOrder {k : ℕ} (hk : k ≤ l) (b : ℂ) :
    HasZeroOfOrder I J X k (m b) ∧ HasZeroOfOrder I J X k (m' b) := by
  induction k generalizing b with
  | zero => exact ⟨hasZeroOfOrder_zero (hJ _) X, hasZeroOfOrder_zero (hJ _) X⟩
  | succ k ih =>
    replace ih := ih (k.le_succ.trans hk)
    have key : ∀ σ σ' : Fin k → ℂ → E, (∀ i, IsLineField I J m m' (σ i) (σ' i)) →
        ∀ b, leadingTerm I J X k (m b) (fun i => σ i b) = 0 := fun σ σ' hσ => by
      obtain ⟨c, hc⟩ := h.exists_eq _ _ (.leadingTerm hX h.left h.right h.inv
        (fun b => (ih b).1) (fun b => (ih b).2) hσ)
        (leadingTerm_eq_zero_of_lt hX h0 (by lia) _) (leadingTerm_eq_zero_of_lt hX h0' (by lia) _)
      obtain ⟨N, z, hz0, hz⟩ := exists_chart (hJ (m 0))
      have h1 := hasDerivAt_leadingTerm hX h.left hz hz0 (fun b => (ih b).1)
        (hasZeroOfOrder_of_le h0 (by lia)) fun i => (hσ i).left
      simp only [hc, leadingTerm_eq_zero_of_lt hX h0 (show k + 1 < l + 1 by lia)] at h1
      have h2 := (hasDerivAt_complexMul_velocity h.left hz hz0 c).unique h1
      have h3 : vectorIn I z (m 0) (0 : E) = 0 := funext fun a => map_zero _
      have h4 : c = 0 := (smul_eq_zero.1 (h2.trans h3)).resolve_right fun h5 =>
        h.velocity_ne_zero (hz.vectorIn_injective hz0 (h5.trans h3.symm))
      intro b
      rw [hc, h4, zero_mul, complexMul, zero_re, zero_im, zero_smul, zero_smul,
        add_zero]
    have key' : ∀ b, HasZeroOfOrder I J X (k + 1) (m b) := fun b => by
      refine (ih b).1.succ hX
        (σ := fun p : {p : (ℂ → E) × (ℂ → E) // IsLineField I J m m' p.1 p.2} => p.1.1 b)
        (fun f hf hd => h.dComplex_eq_zero b f hf fun τ τ' hτ => hd ⟨(τ, τ'), hτ⟩)
        fun x => key (fun i => (x i).1.1) (fun i => (x i).1.2) (fun i => (x i).2) b
    refine ⟨key' b, ?_⟩
    obtain rfl | hb := eq_or_ne b 0
    · exact hasZeroOfOrder_of_le h0' (by lia)
    · rw [← inv_inv b, h.inv _ (inv_ne_zero hb)]
      exact key' _

/-- **Tuples that contain the direction of a line.** The leading term takes them to multiples of
this direction. -/
theorem exists_leadingTerm_eq (v : Fin l → E) : ∃ c : ℂ,
    leadingTerm I J X (l + 1) (m 0) (Fin.cons (velocity I m 0) v) =
      complexMul J (m 0) c (velocity I m 0) := by
  have ih := h.hasZeroOfOrder hJ hX h0 h0' le_rfl
  obtain ⟨N, z, hz0, hz⟩ := exists_chart (hJ (m 0))
  set d := vectorIn I z (m 0) (velocity I m 0) with hd
  have hL : ∀ v : Fin l → E,
      vectorIn I z (m 0) (leadingTerm I J X (l + 1) (m 0) (Fin.cons (velocity I m 0) v)) =
        fderiv ℂ (iteratedFDeriv ℂ l (fieldIn I z X)) (z (m 0)) d fun i =>
          vectorIn I z (m 0) (v i) := fun v => h0.vectorIn_leadingTerm hX hz hz0 _
  have h1 : (Submodule.span ℂ {d}).mkQ.compMultilinearMap
      (fderiv ℂ (iteratedFDeriv ℂ l (fieldIn I z X)) (z (m 0)) d).toMultilinearMap = 0 := by
    refine MultilinearMap.ext_of_span_eq_top
      (g := fun _ (p : {p : (ℂ → E) × (ℂ → E) // IsLineField I J m m' p.1 p.2}) =>
        vectorIn I z (m 0) (p.1.1 0)) (fun _ => span_vectorIn_eq_top hz hz0
          fun f hf hd => h.dComplex_eq_zero 0 f hf fun τ τ' hτ => hd ⟨(τ, τ'), hτ⟩) fun x => ?_
    obtain ⟨c, hc⟩ := h.exists_eq _ _ (.leadingTerm hX h.left h.right h.inv
      (fun b => (ih b).1) (fun b => (ih b).2) fun i => (x i).2)
      (leadingTerm_eq_zero_of_lt hX h0 l.lt_succ_self _)
      (leadingTerm_eq_zero_of_lt hX h0' l.lt_succ_self _)
    have h2 := hasDerivAt_leadingTerm hX h.left hz hz0 (fun b => (ih b).1) h0
      fun i => (x i).2.left
    simp only [hc] at h2
    have h3 := (hasDerivAt_complexMul_velocity h.left hz hz0 c).unique h2
    rw [hL] at h3
    refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_span_singleton.2 ⟨c, h3⟩)
  have h2 := congrArg (fun A => A fun i => vectorIn I z (m 0) (v i)) h1
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 ((Submodule.Quotient.mk_eq_zero _).1 h2)
  refine ⟨c, hz.vectorIn_injective hz0 ?_⟩
  rw [hL, hz.vectorIn_complexMul hz0]
  exact hc.symm

end IsStandardLine

namespace IsStandardLine

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  (hJ : ∀ x, HasHolomorphicFunctionsAt I J x) (h : IsStandardLine I J m m')
  (hX : IsHolomorphicField I J X) {l : ℕ} (h0 : HasZeroOfOrder I J X (l + 2) (m 0))
  (h0' : HasZeroOfOrder I J X (l + 2) (m' 0))

include hJ h hX h0 h0'

/-- **Tuples that contain the direction of a line twice.** The leading term is zero on them. -/
theorem leadingTerm_eq_zero (v : Fin l → E) : leadingTerm I J X (l + 2) (m 0)
    (Fin.cons (velocity I m 0) (Fin.cons (velocity I m 0) v)) = 0 := by
  have ih := fun b => (h.hasZeroOfOrder hJ hX h0 h0' le_rfl b).1
  obtain ⟨N, z, hz0, hz⟩ := exists_chart (hJ (m 0))
  set d := vectorIn I z (m 0) (velocity I m 0) with hd
  have h3 : ∀ x, vectorIn I z x (0 : E) = 0 := fun x => funext fun a => map_zero _
  have hL : ∀ v : Fin l → E, vectorIn I z (m 0) (leadingTerm I J X (l + 2) (m 0)
      (Fin.cons (velocity I m 0) (Fin.cons (velocity I m 0) v))) =
        (fderiv ℂ (iteratedFDeriv ℂ (l + 1) (fieldIn I z X)) (z (m 0)) d).curryLeft d fun i =>
          vectorIn I z (m 0) (v i) := fun v => by
    rw [h0.vectorIn_leadingTerm hX hz hz0, ContinuousMultilinearMap.curryLeft_apply,
      iteratedFDeriv_succ_apply_left]
    exact congrArg _ (funext fun i => Fin.cases rfl (fun _ => rfl) i)
  have h1 : ((fderiv ℂ (iteratedFDeriv ℂ (l + 1) (fieldIn I z X)) (z (m 0)) d).curryLeft
      d).toMultilinearMap = 0 := by
    refine MultilinearMap.ext_of_span_eq_top
      (g := fun _ (p : {p : (ℂ → E) × (ℂ → E) // IsLineField I J m m' p.1 p.2}) =>
        vectorIn I z (m 0) (p.1.1 0)) (fun _ => span_vectorIn_eq_top hz hz0
          fun f hf hd => h.dComplex_eq_zero 0 f hf fun τ τ' hτ => hd ⟨(τ, τ'), hτ⟩) fun x => ?_
    refine (hL _).symm.trans ?_
    have h2 := hasDerivAt_leadingTerm hX h.left hz hz0 ih h0
      (σ := Fin.cons (velocity I m) fun i => (x i).1.1)
      fun i => Fin.cases (isHolomorphicAlong_velocity hJ h.left) (fun i => (x i).2.left) i
    have h4 : ∀ b, leadingTerm I J X (l + 1) (m b)
        (fun i => (Fin.cons (velocity I m) fun i => (x i).1.1 : Fin (l + 1) → ℂ → E) i b) = 0 :=
      fun b => by
        obtain ⟨N, z, hb, hz⟩ := exists_chart (hJ (m b))
        exact leadingTerm_eq_zero_of_family hX (h.left.mdifferentiableAt hz hb) (.of_forall ih)
          (w := (1 : ℂ)) rfl
    simp only [h4, h3] at h2
    refine Eq.trans ?_ (h2.unique (hasDerivAt_const _ _))
    exact congrArg (fun v => vectorIn I z (m 0) (leadingTerm I J X (l + 2) (m 0)
      (Fin.cons (velocity I m 0) v))) (funext fun i => Fin.cases rfl (fun _ => rfl) i)
  refine hz.vectorIn_injective hz0 ((hL v).trans (Eq.trans ?_ (h3 _).symm))
  exact congrArg (fun A => A fun i => vectorIn I z (m 0) (v i)) h1

end IsStandardLine

/-- **The next order.** Let `X` vanish to the order `l + 2` at a point `x` and at the other ends of
standard lines through `x`, and along a family of points through `x`.  If the directions of the
lines and the tangent vectors of the family span the tangent space at `x`, then `X` vanishes to the
order `l + 3` at `x`. -/
theorem hasZeroOfOrder_succ [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
    (hJ : ∀ x, HasHolomorphicFunctionsAt I J x) (hX : IsHolomorphicField I J X) {l : ℕ} {x : M}
    (h0 : HasZeroOfOrder I J X (l + 2) x) {ι : Type*} {m m' : ι → ℂ → M}
    (h : ∀ i, IsStandardLine I J (m i) (m' i)) (hm : ∀ i, m i 0 = x)
    (h0' : ∀ i, HasZeroOfOrder I J X (l + 2) (m' i 0)) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {F : V → M} {a : V} (hF : MDifferentiableAt 𝓘(ℝ, V) I F a) (ha : F a = x)
    (hFX : ∀ᶠ b in 𝓝 a, HasZeroOfOrder I J X (l + 2) (F b))
    (hspan : ∀ f : M → ℂ, (∀ᶠ y in 𝓝 x, IsHolomorphicFunctionAt I J f y) →
      (∀ i, dComplex I f x (velocity I (m i) 0) = 0) →
      (∀ w, dComplex I f x (mfderiv 𝓘(ℝ, V) I F a w) = 0) → dComplex I f x = 0) :
    HasZeroOfOrder I J X (l + 3) x := by
  refine h0.succ hX (σ := Sum.elim (fun i => velocity I (m i) 0)
    fun w => (mfderiv 𝓘(ℝ, V) I F a w : E)) (fun f hf h1 => hspan f hf (fun i => h1 (Sum.inl i))
      fun w => h1 (Sum.inr w)) fun y => ?_
  by_cases hy : ∃ i w, y i = Sum.inr w
  · obtain ⟨i, w, hi⟩ := hy
    rw [← h0.leadingTerm_comp_perm hX _ (Equiv.swap 0 i)]
    subst ha
    refine leadingTerm_eq_zero_of_family hX hF hFX (w := w) ?_
    rw [Function.comp_apply, Equiv.swap_apply_left, hi]
    rfl
  · have h2 : ∀ i, ∃ x, y i = Sum.inl x := fun i => by
      rcases e : y i with x | w
      · exact ⟨x, rfl⟩
      · exact (hy ⟨i, w, e⟩).elim
    choose q hq using h2
    simp only [hq]
    change leadingTerm I J X (l + 2) x (fun i => velocity I (m (q i)) 0) = 0
    obtain ⟨N, z, hz, hx, -⟩ := id h0
    have h3 : ∀ (i : ι) (v : Fin (l + 1) → E), ∃ c : ℂ, leadingTerm I J X (l + 2) x
        (Fin.cons (velocity I (m i) 0) v) = complexMul J x c (velocity I (m i) 0) := fun i v => by
      have h4 := (h i).exists_leadingTerm_eq hJ hX ((hm i).symm ▸ h0) (h0' i) v
      rwa [hm] at h4
    have h4 : ∀ (i : ι) (v : Fin l → E), leadingTerm I J X (l + 2) x
        (Fin.cons (velocity I (m i) 0) (Fin.cons (velocity I (m i) 0) v)) = 0 := fun i v => by
      have h4 := (h i).leadingTerm_eq_zero hJ hX ((hm i).symm ▸ h0) (h0' i) v
      rwa [hm] at h4
    set v : Fin (l + 2) → E := fun i => velocity I (m (q i)) 0
    have hv : v = Fin.cons (v 0) (Fin.cons (v 1) fun i => v i.succ.succ) :=
      funext fun i => Fin.cases rfl (fun i => Fin.cases rfl (fun _ => rfl) i) i
    obtain ⟨c₀, hc₀⟩ := h3 (q 0) (Fin.cons (v 1) fun i => v i.succ.succ)
    obtain ⟨c₁, hc₁⟩ := h3 (q 1) (Fin.cons (v 0) fun i => v i.succ.succ)
    have hs : leadingTerm I J X (l + 2) x (Fin.cons (v 1) (Fin.cons (v 0) fun i => v i.succ.succ)) =
        leadingTerm I J X (l + 2) x v := by
      rw [← h0.leadingTerm_comp_perm hX v (Equiv.swap 0 1)]
      congr 1
      funext i
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
      · simp
      · simp
      · rw [comp_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
          (by simp [Fin.ext_iff])]
        rfl
    have hz0 : ∀ v : E, complexMul J x 0 v = 0 := fun v => by
      simp [complexMul]
    rw [hs] at hc₁
    obtain rfl | hne := eq_or_ne c₁ 0
    · rw [hc₁, hz0]
    have hv1 : v 1 = complexMul J x (c₁⁻¹ * c₀) (v 0) := by
      refine hz.vectorIn_injective hx ?_
      have h5 := congrArg (vectorIn I z x) (hc₁.symm.trans ((congrArg _ hv).trans hc₀))
      rw [hz.vectorIn_complexMul hx, hz.vectorIn_complexMul hx] at h5
      rw [hz.vectorIn_complexMul hx, mul_smul, eq_inv_smul_iff₀ hne]
      exact h5
    have h5 := h0.leadingTerm_complexMul hX (Fin.cons 1 (Fin.cons (c₁⁻¹ * c₀) 1))
      (Fin.cons (v 0) (Fin.cons (v 0) fun i => v i.succ.succ))
    rw [h4 (q 0)] at h5
    have h6 : v = fun i => complexMul J x
        ((Fin.cons 1 (Fin.cons (c₁⁻¹ * c₀) 1) : Fin (l + 2) → ℂ) i)
        ((Fin.cons (v 0) (Fin.cons (v 0) fun i => v i.succ.succ) : Fin (l + 2) → E) i) := by
      have h7 : ∀ v : E, complexMul J x 1 v = v := fun v => by simp [complexMul]
      exact hv.trans (funext fun i => Fin.cases (h7 _).symm (fun i => Fin.cases hv1
        (fun _ => (h7 _).symm) i) i)
    rw [h6]
    refine h5.trans (hz.vectorIn_injective hx ?_)
    rw [hz.vectorIn_complexMul hx]
    have h8 : vectorIn I z x (0 : E) = 0 := funext fun a => map_zero _
    rw [h8, smul_zero]

end LaszloRigidity
