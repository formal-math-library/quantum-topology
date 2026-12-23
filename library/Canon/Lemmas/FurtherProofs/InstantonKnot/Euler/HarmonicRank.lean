/-
Harmonic functions and one-forms on closed three-manifolds and the first Betti number.
-/
import Canon.Lemmas.Manifold.CircleLattice.FirstBetti
import Canon.Lemmas.Manifold.WindingHomUniverse
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.CircleClosure
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.FormIndex
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.FrameForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Slices
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.DefectForm

/-!
# Harmonic forms on closed three-manifolds

On a closed Riemannian three-manifold each closed one-form is the sum of a harmonic form and a
gradient.  So the harmonic one-forms are counted by the first Betti number, and the harmonic
functions are the constants.

## Main results

* `FurtherProofs.InstantonKnot.hessianOperator_eq_zero_iff`: harmonic functions and one-forms.
* `FurtherProofs.InstantonKnot.exists_harmonic_add_gradient`: closed one-forms.
* `FurtherProofs.InstantonKnot.MetricFrame.harmonicRank_eq`,
  `FurtherProofs.InstantonKnot.FloerSlice.harmonicRank_eq`: their number.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold MeasureTheory Module Function

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

open MetricBundle

/-- The homomorphisms of a finitely generated abelian group to the integers have its rank. -/
private theorem finrank_addMonoidHom_int (G : Type*) [AddCommGroup G] [inst : Module ℤ G]
    [Module.Finite ℤ G] : finrank ℤ (G →+ ℤ) = finrank ℤ G := by
  obtain rfl : inst = AddCommGroup.toIntModule G := Subsingleton.elim _ _
  have h : (Submodule.torsion ℤ G).dualAnnihilator = ⊤ := eq_top_iff.2 fun f _ =>
    (Submodule.mem_dualAnnihilator _).2 fun x hx => by
      obtain ⟨r, hr⟩ := (Submodule.mem_torsion_iff x).1 hx
      have h1 : (r : ℤ) * f x = 0 := by
        rw [← smul_eq_mul, ← map_smul]
        exact (congrArg f hr).trans (map_zero f)
      exact (mul_eq_zero.1 h1).resolve_left (nonZeroDivisors.ne_zero r.2)
  rw [(addMonoidHomLequivInt ℤ).finrank_eq, ← finrank_top, ← h,
    ← (Submodule.torsion ℤ G).dualQuotEquivDualAnnihilator.finrank_eq]
  exact (finrank_linearMap_self ..).trans (finrank_quotient_eq_of_le_torsion le_rfl)

section Forms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {n : ℕ}

/-- A form is determined by its values on the frame. -/
theorem MetricFrame.form_eq_of_forall (T : MetricFrame I N n) {p : ℕ} {x : N}
    {η θ : TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ}
    (h : ∀ v : Fin p → Fin n, η (fun i => T.frame (v i) x) = θ fun i => T.frame (v i) x) :
    η = θ := by
  obtain ⟨b, hb⟩ := T.exists_basis_eq_frame x
  refine ContinuousAlternatingMap.toAlternatingMap_injective (b.ext_alternating fun v _ => ?_)
  simp only [hb]
  exact h v

/-- The differential of a function in the frame. -/
theorem MetricFrame.components_eq_gradient_iff {T : MetricFrame I N n}
    {θ : (x : N) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ} {f : N → ℝ} :
    T.components θ = (trivial T ℝ).gradient f ↔ ∀ x v, θ x ![v] = mvfderiv I f x v := by
  have h1 (x : N) (i : Fin n) : (trivial T ℝ).gradient f x i = mvfderiv I f x (T.frame i x) :=
    deriv_trivial i f x
  refine ⟨fun h x v => ?_, fun h => funext fun x => PiLp.ext fun i => (h x _).trans (h1 x i).symm⟩
  have h2 : θ x = ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
      (mvfderiv I f x) := T.form_eq_of_forall fun v => by
    have h3 : (fun i => T.frame (v i) x) = ![T.frame (v 0) x] := by
      funext i
      fin_cases i
      rfl
    rw [h3]
    exact (congrArg (fun a : PiLp 2 fun _ : Fin n => ℝ => a (v 0)) (congrFun h x)).trans (h1 x _)
  rw [h2]
  rfl

/-- The gradient of a constant. -/
theorem gradient_const (T : MetricFrame I N n) (r : ℝ) : (trivial T ℝ).gradient (fun _ => r) = 0 :=
  funext fun x => PiLp.ext fun i => (deriv_trivial i _ x).trans (frameDeriv_fun_const ..)

/-- A form is zero if its components are. -/
theorem MetricFrame.eq_zero_of_components {T : MetricFrame I N n}
    {θ : (x : N) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ} (h : T.components θ = 0) : θ = 0 :=
  funext fun x => ContinuousAlternatingMap.ext_fin_one fun v => by
    rw [components_eq_gradient_iff.1 (h.trans (gradient_const T 0).symm) x v, mvfderiv_const]
    rfl

/-- A function whose gradient is zero is constant. -/
theorem exists_eq_of_gradient_eq_zero [ConnectedSpace N] {T : MetricFrame I N n} {f : N → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (h : (trivial T ℝ).gradient f = 0) : ∃ r, ∀ x, f x = r := by
  have h1 : T.components 0 = (trivial T ℝ).gradient f := h.symm
  have h2 := MetricFrame.components_eq_gradient_iff.1 h1
  obtain ⟨y⟩ := (inferInstance : Nonempty N)
  exact ⟨_, fun x => eq_of_mfderiv_eq_zero_of_isPreconnected isOpen_univ isPreconnected_univ
    (fun z _ => hf.mdifferentiable (by simp) z)
    (fun z _ => ContinuousLinearMap.ext fun v => (h2 z v).symm) (mem_univ x) (mem_univ y)⟩

end Forms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : Type*}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] {T : MetricFrame I N 3}

/-- **Closed forms** have no curl. -/
theorem curl_components_eq_zero_iff {θ : (x : N) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ}
    (hθ : IsSmoothForm I θ) :
    (trivial T ℝ).curl (T.components θ) = 0 ↔ Manifold.extDeriv I θ = 0 := by
  refine ⟨fun h => funext fun x => T.form_eq_of_forall fun v => ?_, fun h => ?_⟩
  · have h1 (i : Fin 3) : (trivial T ℝ).extDeriv (T.components θ) (i + 1) (i + 2) x = 0 :=
      congrArg (fun a : PiLp 2 fun _ : Fin 3 => ℝ => a i) (congrFun h x)
    have h2 (i j : Fin 3) : (trivial T ℝ).extDeriv (T.components θ) i j x = 0 := by
      obtain rfl | ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩ :
          i = j ∨ (∃ k, i = k + 1 ∧ j = k + 2) ∨ ∃ k, j = k + 1 ∧ i = k + 2 := by decide +revert
      · exact sub_self _
      · exact h1 k
      · exact (neg_sub _ _).symm.trans (neg_eq_zero.2 (h1 k))
    have h3 : (fun i => T.frame (v i) x) = ![T.frame (v 0) x, T.frame (v 1) x] := by
      funext i
      fin_cases i <;> rfl
    rw [h3]
    exact (T.extDeriv_components hθ _ _ x).symm.trans (h2 _ _)
  · funext x
    ext i
    exact (T.extDeriv_components hθ _ _ x).trans (by rw [h]; rfl)

variable [MeasurableSpace E] [BorelSpace E] [CompactSpace N] [T2Space N]

/-- A smooth section whose square has integral zero is zero. -/
private theorem eq_zero_of_integral [MeasurableSpace N] [BorelSpace N]
    {a : N → PiLp 2 fun _ : Fin 3 => ℝ} (ha : (trivial T ℝ).forms.IsSmooth a)
    (h : ∫ x, ⟪a x, a x⟫ ∂T.volume = 0) : a = 0 := by
  have h1 : SmoothSection.mk (trivial T ℝ).forms a ha = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ), SmoothSection.inner_def]
    exact h
  exact congrArg DFunLike.coe h1

/-- **Harmonic functions and one-forms**: the kernel of the operator
`(f, a) ↦ (div a, curl a - grad f)`. -/
theorem hessianOperator_eq_zero_iff
    {u : SmoothSection ((trivial T ℝ).prod (trivial T ℝ).forms)} :
    (isParallelSymbol_hessianSymbol (trivial T ℝ)).operator u = 0 ↔
      (trivial T ℝ).gradient (fun x => (u x).fst) = 0 ∧
      (trivial T ℝ).curl (fun x => (u x).snd) = 0 ∧
      (trivial T ℝ).divergence (fun x => (u x).snd) = 0 := by
  obtain ⟨hf, ha⟩ := isSmooth_prod.1 u.isSmooth
  set f : N → ℝ := fun x => (u x).fst
  set a : N → PiLp 2 fun _ : Fin 3 => ℝ := fun x => (u x).snd
  have h0 (x : N) := u.isSmooth.isDiffAt x
  have h1 := (isParallelSymbol_hessianSymbol (trivial T ℝ)).operator_apply u
  refine ⟨fun h => ?_, fun ⟨h2, h3, h4⟩ => DFunLike.ext _ _ fun x => (h1 x).trans ?_⟩
  · have h2 (x : N) := (h1 x).symm.trans (congrArg (fun w => w x) h)
    have h3 : (trivial T ℝ).curl a = (trivial T ℝ).gradient f := funext fun x => PiLp.ext fun j =>
      sub_eq_zero.1 ((sum_hessianMap_snd (h0 x) j).symm.trans
        (congrArg (fun p : WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ) => p.snd j) (h2 x)))
    borelize N
    have h4 : (trivial T ℝ).gradient f = 0 := eq_zero_of_integral (isSmooth_gradient hf) (by
      have h5 := integral_inner_curl ha (isSmooth_gradient hf)
      rw [h3, curl_gradient (isSmooth_trivial.1 hf)] at h5
      exact h5.trans (by simp))
    exact ⟨h4, h3.trans h4, funext fun x =>
      (sum_hessianMap_fst (h0 x)).symm.trans (congrArg WithLp.fst (h2 x))⟩
  · refine WithLp.ofLp_injective 2 (Prod.ext ((sum_hessianMap_fst (h0 x)).trans (congrFun h4 x))
      (PiLp.ext fun j => (sum_hessianMap_snd (h0 x) j).trans (sub_eq_zero.2 ?_)))
    exact congrArg (fun p : PiLp 2 fun _ : Fin 3 => ℝ => p j) (congrFun (h3.trans h2.symm) x)

/-- There are finitely many independent harmonic functions and one-forms. -/
theorem finiteDimensional_ker_hessianOperator (T : MetricFrame I N 3) : FiniteDimensional ℝ
    (LinearMap.ker (isParallelSymbol_hessianSymbol (trivial T ℝ)).operator) := by
  obtain ⟨_, _, h⟩ := (isParallelSymbol_hessianSymbol (trivial T ℝ)).exists_isDirac
    inner_hessianMap hessianMap_hessianMap
    ((isParallelSymbol_hessianSymbol (trivial T ℝ)).isSymmetric_operator inner_hessianMap)
    (Y := 0) fun _ _ => (add_zero _).symm
  have h1 := h.solvableOperator.toRegularOperator.finiteDimensional_ker_sub 0
  rwa [zero_smul, sub_zero] at h1

/-- **Closed one-forms** are sums of harmonic forms and gradients. -/
theorem exists_harmonic_add_gradient {a : N → PiLp 2 fun _ : Fin 3 => ℝ}
    (ha : (trivial T ℝ).forms.IsSmooth a) (h0 : (trivial T ℝ).curl a = 0) :
    ∃ (b : N → PiLp 2 fun _ : Fin 3 => ℝ) (f : N → ℝ), (trivial T ℝ).forms.IsSmooth b ∧
      (trivial T ℝ).curl b = 0 ∧ (trivial T ℝ).divergence b = 0 ∧ ContMDiff I 𝓘(ℝ) ∞ f ∧
        a = b + (trivial T ℝ).gradient f := by
  borelize N
  have := finiteDimensional_ker_hessianOperator T
  set K := LinearMap.ker (isParallelSymbol_hessianSymbol (trivial T ℝ)).operator
  let P (c : N → PiLp 2 fun _ : Fin 3 => ℝ) (hc : (trivial T ℝ).forms.IsSmooth c) :
      SmoothSection ((trivial T ℝ).prod (trivial T ℝ).forms) :=
    .mk _ (fun x => WithLp.toLp 2 (0, c x)) (isSmooth_prod.2 ⟨isSmooth_zero, hc⟩)
  set p := K.starProjection (P a ha)
  obtain ⟨-, h1, h2⟩ := hessianOperator_eq_zero_iff.1 (K.starProjection_apply_mem (P a ha))
  have hb := (isSmooth_prod.1 p.isSmooth).2
  obtain ⟨f, hf, hfa⟩ := exists_eq_gradient (ha.sub hb) (funext fun x => PiLp.ext fun i => by
      refine (extDeriv_sub (ha.isDiffAt x) (hb.isDiffAt x) _ _).trans ?_
      rw [← curl_apply, ← curl_apply, h0, h1, sub_self]
      rfl) fun c hc h3 h4 => by
    have h5 := K.starProjection_inner_eq_zero (P a ha) (P c hc) (hessianOperator_eq_zero_iff.2
      ⟨gradient_const T 0, h3, h4⟩)
    rw [SmoothSection.inner_def] at h5
    refine (integral_congr_ae (.of_forall fun x => ?_)).trans h5
    show _ = ⟪_, (0 : ℝ)⟫ + ⟪a x - (p x).snd, c x⟫
    rw [inner_zero_right, zero_add]
  exact ⟨_, f, hb, h1, h2, hf, funext fun x => by
    rw [Pi.add_apply, ← hfa, add_sub_cancel]⟩

/-- A function is constant near each point if its gradient has no divergence. -/
private theorem gradient_eq_zero_of_harmonic {f : N → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (h : (trivial T ℝ).divergence ((trivial T ℝ).gradient f) = 0) :
    (trivial T ℝ).gradient f = 0 := by
  borelize N
  have h1 : (trivial T ℝ).forms.IsSmooth ((trivial T ℝ).gradient f) :=
    isSmooth_gradient (isSmooth_trivial.2 hf)
  have h2 := integral_inner_divergence (trivial T ℝ) (isSmooth_trivial.2 hf) h1
    (.inl (HasCompactSupport.of_compactSpace _))
  rw [h] at h2
  exact eq_zero_of_integral h1 (neg_eq_zero.1 (h2.symm.trans (by simp)))

variable (T) in
/-- A number and a closed one-form as a pair of a function and a one-form. -/
def MetricFrame.closedPair : ℝ × LinearMap.ker (extDerivLinear I N 1) →ₗ[ℝ]
    SmoothSection ((trivial T ℝ).prod (trivial T ℝ).forms) where
  toFun p := .mk _ (fun x => WithLp.toLp 2 (p.1, T.components p.2.1.1 x))
    (isSmooth_prod.2 ⟨isSmooth_trivial.2 contMDiff_const, T.isSmooth_components p.2.1.2⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Such a pair is harmonic if the form is coclosed. -/
theorem MetricFrame.operator_closedPair_eq_zero_iff
    {p : ℝ × LinearMap.ker (extDerivLinear I N 1)} :
    (isParallelSymbol_hessianSymbol (trivial T ℝ)).operator (T.closedPair p) = 0 ↔
      (trivial T ℝ).divergence (T.components p.2.1.1) = 0 :=
  hessianOperator_eq_zero_iff.trans ⟨fun h => h.2.2, fun h => ⟨gradient_const T p.1,
    (curl_components_eq_zero_iff p.2.1.2).2 (LinearMap.mem_ker.1 p.2.2), h⟩⟩

/-- The pair determines the number and the form. -/
theorem MetricFrame.injective_closedPair [Nonempty N] : Injective T.closedPair :=
  (injective_iff_map_eq_zero _).2 fun p hp => by
    have h1 (x : N) : (p.1, T.components p.2.1.1 x) = 0 :=
      congrArg (fun u : SmoothSection _ => (u x).ofLp) hp
    obtain ⟨x⟩ := (inferInstance : Nonempty N)
    exact Prod.ext (Prod.ext_iff.1 (h1 x)).1 (Subtype.ext (Subtype.ext
      (MetricFrame.eq_zero_of_components (funext fun x => (Prod.ext_iff.1 (h1 x)).2))))

/-- Harmonic functions are constant and harmonic forms are closed. -/
theorem MetricFrame.ker_le_range_closedPair [ConnectedSpace N] :
    LinearMap.ker (isParallelSymbol_hessianSymbol (trivial T ℝ)).operator ≤
      LinearMap.range T.closedPair := fun u hu => by
  obtain ⟨h1, h2, -⟩ := hessianOperator_eq_zero_iff.1 hu
  obtain ⟨hf, ha⟩ := isSmooth_prod.1 u.isSmooth
  obtain ⟨θ, hθ, hθa⟩ := T.exists_components_eq ha
  obtain ⟨r, hr⟩ := exists_eq_of_gradient_eq_zero (isSmooth_trivial.1 hf) h1
  rw [← hθa, curl_components_eq_zero_iff hθ] at h2
  exact ⟨(r, ⟨⟨θ, hθ⟩, LinearMap.mem_ker.2 h2⟩), DFunLike.ext _ _ fun x =>
    WithLp.ofLp_injective 2 (Prod.ext (hr x).symm (congrFun hθa x))⟩

/-- **Harmonic functions and one-forms** are counted by the first Betti number. -/
theorem MetricFrame.harmonicRank_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : Type} [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
    (T : MetricFrame I N 3) :
    T.harmonicRank = finrank ℝ (deRhamCohomology I N 1) + 1 := by
  have := finiteDimensional_ker_hessianOperator T
  set K := LinearMap.ker (isParallelSymbol_hessianSymbol (trivial T ℝ)).operator
  obtain ⟨q, hq, hq0⟩ : ∃ q : LinearMap.ker (extDerivLinear I N 1) →ₗ[ℝ] deRhamCohomology I N 1,
      Surjective q ∧ ∀ z, q z = 0 ↔
        ∃ f, ContMDiff I 𝓘(ℝ) ∞ f ∧ T.components z.1.1 = (trivial T ℝ).gradient f :=
    ⟨Submodule.mkQ _, Submodule.mkQ_surjective _, fun z => (Submodule.Quotient.mk_eq_zero _).trans
      ((mem_exactForms_one_iff _).trans (exists_congr fun f => and_congr_right fun _ =>
        MetricFrame.components_eq_gradient_iff.symm))⟩
  let W := K.comap T.closedPair
  let e₁ : W ≃ₗ[ℝ] K := (Submodule.equivMapOfInjective _ T.injective_closedPair W).trans
    (.ofEq _ _ (Submodule.map_comap_eq_of_le T.ker_le_range_closedPair))
  have h₂ : Bijective ((LinearMap.id.prodMap q) ∘ₗ W.subtype) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun p hp => ?_, fun ⟨r, y⟩ => ?_⟩
    · obtain ⟨hp1, hp2⟩ := Prod.ext_iff.1 hp
      obtain ⟨f, hf, hfp⟩ := (hq0 p.1.2).1 hp2
      have h1 := MetricFrame.operator_closedPair_eq_zero_iff.1 p.2
      rw [hfp] at h1
      exact Subtype.ext (Prod.ext hp1 (Subtype.ext (Subtype.ext
        (MetricFrame.eq_zero_of_components (hfp.trans (gradient_eq_zero_of_harmonic hf h1))))))
    · obtain ⟨z, rfl⟩ := hq y
      obtain ⟨b, f, hb, hb1, hb2, hf, hfz⟩ := exists_harmonic_add_gradient
        (T.isSmooth_components z.1.2)
        ((curl_components_eq_zero_iff z.1.2).2 (LinearMap.mem_ker.1 z.2))
      obtain ⟨θ, hθ, rfl⟩ := T.exists_components_eq hb
      let w : LinearMap.ker (extDerivLinear I N 1) :=
        ⟨⟨θ, hθ⟩, LinearMap.mem_ker.2 ((curl_components_eq_zero_iff hθ).1 hb1)⟩
      have h1 : q (z - w) = 0 := (hq0 _).2 ⟨f, hf, funext fun x =>
        sub_eq_of_eq_add' (congrFun hfz x)⟩
      exact ⟨⟨(r, w), MetricFrame.operator_closedPair_eq_zero_iff.2 hb2⟩,
        Prod.ext rfl (sub_eq_zero.1 ((map_sub q z w).symm.trans h1)).symm⟩
  let e := e₁.symm.trans (.ofBijective _ h₂)
  have := Module.Finite.equiv e
  have := Module.Finite.of_surjective (LinearMap.snd ℝ ℝ (deRhamCohomology I N 1))
    Prod.snd_surjective
  rw [show T.harmonicRank = finrank ℝ K from rfl, e.finrank_eq, Module.finrank_prod, finrank_self,
    add_comm]

/-- **Harmonic forms and the first Betti number.** -/
theorem FloerSlice.harmonicRank_eq (N : FloerSlice) :
    N.frame.harmonicRank = N.marked.betti + 1 := by
  have := finite_homology_one_of_compact (𝓡 3) (M := N.Space)
  rw [N.frame.harmonicRank_eq, (finite_finrank_deRhamCohomology_one (𝓡 3) N.Space).2,
    finrank_addMonoidHom_int]
  rfl

end FurtherProofs.InstantonKnot

end
