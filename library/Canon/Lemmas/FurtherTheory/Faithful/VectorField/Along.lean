/-
The leading terms of a holomorphic vector field along holomorphic maps and under holomorphic maps.
-/
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Jets

/-!
# Leading terms along holomorphic maps

Along a holomorphic map whose values are zeros of order `l` of a holomorphic vector field, the
leading term takes holomorphic families of tangent vectors to such families.  It is natural under
the diffeomorphisms that carry complex structures and holomorphic fields to each other.

## Main definitions

* `FurtherTheory.Faithful.IsHolomorphicInto`: holomorphic maps from a complex vector space;
* `FurtherTheory.Faithful.IsHolomorphicAlong`: holomorphic families of tangent vectors.

## Main results

* `FurtherTheory.Faithful.isHolomorphicAlong_leadingTerm`;
* `FurtherTheory.Faithful.leadingTerm_map`, `FurtherTheory.Faithful.leadingTerm_selfMap`.
-/

open Filter Function Module Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]

/-- The map `F` from a complex vector space is holomorphic: its composites with holomorphic
functions are. -/
def IsHolomorphicInto (J : M → E → E) (F : D → M) : Prop :=
  Continuous F ∧ ∀ (f : M → ℂ) (a : D), (∀ᶠ x in 𝓝 (F a), IsHolomorphicFunctionAt I J f x) →
    DifferentiableAt ℂ (fun b => f (F b)) a

/-- The tangent vectors `σ a` at the points `F a` depend holomorphically on `a`: the derivatives of
holomorphic functions along them do. -/
def IsHolomorphicAlong (J : M → E → E) (F : D → M) (σ : D → E) : Prop :=
  ∀ (f : M → ℂ) (a : D), (∀ᶠ x in 𝓝 (F a), IsHolomorphicFunctionAt I J f x) →
    DifferentiableAt ℂ (fun b => dComplex I f (F b) (σ b)) a

variable {I} {J : M → E → E} {X : M → E} (hX : IsHolomorphicField I J X) {l : ℕ}

include hX

/-- **Leading terms along holomorphic maps** are holomorphic. -/
theorem isHolomorphicAlong_leadingTerm {F : D → M} (hF : IsHolomorphicInto I J F)
    (h : ∀ a, HasZeroOfOrder I J X l (F a)) {σ : Fin l → D → E}
    (hσ : ∀ i, IsHolomorphicAlong I J F (σ i)) :
    IsHolomorphicAlong I J F fun a => leadingTerm I J X l (F a) fun i => σ i a := by
  intro f a hf
  obtain ⟨N, z, hz, hm, -⟩ := h a
  have h1 : (fun b => dComplex I f (F b) (leadingTerm I J X l (F b) fun i => σ i b)) =ᶠ[𝓝 a]
      fun b => fderiv ℂ (fun c => f (z.symm c)) (z (F b))
        (iteratedFDeriv ℂ l (fieldIn I z X) (z (F b)) fun i => vectorIn I z (F b) (σ i b)) := by
    filter_upwards [hF.1.continuousAt.eventually (hf.and (z.open_source.eventually_mem hm))] with b
      hb
    rw [hz.dComplex_eq hb.2 hb.1.1, (hz.differentiableAt hb.2 hb.1).fderiv_restrictScalars ℝ,
      ← (h b).vectorIn_leadingTerm hX hz hb.2]
    rfl
  refine DifferentiableAt.congr_of_eventuallyEq ?_ h1
  have h2 : DifferentiableAt ℂ (fun b => z (F b)) a := differentiableAt_pi.2 fun i =>
    hF.2 _ a (hz.eventually hm i)
  have h3 : ∀ i, DifferentiableAt ℂ (fun b => vectorIn I z (F b) (σ i b)) a := fun i =>
    differentiableAt_pi.2 fun j => hσ i _ a (hz.eventually hm j)
  have h4 : DifferentiableAt ℂ (iteratedFDeriv ℂ l (fieldIn I z X)) (z (F a)) :=
    (((hX.analyticAt hz hm).contDiffAt (n := ω)).iteratedFDeriv_right (m := 1)
      (by simp)).differentiableAt (by simp)
  exact ((hz.analyticAt hm hf).fderiv.differentiableAt.comp a h2).clm_apply
    ((h4.comp a h2).hasFDerivAt.continuousMultilinearMap_apply
      fun i => (h3 i).hasFDerivAt).differentiableAt

omit hX

section Map

variable {J' : M → E → E} {X' : M → E} {f : M → ℂ} {T : M ≃ₜ M} (hT : ContMDiff I I ∞ T)
  (hT' : ContMDiff I I ∞ T.symm)

include hT hT'

theorem dSelf_symm_dSelf (m : M) (v : E) : dSelf I T.symm (T m) (dSelf I T m v) = v := by
  have h1 := ((hT' (T m)).mdifferentiableAt (by simp)).hasMFDerivAt.comp m
    ((hT m).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : T.symm ∘ T = id := funext T.symm_apply_apply
  rw [h2] at h1
  exact congrArg (fun L : E →L[ℝ] E => L v) (h1.mfderiv.symm.trans mfderiv_id)

variable (hJ : ∀ m v, dSelf I T m (J' m v) = J (T m) (dSelf I T m v))

include hJ

theorem dSelf_symm_complexStructure (m : M) (v : E) :
    dSelf I T.symm m (J m v) = J' (T.symm m) (dSelf I T.symm m v) := by
  obtain ⟨m, rfl⟩ := T.surjective m
  have h1 : dSelf I T m (dSelf I T.symm (T m) v) = v := by
    simpa using dSelf_symm_dSelf (T := T.symm) hT' hT (T m) v
  rw [← h1, ← hJ, dSelf_symm_dSelf hT hT', h1, T.symm_apply_apply]

omit hT' in
/-- Holomorphic functions, read through a diffeomorphism that carries complex structures to each
other, are holomorphic. -/
theorem IsHolomorphicFunctionAt.comp_diffeomorph {m : M}
    (hf : IsHolomorphicFunctionAt I J f (T m)) : IsHolomorphicFunctionAt I J' (f ∘ T) m :=
  ⟨hf.1.comp m (hT m), fun v => by
    rw [dComplex_comp_self hf.1 hT, dComplex_comp_self hf.1 hT, hJ, hf.2]⟩

/-- The image of a holomorphic vector field under a diffeomorphism that carries complex structures
to each other is holomorphic. -/
theorem IsHolomorphicField.map (hX' : IsHolomorphicField I J' X') :
    IsHolomorphicField I J fun m => dSelf I T (T.symm m) (X' (T.symm m)) := by
  intro f m hf
  have h1 : ∀ᶠ x in 𝓝 (T.symm m), IsHolomorphicFunctionAt I J f (T x) := by
    refine T.continuous.continuousAt.eventually ?_
    rwa [T.apply_symm_apply]
  have h2 := hX' (f ∘ T) (T.symm m) (h1.mono fun x hx => hx.comp_diffeomorph hT hJ)
  filter_upwards [T.symm.continuous.continuousAt.eventually h2.eventually_nhds, hf.eventually_nhds]
    with x hx hx'
  have h3 : IsHolomorphicFunctionAt I J
      ((fun y => dComplex I (f ∘ T) y (X' y)) ∘ T.symm) x :=
    hx.self_of_nhds.comp_diffeomorph (T := T.symm) hT' (dSelf_symm_complexStructure hT hT' hJ)
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [hx'] with y hy
  have h4 : T (T.symm y) = y := T.apply_symm_apply y
  have h5 := dComplex_comp_self (f := f) (m := T.symm y) (by rw [h4]; exact hy.1) hT
    (X' (T.symm y))
  rw [h4] at h5
  exact h5.symm

/-- **Naturality of leading terms** under the diffeomorphisms that carry complex structures and
holomorphic fields to each other. -/
theorem leadingTerm_map (hX' : IsHolomorphicField I J' X') (hX : IsHolomorphicField I J X)
    (hTX : ∀ m, dSelf I T m (X' m) = X (T m)) {m : M} (h : HasZeroOfOrder I J' X' l m) :
    HasZeroOfOrder I J X l (T m) ∧ ∀ v, leadingTerm I J X l (T m) (fun i => dSelf I T m (v i)) =
      dSelf I T m (leadingTerm I J' X' l m v) := by
  obtain ⟨N, z, hz, hm, hz0⟩ := id h
  set z' := T.symm.transOpenPartialHomeomorph z
  have hz'a : ∀ x, z' (T x) = z x := fun x => congrArg z (T.symm_apply_apply x)
  have hz's : IsHolomorphicChart I J z' :=
    ⟨fun x hx a => (hz.holomorphic (T.symm x) hx a).comp_diffeomorph (T := T.symm) hT'
      (dSelf_symm_complexStructure hT hT' hJ), hT.comp_contMDiffOn hz.contMDiffOn_symm⟩
  have hm' : T m ∈ z'.source := by
    change T.symm (T m) ∈ z.source
    rwa [T.symm_apply_apply]
  have hv : ∀ x ∈ z.source, ∀ v, vectorIn I z' (T x) (dSelf I T x v) = vectorIn I z x v :=
    fun x hx v => funext fun a => by
      have hx' : T x ∈ z'.source := by
        change T.symm (T x) ∈ z.source
        rwa [T.symm_apply_apply]
      refine (dComplex_comp_self (hz's.holomorphic (T x) hx' a).1 hT v).symm.trans ?_
      rw [show (fun y => z' y a) ∘ T = fun y => z y a from funext fun y => congrFun (hz'a y) a]
      rfl
  have hXz : fieldIn I z' X =ᶠ[𝓝 (z m)] fieldIn I z X' := by
    filter_upwards [z.open_target.mem_nhds (z.map_source hm)] with c hc
    change vectorIn I z' (T (z.symm c)) (X (T (z.symm c))) = _
    rw [← hTX, hv _ (z.map_target hc), fieldIn]
  have h' : HasZeroOfOrder I J X l (T m) :=
    ⟨N, z', hz's, hm', fun j hj => by rw [hz'a, (hXz.iteratedFDeriv ℂ j).self_of_nhds, hz0 j hj]⟩
  refine ⟨h', fun v => hz's.vectorIn_injective hm' ?_⟩
  rw [h'.vectorIn_leadingTerm hX hz's hm', hz'a, (hXz.iteratedFDeriv ℂ l).self_of_nhds, hv m hm,
    h.vectorIn_leadingTerm hX' hz hm]
  simp only [hv m hm]

end Map

/-- **Naturality of leading terms** under the holomorphic automorphisms that preserve the field. -/
theorem leadingTerm_selfMap (hX : IsHolomorphicField I J X) {T : M ≃ₜ M}
    (hT : IsHolomorphicSelfMap I J T) (hT' : IsHolomorphicSelfMap I J T.symm)
    (hTX : ∀ m, dSelf I T m (X m) = X (T m)) {m : M} (h : HasZeroOfOrder I J X l m) :
    HasZeroOfOrder I J X l (T m) ∧ ∀ v, leadingTerm I J X l (T m) (fun i => dSelf I T m (v i)) =
      dSelf I T m (leadingTerm I J X l m v) :=
  leadingTerm_map hT.1 hT'.1 hT.2 hX hX hTX h

end FurtherTheory.Faithful
