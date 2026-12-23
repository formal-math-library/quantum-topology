/-
Unique continuation for the cokernel of the linearised equation of anti-self-duality.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndEquation
import Canon.Lemmas.FurtherProofs.InstantonKnot.UniqueContinuation.Cokernel

/-!
# Unique continuation for the linearised equation

The value at the point `x` of a term of the equation of anti-self-duality may depend on the
connection on a set `Z x`, for example a slice of an end or a circle.  Then a square integrable form
orthogonal to the range of the linearised equation solves an equation which sees the same sets.  If
these are the slices of ends and necks, then the form is zero if it vanishes on an open set which
meets each component.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.DependsOn F Z Q`: the value of the term `Q` at `x`
  depends on the connection on `Z x`.
* `FurtherProofs.InstantonKnot.QuaternionBundle.HasContinuation F Z U`: forms with such equations
  are zero if they vanish on `U`.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsSliced F Ω t N Q`: the term `Q` vanishes on `Ω`
  and depends on the slices of `t k` on `N k`.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.DependsOn.exists_isSolutionAlong`: the equation
  for the forms orthogonal to the range.
* `FurtherProofs.InstantonKnot.QuaternionBundle.hasContinuation_sliceThrough`: unique continuation
  for equations which see slices.
-/

open scoped Manifold ContDiff ENNReal NNReal RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace IsExhaustion coeFn_lpSmul lpSmul)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {κ : Type*} {A a b : M → FormSpace}

namespace QuaternionBundle

/-- The value of the term `Q` at the point `x` only depends on the connection on the set `Z x`. -/
def DependsOn (F : QuaternionBundle T) (Z : M → Set M) (Q : (M → FormSpace) → M → FormSpace) :
    Prop :=
  ∀ ⦃A B : M → FormSpace⦄ ⦃x : M⦄, F.IsConnection A → F.IsConnection B → (∀ y ∈ Z x, A y = B y) →
    Q A x = Q B x

/-- The term `Q` vanishes on `Ω`, and on the sets `N k` it only depends on the connection on the
slices of the time `t k`. -/
structure IsSliced (F : QuaternionBundle T) (Ω : Set M) (t : κ → M → ℝ) (N : κ → Set M)
    (Q : (M → FormSpace) → M → FormSpace) : Prop where
  eq_zero {A : M → FormSpace} {x : M} : F.IsConnection A → x ∈ Ω → Q A x = 0
  eq_of_slice (k : κ) {A B : M → FormSpace} {x : M} : F.IsConnection A → F.IsConnection B →
    x ∈ N k → (∀ y ∈ N k, t k y = t k x → A y = B y) → Q A x = Q B x

namespace IsSliced

variable {Ω : Set M} {t : κ → M → ℝ} {N : κ → Set M} {Q Q' : (M → FormSpace) → M → FormSpace}

/-- Sums. -/
theorem add (h : F.IsSliced Ω t N Q) (h' : F.IsSliced Ω t N Q') :
    F.IsSliced Ω t N fun A x => Q A x + Q' A x where
  eq_zero hA hx := by rw [h.eq_zero hA hx, h'.eq_zero hA hx, add_zero]
  eq_of_slice k _ _ _ hA hB hx hAB := by
    rw [h.eq_of_slice k hA hB hx hAB, h'.eq_of_slice k hA hB hx hAB]

/-- Multiples. -/
theorem const_smul (h : F.IsSliced Ω t N Q) (c : ℝ) : F.IsSliced Ω t N fun A x => c • Q A x where
  eq_zero hA hx := by rw [h.eq_zero hA hx, smul_zero]
  eq_of_slice k _ _ _ hA hB hx hAB := by rw [h.eq_of_slice k hA hB hx hAB]

/-- Series. -/
theorem tsum {ι : Type*} {Q : ι → (M → FormSpace) → M → FormSpace}
    (h : ∀ i, F.IsSliced Ω t N (Q i)) : F.IsSliced Ω t N fun A x => ∑' i, Q i A x where
  eq_zero hA hx := (tsum_congr fun i => (h i).eq_zero hA hx).trans tsum_zero
  eq_of_slice k _ _ _ hA hB hx hAB := tsum_congr fun i => (h i).eq_of_slice k hA hB hx hAB

end IsSliced

/-- The bracket with a connection carries smooth forms to smooth forms. -/
theorem isSmooth_imaginaryBracket (hA : F.IsConnection A)
    {u : M → ImaginaryForm 4} (hu : F.imaginaryForms.IsSmooth u) :
    F.imaginaryValues.IsSmooth fun x => imaginaryBracket (imaginaryPart (A x)) (u x) := by
  refine (MetricBundle.isSmooth_restrict (F.isInvariant_imaginary.tensor T.values)).2
    (MetricBundle.isSmooth_iff.2 fun x => ?_)
  refine (F.isParallelPairing_formBracket.isSmoothAt (hA.1.isSmoothAt x)
    ((isConnection_toForm hu).1.isSmoothAt x)).congr_of_eventuallyEq (.of_forall fun y => ?_)
  refine (toForm_imaginaryBracket _ _).trans ?_
  rw [toForm_imaginaryPart (hA.2 y)]
  rfl

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {P : Perturbation F} {Ω : Set M} {t : κ → M → ℝ} {N : κ → Set M} {J : κ → Set ℝ}

namespace DependsOn

variable {Z : M → Set M} (h : F.DependsOn Z P.toFun) (hA : F.IsConnection A)
include h hA

/-- The derivative in directions which are proportional on the set. -/
private theorem deriv_eq_smul {x : M} (ha : F.IsConnection a)
    (hx : P.majorant.toFun (fun y => ‖a y‖ₑ) x ≠ ⊤) (hb : F.IsConnection b)
    (hx' : P.majorant.toFun (fun y => ‖b y‖ₑ) x ≠ ⊤) {c : ℝ} (hab : ∀ y ∈ Z x, b y = c • a y) :
    P.deriv A b x = c • P.deriv A a x := by
  have h1 : HasDerivAt (fun s : ℝ => P.toFun (A + (s * c) • a) x) (c • P.deriv A a x) 0 :=
    HasDerivAt.scomp_of_eq 0 (Perturbation.hasDerivAt_toFun hA ha x hx)
      (by simpa using (hasDerivAt_id (0 : ℝ)).mul_const c) (by simp)
  refine (Perturbation.hasDerivAt_toFun hA hb x hx').unique (h1.congr_of_eventuallyEq
    (.of_forall fun s => h (hA.add (hb.const_smul s)) (hA.add (ha.const_smul (s * c)))
      fun y hy => ?_))
  rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hab y hy, smul_smul]

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {C : ℝ≥0}
  (hC : F.imaginaryForms.IsEmbedded C)

/-- The derivative of the term in a direction which it does not see. -/
theorem valueDeriv_eq_zero {K : F.imaginaryForms.jets} {v : M → ImaginaryForm 4}
    (hK : F.imaginaryForms.IsJet K.1 v) (hv : ∀ x, ∀ y ∈ Z x, v y = 0) :
    P.valueDeriv hA hC (F.imaginaryForms.jetValue K) = 0 := by
  refine Lp.ext ?_
  filter_upwards [P.toForm_valueDeriv hA hC hK, P.ae_majorant_toForm_ne_top hK,
    Lp.coeFn_zero (ImaginaryForm 4) 2 T.volume] with x h1 h2 h3
  have ha := isConnection_toForm hK.isSmooth
  refine toForm.injective (h1.trans ?_)
  rw [h3, Pi.zero_apply, map_zero, h.deriv_eq_smul hA ha h2 ha h2 (c := 0) fun y hy => by
    rw [hv x y hy, map_zero, smul_zero], zero_smul]

/-- The derivative of the term commutes with functions which are constant on the sets. -/
theorem valueDeriv_lpSmul {θ : M → ℝ} (hθ : IsBoundedCutoff T.frame θ)
    (hZ : ∀ x, ∀ y ∈ Z x, θ y = θ x) (f : Lp (ImaginaryForm 4) 2 T.volume) :
    P.valueDeriv hA hC (lpSmul _ hθ f) = lpSmul _ hθ (P.valueDeriv hA hC f) := by
  refine F.imaginaryForms.denseRange_jetValue.induction_on f
    (isClosed_eq (by fun_prop) (by fun_prop)) fun K => ?_
  refine MetricBundle.jets_induction (P := fun K => P.valueDeriv hA hC
    (lpSmul _ hθ (F.imaginaryForms.jetValue K)) = lpSmul _ hθ (P.valueDeriv hA hC
      (F.imaginaryForms.jetValue K))) (isClosed_eq (by fun_prop) (by fun_prop))
        (fun K v _ hK => ?_) K
  rw [← MetricBundle.jetValue_jetSmul]
  have hK' : F.imaginaryForms.IsJet (F.imaginaryForms.jetSmul hθ K).1 _ := hK.smulJet hθ
  refine Lp.ext ?_
  filter_upwards [P.toForm_valueDeriv hA hC hK, P.toForm_valueDeriv hA hC hK',
    coeFn_lpSmul hθ (P.valueDeriv hA hC (F.imaginaryForms.jetValue K)),
    P.ae_majorant_toForm_ne_top hK, P.ae_majorant_toForm_ne_top hK'] with x h1 h2 h3 h4 h5
  refine toForm.injective (h2.trans ?_)
  rw [h3, map_smul, h1]
  exact h.deriv_eq_smul hA (isConnection_toForm hK.isSmooth) h4 (isConnection_toForm hK'.isSmooth)
    h5 fun y hy => by rw [map_smul, hZ x y hy]

/-- **The forms orthogonal to the range of the linearised equation** solve an equation whose terms
see the same sets. -/
theorem exists_isSolutionAlong {τ : M → ℝ} (hτ : IsExhaustion T.frame τ) {R : ℝ}
    (hR : F.imaginaryValues.IsCurvatureBound R) (hA' : ∃ K, ∀ x, ‖A x‖ ≤ K)
    {p : Lp (ImaginaryForm 4) 2 T.volume} (hp : ∀ K, ⟪p, P.sliceDeriv hA hA' hC 0 K⟫ = 0) :
    ∃ g, F.imaginaryValues.IsSolutionAlong F.imaginaryForms
      (fun i => -ContinuousLinearMap.adjoint (imaginarySymbol i)) Z p g := by
  obtain ⟨hm, e⟩ := P.exists_sliceDeriv_eq hA hC hA'
  exact isParallelSymbol_imaginarySymbol.exists_isSolutionAlong isDiracSymbol_imaginarySymbol hτ hR
    hm (fun K => by rw [← e]; exact hp K) (fun u hu => isSmooth_imaginaryBracket hA hu)
      (fun U _ hZ _ _ hK _ hvU => h.valueDeriv_eq_zero hA hC hK fun x y hy =>
        image_eq_zero_of_notMem_tsupport fun h => disjoint_left.1 (hZ x) hy (hvU h))
      fun _ hθ hZ => h.valueDeriv_lpSmul hA hC hθ hZ

end DependsOn

/-- The slice through the point `x`.  The points of the open set `Ω` have none. -/
def sliceThrough (Ω : Set M) (t : κ → M → ℝ) (N : κ → Set M) (x : M) : Set M :=
  {y | y ∉ Ω ∧ ∃ k, x ∈ N k ∧ y ∈ N k ∧ t k y = t k x}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- The value of a sliced term at a point depends on the slice through this point. -/
theorem IsSliced.dependsOn {Q : (M → FormSpace) → M → FormSpace} (h : F.IsSliced Ω t N Q)
    {T' : MetricFrame I M 4} (hP : T'.IsProductSystem Ω t N J) :
    F.DependsOn (sliceThrough Ω t N) Q := by
  intro A B x hA hB hAB
  by_cases hx : x ∈ Ω
  · rw [h.eq_zero hA hx, h.eq_zero hB hx]
  obtain ⟨k, hk⟩ := (hP.mem_or_exists_mem x).resolve_left hx
  obtain ⟨O, -, e⟩ := hP.exists_inter_eq k
  refine h.eq_of_slice k hA hB hk fun y hy hyt => hAB y ⟨fun h0 => hx (e.superset ⟨hk, ?_⟩).2, k,
    hk, hy, hyt⟩
  rw [mem_preimage, ← hyt]
  exact (e.subset ⟨hy, h0⟩).2

/-- Forms which solve the adjoint of the linearised equation are zero if they vanish on the set `U`.
The terms of the equation see the sets `Z x`. -/
def HasContinuation (F : QuaternionBundle T) (Z : M → Set M) (U : Set M) : Prop :=
  ∀ f g, F.imaginaryValues.IsSolutionAlong F.imaginaryForms
      (fun i => -ContinuousLinearMap.adjoint (imaginarySymbol i)) Z f g →
    (∀ᵐ x ∂T.volume, x ∈ U → f x = 0) → ∀ᵐ x ∂T.volume, f x = 0

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]

omit [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M] [BorelSpace M] [BoundarylessManifold I M]
  [T2Space M] in
include I in
/-- A property holds almost everywhere if it does so on each component. -/
private theorem ae_of_forall_connectedComponent {μ : Measure M} {p : M → Prop}
    (h : ∀ x, ∀ᵐ y ∂μ, y ∈ connectedComponent x → p y) : ∀ᵐ y ∂μ, p y := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have : LocallyPathConnectedSpace (range I) := I.convex_range.locallyPathConnectedSpace
  have : LocallyConnectedSpace H :=
    I.isClosedEmbedding.isEmbedding.toHomeomorph.locallyConnectedSpace
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  obtain ⟨s, hs, hsd⟩ := TopologicalSpace.exists_countable_dense M
  filter_upwards [(ae_ball_iff hs).2 fun x _ => h x] with y hy
  obtain ⟨x, hxs, hx⟩ := hsd.exists_mem_open (isOpen_connectedComponent (x := y))
    ⟨y, mem_connectedComponent⟩
  exact hy x hxs (connectedComponent_eq hx ▸ mem_connectedComponent)

/-- **Unique continuation for equations which see slices.**  It begins at some slices of a product
which meets `Ω`, in each component. -/
theorem hasContinuation_sliceThrough (F : QuaternionBundle T) (hP : T.IsProductSystem Ω t N J)
    {U : Set M} (hU : ∀ C : Set M, IsClopen C → C.Nonempty → ∃ k, (C ∩ (Ω ∩ N k)).Nonempty ∧
      ∃ O, IsOpen O ∧ (J k ∩ O).Nonempty ∧ N k ∩ t k ⁻¹' O ⊆ U) :
    F.HasContinuation (sliceThrough Ω t N) U := by
  intro f g hfg h0
  have : LocallyPathConnectedSpace (range I) := I.convex_range.locallyPathConnectedSpace
  have : LocallyConnectedSpace H :=
    I.isClosedEmbedding.isEmbedding.toHomeomorph.locallyConnectedSpace
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  obtain ⟨Y, hY, h1⟩ := hfg.exists_field
  obtain ⟨c, hc⟩ := hfg.exists_integral_le
  have h2 (k) : ∀ K ⊆ J k, IsCompact K → ∃ C : ℝ, ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ K →
      ∫ x in N k, ‖χ (t k x) • ∑ i, (-ContinuousLinearMap.adjoint (imaginarySymbol i)) (g x i)‖ ^ 2
        ∂T.volume ≤ C * ∫ x in N k, ‖χ (t k x) • f x‖ ^ 2 ∂T.volume := by
    refine fun K hKJ hK => ⟨c, fun χ hχ hχK => ?_⟩
    have hk := hP.isProduct k
    obtain ⟨h2, h3, -⟩ := hk.contMDiff_indicator hχ
      (hK.of_isClosed_subset (isClosed_tsupport χ) hχK) (hχK.trans hKJ)
    have h4 := hc _ (MetricBundle.isBoundedCutoff_of_hasCompactSupport T h2 h3) fun x y hy => by
      obtain ⟨-, l, hx, hy, hyt⟩ := hy
      by_cases hlk : l = k
      · subst hlk
        rw [indicator_of_mem hy, indicator_of_mem hx, hyt]
      · rw [indicator_of_notMem fun h0 => hlk (hP.eq_of_mem l k y hy h0),
          indicator_of_notMem fun h0 => hlk (hP.eq_of_mem l k x hx h0)]
    rwa [T.integral_norm_indicator hk.isOpen.measurableSet,
      T.integral_norm_indicator hk.isOpen.measurableSet] at h4
  refine ae_of_forall_connectedComponent (I := I) (p := fun x => f x = 0) fun x => ?_
  obtain ⟨k, hk, O, hO, hne, hOU⟩ := hU _ isClopen_connectedComponent ⟨x, mem_connectedComponent⟩
  refine hfg.isLocalJet.ae_eq_zero_of_isPreconnected hP isParallelSymbol_imaginarySymbol.adjoint
    isDiracSymbol_imaginarySymbol.adjoint (fun k p => (hY k p).mono inter_subset_left)
    (h1 Ω hP.isOpen fun x => disjoint_left.2 fun y hy => hy.1) h2 (hP.isProduct k).isOpen
    (hfg.isLocalJet.ae_eq_zero_of_isProduct (hP.isProduct k)
      isParallelSymbol_imaginarySymbol.adjoint isDiracSymbol_imaginarySymbol.adjoint (h2 k) hO hne
        ?_)
    isPreconnected_connectedComponent hk
  filter_upwards [h0] with y hy hyN hyO using hy (hOU ⟨hyN, hyO⟩)

end QuaternionBundle

end FurtherProofs.InstantonKnot
