/-
Unique continuation for the cokernel of the linearised equation of anti-self-duality, over an
orbifold.
-/
import Canon.Lemmas.MeasureTheory.LpRestrict
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.FormMajorant
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.Symbol
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.ValueDeriv
import Canon.Lemmas.FurtherProofs.Orbifold.UniqueContinuation.SlicedEquations

/-!
# Unique continuation for the linearised equation over orbifolds

The value at the point `x` of a term of the equation of anti-self-duality may depend on the
connection on a set `Z x`, for example a slice of an end or a circle.  Then a square integrable form
orthogonal to the range of the linearised equation solves an equation which sees the same sets.  If
these are the slices of ends and necks, then the form is zero if it vanishes on an open set which
meets each component.  The same holds for the forms in the kernel.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.DependsOn F Z Q`: the value of the term `Q` at `x`
  depends on the connection on `Z x`.
* `FurtherProofs.Orbifold.QuaternionBundle.HasContinuation F Z U`: forms with such equations
  are zero if they vanish on `U`.
* `FurtherProofs.Orbifold.QuaternionBundle.IsSliced F Ω t N Q`: the term `Q` vanishes on `Ω`
  and depends on the slices of `t k` on `N k`.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.DependsOn.exists_isSolutionAlong`: the equation
  for the forms orthogonal to the range.
* `FurtherProofs.Orbifold.QuaternionBundle.DependsOn.isSolutionAlong`: the equation for the forms
  in the kernel.
* `FurtherProofs.Orbifold.QuaternionBundle.hasContinuation_sliceThrough`: unique continuation
  for equations which see slices.
-/

open scoped Manifold ContDiff ENNReal NNReal RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.InstantonKnot
  (ImaginaryForm imaginaryBracket imaginaryPart imaginarySymbol isDiracSymbol_imaginarySymbol
  toForm toForm_imaginaryBracket toForm_imaginaryPart)
open FurtherProofs.PropertyP (FormSpace IsExhaustion coeFn_lpSmul lpSmul)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}
  {A a b : M → FormSpace}

namespace QuaternionBundle

open FurtherProofs.InstantonKnot.QuaternionBundle (sliceThrough)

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

/-- The value of a sliced term at a point depends on the slice through this point. -/
theorem dependsOn (h : F.IsSliced Ω t N Q) {J : κ → Set ℝ} {T' : MetricFrame I M 4}
    (hP : T'.IsProductSystem Ω t N J) :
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

end IsSliced

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {P : Perturbation F}
  {Ω : Set M} {t : κ → M → ℝ} {N : κ → Set M} {J : κ → Set ℝ}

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

variable [I.Boundaryless] [T2Space M] {C : ℝ≥0} (hC : F.imaginaryForms.IsEmbedded C)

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
theorem valueDeriv_lpSmul {θ : M → ℝ} (hθ : T.IsBoundedCutoff θ)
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

/-- The derivative of the term vanishes at points which do not see anything. -/
private theorem ae_valueDeriv_eq_zero {U : Set M} (hU : MeasurableSet U) (hZ : ∀ x ∈ U, Z x = ∅)
    (f : Lp (ImaginaryForm 4) 2 T.volume) :
    ∀ᵐ x ∂T.volume, x ∈ U → P.valueDeriv hA hC f x = 0 := by
  rw [← LpToLpRestrictCLM_eq_zero_iff hU]
  refine F.imaginaryForms.denseRange_jetValue.induction_on f
    (isClosed_eq (by fun_prop) continuous_const) fun K => ?_
  refine MetricBundle.jets_induction (P := fun K => LpToLpRestrictCLM M (ImaginaryForm 4) ℝ T.volume
    2 U (P.valueDeriv hA hC (F.imaginaryForms.jetValue K)) = 0)
      (isClosed_eq (by fun_prop) continuous_const) (fun K v _ hK => ?_) K
  rw [LpToLpRestrictCLM_eq_zero_iff hU]
  filter_upwards [P.toForm_valueDeriv hA hC hK, P.ae_majorant_toForm_ne_top hK] with x h2 h3 hx
  have ha := isConnection_toForm hK.isSmooth
  refine toForm.injective (h2.trans ?_)
  rw [map_zero, h.deriv_eq_smul hA ha h3 ha h3 (c := 0) fun y hy => ((hZ x hx).subset hy).elim,
    zero_smul]

/-- **The forms in the kernel of the linearised equation** solve an equation whose terms see the
same sets. -/
theorem isSolutionAlong (hA' : ∃ K, ∀ x, ‖A x‖ ≤ K) (hZ : ∀ x, ∀ y ∈ Z x, x ∈ Z y)
    {K : F.imaginaryForms.jets} (hK : P.sliceDeriv hA hA' hC 0 K = 0) :
    F.imaginaryForms.IsSolutionAlong F.imaginaryValues imaginarySymbol Z
      (F.imaginaryForms.jetValue K) (F.imaginaryForms.jetGradient K) := by
  obtain ⟨hm, e⟩ := P.exists_sliceDeriv_eq hA hC hA'
  rw [e] at hK
  exact MetricBundle.isSolutionAlong_of_map_eq_zero (F := F.imaginaryForms)
    (F' := F.imaginaryValues) hm (fun u hu =>
      InstantonKnot.QuaternionBundle.isSmooth_imaginaryBracket (F := F.onCover)
        (isConnection_comp_proj_iff.2 hA) hu)
    (fun U hU hZU => h.ae_valueDeriv_eq_zero hA hC hU.measurableSet (fun x hx =>
      eq_empty_of_forall_notMem fun y hy => disjoint_left.1 (hZU y) (hZ x y hy) hx) _)
    (fun _ hθ hZθ => h.valueDeriv_lpSmul hA hC hθ hZθ) hK

/-- **The forms orthogonal to the range of the linearised equation** solve an equation whose terms
see the same sets. -/
theorem exists_isSolutionAlong {τ : M → ℝ} (hτ : T.IsExhaustion τ) {R : ℝ}
    (hR : F.imaginaryValues.IsCurvatureBound R) (hA' : ∃ K, ∀ x, ‖A x‖ ≤ K)
    {p : Lp (ImaginaryForm 4) 2 T.volume} (hp : ∀ K, ⟪p, P.sliceDeriv hA hA' hC 0 K⟫ = 0) :
    ∃ g, F.imaginaryValues.IsSolutionAlong F.imaginaryForms
      (fun i => -ContinuousLinearMap.adjoint (imaginarySymbol i)) Z p g := by
  obtain ⟨hm, e⟩ := P.exists_sliceDeriv_eq hA hC hA'
  exact isParallelSymbol_imaginarySymbol.exists_isSolutionAlong isDiracSymbol_imaginarySymbol hτ hR
    hm (fun K => by rw [← e]; exact hp K) (fun u hu =>
      InstantonKnot.QuaternionBundle.isSmooth_imaginaryBracket (F := F.onCover)
        (isConnection_comp_proj_iff.2 hA) hu)
      (fun U _ hZ _ _ hK _ hvU => h.valueDeriv_eq_zero hA hC hK fun x y hy =>
        image_eq_zero_of_notMem_tsupport fun h => disjoint_left.1 (hZ x) hy (hvU h))
      fun _ hθ hZ => h.valueDeriv_lpSmul hA hC hθ hZ

end DependsOn

/-- Forms of class `L²` which solve the adjoint of the linearised equation are zero if they vanish
on the set `U`.  The terms of the equation see the sets `Z x`. -/
def HasContinuation (F : QuaternionBundle T) (Z : M → Set M) (U : Set M) : Prop :=
  ∀ (f : Lp (ImaginaryForm 4) 2 T.volume) g, F.imaginaryValues.IsSolutionAlong F.imaginaryForms
      (fun i => -ContinuousLinearMap.adjoint (imaginarySymbol i)) Z f g →
    (∀ᵐ x ∂T.volume, x ∈ U → f x = 0) → ∀ᵐ x ∂T.volume, f x = 0

variable [I.Boundaryless] [T2Space M]

/-- **Unique continuation for equations which see slices.**  It begins at some slices of a product
which meets `Ω`, in each component. -/
theorem hasContinuation_sliceThrough (F : QuaternionBundle T) (hP : T.IsProductSystem Ω t N J)
    {U : Set M} (hU : ∀ C : Set M, IsClopen C → C.Nonempty → ∃ k, (C ∩ (Ω ∩ N k)).Nonempty ∧
      ∃ O, IsOpen O ∧ (J k ∩ O).Nonempty ∧ N k ∩ t k ⁻¹' O ⊆ U) :
    F.HasContinuation (sliceThrough Ω t N) U := fun _ _ h =>
  h.ae_eq_zero isParallelSymbol_imaginarySymbol.adjoint isDiracSymbol_imaginarySymbol.adjoint hP hU

end QuaternionBundle

end FurtherProofs.Orbifold
