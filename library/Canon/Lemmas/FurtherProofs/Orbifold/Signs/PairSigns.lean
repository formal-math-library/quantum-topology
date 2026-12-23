/-
The complex signs of pairs of operators orient and multiply.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.PairSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ComplexCuts
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.Ends

/-!
# The complex signs of pairs

Operators which are complex linear on the ends of an orbifold are complex linear in pairs.  So each
of them has a complex sign beside one fixed operator of this kind.  These signs orient the
operators, and they multiply if a complex linear operator over the cylinder is joined to an end.

## Main definition

* `FurtherProofs.Orbifold.IsEndField.operators h F`: the operators which are complex linear
  on the ends.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.pairJets_comp_self`: complex structures from sections.
* `FurtherProofs.Orbifold.IsEndField.orients_pairSigns`: the signs orient.
* `FurtherProofs.Orbifold.IsEndField.multiplies_pairSigns`: **the signs multiply**.
-/

open scoped Manifold ContDiff ENNReal
open Set Filter Manifold MeasureTheory
open FurtherProofs.InstantonKnot
  (ImaginaryForm IsOperatorClass Multiplies Orients complexSigns corner fieldForm
  fieldMulL_comp_self imaginaryProduct imaginarySymbol neg_comp_neg pairSigns)
open FurtherProofs.PropertyP
open FurtherProofs.Orbifold.MetricBundle (pairJets trivial)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]

section Square

variable {n : ℕ} {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Products with a section which is a complex structure** are complex structures. -/
theorem MetricBundle.pairJets_comp_self [I.Boundaryless] [SigmaCompactSpace M]
    [T2Space M] {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    [FiniteDimensional ℝ V] {F₀ : MetricBundle T U} {F : MetricBundle T V}
    {B : U →ₗ[ℝ] V →ₗ[ℝ] V} {w : M → U} (hB : IsParallelPairing F₀ F F B) (hw : F₀.IsBounded w)
    (h : ∀ x a, B (w x) (B (w x) a) = -a) :
    pairJets hB hw ∘L pairJets hB hw = -.id ℝ F.jets := by
  refine ContinuousLinearMap.ext fun u => F.injective_jetValue (Lp.ext ?_)
  have h3 := Lp.coeFn_neg (F.jetValue u)
  rw [← map_neg] at h3
  filter_upwards [coeFn_jetValue_pairJets hB hw (pairJets hB hw u), coeFn_jetValue_pairJets hB hw u,
    h3] with x h1 h2 h3
  exact h1.trans ((by rw [h2, h]; rfl : _ = (-⇑(F.jetValue u)) x).trans h3.symm)

end Square

variable {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}

namespace IsEndField

variable {Φ : κ → T.End J} {v : ∀ k, (Φ k).Slice → PiLp 2 fun _ : Fin 3 => ℝ}
  {w : M → PiLp 2 fun _ : Fin 4 => ℝ} {s : M → ℝ}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- The square of the product with the self-dual two-form of the slices. -/
private theorem imaginaryProduct_fieldForm (h : IsEndField Φ v w s) {τ : M → ℝ}
    (h' : IsEndSystem τ Φ) (k : κ) (y : (Φ k).Slice) (a : ImaginaryForm 4) :
    imaginaryProduct (fieldForm (v k y)) (imaginaryProduct (fieldForm (v k y)) a) = -a := by
  obtain ⟨R, hR⟩ := h.exists_eq
  obtain ⟨C, hC⟩ :=
    h.hasCompactSupport.isCompact.bddAbove_image h'.contMDiff.continuous.continuousOn
  obtain ⟨r, hr⟩ := exists_gt (max (max R C) 0)
  obtain ⟨⟨h1, h2⟩, h3⟩ := max_lt_iff.1 hr |>.imp_left max_lt_iff.1
  have h4 : (Φ k).sign * ((Φ k).sign * r) = r := by rw [← mul_assoc, (Φ k).sign_mul_self, one_mul]
  set p := ((Φ k).sign * r, y)
  have h5 : s ((Φ k).map p) = 0 := by
    by_contra h5
    have h6 := hC (mem_image_of_mem _ (subset_tsupport s h5))
    rw [h'.apply_map k p (((Φ k).mem_source_map _).2 (by rwa [h4])), h4] at h6
    exact h6.not_gt h2
  have h6 := h.isEndStructure_imaginary.apply_apply ((Φ k).map p) a
  rw [hR k p (by rwa [h4]), h5] at h6
  simpa using h6

variable [I.Boundaryless] [SigmaCompactSpace M] [T2Space M]

/-- The operators which look like the principal part over compact sets and are complex linear on the
ends. -/
def operators (h : IsEndField Φ v w s) (F : QuaternionBundle T) :
    Set (F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume) :=
  {L | F.imaginaryForms.IsLocallyNear (F.imaginaryForms.diracOperator imaginarySymbol 0) L ∧
    IsAlmostComplex (pairJets F.isParallelPairing_imaginaryProduct h.isBounded)
      (fieldMulL T.volume _ (h.isBounded.memLp imaginaryProduct)) L}

variable (h : IsEndField Φ v w s) {p q : ℕ}
  {S : F.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × (Fin q → ℝ)}

private theorem isAlmostComplex_prodMap {L L' : F.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume} (hL : L ∈ h.operators F) (hL' : L' ∈ h.operators F) :
    IsAlmostComplex (h.isEndStructure_imaginary.pairJ F.isParallelPairing_imaginaryProduct)
      h.isEndStructure_imaginary.pairLp (L.prodMap L') :=
  h.isEndStructure_imaginary.isAlmostComplex h.isEndStructure_imaginary _ hL.1 hL'.1 hL.2 hL'.2

/-- The complex signs of pairs orient the operators which are complex linear on the ends. -/
theorem orients_pairSigns (hS : S.IsInvertible) (hS' : corner S ∈ h.operators F)
    {𝒟 : Set (F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume)}
    (h𝒟 : IsOperatorClass 𝒟) (h𝒟' : 𝒟 ⊆ h.operators F) :
    Orients 𝒟 (pairSigns (h.isEndStructure_imaginary.pairJ F.isParallelPairing_imaginaryProduct)
      h.isEndStructure_imaginary.pairLp S) :=
  h𝒟.orients_pairSigns (h.isEndStructure_imaginary.pairJ_comp_pairJ _)
    h.isEndStructure_imaginary.pairLp_comp_pairLp hS fun _ hL =>
      h.isAlmostComplex_prodMap hS' (h𝒟' hL)

end IsEndField

variable [MeasurableSpace E'] [BorelSpace E'] [J.Boundaryless]
  [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] {N : κ → SliceDatum J} {ε : κ → ℝ}
  (W : F.Ends N ε) {v : ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℝ}
  {w : M → PiLp 2 fun _ : Fin 4 => ℝ} {s : M → ℝ}
  (h : IsEndField (fun k => (W.toEnd k).toEnd) v w s)
  (hv : ∀ k, (trivial (N k).frame.cylinder ℝ).values.IsBounded fun p => fieldForm (v k p.2))

/-- **The complex signs of pairs multiply** if a complex linear operator over the cylinder is joined
to an end. -/
theorem IsEndField.multiplies_pairSigns {p q : ℕ}
    {S : F.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × (Fin q → ℝ)}
    (hS : S.IsInvertible) (hS' : corner S ∈ h.operators F) (k : κ)
    {𝒟 𝒟' : Set (F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume)}
    {𝒟₀ : Set ((N k).bundle.cylinder.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 (N k).frame.cylinder.volume)}
    (h𝒟 : 𝒟 ⊆ h.operators F) (h𝒟' : 𝒟' ⊆ h.operators F) (h₀ : ∀ K ∈ 𝒟₀, IsAlmostComplex
      (-pairJets (N k).bundle.cylinder.isParallelPairing_imaginaryProduct (hv k))
      (-fieldMulL _ _ ((hv k).memLp imaginaryProduct)) K) :
    Multiplies atTop (W.pieces k) 1
      𝒟' (pairSigns (h.isEndStructure_imaginary.pairJ F.isParallelPairing_imaginaryProduct)
        h.isEndStructure_imaginary.pairLp S)
      𝒟 (pairSigns (h.isEndStructure_imaginary.pairJ F.isParallelPairing_imaginaryProduct)
        h.isEndStructure_imaginary.pairLp S)
      𝒟₀ (complexSigns
        (-pairJets (N k).bundle.cylinder.isParallelPairing_imaginaryProduct (hv k))
        (-fieldMulL _ _ ((hv k).memLp imaginaryProduct))) := by
  have hB (k : κ) := (N k).bundle.cylinder.isParallelPairing_imaginaryProduct
  have h1 (p : ℝ × (N k).Slice) (a : ImaginaryForm 4) :=
    h.imaginaryProduct_fieldForm W.isEndSystem k p.2 a
  have h2 := MetricBundle.pairJets_comp_self (hB k) (hv k) h1
  have h3 := fieldMulL_comp_self ((hv k).memLp imaginaryProduct) h1
  exact (W.isEndSystem.isExhausting_pieces k _ _ _).multiplies_pairSigns
    (h.eventually_isComplex W.isEndSystem _ _ _ hB hv _ _ k)
    (h.isEndStructure_imaginary.pairJ_comp_pairJ _) h.isEndStructure_imaginary.pairLp_comp_pairLp
    (neg_comp_neg h2) (neg_comp_neg h3) hS (fun _ hL => h.isAlmostComplex_prodMap hS' (h𝒟' hL))
    (fun _ hL => h.isAlmostComplex_prodMap hS' (h𝒟 hL)) h₀

end FurtherProofs.Orbifold
