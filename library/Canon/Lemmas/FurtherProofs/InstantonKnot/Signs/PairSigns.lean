/-
The complex signs of pairs of operators orient and multiply.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexCuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Ends
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.PairsTogether

/-!
# The complex signs of pairs

Operators which are complex linear on the ends of a manifold are complex linear in pairs.  So each
of them has a complex sign beside one fixed operator of this kind.  These signs orient the
operators, and they multiply if a complex linear operator over the cylinder is joined to an end.

## Main definitions

* `FurtherProofs.InstantonKnot.pairSigns J J' S`: the complex signs of pairs with first operator
  `S`.
* `FurtherProofs.InstantonKnot.IsEndField.operators h F`: the operators which are complex linear
  on the ends.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.pairJets_comp_self`: complex structures from sections.
* `FurtherProofs.InstantonKnot.IsEndField.orients_pairSigns`: the signs orient.
* `FurtherProofs.InstantonKnot.IsEndField.multiplies_pairSigns`: **the signs multiply**.
-/

open scoped Manifold ContDiff ENNReal
open Set Filter Manifold MeasureTheory
open FurtherProofs.PropertyP
open FurtherProofs.InstantonKnot.MetricBundle (pairJets trivial)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Pairs

variable {E₁ F₁ E₂ F₂ E₃ F₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
  [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] {J : E₁ × E₂ →L[ℝ] E₁ × E₂}
  {J' : F₁ × F₂ →L[ℝ] F₁ × F₂} {J₃ : E₃ →L[ℝ] E₃} {J₃' : F₃ →L[ℝ] F₃} {p q : ℕ}
  {S : E₁ × (Fin p → ℝ) →L[ℝ] F₁ × (Fin q → ℝ)} {𝒟 𝒟' : Set (E₂ →L[ℝ] F₂)}
  {𝒟₃ : Set (E₃ →L[ℝ] F₃)}

/-- The complex signs of pairs whose first operator is `S`. -/
def pairSigns (J : E₁ × E₂ →L[ℝ] E₁ × E₂) (J' : F₁ × F₂ →L[ℝ] F₁ × F₂)
    (S : E₁ × (Fin p → ℝ) →L[ℝ] F₁ × (Fin q → ℝ)) : BorderFunction E₂ F₂ :=
  ⟨fun S' => pairSign J J' S S'⟩

/-- The opposite of a complex structure is a complex structure. -/
theorem neg_comp_neg (h : J₃ ∘L J₃ = -.id ℝ E₃) : (-J₃) ∘L (-J₃) = -.id ℝ E₃ := by
  rw [ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg, neg_neg, h]

variable [CompleteSpace E₁] [CompleteSpace F₁] [CompleteSpace E₂] [CompleteSpace F₂]

/-- **The signs of pairs orient** a class of operators which are complex linear beside `S`. -/
theorem IsOperatorClass.orients_pairSigns (h𝒟 : IsOperatorClass 𝒟)
    (hJ : J ∘L J = -.id ℝ (E₁ × E₂)) (hJ' : J' ∘L J' = -.id ℝ (F₁ × F₂)) (hS : S.IsInvertible)
    (h : ∀ T ∈ 𝒟, IsAlmostComplex J J' ((corner S).prodMap T)) :
    Orients 𝒟 (pairSigns J J' S) where
  mul_eq_sign {p q p' q' R R'} hR hR' i i' := by
    have h1 : IsOperatorClass ((corner S).prodMap '' 𝒟) := by
      refine ⟨?_, ?_⟩
      · rintro _ _ ⟨T, hT, rfl⟩ ⟨T', hT', rfl⟩
        have h2 := prodMap_mem_approximable (zero_mem (approximable E₁ F₁)) (h𝒟.sub_mem hT hT')
        convert h2 using 1
        ext x <;> simp
      · obtain ⟨p, q, R, hR, i⟩ := h𝒟.exists_isInvertible
        exact ⟨_, _, together S R, ⟨_, hR, corner_together.symm⟩, isInvertible_together hS i⟩
    exact ((h1.orients_complexSigns hJ hJ' (by rintro _ ⟨T, hT, rfl⟩; exact h T hT)).mul_eq_sign
      (S := together S R) (S' := together S R') ⟨_, hR, corner_together.symm⟩
      ⟨_, hR', corner_together.symm⟩ (isInvertible_together hS i)
      (isInvertible_together hS i')).trans (sign_together_left hS i i' (h𝒟.sub_mem hR hR'))

variable [CompleteSpace E₃] [CompleteSpace F₃] {ι : Type*} {l : Filter ι}
  {P : ι → Pieces E₂ F₂ (E₂ × E₃) (F₂ × F₃)}

/-- **The signs of pairs multiply** with the complex signs of the operators which are joined. -/
theorem IsExhausting.multiplies_pairSigns (hP : IsExhausting l P)
    (hPJ : ∀ᶠ i in l, ((P i).after E₁ F₁).IsComplex J J' (assocI J J₃) (assocI J' J₃'))
    (hJ : J ∘L J = -.id ℝ (E₁ × E₂)) (hJ' : J' ∘L J' = -.id ℝ (F₁ × F₂))
    (hJ₃ : J₃ ∘L J₃ = -.id ℝ E₃) (hJ₃' : J₃' ∘L J₃' = -.id ℝ F₃) (hS : S.IsInvertible)
    (h' : ∀ T ∈ 𝒟', IsAlmostComplex J J' ((corner S).prodMap T))
    (h : ∀ T ∈ 𝒟, IsAlmostComplex J J' ((corner S).prodMap T))
    (h₃ : ∀ T ∈ 𝒟₃, IsAlmostComplex J₃ J₃' T) :
    Multiplies l P 1 𝒟' (pairSigns J J' S) 𝒟 (pairSigns J J' S) 𝒟₃ (complexSigns J₃ J₃') := by
  intro p₂ q₂ p₃ q₃ S₂ S₃ hS₂ hS₃ i₂ i₃
  obtain ⟨ε, hε, h1⟩ := hP.exists_pairSign_glued hPJ hJ hJ' hJ₃ hJ₃' hS i₂ i₃ (h _ hS₂) (h₃ _ hS₃)
  refine ⟨ε, hε, h1.mono fun i hi T hT hTs => (hi T hTs (h' T hT)).trans ?_⟩
  rw [((even_add_of_isAlmostComplex hJ₃ hJ₃' i₃ (h₃ _ hS₃)).mul_left p₂).neg_one_pow, one_mul,
    one_mul]
  rfl

end Pairs

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]

section Square

variable {n : ℕ} {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Fields of complex structures are complex structures. -/
theorem fieldMulL_comp_self {X : Type*} [MeasurableSpace X] {μ : Measure X} {β : X → V →L[ℝ] V}
    (hβ : MemLp β ∞ μ) (h : ∀ x a, β x (β x a) = -a) :
    fieldMulL μ β hβ ∘L fieldMulL μ β hβ = -.id ℝ (Lp V 2 μ) := by
  refine ContinuousLinearMap.ext fun f => Lp.ext ?_
  filter_upwards [coeFn_fieldMulL hβ (fieldMulL μ β hβ f), coeFn_fieldMulL hβ f,
    Lp.coeFn_neg f] with x h1 h2 h3
  exact h1.trans ((by rw [h2, h]; rfl : _ = (-⇑f) x).trans h3.symm)

/-- **Products with a section which is a complex structure** are complex structures. -/
theorem MetricBundle.pairJets_comp_self [BoundarylessManifold I M] [SigmaCompactSpace M]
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

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]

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

variable [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [J.Boundaryless]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {N : κ → SliceDatum J} {ε : κ → ℝ}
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

end FurtherProofs.InstantonKnot
