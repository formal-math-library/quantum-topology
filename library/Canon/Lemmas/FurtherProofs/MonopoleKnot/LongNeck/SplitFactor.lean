/-
The factor by which signs of the monopole equations multiply along long necks is that of the forms.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.FormSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SplitSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.UnionParts
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.UnionSums

/-!
# The factor of long necks at split limits

Two four-manifolds are joined along longer and longer necks.  The signs of the linearised monopole
equations over the unions are products of the signs over the parts, up to a factor for each neck.
Let the limits at the ends act on forms and on spinors.  The complex signs of the operators on
spinors multiply exactly, so the factor is that of the operators on forms.  It has nothing to do
with the spin-c structures.

## Main results

* `FurtherProofs.MonopoleKnot.multipliesAlong_spinors`: complex signs of spinors multiply.
* `FurtherProofs.MonopoleKnot.eventuallyEq_of_isSum`: **the factor is that of the forms**.
-/

open scoped Manifold ContDiff Quaternion
open Set Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot MetricBundle

/-- Complex signs multiply. -/
private theorem multipliesAlong_complexSigns_aux {ι : Type*} {l : Filter ι} {E F : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    {E' F' E'' F'' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [NormedAddCommGroup F''] [NormedSpace ℝ F'']
    {P : ∀ i, Pieces (E i) (F i) (E' × E'') (F' × F'')} {𝒟 : ∀ i, Set (E i →L[ℝ] F i)}
    {𝒟' : Set (E' →L[ℝ] F')} {𝒟'' : Set (E'' →L[ℝ] F'')} [∀ i, CompleteSpace (E i)]
    [∀ i, CompleteSpace (F i)] [CompleteSpace E'] [CompleteSpace F'] [CompleteSpace E'']
    [CompleteSpace F''] {J : ∀ i, E i →L[ℝ] E i} {K : ∀ i, F i →L[ℝ] F i} {J' : E' →L[ℝ] E'}
    {K' : F' →L[ℝ] F'} {J'' : E'' →L[ℝ] E''} {K'' : F'' →L[ℝ] F''}
    (h : IsGlueingAlong l P 𝒟 𝒟' 𝒟'')
    (hP : ∀ᶠ i in l, (P i).IsComplex (J i) (K i) (J'.prodMap J'') (K'.prodMap K''))
    (hJ : ∀ i, J i ∘L J i = -.id ℝ (E i)) (hK : ∀ i, K i ∘L K i = -.id ℝ (F i))
    (hJ' : J' ∘L J' = -.id ℝ E') (hK' : K' ∘L K' = -.id ℝ F') (hJ'' : J'' ∘L J'' = -.id ℝ E'')
    (hK'' : K'' ∘L K'' = -.id ℝ F'')
    (h𝒟 : ∀ i, ∀ T ∈ 𝒟 i, PropertyP.IsAlmostComplex (J i) (K i) T)
    (h𝒟' : ∀ T ∈ 𝒟', PropertyP.IsAlmostComplex J' K' T)
    (h𝒟'' : ∀ T ∈ 𝒟'', PropertyP.IsAlmostComplex J'' K'' T) :
    MultipliesAlong l P (fun _ => 1) 𝒟 (fun i => complexSigns (J i) (K i)) 𝒟' (complexSigns J' K')
      𝒟'' (complexSigns J'' K'') where
  toIsGlueingAlong := h
  orients i := (h.whole i).orients_complexSigns (hJ i) (hK i) (h𝒟 i)
  orients_first := h.first.orients_complexSigns hJ' hK' h𝒟'
  orients_second := h.second.orients_complexSigns hJ'' hK'' h𝒟''
  exists_eq _ _ _ _ _ _ h₁ h₂ i₁ i₂ := h.isExhausting.exists_complexSigns_eq hP hJ hK hJ' hK' hJ''
    hK'' h𝒟 h𝒟' h𝒟'' _ _ h₁ h₂ i₁ i₂

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I' L]
  [SigmaCompactSpace L] [T2Space L] {T' : MetricFrame I' L 4}
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I'' R]
  [SigmaCompactSpace R] [T2Space R] {T'' : MetricFrame I'' R 4} {s : L → ℝ} {s' : R → ℝ}
  {S' : SpincBundle T'} {S'' : SpincBundle T''} {K κ κ' : Type*} {N : K → SliceDatum}
  {N₁ : κ → SliceDatum} {N₂ : κ' → SliceDatum} {ε ε' : K → ℝ} {ε₁ : κ → ℝ} {ε₂ : κ' → ℝ}
  {W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)} {W'' : S''.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)}
  {ι : Type*} {l : Filter ι} {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] [∀ i, BoundarylessManifold I (M i)]
  [∀ i, SigmaCompactSpace (M i)] [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) 4}
  {S : ∀ i, SpincBundle (T i)} {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {hX : ∀ i, IsNeckOf (X i) (S i) W' W''} {A A' A'' : Type*} [Fintype A] [Fintype A'] [Fintype A'']
  {D : A → SliceDatum} {D' : A' → SliceDatum} {D'' : A'' → SliceDatum} {δ : A → ℝ} {δ' : A' → ℝ}
  {δ'' : A'' → ℝ} {V : ∀ i, (S i).Ends D δ} {V' : S'.Ends D' δ'} {V'' : S''.Ends D'' δ''}
  {w : ∀ k, (D k).SpinorTerm} {x : ∀ k, (D' k).SpinorTerm} {y : ∀ k, (D'' k).SpinorTerm}
  (h : IsGlueingAlong l (fun i => (hX i).spinorPieces) (fun i => (V i).spinorClass w 1)
    (V'.spinorClass x 1) (V''.spinorClass y 1))

set_option maxHeartbeats 4000000 in
private theorem isComplex_spinorPieces_aux (i : ι) :
    (hX i).spinorPieces.IsComplex (S i).jetsI (spinorI (T i).volume)
      (S'.jetsI.prodMap S''.jetsI) ((spinorI T'.volume).prodMap (spinorI T''.volume)) :=
  (X i).isComplex_pieces (phase Complex.I).toContinuousLinearMap _ _
    (S i).jetValue_jetsI S'.jetValue_jetsI S''.jetValue_jetsI

include h

set_option maxHeartbeats 4000000 in
/-- **The complex signs of spinors** with given limits multiply along long necks. -/
theorem multipliesAlong_spinors : MultipliesAlong l (fun i => (hX i).spinorPieces) (fun _ => 1)
    (fun i => (V i).spinorClass w 1) (fun i => complexSigns (S i).jetsI (spinorI (T i).volume))
    (V'.spinorClass x 1) (complexSigns S'.jetsI (spinorI T'.volume))
    (V''.spinorClass y 1) (complexSigns S''.jetsI (spinorI T''.volume)) := by
  refine multipliesAlong_complexSigns_aux h ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact .of_forall fun i => isComplex_spinorPieces_aux (hX := hX) i
  · exact fun i => (S i).jetsI_comp_jetsI
  · exact fun _ => spinorI_comp_spinorI _
  · exact S'.jetsI_comp_jetsI
  · exact spinorI_comp_spinorI _
  · exact S''.jetsI_comp_jetsI
  · exact spinorI_comp_spinorI _
  · exact fun _ _ => SpincBundle.Ends.isAlmostComplex_of_mem_spinorClass
  · exact fun _ => SpincBundle.Ends.isAlmostComplex_of_mem_spinorClass
  · exact fun _ => SpincBundle.Ends.isAlmostComplex_of_mem_spinorClass

variable {o' : FormSigns T'} {o'' : FormSigns T''} {o : ∀ i, FormSigns (T i)} {χ χ₁ : ι → ℤ}
  {𝒟 : ∀ i, Set ((S i).pairs.jets →L[ℝ] Lp PairSpace 2 (T i).volume)}
  {σ : ∀ i, BorderFunction (S i).pairs.jets (Lp PairSpace 2 (T i).volume)}
  {𝒟' : Set (S'.pairs.jets →L[ℝ] Lp PairSpace 2 T'.volume)}
  {σ' : BorderFunction S'.pairs.jets (Lp PairSpace 2 T'.volume)}
  {𝒟'' : Set (S''.pairs.jets →L[ℝ] Lp PairSpace 2 T''.volume)}
  {σ'' : BorderFunction S''.pairs.jets (Lp PairSpace 2 T''.volume)}

/-- **The factor of the signs at split limits** is that of the signs of the operators on forms. -/
theorem eventuallyEq_of_isSum
    (m : MultipliesAlong l (fun i => (X i).pieces PairSpace
        (SpincBundle.isIdentification_pairs (hX i).isIdentification_plus_left)
        (SpincBundle.isIdentification_pairs (hX i).isIdentification_plus_right))
      χ 𝒟 σ 𝒟' σ' 𝒟'' σ'')
    (m₁ : MultipliesAlong l (fun i => (X i).formPieces) χ₁ (fun i => (o i).operators 1)
      (fun i => (o i).sign 1) (o'.operators 1) (o'.sign 1) (o''.operators 1) (o''.sign 1))
    (hσ : ∀ i, IsSum ((o i).operators 1) ((o i).sign 1) ((V i).spinorClass w 1)
      (complexSigns (S i).jetsI (spinorI (T i).volume))
      (carriedClass (prodJets (trivial (T i) ℝ).forms (S i).plus)
        (lpProd (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ] (T i).volume) (𝒟 i))
      ((σ i).carried (prodJets (trivial (T i) ℝ).forms (S i).plus)
        (lpProd (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ] (T i).volume)))
    (hσ' : IsSum (o'.operators 1) (o'.sign 1) (V'.spinorClass x 1)
      (complexSigns S'.jetsI (spinorI T'.volume))
      (carriedClass (prodJets (trivial T' ℝ).forms S'.plus)
        (lpProd (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ] T'.volume) 𝒟')
      (σ'.carried (prodJets (trivial T' ℝ).forms S'.plus)
        (lpProd (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ] T'.volume)))
    (hσ'' : IsSum (o''.operators 1) (o''.sign 1) (V''.spinorClass y 1)
      (complexSigns S''.jetsI (spinorI T''.volume))
      (carriedClass (prodJets (trivial T'' ℝ).forms S''.plus)
        (lpProd (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ] T''.volume) 𝒟'')
      (σ''.carried (prodJets (trivial T'' ℝ).forms S''.plus)
        (lpProd (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ] T''.volume))) : χ =ᶠ[l] χ₁ := by
  have h1 := m.eventuallyEq_mul m₁ (multipliesAlong_spinors h)
    (.of_forall fun i => (X i).isCarried_pieces_prod _ _ _ _) hσ hσ' hσ''
    (hasParity_of_isAlmostComplex S'.jetsI_comp_jetsI (spinorI_comp_spinorI _)
      fun _ => SpincBundle.Ends.isAlmostComplex_of_mem_spinorClass)
    (hasParity_of_isAlmostComplex S''.jetsI_comp_jetsI (spinorI_comp_spinorI _)
      fun _ => SpincBundle.Ends.isAlmostComplex_of_mem_spinorClass)
  exact h1.trans (.of_forall fun i => mul_one _)

end FurtherProofs.MonopoleKnot
