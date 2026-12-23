/-
Signs of the linearised monopole equations at limits which act on forms and on spinors.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.CoherentForms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.CoherentSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SplitLimits

/-!
# Signs at limits which act on forms and on spinors

Over a four-manifold with ends the linearised monopole equations are direct sums if their limits at
the ends act on forms and on spinors separately.  Coherent signs are the products of those of the
operators on forms and of the complex signs of the operators on spinors, up to one sign for all
limits and all metrics.  So an orientation of the operators on forms fixes coherent signs.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.AreCoherent.exists_isSum`: **the signs at split
  limits**.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.AreCoherent.exists_areCoherent_isSum`: **coherent
  signs with a given part on forms**.
-/

open scoped Manifold ContDiff Quaternion
open Set Filter Function Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Ends

open InstantonKnot MetricBundle PropertyP SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*} {N : κ → SliceDatum} {ε : κ → ℝ}
  {W : S.Ends N ε}

/-- Fields are cut far out on an end part by part. -/
private theorem isCarried_pieces (k : κ) (r : Ioi (0 : ℝ)) :
    (W.pieces k r).IsCarried ((W.isEndSystem.formPieces k r).beside (W.spinorPieces k r))
      (prodJets (trivial T ℝ).forms S.plus) (lpProd (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ] T.volume)
      ((prodJets (trivial T ℝ).forms S.plus).prodCongr
        (prodJets (N k).metric.lineForms (N k).spinc.plus))
      ((lpProd (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ] T.volume).prodCongr
        (lpProd (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ] (N k).metric.cylinder.volume)) := by
  have h := (W.isEndSystem.neck k r.2).isCarried_pieces_prod (W := PiLp 2 fun _ : Fin 4 => ℝ)
    (W' := ℍ[ℝ]) (F := (trivial T ℝ).forms) (F' := S.plus) (F₁ := (trivial T ℝ).forms)
    (F₁' := S.plus) (F₂ := (N k).metric.lineForms) (F₂' := (N k).spinc.plus)
    (W.isEndSystem.isIdentification_neck_left k r.2 (trivial T ℝ).forms)
  have h2 := h (W.isEndSystem.isIdentification_neck_right k r.2
    (N k).metric.isIdentification_lineForms (W.isIdentification k).trivial.forms)
  have h3 := h2 (W.isEndSystem.isIdentification_neck_left k r.2 S.plus)
  have h4 := h3 (W.isEndSystem.isIdentification_neck_right k r.2
    (fun c => (N k).spinors.isIdentification_translate c) (W.isIdentification_plus k))
  exact h4

/-- Spinors are cut far out on an end by complex linear maps. -/
private theorem isComplex_spinorPieces (k : κ) (r : Ioi (0 : ℝ)) :
    (W.spinorPieces k r).IsComplex S.jetsI (spinorI T.volume) (S.jetsI.prodMap (N k).spinc.jetsI)
      ((spinorI T.volume).prodMap (spinorI (N k).metric.cylinder.volume)) := by
  have h := (W.isEndSystem.neck k r.2).isComplex_pieces (F := S.plus) (F'' := (N k).spinc.plus)
    (Y := (phase Complex.I).toContinuousLinearMap) (phase Complex.I).toContinuousLinearMap
    (J := S.jetsI) (J₁ := S.jetsI) (J₂ := (N k).spinc.jetsI)
    (W.isEndSystem.isIdentification_neck_left k r.2 S.plus)
  have h2 := h (W.isEndSystem.isIdentification_neck_right k r.2
    (fun c => (N k).spinors.isIdentification_translate c) (W.isIdentification_plus k))
  have h3 := h2 S.jetValue_jetsI S.jetValue_jetsI (N k).spinc.jetValue_jetsI
  exact h3

variable [Fintype κ]

/-- **Operators on spinors with complex linear limits** are complex linear up to limits of operators
of finite rank. -/
theorem isAlmostComplex_of_mem_spinorClass {s : ∀ k, (N k).SpinorTerm} {G : T.Metric}
    {K : S.plus.jets →L[ℝ] Lp ℍ[ℝ] 2 T.volume} (hK : K ∈ W.spinorClass s G) :
    IsAlmostComplex S.jetsI (spinorI T.volume) K := by
  have h1 (k : κ) (c : ℝ) : (N k).spinc.plus.IsIdentification (N k).spinc.plus
    (translate (N k).Slice c) := (N k).spinors.isIdentification_translate c
  have h2 (k : κ) : (s k).operator ∘L (N k).spinc.jetsI =
    spinorI (N k).metric.cylinder.volume ∘L (s k).operator := spinorLine_comp_jetsI (s k).2.1
  have h := SpincBundle.isAlmostComplex_of_mem_endClass (S := S) W.isEndSystem
    (S₀ := fun k => (N k).spinc) h1
  have h3 := h W.isIdentification_plus (G := G) (L := fun k => (s k).operator) (D := K)
  have h4 := h3 h2
  exact h4 hK

set_option maxHeartbeats 400000 in
/-- Direct sums of operators on forms and on spinors. -/
private theorem prodMap_mem_operators {ρ : ∀ k, (N k).metric.FormTerm} {s : ∀ k, (N k).SpinorTerm}
    {G : T.Metric} {K₁ : (trivial T ℝ).forms.jets →L[ℝ] Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 T.volume}
    {K₂ : S.plus.jets →L[ℝ] Lp ℍ[ℝ] 2 T.volume} (h₁ : K₁ ∈ W.isEndSystem.formClass ρ G)
    (h₂ : K₂ ∈ W.spinorClass s G) :
    K₁.prodMap K₂ ∈ carriedClass (prodJets (trivial T ℝ).forms S.plus)
      (lpProd (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ] T.volume)
      (W.operators (fun k => .inr (splitLimit (ρ k) (s k))) G) :=
  prodMap_mem_carriedClass (P := W.pieces) (P₁ := W.isEndSystem.formPieces)
    (P₂ := W.spinorPieces) (E := S.pairs.jets) (F := Lp PairSpace 2 T.volume)
    (E₁ := (trivial T ℝ).forms.jets) (F₁ := Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 T.volume)
    (E₂ := S.plus.jets) (F₂ := Lp ℍ[ℝ] 2 T.volume) (E₀ := fun k => (N k).spinc.pairs.jets)
    (F₀ := fun k => Lp PairSpace 2 (N k).metric.cylinder.volume)
    (E₃ := fun k => (N k).metric.lineForms.jets)
    (F₃ := fun k => Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 (N k).metric.cylinder.volume)
    (E₄ := fun k => (N k).spinc.plus.jets) (F₄ := fun k => Lp ℍ[ℝ] 2 (N k).metric.cylinder.volume)
    (D := S.metricOperator G) (D₁ := formOperator G) (D₂ := S.spinorOperator G)
    (K := fun k => Label.operator (N := N k) (.inr (splitLimit (ρ k) (s k))))
    (K₁ := fun k => (ρ k).operator) (K₂ := fun k => (s k).operator)
    (a := prodJets (trivial T ℝ).forms S.plus)
    (b := lpProd (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ] T.volume)
    (a₀ := fun k => prodJets (N k).metric.lineForms (N k).spinc.plus)
    (b₀ := fun k => lpProd (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ] (N k).metric.cylinder.volume)
    h₁ h₂ (fun k => .of_forall fun r => isCarried_pieces k r) (S.metricOperator_eq_prodMap G)
    fun k => operator_splitLimit (ρ k) (s k)

variable [DecidableEq κ] {χ : (∀ k, (N k).Label) → ∀ k, (N k).Label → ℤ}
  {σ₀ : ∀ k, (N k).Label → (N k).Label →
    BorderFunction (N k).spinc.pairs.jets (Lp PairSpace 2 (N k).metric.cylinder.volume)}
  {σ : (∀ k, (N k).Label) → T.Metric → BorderFunction S.pairs.jets (Lp PairSpace 2 T.volume)}
  {σ₁ : (∀ k, (N k).metric.FormTerm) → T.Metric →
    BorderFunction (trivial T ℝ).forms.jets (Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 T.volume)}

set_option maxHeartbeats 1000000 in
/-- **The signs at limits which act on forms and on spinors** are the products of those of the
operators on forms and of the complex signs on spinors, up to one sign for all limits and metrics.
-/
theorem AreCoherent.exists_isSum (hN : ∀ k, (N k).IsRegular) (hσ : W.AreCoherent χ σ₀ σ)
    (hσ₀ : ∀ k s t, Orients ((N k).lines (ε k) (W.sign_mul_self k) s.term t.term) (σ₀ k s t))
    (h₀ : ∀ k (s t : (N k).ComplexTerm), IsMultiple 1
      ((N k).lines (ε k) (W.sign_mul_self k) s.1 t.1) (σ₀ k (.inr s) (.inr t))
      (complexSigns (N k).jetsI (N k).lpI))
    (hχ : ∀ (x : ∀ k, (N k).ComplexTerm) k (t : (N k).ComplexTerm),
      χ (fun k => .inr (x k)) k (.inr t) = 1)
    (hσ₁ : W.isEndSystem.AreFormSigns σ₁) :
    ∃ c, c * c = 1 ∧ ∀ (ρ : ∀ k, (N k).metric.FormTerm) (s : ∀ k, (N k).SpinorTerm) (G : T.Metric)
      {τ : BorderFunction S.pairs.jets (Lp PairSpace 2 T.volume)},
      IsMultiple c (W.operators (fun k => .inr (splitLimit (ρ k) (s k))) G)
        (σ (fun k => .inr (splitLimit (ρ k) (s k))) G) τ →
      IsSum (W.isEndSystem.formClass ρ G) (σ₁ ρ G) (W.spinorClass s G)
        (complexSigns S.jetsI (spinorI T.volume))
        (carriedClass (prodJets (trivial T ℝ).forms S.plus)
          (lpProd (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ] T.volume)
          (W.operators (fun k => .inr (splitLimit (ρ k) (s k))) G))
        (τ.carried (prodJets (trivial T ℝ).forms S.plus)
          (lpProd (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ] T.volume)) := by
  let f (k : κ) (p : (N k).metric.FormTerm × (N k).SpinorTerm) : (N k).Label :=
    .inr (splitLimit p.1 p.2)
  have h1 := HasEnds.exists_isSum_complexSigns
    (𝓛 := fun k => (N k).metric.FormTerm × (N k).SpinorTerm)
    (E := S.pairs.jets) (F := Lp PairSpace 2 T.volume) (E₁ := (trivial T ℝ).forms.jets)
    (F₁ := Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 T.volume) (E₂ := S.plus.jets)
    (F₂ := Lp ℍ[ℝ] 2 T.volume) (E₀ := fun k => (N k).spinc.pairs.jets)
    (F₀ := fun k => Lp PairSpace 2 (N k).metric.cylinder.volume)
    (E₃ := fun k => (N k).metric.lineForms.jets)
    (F₃ := fun k => Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 (N k).metric.cylinder.volume)
    (E₄ := fun k => (N k).spinc.plus.jets) (F₄ := fun k => Lp ℍ[ℝ] 2 (N k).metric.cylinder.volume)
    (D := S.metricOperator) (D₁ := formOperator) (D₂ := S.spinorOperator)
    (𝒟 := fun x G => W.operators (fun k => f k (x k)) G)
    (𝒟₁ := fun x G => W.isEndSystem.formClass (fun k => (x k).1) G)
    (𝒟₂ := fun x G => W.spinorClass (fun k => (x k).2) G)
    (σ := fun x G => σ (fun k => f k (x k)) G) (σ₁ := fun x G => σ₁ (fun k => (x k).1) G)
    (σ₀ := fun k s t => σ₀ k (f k s) (f k t)) (J := fun k => (N k).jetsI) (K := fun k => (N k).lpI)
    (J₂ := S.jetsI) (K₂ := spinorI T.volume) (J₃ := fun k => (N k).metric.formJetsI)
    (K₃ := fun k => (N k).metric.formLpI) (J₄ := fun k => (N k).spinc.jetsI)
    (K₄ := fun k => spinorI (N k).metric.cylinder.volume)
    (a := prodJets (trivial T ℝ).forms S.plus)
    (b := lpProd (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ] T.volume)
    (a₀ := fun k => prodJets (N k).metric.lineForms (N k).spinc.plus)
    (b₀ := fun k => lpProd (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ] (N k).metric.cylinder.volume)
    (fun G => ((W.hasEnds_isMoving hN).1 G).comp f)
    (fun G => (W.isEndSystem.hasEnds_isMoving_forms.1 G).comp
      fun k (p : (N k).metric.FormTerm × (N k).SpinorTerm) => p.1)
    (fun G => (W.hasEnds_isMoving_spinors.1 G).comp
      fun k (p : (N k).metric.FormTerm × (N k).SpinorTerm) => p.2)
    (fun k s t => hσ₀ k (f k s) (f k t))
    (fun k s t => h₀ k (splitLimit s.1 s.2) (splitLimit t.1 t.2))
    (fun x => hσ.orientsMoving fun k => f k (x k)) (fun x k t G => by
      have h := hσ.multiplies (fun j => f j (x j)) k (f k t) G
      have e5 : χ (fun j => f j (x j)) k (f k t) = 1 := hχ (fun j => splitLimit (x j).1 (x j).2) k _
      rw [e5] at h
      simp only [apply_update f]
      exact h)
    (fun x => hσ₁.orientsMoving fun k => (x k).1) (fun x k t G => by
      have h := hσ₁.multiplies (fun j => (x j).1) k t.1 G
      simp only [apply_update fun k (p : (N k).metric.FormTerm × (N k).SpinorTerm) => p.1]
      exact h)
    (fun x => W.hasEnds_isMoving_spinors.2 fun k => (x k).2)
    (fun k => .of_forall fun r => isComplex_spinorPieces k r)
    S.jetsI_comp_jetsI (spinorI_comp_spinorI _)
    (fun k => MetricFrame.formJetsI_comp_formJetsI (N k).isComplexField_sliceForms)
    (fun k => MetricFrame.formLpI_comp_formLpI) (fun k => (N k).spinc.jetsI_comp_jetsI)
    (fun k => spinorI_comp_spinorI _) (fun x G K hK => isAlmostComplex_of_mem_spinorClass hK)
    (fun k s t K hK => MetricFrame.isAlmostComplex_of_mem_formLines (W.sign_mul_self k) hK)
    (fun k s t K hK => isAlmostComplex_of_mem_spinorLines (W.sign_mul_self k) hK)
    (fun k => .of_forall fun r => isCarried_pieces k r) S.metricOperator_eq_prodMap
    (fun x G _ _ h h' => prodMap_mem_operators h h') (fun k u => prodJets_jetsI u)
    (fun k v => lpProd_lpI v) fun k s t _ _ h h' =>
      prodMap_mem_lines s.1 t.1 s.2 t.2 (W.sign_mul_self k) h h' rfl rfl
  exact h1.imp fun c hc => ⟨hc.1, fun ρ s G _ hτ => hc.2 (fun k => (ρ k, s k)) G hτ⟩

/-- Coherent signs may be changed by one sign. -/
theorem AreCoherent.const_mul (hN : ∀ k, (N k).IsRegular) (hσ : W.AreCoherent χ σ₀ σ) {c : ℤ}
    (hc : c * c = 1) : W.AreCoherent χ σ₀ fun x G => ⟨fun S => c * σ x G S⟩ where
  orientsMoving x := (hσ.orientsMoving x).const_mul hc
  multiplies x k t G :=
    (((W.hasEnds_isMoving hN).1 G).isGlueing x k t).multiplies_const_mul (hσ.multiplies x k t G) hc

/-- **Signs of operators on forms fix coherent signs** of the linearised equations. -/
theorem AreCoherent.exists_areCoherent_isSum (hN : ∀ k, (N k).IsRegular)
    (hσ : W.AreCoherent χ σ₀ σ)
    (hσ₀ : ∀ k s t, Orients ((N k).lines (ε k) (W.sign_mul_self k) s.term t.term) (σ₀ k s t))
    (h₀ : ∀ k (s t : (N k).ComplexTerm), IsMultiple 1
      ((N k).lines (ε k) (W.sign_mul_self k) s.1 t.1) (σ₀ k (.inr s) (.inr t))
      (complexSigns (N k).jetsI (N k).lpI))
    (hχ : ∀ (x : ∀ k, (N k).ComplexTerm) k (t : (N k).ComplexTerm),
      χ (fun k => .inr (x k)) k (.inr t) = 1) {ρ : ∀ k, (N k).metric.FormTerm}
    {o : T.Metric →
      BorderFunction (trivial T ℝ).forms.jets (Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 T.volume)}
    (ho : OrientsMoving formOperator (W.isEndSystem.formClass ρ) o) :
    ∃ σ', W.AreCoherent χ σ₀ σ' ∧ ∀ (s : ∀ k, (N k).SpinorTerm) (G : T.Metric),
      IsSum (W.isEndSystem.formClass ρ G) (o G) (W.spinorClass s G)
        (complexSigns S.jetsI (spinorI T.volume))
        (carriedClass (prodJets (trivial T ℝ).forms S.plus)
          (lpProd (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ] T.volume)
          (W.operators (fun k => .inr (splitLimit (ρ k) (s k))) G))
        ((σ' (fun k => .inr (splitLimit (ρ k) (s k))) G).carried
          (prodJets (trivial T ℝ).forms S.plus)
          (lpProd (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ] T.volume)) := by
  have h1 := W.isEndSystem.exists_areFormSigns ho
  refine h1.elim fun σ₁ h2 => ?_
  have h3 := hσ.exists_isSum hN hσ₀ h₀ hχ h2.1
  refine h3.elim fun c hc => ⟨_, hσ.const_mul hN hc.1, fun s G => ?_⟩
  have h4 := hc.2 ρ s G (τ := ⟨fun S => c * σ _ G S⟩) fun _ _ _ _ _ => rfl
  refine ⟨h4.orients, h4.prodMap_mem, fun m₁ m₂ i₁ i₂ => ?_⟩
  have h5 := h2.2 G _ m₁ i₁
  exact (h4.together_eq m₁ m₂ i₁ i₂).trans (congrArg (· * _) (h5.trans (one_mul _)))

end FurtherProofs.MonopoleKnot.SpincBundle.Ends
