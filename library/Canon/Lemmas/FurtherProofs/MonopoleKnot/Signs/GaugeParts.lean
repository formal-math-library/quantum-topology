/-
Gauge transformations keep the signs of the linearised monopole equations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SmallerClasses
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.GaugeClasses
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.PartComplex
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.TransportedForms

/-!
# Gauge transformations keep signs

Gauge transformations act on spinors and fix one-forms.  So they keep the signs of sums of operators
on one-forms and of complex linear operators on spinors.  Hence they keep all coherent signs which
are of this kind at some limit and at its transforms.

## Main results

* `FurtherProofs.MonopoleKnot.FormSigns.IsPart.isMultiple_one`: signs at direct sums.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.areGaugeSigns_of_isPart`: **coherent signs**.
-/

open scoped Manifold ContDiff Quaternion
open Set Filter Manifold MeasureTheory WithLp
open FurtherProofs.PropertyP (IsAlmostComplex)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E F E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup E₁]
  [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] {a : E ≃L[ℝ] E} {b : F ≃L[ℝ] F}
  {p : E ≃L[ℝ] E₁ × E₂} {q : F ≃L[ℝ] F₁ × F₂} {a₂ : E₂ ≃L[ℝ] E₂} {b₂ : F₂ ≃L[ℝ] F₂}
  {𝒟 𝒟' : Set (E →L[ℝ] F)} {σ σ' : BorderFunction E F} {𝒟₁ : Set (E₁ →L[ℝ] F₁)}
  {σ₁ : BorderFunction E₁ F₁} {𝒟₂ 𝒟₂' : Set (E₂ →L[ℝ] F₂)} {J : E₂ →L[ℝ] E₂} {J' : F₂ →L[ℝ] F₂}

/-- Complex linear isomorphisms of the second summand keep the signs of direct sums. -/
theorem IsSum.isMultiple_one
    (h : IsSum 𝒟₁ σ₁ 𝒟₂ (complexSigns J J') (carriedClass p q 𝒟) (σ.carried p q))
    (h' : IsSum 𝒟₁ σ₁ 𝒟₂' (complexSigns J J') (carriedClass p q 𝒟') (σ'.carried p q))
    (h𝒟 : IsOperatorClass 𝒟) (h𝒟' : IsOperatorClass 𝒟') (h₁ : IsOperatorClass 𝒟₁)
    (h₂ : IsOperatorClass 𝒟₂) (h₂' : IsOperatorClass 𝒟₂') (hσ : Orients 𝒟 σ) (hσ' : Orients 𝒟' σ')
    (hσ₁ : Orients 𝒟₁ σ₁) (hJ : J ∘L J = -.id ℝ E₂) (hJ' : J' ∘L J' = -.id ℝ F₂)
    (hc : ∀ T ∈ 𝒟₂, IsAlmostComplex J J' T) (hc' : ∀ T ∈ 𝒟₂', IsAlmostComplex J J' T)
    (ha : ∀ u, p (a u) = ((p u).1, a₂ (p u).2)) (hb : ∀ f, q (b f) = ((q f).1, b₂ (q f).2))
    (ha₂ : ∀ u, a₂ (J u) = J (a₂ u)) (hb₂ : ∀ f, b₂ (J' f) = J' (b₂ f))
    (m : ∀ T ∈ 𝒟, b.toContinuousLinearMap ∘L T ∘L a.symm.toContinuousLinearMap ∈ 𝒟') :
    IsMultiple 1 𝒟 σ (σ'.carried a.symm b.symm) := by
  have h3 := hσ'.carried (a := a.symm) (b := b.symm) h𝒟'
  obtain ⟨c, -, e⟩ := hσ.exists_isMultiple (𝒟 := 𝒟)
    ⟨fun hS hS' => h3.mul_eq_sign (m _ hS) (m _ hS')⟩ h𝒟
  obtain rfl : c = 1 := h.eq_of_isMultiple h' h₁ h₂ h𝒟' h₂' hσ₁ hJ hJ' hJ hJ' hc hc'
    (a₁ := .refl ℝ E₁) (b₁ := .refl ℝ F₁) ha hb ha₂ hb₂ m (fun _ h => h) e (.refl 𝒟₁ σ₁)
  exact e

end FurtherProofs.InstantonKnot

namespace FurtherProofs.MonopoleKnot

open InstantonKnot MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {S : SpincBundle T}

omit [SigmaCompactSpace M] in
private theorem isCarriedAlong_turn (g : boundedGaugeGroup T) :
    IsCarriedAlong (turnJets S g) (turnLp g).toContinuousLinearEquiv id
      (fun x => turnPair (g.1 x)) fun x => turnPair (g.1 x) where
  tendsto_ae := tendsto_id
  jetValue_eq u := by
    rw [jetValue_turnJets]
    exact coeFn_turnLp g _
  apply_eq := coeFn_turnLp g

/-- Gauge transformations act on spinors and fix one-forms. -/
theorem exists_turn_parts (S : SpincBundle T) (g : boundedGaugeGroup T) :
    ∃ (a : S.plus.jets ≃L[ℝ] S.plus.jets) (b : Lp ℍ[ℝ] 2 T.volume ≃L[ℝ] Lp ℍ[ℝ] 2 T.volume),
      (∀ u, a (S.jetsI u) = S.jetsI (a u)) ∧
      (∀ f, b (spinorI T.volume f) = spinorI T.volume (b f)) ∧
      (∀ u, prodJets (trivial T ℝ).forms S.plus (turnJets S g u) =
        ((prodJets (trivial T ℝ).forms S.plus u).1, a (prodJets (trivial T ℝ).forms S.plus u).2)) ∧
      ∀ f, lpProd (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ] T.volume (turnLp g f) =
        ((lpProd (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ] T.volume f).1,
          b (lpProd (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ] T.volume f).2) := by
  have h := IsCarriedAlong.exists_parts (F := (trivial T ℝ).forms) (F₁ := (trivial T ℝ).forms)
    (F' := S.plus) (F₁' := S.plus) (isCarriedAlong_turn (S := S) g)
    (A := fun _ => .id ℝ _) (A' := fun x => (phase (g.1 x)).toContinuousLinearMap)
    (B := fun _ => .id ℝ _) (B' := fun x => (phase (g.1 x)).toContinuousLinearMap)
    (fun _ _ => rfl) fun _ _ => rfl
  exact h.elim fun a₁ h => h.elim fun b₁ h => h.elim fun a h => h.elim fun b h =>
    ⟨a, b, h.2.1.mapJets_comm S.isParallel_plus S.isParallel_plus fun _ _ => phase_comm _ _ _,
      h.2.1.compLpL_comm fun _ _ => phase_comm _ _ _, fun u => (h.2.2.1 u).trans (Prod.ext
      ((trivial T ℝ).forms.injective_jetValue (Lp.ext (h.1.jetValue_eq _))) rfl),
      fun f => (h.2.2.2 f).trans (Prod.ext (Lp.ext (h.1.apply_eq _)) rfl)⟩

variable {𝒟 𝒟' : Set (S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume)}
  {σ σ' : BorderFunction S.pairs.jets (Lp PairSpace 2 T.volume)} {o : FormSigns T} {G : T.Metric}

/-- **Gauge transformations keep signs** which are those of the operators on one-forms. -/
theorem FormSigns.IsPart.isMultiple_one (h : o.IsPart S G 𝒟 σ) (h' : o.IsPart S G 𝒟' σ')
    (h𝒟 : IsOperatorClass 𝒟) (h𝒟' : IsOperatorClass 𝒟') (hσ : Orients 𝒟 σ) (hσ' : Orients 𝒟' σ')
    (g : boundedGaugeGroup T)
    (m : ∀ K ∈ 𝒟, (turnLp g).toContinuousLinearEquiv.toContinuousLinearMap ∘L K ∘L
      (turnJets S g).symm.toContinuousLinearMap ∈ 𝒟') :
    IsMultiple 1 𝒟 σ (σ'.carried (turnJets S g).symm (turnLp g).toContinuousLinearEquiv.symm) :=
  (exists_turn_parts S g).elim fun _ h3 => h3.elim fun _ h3 => h.exists_isSum.elim fun _ h =>
    h'.exists_isSum.elim fun _ h' => IsSum.isMultiple_one (E := S.pairs.jets)
      (F := Lp PairSpace 2 T.volume) (a := turnJets S g) (b := (turnLp g).toContinuousLinearEquiv)
      (𝒟 := 𝒟) (𝒟' := 𝒟') (σ := σ) (σ' := σ') h.2.2 h'.2.2 h𝒟 h𝒟'
      (o.orientsMoving.isOperatorClass G) h.1 h'.1 hσ hσ' (o.orientsMoving.orients G)
      S.jetsI_comp_jetsI (spinorI_comp_spinorI _) h.2.1 h'.2.1 h3.2.2.1 h3.2.2.2 h3.1 h3.2.1 m

/-- **All gauge transformations keep coherent signs** which are those of the operators on one-forms
at a limit and at its transforms. -/
theorem SpincBundle.Ends.areGaugeSigns_of_isPart {κ : Type*} [Fintype κ] [DecidableEq κ]
    {N : κ → SliceDatum} {ε : κ → ℝ} {W : S.Ends N ε} {σ₀ : ∀ k, (N k).Label → (N k).Label →
      BorderFunction (N k).spinc.pairs.jets (Lp PairSpace 2 (N k).metric.cylinder.volume)}
    {χ : (∀ k, (N k).Label) → ∀ k, (N k).Label → ℤ} {σ : (∀ k, (N k).Label) → T.Metric →
      BorderFunction S.pairs.jets (Lp PairSpace 2 T.volume)} (hN : ∀ k, (N k).IsRegular)
    (h₀ : ∀ k s t, Orients ((N k).lines (ε k) (W.sign_mul_self k) s.term t.term) (σ₀ k s t))
    (hΓ : ∀ k (g : (N k).turns) s t,
      IsMultiple 1 ((N k).lines (ε k) (W.sign_mul_self k) s.term t.term) (σ₀ k s t)
        ((σ₀ k (g • s) (g • t)).carried ((N k).jetTurns g).symm ((N k).lpTurns g).symm))
    (hχ : ∀ x k t, χ x k t * χ x k t = 1)
    (hχ' : ∀ (s : ∀ k, (N k).turns) x k t, χ (fun k => s k • x k) k (s k • t) = χ x k t)
    (hσ : W.AreCoherent χ σ₀ σ) {x : ∀ k, (N k).Label} (h : ∀ s : ∀ k, (N k).turns,
      o.IsPart S G (W.operators (fun k => s k • x k) G) (σ (fun k => s k • x k) G)) :
    AreGaugeSigns (gaugeJets S) gaugeLp W.fieldsNear S.metricOperator
      (fun B => W.operators fun k => .inl (B k)) fun B => σ fun k => .inl (B k) := by
  have h1 : o.IsPart S G (W.operators x G) (σ x G) := by
    simpa only [Pi.one_apply, one_smul] using h 1
  exact areGaugeSigns hN h₀ hΓ hχ hχ' hσ fun g s hg => h1.isMultiple_one (h s)
    ((hσ.orientsMoving _).isOperatorClass G) ((hσ.orientsMoving _).isOperatorClass G)
    ((hσ.orientsMoving _).orients G) ((hσ.orientsMoving _).orients G) g
    fun _ => W.comp_comp_mem_operators hg fun _ => rfl

end FurtherProofs.MonopoleKnot
