/-
Isomorphisms of spin-c structures change signs as their diffeomorphisms do for one-forms.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.CarriedSums
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.FormSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.TransportParts
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.TransportedSigns

/-!
# Isomorphisms of spin-c structures and signs of one-forms

The linearised monopole equations may be sums of an operator on one-forms and of a complex linear
one on spinors.  Let their signs be those of the operators on one-forms.  Then an isomorphism of
spin-c structures changes the signs as its diffeomorphism does for one-forms.

## Main definition

* `FurtherProofs.MonopoleKnot.FormSigns.IsPart`: signs for sums of operators.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Transport.IsFlat.isMultiple`: **the sign of an
  isomorphism** of spin-c structures.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory WithLp

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot PropertyP

/-- The complex structure of square integrable spinors. -/
private theorem phase_comp_phase {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    (phase Complex.I).toContinuousLinearMap.compLpL 2 μ ∘L
      (phase Complex.I).toContinuousLinearMap.compLpL 2 μ = -.id ℝ (Lp ℍ[ℝ] 2 μ) := by
  refine ContinuousLinearMap.ext fun f => Lp.ext ?_
  filter_upwards [(phase Complex.I).toContinuousLinearMap.coeFn_compLpL (p := 2)
    ((phase Complex.I).toContinuousLinearMap.compLpL 2 μ f),
    (phase Complex.I).toContinuousLinearMap.coeFn_compLpL (p := 2) f, Lp.coeFn_neg f]
    with x h1 h2 h3
  refine h1.trans (Eq.trans ?_ h3.symm)
  rw [h2]
  refine (phase_mul Complex.I Complex.I (f x)).symm.trans ?_
  rw [Complex.I_mul_I, map_neg, LinearMap.neg_apply, phase_one]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4}

section Definition

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]

/-- The signs `σ` for the class `𝒟` of operators on pairs and the metric `G` are those of the
operators on one-forms, at sums with operators on spinors which are complex linear up to limits of
operators of finite rank. -/
structure FormSigns.IsPart (o : FormSigns T) (S : SpincBundle T) (G : T.Metric)
    (𝒟 : Set (S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume))
    (σ : BorderFunction S.pairs.jets (Lp PairSpace 2 T.volume)) : Prop where
  exists_isSum : ∃ 𝒟₂ : Set (S.plus.jets →L[ℝ] Lp ℍ[ℝ] 2 T.volume), IsOperatorClass 𝒟₂ ∧
    (∀ D ∈ 𝒟₂, IsAlmostComplex (MetricBundle.mapJets S.isParallel_plus)
      ((phase Complex.I).toContinuousLinearMap.compLpL 2 T.volume) D) ∧
    IsSum (o.operators G) (o.sign G) 𝒟₂ (complexSigns (MetricBundle.mapJets S.isParallel_plus)
      ((phase Complex.I).toContinuousLinearMap.compLpL 2 T.volume))
        (carriedClass (MetricBundle.prodJets _ _) (lpProd _ _ _) 𝒟)
          (σ.carried (MetricBundle.prodJets _ _) (lpProd _ _ _))

end Definition

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] [MeasurableSpace M'] [BorelSpace M'] [BoundarylessManifold I M]
  [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I' M'] [SigmaCompactSpace M'] [T2Space M']
  {T' : MetricFrame I' M' 4} {S : SpincBundle T} {S' : SpincBundle T'}

/-- The complex structure of spinors of class `L²_1`. -/
private theorem mapJets_comp_mapJets :
    MetricBundle.mapJets S.isParallel_plus ∘L MetricBundle.mapJets S.isParallel_plus =
      -.id ℝ S.plus.jets := by
  refine ContinuousLinearMap.ext fun u => S.plus.injective_jetValue ?_
  refine (MetricBundle.jetValue_mapJets S.isParallel_plus _).trans ((congrArg
    ((phase Complex.I).toContinuousLinearMap.compLpL 2 T.volume)
      (MetricBundle.jetValue_mapJets S.isParallel_plus u)).trans ?_)
  exact (DFunLike.congr_fun (phase_comp_phase T.volume) (S.plus.jetValue u)).trans
    (map_neg S.plus.jetValue u).symm

namespace SpincBundle.Transport

variable {F : S'.Transport S} {κ : Type*} [Fintype κ] {N : κ → SliceDatum} {ε : κ → ℝ}
  {W' : S'.Ends N ε} {W : S.Ends N ε} {η : ∀ k, (N k).Slice → Circle} {o : FormSigns T}
  {o' : FormSigns T'} {c : ℤ} {e : ℤˣ} {G : T.Metric} {x : ∀ k, (N k).Label}
  {σ : BorderFunction S.pairs.jets (Lp PairSpace 2 T.volume)}
  {σ' : BorderFunction S'.pairs.jets (Lp PairSpace 2 T'.volume)}
  {a : S.pairs.jets ≃L[ℝ] S'.pairs.jets}
  {b : Lp PairSpace 2 T.volume ≃L[ℝ] Lp PairSpace 2 T'.volume}

/-- The sign of an isomorphism at limits which act on one-forms and on spinors. -/
private theorem IsFlat.eq_of_isPart (h : F.IsFlat W' W η)
    (ha : ∀ J w, S'.pairs.IsJet (a J).1 (fun x => F.linear x (w (F.map x))) ↔ S.pairs.IsJet J.1 w)
    (hb : ∀ f, ∀ᵐ x ∂T'.volume, b f x = F.value x (f (F.map x))) (hG : G.toStretch = F.metric)
    (ho : o.IsPart S G (W.operators x G) σ)
    (ho' : o'.IsPart S' 1 (W'.operators (fun k => h.turn k • x k) 1) σ')
    (h𝒟' : IsOperatorClass (W'.operators (fun k => h.turn k • x k) 1))
    (he : o.AgreesAlong o' F.map e)
    (hc : IsMultiple c (W.operators x G) σ (σ'.carried a.symm b.symm)) : c = e := by
  have h0 := exists_parts hG ha hb
  obtain ⟨a₁, b₁, a₂, b₂, h1, h2, h3, h4, h5⟩ := h0
  obtain ⟨𝒟₂, h₂, hc₂, hs⟩ := ho.exists_isSum
  obtain ⟨𝒟₂', h₂', hc₂', hs'⟩ := ho'.exists_isSum
  have h6 : (T'.stretch 1).IsIsometry (T.stretch G.toStretch) F.map :=
    ⟨F.isGlobalIso.contMDiffOn, F.isGlobalIso.contMDiffOn_symm, fun x _ =>
      ⟨_, F.rotation.mem (F.map x), MetricFrame.mfderiv_stretch_eq_iff.2 (by
        rw [hG, F.derivMatrix_eq]
        exact one_mul _)⟩⟩
  have h7 := hs.eq_of_isMultiple hs' (a := a) (b := b) (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂)
    (c := c) (ε := e)
  exact h7 (o.orientsMoving.isOperatorClass G) h₂ h𝒟' h₂' (o.orientsMoving.orients G)
    mapJets_comp_mapJets (phase_comp_phase _) mapJets_comp_mapJets (phase_comp_phase _) hc₂ hc₂' h4
    h5 h2 h3 (fun D hD => h.comp_comp_mem_operators ha hb hG hD) (he.comp_comp_mem h6 h1) hc
    (he.isMultiple h6 h1)

variable [DecidableEq κ] {σ₀ : ∀ k, (N k).Label → (N k).Label →
    BorderFunction (N k).spinc.pairs.jets (Lp PairSpace 2 (N k).metric.cylinder.volume)}
  {χ χ' : (∀ k, (N k).Label) → ∀ k, (N k).Label → ℤ}
  {τ : (∀ k, (N k).Label) → T.Metric → BorderFunction S.pairs.jets (Lp PairSpace 2 T.volume)}
  {τ' : (∀ k, (N k).Label) → T'.Metric → BorderFunction S'.pairs.jets (Lp PairSpace 2 T'.volume)}

/-- **The sign of an isomorphism** of spin-c structures is that of its diffeomorphism for one-forms,
for all limits. -/
theorem IsFlat.isMultiple (h : F.IsFlat W' W η) (hN : ∀ k, (N k).IsRegular)
    (ha : ∀ J w, S'.pairs.IsJet (a J).1 (fun x => F.linear x (w (F.map x))) ↔ S.pairs.IsJet J.1 w)
    (hb : ∀ f, ∀ᵐ x ∂T'.volume, b f x = F.value x (f (F.map x)))
    (hτ : W.AreCoherent χ σ₀ τ) (hτ' : W'.AreCoherent χ' σ₀ τ')
    (hσ₀ : ∀ k s t, Orients ((N k).lines (ε k) (W.sign_mul_self k) s.term t.term) (σ₀ k s t))
    (hs : ∀ k (g : (N k).turns) s t,
      IsMultiple 1 ((N k).lines (ε k) (W.sign_mul_self k) s.term t.term) (σ₀ k s t)
        ((σ₀ k (g • s) (g • t)).carried ((N k).jetTurns g).symm ((N k).lpTurns g).symm))
    (hχ : ∀ x k t, χ x k t * χ x k t = 1)
    (hχ' : ∀ x k t, χ' (fun k => h.turn k • x k) k (h.turn k • t) = χ x k t)
    (hG : G.toStretch = F.metric) (ho : o.IsPart S G (W.operators x G) (τ x G))
    (ho' : o'.IsPart S' 1 (W'.operators (fun k => h.turn k • x k) 1)
      (τ' (fun k => h.turn k • x k) 1)) (he : o.AgreesAlong o' F.map e) (y : ∀ k, (N k).Label) :
    IsMultiple e (W.operators y G) (τ y G)
      ((τ' (fun k => h.turn k • y k) 1).carried a.symm b.symm) := by
  obtain ⟨c, -, hc⟩ := h.exists_isMultiple hN ha hb hτ hτ' hσ₀ hs hχ hχ' hG
  obtain rfl := h.eq_of_isPart ha hb hG ho ho' ((hτ'.orientsMoving _).isOperatorClass 1) he (hc x)
  exact hc y

end SpincBundle.Transport

end FurtherProofs.MonopoleKnot
