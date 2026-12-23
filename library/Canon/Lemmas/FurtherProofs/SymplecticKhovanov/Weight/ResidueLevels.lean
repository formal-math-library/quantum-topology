/-
For almost every residue the discs over the bigon with this residue are regular.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.JoinedComplex
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.RegularLevels
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.BigonPlace

/-!
# Discs over the bigon with a given residue

Near a disc over the bigon with one pole the three conditions on it and the residue are together a
mean.  So for almost every number the discs with this residue are cut out transversally by four
conditions, if all discs over the bigon with one pole are by three.

## Main definitions

* `SeidelSmith.sectionResidue O f u`: the residue of a disc over the bigon.

## Main results

* `SeidelSmith.setOf_sectionResidue_mem`: the discs whose residue is in a given set.
* `SeidelSmith.IsSuspension.exists_isGermAt_sectionResidue`: the conditions and the residue.
* `SeidelSmith.IsSuspension.ae_sectionResidue`: almost every residue is regular.
-/

open Set Metric Filter MeasureTheory HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath FramedTori)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined instIsComplexManifoldJoined

variable {X : Type*} [TopologicalSpace X]

/-- The residue at the pole of a disc over the bigon, if it is real. -/
def sectionResidue (O : Set X) (f : X → ℂ) (u : C(closedBall (0 : ℂ) 1, X × PlanePair)) : ℝ :=
  (residueAlong (Prod.fst ⁻¹' O) (f ∘ Prod.fst) 1 (stripForm u)).re

/-- The discs whose residue is in a given set. -/
theorem setOf_sectionResidue_mem {O : Set X} {f : X → ℂ} {τ : ℝ} {P : Set (ℝ × ℝ)} (Q : Set ℝ) :
    {u ∈ poleSections O f τ P | sectionResidue O f u ∈ Q} =
      poleSections O f τ (P ∩ Prod.snd ⁻¹' Q) := by
  have key {u : C(closedBall (0 : ℂ) 1, X × PlanePair)} {a : ℂ} {r : ℝ}
      (h : HasResidue (Prod.fst ⁻¹' O) (f ∘ Prod.fst) (stripForm u) a r) :
      sectionResidue O f u = r := by
    simp [sectionResidue, h.residueAlong_eq]
  ext u
  constructor
  · rintro ⟨⟨⟨a, s, r, hsr, h, hg⟩, hu⟩, hQ⟩
    exact ⟨⟨a, s, r, ⟨hsr, (key h).symm ▸ hQ⟩, h, hg⟩, hu⟩
  · rintro ⟨⟨a, s, r, hsr, h, hg⟩, hu⟩
    exact ⟨⟨⟨a, s, r, hsr.1, h, hg⟩, hu⟩, key h ▸ hsr.2⟩

variable {d : ℕ} [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {O : Set X}
  {O' : Set (X × PlanePair)} {f : X → ℂ}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair)}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {F : ℝ → X → X} {L₀ L₁ : Set X}
  {w : C(closedBall (0 : ℂ) 1, X × PlanePair)} {x : ↥(L₀ ∩ F 1 '' L₁)} {y : ↥(L₀ ∩ F 0 '' L₁)}
  {φ : WhitneyClass (restingSet L₀) (movingSet F L₁) (cornersEquiv F L₀ L₁ (.inr (.inl x))).1
    (cornersEquiv F L₀ L₁ (.inr (.inr y))).1} {τ : ℝ} {P : Set (ℝ × ℝ)}

/-- Near a disc over the bigon with one pole the three conditions and the residue are together a
mean. -/
theorem IsSuspension.exists_isGermAt_sectionResidue (hA : IsSuspension K O' A)
    (hf : ∀ r, IsPoleFunction (K r) O f) (hO : Disjoint (Prod.fst ⁻¹' O) O')
    (hx : ¬(x.1 ∈ O ∧ f x = 0)) (hy : ¬(y.1 ∈ O ∧ f y = 0)) (hw : w ∈ poleSections O f τ P ∩
      moduliSpace 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A (restingSet L₀) (movingSet F L₁) _ _ φ) :
    ∃ H : MeanCondition (d + (1 + 1)) (X × PlanePair) (2 + 1 + 1), H.IsGermAt
      (moduliSpace 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A (restingSet L₀) (movingSet F L₁) _ _ φ)
        (fun u => Fin.append (sectionConditions O f τ u) fun _ : Fin 1 => sectionResidue O f u)
          w := by
  have hg := IsSheared.isPlaceFunction hA fun ζ => hf (bend ζ)
  have hf' := IsSheared.isPoleFunction hA (fun ζ => hf (bend ζ)) hO
  obtain ⟨⟨⟨a, s, r, -, hres, -⟩, -⟩, hwM⟩ := hw
  obtain ⟨e, he, hes, heC⟩ := exists_isGermOff_bigonTime (A := A)
    (hA.mem_bigonDomain hwM PointCondition.centre_mem_strip) {p | p ∈ Prod.fst ⁻¹' O ∧ _}
  obtain ⟨H, hH⟩ := hg.exists_isGermOff hf' hA.isAlmostComplexPath hwM.2.2.2 hres
    ⟨((hres.eq_zero_iff a (Ioo_subset_Icc_self hres.re_mem)).2 rfl).1,
      hA.mem_bigonDomain hwM ⟨Ioo_subset_Icc_self hres.re_mem, trivial⟩⟩ (τ * Complex.I)
    (ContinuousLinearMap.pi ![Complex.imCLM, Complex.reCLM])
      (ContinuousLinearMap.pi fun _ : Fin 1 => Complex.imCLM) he hes heC
  have hgerm := (hH.isGermAt (isNearOff_nhds hf'.isClosed
    ((hwM.2.1.1 StripPath.bottomPoint rfl).symm ▸ hx)
      ((hwM.2.1.2.1 StripPath.topPoint rfl).symm ▸ hy)) (M := moduliSpace _ A _ _ _ _ φ)
        fun u hu => hu.2.2.2).map (ContinuousLinearMap.pi fun i => .proj (![0, 2, 3, 1] i))
  refine ⟨_, hgerm.1, hgerm.2.mono fun u hu => Eq.trans (funext fun i => ?_) hu⟩
  fin_cases i <;> rfl

omit φ in
/-- **Almost every residue is regular.**  If the three conditions on the discs over the bigon with
one pole are cut out transversally, then for almost every number so are these conditions together
with the residue at the discs with this residue. -/
theorem IsSuspension.ae_sectionResidue [T2Space X] [SecondCountableTopology X]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {T : FramedTori (d := d + (1 + 1)) (restingSet L₀) (movingSet F L₁)}
    (hA : IsSuspension K O' A) (hf : ∀ r, IsPoleFunction (K r) O f)
    (hO : Disjoint (Prod.fst ⁻¹' O) O') (hp : 2 < p) (hp' : p ≠ ⊤)
    (hα : IsClosed (restingSet L₀)) (hβ : IsClosed (movingSet F L₁))
    (hT : IsStraightPair (d := d + (1 + 1)) (restingSet L₀) (movingSet F L₁))
    (hJ : IsTamedPath (restingSet L₀) (movingSet F L₁) A) (hF : T.ExtendsLocally)
    (hx : ¬(x.1 ∈ O ∧ f x = 0)) (hy : ¬(y.1 ∈ O ∧ f y = 0)) (hP : IsOpen P)
    (hreg : ∀ φ, ∀ w ∈ poleSections O f τ P ∩ moduliSpace 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A
      (restingSet L₀) (movingSet F L₁) (cornersEquiv F L₀ L₁ (.inr (.inl x))).1
        (cornersEquiv F L₀ L₁ (.inr (.inr y))).1 φ,
      (∃ n, IsRegularOfIndex p (restingSet L₀) (movingSet F L₁) A
        (cornersEquiv F L₀ L₁ (.inr (.inl x))).1 (cornersEquiv F L₀ L₁ (.inr (.inr y))).1 w n) ∧
      ∃ h : MeanCondition (d + (1 + 1)) (X × PlanePair) (2 + 1),
        h.IsGermAt (moduliSpace 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A (restingSet L₀) (movingSet F L₁) _ _
          φ) (sectionConditions O f τ) w ∧ h.IsRegularAt p (restingSet L₀) (movingSet F L₁) A
            (cornersEquiv F L₀ L₁ (.inr (.inl x))).1 (cornersEquiv F L₀ L₁ (.inr (.inr y))).1 w) :
    ∀ᵐ δ : ℝ, ∀ φ, ∀ w ∈ poleSections O f τ P ∩ moduliSpace 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A
      (restingSet L₀) (movingSet F L₁) (cornersEquiv F L₀ L₁ (.inr (.inl x))).1
        (cornersEquiv F L₀ L₁ (.inr (.inr y))).1 φ, sectionResidue O f w = δ →
      ∃ H : MeanCondition (d + (1 + 1)) (X × PlanePair) (2 + 1 + 1), H.IsGermAt
        (moduliSpace 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A (restingSet L₀) (movingSet F L₁) _ _ φ)
          (fun u => Fin.append (sectionConditions O f τ u) fun _ : Fin 1 => sectionResidue O f u)
            w ∧ H.IsRegularAt p (restingSet L₀) (movingSet F L₁) A
              (cornersEquiv F L₀ L₁ (.inr (.inl x))).1 (cornersEquiv F L₀ L₁ (.inr (.inr y))).1
                w :=
  ae_exists_isRegularAt_of_isCutOut hp hp' hα hβ hT hJ hF
    (fun _ => hA.isCutOut_poleSections hf hO hx hy τ hP) hreg
      fun _ _ hw => hA.exists_isGermAt_sectionResidue hf hO hx hy hw

end SeidelSmith
