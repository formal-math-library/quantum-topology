import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Lambda.Band
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Lambda.EndDefect

/-!
# The defects of glued structures at `M`

Glued data with one map on `M` send `T` to vectors of one reading along `M`.  When the closed
cochains of `M` vanish on loops the two structures therefore have the same defects at the foot of
every band.

## Main results

*
  `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel.defect_band_eq_of_acyclic`.
  -/

open Module Set Function Metric AlgebraicTopology FloerAnalysis FloerAnalysis.SpinClass EulerVect
  PoleDegree Bundle

open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel

open _root_.FloerTheory.NegativeDefinite _root_.FloerTheory.NegativeDefinite.SpinC
  _root_.FloerTheory.NegativeDefinite.SpinC.TraceModel

open FurtherProofs.DInvariant

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X} {g : Metric4 X}
  {M N : Type} [TopologicalSpace M] [TopologicalSpace N] [T1Space M] {D : TraceModel X M N}
  {P₀ P₁ : Finset (ℝ × M)} {F₀ : D.JoinData (P₀ : Set (ℝ × M))}
  {F₁ : D.JoinData (P₁ : Set (ℝ × M))}
  {hP₀ : ∀ q ∈ P₀, q.2 ∉ D.core → (𝓡∂ 4).IsInteriorPoint (D.phasePoint q)}
  {hP₁ : ∀ q ∈ P₁, q.2 ∉ D.core → (𝓡∂ 4).IsInteriorPoint (D.phasePoint q)}

/-- **Equal defects at the foot of a band.** -/
theorem defect_band_eq_of_acyclic (ha : F₀.lowerMap = F₁.lowerMap)
    (hlow : D.lower.IsPositive oX) {jM : C(M, X)}
    (hfoot : ∀ y, jM y ∈ D.lower.domain ∧ D.lower.base (jM y) = y ∧ D.lower.time (jM y) = 0)
    (hout₀ : ∀ y, jM y ∉ (gluedFields F₀ hP₀).points)
    (hout₁ : ∀ y, jM y ∉ (gluedFields F₁ hP₁).points)
    {ψ₀ ψ₁ : singularCochain X ℚ 2}
    {η₀ : singularCochain (pairOfFields oX g (gluedFields F₀ hP₀)).Pairs ℚ 1}
    {η₁ : singularCochain (pairOfFields oX g (gluedFields F₁ hP₁)).Pairs ℚ 1}
    (h₀ : IsPairPrimitive (pairOfFields oX g (gluedFields F₀ hP₀)) ψ₀ η₀)
    (h₁ : IsPairPrimitive (pairOfFields oX g (gluedFields F₁ hP₁)) ψ₁ η₁)
    {ζ₀ ζ₁ : singularCochain M ℚ 1}
    (hζ₀ : singularCoboundary ℚ M ℚ 1 ζ₀ = singularCochainMap ℚ ℚ 2 jM ψ₀)
    (hζ₁ : singularCoboundary ℚ M ℚ 1 ζ₁ = singularCochainMap ℚ ℚ 2 jM ψ₁)
    (hM : ∀ c : singularCochain M ℚ 1, singularCoboundary ℚ M ℚ 1 c = 0 →
      ∀ f : C(Circle, M), loopValue c f = 0)
    {l : C(Circle, M)} {hl : ∀ z, l z ∉ D.core} (hl₀ : ∀ z σ, (σ, l z) ∉ P₀)
    (hl₁ : ∀ z σ, (σ, l z) ∉ P₁) (u : C(unitInterval × Circle, ℝ × ℂ))
    (hu : ∀ z (r : ℝ), u (0, z) ≠ r • F₀.lowerMap (l z))
    (u' : C(unitInterval × Circle, ℝ × ℂ)) (huu : ∀ z, u' (0, z) = u (0, z)) :
    loopValue η₀ ((D.lowerSection (pairOfFields oX g (gluedFields F₀ hP₀)) (D.band l hl)
        (fun q => (band_spec q).1.1) (band_notMem F₀ hP₀ hl₀) u).comp
          ⟨fun z => ((0 : unitInterval), z), by fun_prop⟩) - loopValue ζ₀ l =
      loopValue η₁ ((D.lowerSection (pairOfFields oX g (gluedFields F₁ hP₁)) (D.band l hl)
        (fun q => (band_spec q).1.1) (band_notMem F₁ hP₁ hl₁) u').comp
          ⟨fun z => ((0 : unitInterval), z), by fun_prop⟩) - loopValue ζ₁ l := by
  have hne : ∀ y, jM y ≠ D.centre := fun y => ne_centre (hfoot y).1
  have hT : Continuous fun y => (⟨jM y, D.T (jM y)⟩ : TangentBundle (𝓡∂ 4) X) :=
    D.continuousOn_T.comp_continuous jM.continuous hne
  -- the reading along `M`
  have hread : ∀ {P : Finset (ℝ × M)} (F : D.JoinData (P : Set (ℝ × M)))
      (hP : ∀ q ∈ P, q.2 ∉ D.core → (𝓡∂ 4).IsInteriorPoint (D.phasePoint q)) (y : M),
      jM y ∉ (gluedFields F hP).points →
      D.lower.read (jM y) ((pairOfFields oX g (gluedFields F hP)).J (jM y) (D.T (jM y))) =
        F.lowerMap y := fun F hP y hy => by
    obtain ⟨hd, hb, ht⟩ := hfoot y
    rw [read_J_gluedFields_lower F hP hd hy, hb]
    split_ifs with hup
    · rw [show D.phase (jM y) = 0 by simp [phase, ht]]
      exact F.joining_zero _ (hb ▸ (D.mem_upper_iff _ hd).1 hup)
    · rfl
  have hband : ∀ z, D.band l hl (0, z) = jM (l z) := fun z => by
    have e := D.lower.point_time _ (hfoot (l z)).1
    rw [(hfoot (l z)).2.2, (hfoot (l z)).2.1] at e
    show D.lower.point (((0 : unitInterval) : ℝ) * D.length (l z)) (l z) = _
    rw [Set.Icc.coe_zero, zero_mul, e]
  have hw : Continuous fun z =>
      (⟨jM (l z), D.lower.push (jM (l z)) (u (0, z))⟩ : TangentBundle (𝓡∂ 4) X) :=
    D.lower.continuousOn_push.comp_continuous
      (f := fun z : Circle => (jM (l z), u ((0 : unitInterval), z))) (by fun_prop)
      fun z => ⟨(hfoot _).1, mem_univ _⟩
  have hsec : ∀ (S : AlmostComplexPair oX) (hp : ∀ q, D.band l hl q ∉ S.punctures)
      (hpM : ∀ y, jM y ∉ S.punctures) (v : C(unitInterval × Circle, ℝ × ℂ)),
      (∀ z, v (0, z) = u (0, z)) →
      (D.lowerSection S (D.band l hl) (fun q => (band_spec q).1.1) hp v).comp
          ⟨fun z => ((0 : unitInterval), z), by fun_prop⟩ =
        pairSection S (p := fun z => jM (l z)) (u := fun z => D.T (jM (l z)))
          (w := fun z => D.lower.push (jM (l z)) (u (0, z))) (hT.comp l.continuous) hw
          fun _ => hpM _ := fun S hp hpM v hv => ContinuousMap.ext fun z => Subtype.ext (by
    show (⟨D.band l hl (0, z), (D.T (D.band l hl (0, z)),
        D.lower.push (D.band l hl (0, z)) (v (0, z)))⟩ :
      Bundle.TotalSpace (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))
        ((TangentSpace (𝓡∂ 4) : X → Type) ×ᵇ (TangentSpace (𝓡∂ 4) : X → Type))) = _
    rw [hv]
    exact congrArg (fun x => (⟨x, (D.T x, D.lower.push x (u (0, z)))⟩ :
      Bundle.TotalSpace (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))
        ((TangentSpace (𝓡∂ 4) : X → Type) ×ᵇ (TangentSpace (𝓡∂ 4) : X → Type)))) (hband z))
  rw [hsec (pairOfFields oX g (gluedFields F₀ hP₀)) (band_notMem F₀ hP₀ hl₀) hout₀ u fun _ => rfl,
    hsec (pairOfFields oX g (gluedFields F₁ hP₁)) (band_notMem F₁ hP₁ hl₁) hout₁ u' huu]
  exact h₀.defect_eq_of_acyclic h₁ hlow (fun y => (hfoot y).1) hout₀ hout₁ hT
    (fun y => D.T_ne_zero _ (hne y))
    (fun y => by rw [hread F₁ hP₁ y (hout₁ y), hread F₀ hP₀ y (hout₀ y), ha])
    hζ₀ hζ₁ hM l (u := fun z => u (0, z)) hw
    (fun z r => by rw [hread F₀ hP₀ _ (hout₀ _)]; exact hu z r)

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel

end
