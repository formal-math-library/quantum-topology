/-
Generic perturbations of a family of equations of anti-self-duality, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Regular
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.CountableClasses
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.UniversalCharts

/-!
# Generic perturbations over orbifolds

If the equation with variable perturbations is regular at its solutions with given limits, then for
most perturbations these solutions are regular up to dimension one.

## Main result

* `FurtherProofs.Orbifold.Family.exists_isGδ_isRegularTo`: generic perturbations.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Manifold MeasureTheory Filter Function Module
open FurtherProofs.InstantonKnot (ImaginaryForm IsOntoOver isOntoOver_top)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

section Parameters

variable {P Q V Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q]
  [NormedSpace ℝ Q] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] (L : (P × Q) × V →L[ℝ] Y)

/-- An operator with parameters in two spaces, restricted to those in the first one. -/
private theorem isOntoOver_ker_snd : IsOntoOver L (ContinuousLinearMap.snd ℝ P Q).ker ↔
    Surjective (L ∘L (ContinuousLinearMap.inl ℝ P Q).prodMap (.id ℝ V)) := by
  refine ⟨fun h y => ?_, fun h y => ?_⟩
  · obtain ⟨⟨p, q⟩, hq, v, rfl⟩ := h y
    obtain rfl : q = 0 := hq
    exact ⟨(p, v), rfl⟩
  · obtain ⟨⟨p, v⟩, rfl⟩ := h y
    exact ⟨(p, 0), rfl, v, rfl⟩

/-- The index of the operator with parameters in the first space. -/
private theorem index_add_finrank [FiniteDimensional ℝ P]
    (h : (L ∘L .inr ℝ (P × Q) V).IsFredholm) :
    (L ∘L .inr ℝ (P × Q) V).toLinearMap.index +
      finrank ℝ (ContinuousLinearMap.snd ℝ P Q).ker =
        (L ∘L (ContinuousLinearMap.inl ℝ P Q).prodMap (.id ℝ V)).toLinearMap.index := by
  have h0 : (ContinuousLinearMap.snd ℝ P Q).ker = (LinearMap.inl ℝ P Q).range :=
    (LinearMap.range_inl ℝ P Q).symm
  have h1 := (PropertyP.isFredholm_of_comp_inr (L := L ∘L
    (ContinuousLinearMap.inl ℝ P Q).prodMap (.id ℝ V)) h).2
  rw [h1, h0, LinearMap.finrank_range_of_inj LinearMap.inl_injective]
  rfl

end Parameters

namespace Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ] {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [SecondCountableTopology X] {ι : Type}
  [Fintype ι] {P : Family F Λ} {D : PerturbationSpace F X} {b : ι → Λ → ℝ} {f : Λ → Φ}
  (hb : ∀ i, ContDiff ℝ ∞ (b i)) {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε}

/-- Generic perturbations for the solutions near one connection. -/
private theorem exists_isGδ_near (hW : P.IsAdapted W)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (N k).term.IsRegular) (hf : ContDiff ℝ ∞ f) {O : Set Λ}
    {x : ∀ k, (N k).CriticalClass}
    (hsurj : ∀ z, (P.universal D b fun l _ => f l).IsSolution z → z.1.1 ∈ O →
      z.2 ∈ W.withLimits x → ∀ L, (P.universal D b fun l _ => f l).IsLinearization z L →
        Surjective L)
    [(P.universal D b fun l _ => f l).IsInvariant {z | z.1.1 ∈ O}]
    (hnear : ∀ z : (P.universal D b fun l _ => f l).SolutionSpace {z | z.1.1 ∈ O},
      z.field ∈ W.withLimits x → ∀ Ψ, (P.universal D b fun l _ => f l).IsSliceMap
        (z.parameter, z.field) Ψ → ContDiff ℝ 1 Ψ → ∀ N ∈ 𝓝 0, ∀ᶠ y in 𝓝 z, ∃ x ∈ N, Ψ x = 0 ∧
          ∃ g : F.boundedGaugeGroup,
            F.theory.IsTranslate (z.parameter, z.field) x ((g • y).parameter, (g • y).field))
    {A₀ : M → FormSpace} (hA₀ : ∀ A, F.IsConnection A → T.IsNear A A₀ → A ∈ W.withLimits x) :
    ∃ G : Set (ι → X), IsGδ G ∧ Dense G ∧ ∀ (l : Λ) (w : ι → X) (A : M → FormSpace), l ∈ O → w ∈ G →
      ((P.withTerms D w hb).problem fun l _ => f l).IsSolution (l, A) → T.IsNear A A₀ →
        ∀ L, ((P.withTerms D w hb).problem fun l _ => f l).IsLinearization (l, A) L →
          L.toLinearMap.index ≤ 1 → Surjective L := by
  set q : Λ × (ι → X) →L[ℝ] (ι → X) := .snd ℝ Λ (ι → X)
  have hq : q.HasRightInverse := ⟨.inr ℝ Λ (ι → X), fun _ => rfl⟩
  have h0 : q.ker = (LinearMap.inl ℝ Λ (ι → X)).range := (LinearMap.range_inl ℝ Λ (ι → X)).symm
  have h1 : FiniteDimensional ℝ q.ker := h0 ▸ inferInstance
  have := Problem.SolutionSpace.secondCountableTopology (P := P.universal D b fun l _ => f l)
    (K := {z | z.1.1 ∈ O}) A₀
  obtain ⟨G, hG, hGd, h6⟩ := (hasCharts_universal hb hW hM hN hf hA₀ fun z hz =>
    hnear z (hA₀ _ z.isSolution.isField.1 hz)).exists_isGδ hq
  refine ⟨G, hG, hGd, fun l w A hl hw hz hn L hL hi => ?_⟩
  have hz' := (isSolution_withTerms_iff hb).1 hz
  have hAx := hA₀ A hz.isField.1 hn
  obtain ⟨Ψ, -, -, hL'⟩ := exists_isSliceMap_isLinearization hb W hf hz'
  rw [← hL'.linearization_eq] at hL'
  obtain rfl := hL.eq (isLinearization_withTerms hb hz.isField.1 hL')
  exact (isOntoOver_ker_snd _).1 (h6 ⟨⟨((l, w), A), hz', hl⟩, hn⟩ hw (hsurj _ hz' hl hAx _ hL')
    ((index_add_finrank _ (isFredholm_universal hb hW hM hN hf hz' hAx hL').1).trans_le hi))

omit [SigmaCompactSpace M] [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Φ] in
/-- Solutions are regular if gauge equivalent ones are. -/
private theorem surjective_of_isGaugeEquivalent {Q : Problem F.theory Λ Φ} (hQ : Q.IsGaugeInvariant)
    {l : Λ} {A B : M → FormSpace} (hA : F.theory.IsField A) (hB : F.theory.IsField B)
    (h : F.IsGaugeEquivalent A B)
    {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ}
    (hL : Q.IsLinearization (l, A) L) (hF : L.IsFredholm)
    (hs : ∀ L', Q.IsLinearization (l, B) L' → L'.toLinearMap.index ≤ L.toLinearMap.index →
      Surjective L') : Surjective L := by
  obtain ⟨L', hL', -, hi⟩ := Problem.HasDimension.of_isGaugeEquivalent hQ hA hB h ⟨L, hL, hF, rfl⟩
  exact isOntoOver_top.1 (hL'.isOntoOver hQ hB hA (F.theory.equivalence.symm h) hL
    (isOntoOver_top.2 (hs L' hL' hi.le)))

/-- **Generic perturbations.** -/
theorem exists_isGδ_isRegularTo (hW : P.IsAdapted W)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (N k).term.IsRegular) (hf : ContDiff ℝ ∞ f) {O : Set Λ}
    {x : ∀ k, (N k).CriticalClass}
    (hsurj : ∀ z, (P.universal D b fun l _ => f l).IsSolution z → z.1.1 ∈ O →
      z.2 ∈ W.withLimits x → ∀ L, (P.universal D b fun l _ => f l).IsLinearization z L →
        Surjective L)
    [(P.universal D b fun l _ => f l).IsInvariant {z | z.1.1 ∈ O}]
    (hnear : ∀ z : (P.universal D b fun l _ => f l).SolutionSpace {z | z.1.1 ∈ O},
      z.field ∈ W.withLimits x → ∀ Ψ, (P.universal D b fun l _ => f l).IsSliceMap
        (z.parameter, z.field) Ψ → ContDiff ℝ 1 Ψ → ∀ N ∈ 𝓝 0, ∀ᶠ y in 𝓝 z, ∃ x ∈ N, Ψ x = 0 ∧
          ∃ g : F.boundedGaugeGroup,
            F.theory.IsTranslate (z.parameter, z.field) x ((g • y).parameter, (g • y).field)) :
    ∃ G : Set (ι → X), IsGδ G ∧ Dense G ∧ ∀ w ∈ G, ((P.withTerms D w hb).problem
      fun l _ => f l).IsRegularTo {z | z.1 ∈ O ∧ z.2 ∈ W.withLimits x} 1 := by
  obtain ⟨𝒜, h𝒜, hc, hA⟩ := exists_countable_inClass W.isEndSystem x
  choose G hG hGd h1 using fun A₀ : 𝒜 => exists_isGδ_near hb hW hM hN hf hsurj hnear
    (A₀ := A₀) fun A hA hn =>
      let ⟨_, R, hR⟩ := hc A₀ A₀.2
      ⟨A₀, R, (hc A₀ A₀.2).1, .of_isNear hn, hR⟩
  have := h𝒜.to_subtype
  refine ⟨⋂ A₀, G A₀, .iInter hG, dense_iInter_of_Gδ hG hGd, fun w hw => ?_⟩
  rintro ⟨l, A⟩ ⟨hz, hlO, hAx⟩ L hL hF hi
  obtain ⟨A₀, hA₀, u, hu, hn⟩ := hA A hAx
  have hQ := (P.withTerms D w hb).isGaugeInvariant_problem (F.theory.isCondition_of_contDiff hf)
  have hA' : F.theory.IsField (F.gaugeTransform u A) := by
    obtain ⟨h4, R, hR⟩ := hc A₀ hA₀
    obtain ⟨B, hB⟩ := W.exists_norm_le h4 hR
    obtain ⟨B', hB'⟩ := hn.exists_norm_le
    exact ⟨hz.isField.1.gaugeTransform hu, B' + B, fun y =>
      (norm_le_norm_sub_add _ (A₀ y)).trans (add_le_add (hB' y) (hB y))⟩
  refine surjective_of_isGaugeEquivalent hQ hz.isField hA' ⟨u, hu, rfl⟩ hL hF fun L' hL' hi' => ?_
  exact h1 ⟨A₀, hA₀⟩ l w _ hlO (mem_iInter.1 hw _) ((hQ.isInvariant (K := univ)
    fun _ _ _ _ => trivial).mem_solutions ⟨hz, trivial⟩ hA' ⟨u, hu, rfl⟩).1 hn L' hL' (hi'.trans hi)

end Family

end FurtherProofs.Orbifold
