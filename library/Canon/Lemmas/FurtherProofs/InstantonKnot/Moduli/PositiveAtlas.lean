/-
The solutions of a family of equations on a closed four-manifold as an oriented space.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.FreeCoefficients
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.Convergence
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.LevelIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.PositiveChange

/-!
# Oriented spaces of solutions

Positive families parametrise the solutions of a family of equations on a closed four-manifold up to
gauge equivalence, and basic forms give forms on the parameters.  They are an oriented atlas.  Over
a compact set of metrics and perturbations the solutions are compact if sequences of solutions have
limits.

## Main results

* `FurtherProofs.InstantonKnot.Family.isOrientedAtlas`: the atlas.
* `FurtherProofs.InstantonKnot.Family.isCompact_image_mk`: compact sets of orbits.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory Module Filter Topology
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ}
  {K : Set (Λ × (M → FormSpace))} [(P.problem fun _ _ => ()).IsInvariant K]

/-- **Positive families are an oriented atlas**, with the forms which a basic form gives. -/
theorem isOrientedAtlas [FiniteDimensional ℝ Λ] {S 𝒟 : Set (M → FormSpace)} {o : P.Signs S}
    (ho : o.IsInvariant) (hS : ∀ z : (P.problem fun _ _ => ()).SolutionSpace K, z.field ∈ S)
    (hC : ∀ z : (P.problem fun _ _ => ()).SolutionSpace K, ∃ C, F.HasGap z.field C) {U : Type}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U] {k : ℕ}
    {e : Basis (Fin k) ℝ U} {ι : Type*} {V : ι → Set U}
    {γ : ι → U → (P.problem fun _ _ => ()).SolutionSpace K}
    (h : ∀ i, o.IsPositiveFamily e (V i) (γ i)) {l : ℕ} {Ω : SectionForm M FormSpace l}
    {Ω' : SectionForm M FormSpace (l + 1)} (hΩ : F.IsBasic 𝒟 Ω)
    (hΩ' : F.forms.IsExtDeriv 𝒟 Ω Ω')
    (h𝒟 : ∀ z : (P.problem fun _ _ => ()).SolutionSpace K, z.field ∈ 𝒟) :
    IsOrientedAtlas V (fun i s => (OrbitSpace.mk (γ i s) : OrbitSpace F.boundedGaugeGroup _))
      fun i => Ω.pullback fun s => (γ i s).field where
  isOpen i := (h i).isOpen
  isOpenEmbedding i := (h i).isOpenEmbedding
  locallyLipschitzOn i s hs := by
    obtain ⟨C, N, hN, hC⟩ := Problem.SolutionSpace.locallyLipschitzOn (h i).isOpen
      (h i).isSmoothFamily (h i).contDiffOn_parameter hs
    exact ⟨C, N, hN, fun u hu u' hu' => (OrbitSpace.edist_mk_le _ _).trans (hC hu hu')⟩
  contDiffOn i := (hΩ'.contDiffOn (h i).isOpen (h i).isSmoothFamily fun _ _ => h𝒟 _).of_le
    (by exact_mod_cast le_top)
  change i j s t hs ht hst := by
    obtain ⟨C, hC⟩ := hC (γ j t)
    exact (h i).exists_change (h j) ho hS hs ht hst hC hΩ h𝒟

omit [CompactSpace M] in
/-- **Compact sets of orbits** over compact sets of parameters. -/
theorem isCompact_image_mk {C : Set Λ} (hC : IsCompact C) (hp : ∀ l ∈ C, P.IsProperAt l)
    (hK : ∀ z, (P.problem fun _ _ => ()).IsSolution z → z.1 ∈ C → z ∈ K) :
    IsCompact ((OrbitSpace.mk : _ → OrbitSpace F.boundedGaugeGroup _) ''
      {z : (P.problem fun _ _ => ()).SolutionSpace K | z.parameter ∈ C}) := by
  refine OrbitSpace.isCompact_of_seq fun y hy => ?_
  have h1 (n : ℕ) : (y n).parameter ∈ C := by
    obtain ⟨z, hz, h1⟩ := hy n
    obtain ⟨g, hg⟩ := OrbitSpace.mk_eq_iff.1 h1
    rw [← hg, Problem.SolutionSpace.parameter_smul]
    exact hz
  obtain ⟨l, hl, φ, hφ, h2⟩ := hC.tendsto_subseq h1
  obtain ⟨ψ, hψ, B, hB, h3⟩ := hp l hl (fun n => ((y (φ n)).parameter, (y (φ n)).field))
    (fun n => (y (φ n)).isSolution) h2
  let z : (P.problem fun _ _ => ()).SolutionSpace K := ⟨(l, B), hB, hK _ hB hl⟩
  obtain ⟨g, hg⟩ := Problem.SolutionSpace.exists_tendsto_smul (y := fun n => y (φ (ψ n))) (z := z)
    (h2.comp hψ.tendsto_atTop) h3
  exact ⟨z, φ ∘ ψ, g, ⟨z, hl, rfl⟩, hφ.comp hψ, hg⟩

/-- **Finitely many positive families** cover a compact set of orbits. -/
theorem exists_fin_isPositiveFamily [FiniteDimensional ℝ Λ] {S : Set (M → FormSpace)}
    {o : P.Signs S} {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {k : ℕ}
    {e : Basis (Fin k) ℝ U}
    {A : Set (OrbitSpace F.boundedGaugeGroup ((P.problem fun _ _ => ()).SolutionSpace K))}
    (hA : IsCompact A) (h : ∀ z : (P.problem fun _ _ => ()).SolutionSpace K, OrbitSpace.mk z ∈ A →
      ∃ (V : Set U) (γ : U → (P.problem fun _ _ => ()).SolutionSpace K),
        o.IsPositiveFamily e V γ ∧ ∃ s ∈ V, γ s = z) :
    ∃ (n : ℕ) (V : Fin n → Set U) (γ : Fin n → U → (P.problem fun _ _ => ()).SolutionSpace K),
      (∀ i, o.IsPositiveFamily e (V i) (γ i)) ∧
        ∀ q ∈ A, ∃ i, ∃ s ∈ V i, OrbitSpace.mk (γ i s) = q := by
  have h1 (q : A) : ∃ (V : Set U) (γ : U → (P.problem fun _ _ => ()).SolutionSpace K),
      o.IsPositiveFamily e V γ ∧ ∃ s ∈ V, OrbitSpace.mk (γ s) = q.1 := by
    obtain ⟨z, hz⟩ := q.1.exists_mk_eq
    obtain ⟨V, γ, h1, s, hs, rfl⟩ := h z (hz ▸ q.2)
    exact ⟨V, γ, h1, s, hs, hz⟩
  choose V γ hγ h2 using h1
  let O (q : A) : Set (OrbitSpace F.boundedGaugeGroup _) := (fun s => OrbitSpace.mk (γ q s)) '' V q
  have hO (q : A) : IsOpen (O q) := by
    have h3 := (hγ q).isOpenEmbedding.isOpen_range
    rwa [range_domRestrict] at h3
  obtain ⟨t, ht⟩ := hA.elim_finite_subcover O hO fun q hq => mem_iUnion.2 ⟨⟨q, hq⟩, h2 ⟨q, hq⟩⟩
  let e' := t.equivFin.symm
  refine ⟨t.card, fun i => V (e' i), fun i => γ (e' i), fun i => hγ _, fun q hq => ?_⟩
  obtain ⟨a, ha, s, hs, h3⟩ := mem_iUnion₂.1 (ht hq)
  obtain ⟨i, hi⟩ := e'.surjective ⟨a, ha⟩
  obtain rfl : (e' i).1 = a := congrArg Subtype.val hi
  exact ⟨i, s, hs, h3⟩

end FurtherProofs.InstantonKnot.Family
