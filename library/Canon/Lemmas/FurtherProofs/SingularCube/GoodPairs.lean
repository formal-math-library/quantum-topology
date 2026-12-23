/-
Good perturbations over the families of a pair of vertices of a cube.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.RegularPairs

/-!
# Good perturbations over the families of a cube

The linearised equation at a solution over a family of cobordisms is a Fredholm operator, so the
moduli space has a dimension there.  Hence the perturbations over the family between two vertices of
a cube of resolutions are good exactly if the moduli spaces consist of regular solutions.

## Main results

* `FurtherProofs.Orbifold.IsFamilyReading.exists_hasDimension`: **the dimension** exists.
* `FurtherProofs.SingularCube.isRegularModuli_top_iff`: **good perturbations.**
-/

open Set SingularInstanton TranslationFamily MeasureTheory
open scoped Quaternion Manifold
open FurtherProofs.InstantonKnot (readPath)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] {T : MetricFrame I X 4} {F : QuaternionBundle T} {R : Gram4}
  {r : X → ℝ × ℍ[ℝ]} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  {n : ℕ} {K : Finset (Fin n)} {W : (Fin n → ℝ) → ℝ → Set ℍ[ℝ]} {G : (Fin n → ℝ) → Gram4}
  {A₀ : (Fin n → ℝ) → PairPath} {P : (Fin n → ℝ) → ℝ → Form → Form} {χ : Fin n → ℍ[ℝ] → ℝ}
  {τ : parameterSpace K} {e : parameterSpace K ≃L[ℝ] Λ} {Q : Family F Λ} {θ : Λ → X → ℝ} {κ : Type*}
  [Finite κ] {N : κ → SliceDatum (𝓡 3)} {ς c : κ → ℝ} {Z : F.Ends N ς} {a : X → FormSpace}
  {A : PairPath} {x : ∀ k, (N k).CriticalClass}

/-- **The dimension** of the moduli space over a family of cobordisms at a solution with regular
limits exists. -/
theorem IsFamilyReading.exists_hasDimension (hQ : IsFamilyReading W G P χ τ r e Q θ)
    (h : IsCobordism (W τ) (G τ) (A₀ τ) R F r) (hr : Z.IsClock (fun x => (r x).1) c)
    (hP : IsPathTermOf F (W τ) R (A₀ τ) r (P τ) (Q.term (e τ)))
    (hA : ∀ x, (r x).2 ∈ W τ (r x).1 → a x = readPath R r (A - A₀ τ) x) (hZ : Q.IsCylindrical Z)
    (hN : ∀ k, (N k).term.IsRegular) (hx : a ∈ Z.withLimits x) (ha : F.theory.IsField a) :
    ∃ d, HasDimension K W G P τ A d := by
  have := Fintype.ofFinite κ
  obtain ⟨𝒮⟩ := h.nonempty_bordismSpaces
  exact ⟨_, ((hQ.isOperator h hr hP hA 𝒮 ha).hasIndex_iff
    (QuaternionBundle.Ends.isFredholm_operator_of_mem_withLimits hZ hN (l := e τ)
      (fun x => by rw [hQ.metric_eq_one]; exact .one) ha hx)).2 (add_sub_cancel_right _ _).symm⟩

end FurtherProofs.Orbifold

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace Bordism

variable {P : Diagram.PD} {o : P.Orientation} {X : ResolutionCubeData P o}
  {v u : P.Crossing → Fin 2} {K₁ K₀ : FloerSlice} {S₁ : VertexSlice X K₁ v}
  {S₀ : VertexSlice X K₀ u} {h : u < v} {f : (P.Crossing → ℝ) → ℝ → Form → ℝ}
  {χ ψ : P.Crossing → ℍ[ℝ] → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [T2Space M] [OrbifoldSpace I M]
  [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {W : F.Ends (slice (fun _ : Unit => K₁) fun _ : Unit => K₀) (endSign Unit Unit)}
  {Q : Family F (Times (changes (embed (raise _ v)) (embed (raise _ u))))}

attribute [local instance] PairMember.measurableSpace PairMember.borelSpace

/-- **Good perturbations** over the family of cobordisms between two vertices of a cube are those
for which the moduli spaces over the family consist of regular solutions. -/
theorem isRegularModuli_top_iff
    (hm : ∀ τ : parameterSpace (differing v u), Nonempty (PairMember S₁ S₀ h f χ ψ W Q τ))
    (hf : IsFamilyBetween (differing v u) (differing_nonempty h) (pairSlices X h)
      (pairMetrics X h) (pairTerms X v u f) (movedModel X h ψ) (X.aux v) (X.aux u)) :
    IsRegularModuli (differing v u) (differing_nonempty h) (pairSlices X h) (pairMetrics X h)
        (pairTerms X v u f) (movedModel X h ψ) χ (X.aux v) (X.aux u) ⊤ ↔
      ∀ (β₁ β₀ : Form) (τ : parameterSpace (differing v u)) (A : PairPath),
        (τ, cobordismGaugeOrbit (pairSlices X h τ) A) ∈ moduliSpace (differing v u)
            (differing_nonempty h) (pairSlices X h) (pairMetrics X h) (pairTerms X v u f)
            (movedModel X h ψ) (X.aux v) (X.aux u) β₁ β₀ →
          IsSolution (differing v u) (differing_nonempty h) (pairSlices X h) (pairMetrics X h)
              (pairTerms X v u f) (movedModel X h ψ) (X.aux v) (X.aux u) τ β₁ β₀ A →
            IsRegular (differing v u) (differing_nonempty h) (pairSlices X h) (pairMetrics X h)
              (pairTerms X v u f) (movedModel X h ψ) χ (X.aux v) (X.aux u) τ β₁ β₀ A := by
  refine ⟨fun h1 β₁ β₀ τ A hC hA => ?_, fun h1 => ⟨hf, fun β₁ β₀ τ A hC hA _ _ _ =>
    h1 β₁ β₀ τ A hC hA⟩⟩
  obtain ⟨-, -, ⟨hβ₁, -⟩, -, ⟨hβ₀, -⟩, -⟩ := id hC
  obtain ⟨m⟩ := hm τ
  obtain ⟨a, ha, har, X₁, X₀, -, -, hX⟩ := m.exists_isSolution hf hβ₁ hβ₀ hA
  have hN (k : Fin 1 ⊕ Fin 1) :
      (Sum.elim (fun _ : Fin 1 => S₁.datum) (fun _ : Fin 1 => S₀.datum) k).term.IsRegular := by
    rcases k with k | k
    exacts [S₁.isRegular, S₀.isRegular]
  obtain ⟨d, hd⟩ := m.isFamilyReading.exists_hasDimension m.isCobordism
    (m.isCobordism.isClock m.isReadAt₁ m.isReadAt₀) (m.isFamilyReading.isPathTermOf m.isCobordism)
    har m.isCylindrical hN (m.mem_between hX) ha.isField
  exact h1.2 β₁ β₀ τ A hC hA d le_top hd

end FurtherProofs.SingularCube
