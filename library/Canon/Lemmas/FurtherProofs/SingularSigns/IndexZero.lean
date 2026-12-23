/-
Solutions of index zero over a cobordism of links with an arc.
-/
import Canon.Lemmas.InstantonFloer.CobordismIndex
import Canon.Lemmas.FurtherProofs.SingularSigns.OfficialSigns
import Canon.Lemmas.FurtherProofs.SingularSigns.SolutionOrbits

/-!
# Solutions of index zero

At a solution over a cobordism of links with an arc the closure of the linearised equation is
linear.  If it is onto and has the index zero, then it is a bijection, and the solution is isolated.

## Main results

* `FurtherProofs.Orbifold.IsCobordism.isLinearOn_cobordismOperator`: the linearised equation.
* `SingularInstanton.CobordismData.isIsolatedInstanton_of_hasIndex`: **solutions of index zero**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set SingularInstanton MeasureTheory Filter
open Metric (sphere)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (readPath)

set_option maxSynthPendingDepth 3

section Operators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] [T2Space X] {T : MetricFrame I X 4} {F : QuaternionBundle T} {V : ℝ → Set ℍ[ℝ]}
  {G R : Gram4} {A₀ : PairPath} {r : X → ℝ × ℍ[ℝ]} {κ : Type*} [Fintype κ]
  {N : κ → SliceDatum (𝓡 3)} {ς c : κ → ℝ} {W : F.Ends N ς}

/-- **The linearised equation** over a cobordism has a linear closure. -/
theorem IsCobordism.isLinearOn_cobordismOperator (h : IsCobordism V G A₀ R F r)
    (hr : W.IsClock (fun x => (r x).1) c) {Q : Family F Unit} (hQ : Q.metric () = 1)
    {P : ℝ → Form → Form} (hP : IsPathTermOf F V R A₀ r P (Q.term ()))
    (hQt : ∀ ⦃A A' : X → FormSpace⦄, F.IsConnection A → F.IsConnection A' → ∀ ⦃x⦄,
      (∀ y, (r y).1 = (r x).1 → A y = A' y) → Q.term () A x = Q.term () A' x)
    {A : PairPath} {a : X → FormSpace} (ha : F.theory.IsField a)
    (hA : ∀ x, (r x).2 ∈ V (r x).1 → a x = readPath R r (A - A₀) x) :
    IsLinearOn ((cobordismSpaces V G).extend (cobordismOperator V G P A) 0)
      ((cobordismSpaces V G).domain (cobordismOperator V G P A) 0)
      ((cobordismSpaces V G).values 0) := by
  obtain ⟨C, hC⟩ := W.exists_isEmbedded
  obtain ⟨𝒮⟩ := h.nonempty_bordismSpaces
  obtain ⟨B, hB, e⟩ := Family.exists_operator_eq_diracOperator hC hQ hQt ha
  have h1 := h.isReadAs_operator hC hQ hP ha hA
  rw [e] at h1
  have h2 := 𝒮.isOperator h hr hB h1
  rw [h2.domain_eq, ← 𝒮.coe_values]
  exact (𝒮.realisation 0).isLinearOn (h2.realises 0)

end Operators

private local instance (ζ : SimpleFunction) : MeasurableSpace (ConeSphere ζ) := borel _

private local instance (ζ : SimpleFunction) : BorelSpace (ConeSphere ζ) := ⟨rfl⟩

private local instance {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3))
    (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} : MeasurableSpace (ConeManifold D) := borel _

private local instance {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3))
    (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} : BorelSpace (ConeManifold D) := ⟨rfl⟩

variable {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ : Form} {a₁ : AuxData Γ₁ M₁}
  {a₀ : AuxData Γ₀ M₀} {S : Set (ℝ × ℍ[ℝ])}

/-- **Solutions of index zero** over a cobordism between links with tame auxiliary data are isolated
if the linearised equation is onto. -/
theorem _root_.SingularInstanton.CobordismData.isIsolatedInstanton_of_hasIndex
    (c : CobordismData S a₁ a₀) (hs₁ : IsTame Γ₁.complement a₁.metric M₁ c.secondary₁)
    (hs₀ : IsTame Γ₀.complement a₀.metric M₀ c.secondary₀)
    (ha₁ : IsTame Γ₁.complement a₁.metric M₁ a₁.perturbation)
    (ha₀ : IsTame Γ₀.complement a₀.metric M₀ a₀.perturbation)
    {β₁ β₀ : Form} (hβ₁ : β₁ ∈ criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation)
    (hβ₀ : β₀ ∈ criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation) {A : PairPath}
    (hA : c.IsInstanton β₁ β₀ A) (hs : SurjOn
      ((cobordismSpaces c.complement c.metric).extend (cobordismOperator c.complement c.metric
        c.perturbation A) 0) ((cobordismSpaces c.complement c.metric).domain (cobordismOperator
          c.complement c.metric c.perturbation A) 0)
      ((cobordismSpaces c.complement c.metric).values 0))
    (hi : HasIndex c.complement c.metric c.perturbation A 0) :
    IsIsolatedInstanton c.complement c.metric c.perturbation c.model M₁ M₀ β₁ β₀ A := by
  obtain ⟨-, -, hG₁, -, -, hM₁, -⟩ := a₁.isAdmissible
  obtain ⟨-, -, hG₀, -, -, hM₀, -⟩ := a₀.isAdmissible
  obtain ⟨ζ₁, hζ₁, g₁, e₁⟩ := hG₁.exists_coneMetric
  obtain ⟨ζ₀, hζ₀, g₀, e₀⟩ := hG₀.exists_coneMetric
  obtain ⟨T₁, F₁, h₁⟩ := DoubleCover.exists_isSphere g₁ (e₁.symm ▸ hG₁) hM₁
  obtain ⟨T₀, F₀, h₀⟩ := DoubleCover.exists_isSphere g₀ (e₀.symm ▸ hG₀) hM₀
  have h₁' : IsSphere Γ₁.complement a₁.metric M₁ g₁.frameMatrix F₁ fun x => x.1 := e₁ ▸ h₁
  have h₀' : IsSphere Γ₀.complement a₀.metric M₀ g₀.frameMatrix F₀ fun x => x.1 := e₀ ▸ h₀
  obtain ⟨N₁, -, hN₁⟩ := h₁'.exists_sliceTerm_of_isTame (fun y => mem_regular_coneSphere hζ₁) ha₁
  obtain ⟨N₀, -, hN₀⟩ := h₀'.exists_sliceTerm_of_isTame (fun y => mem_regular_coneSphere hζ₀) ha₀
  obtain ⟨P₁, -, hP₁⟩ := h₁'.exists_sliceTerm_of_isTame (fun y => mem_regular_coneSphere hζ₁) hs₁
  obtain ⟨P₀, -, hP₀⟩ := h₀'.exists_sliceTerm_of_isTame (fun y => mem_regular_coneSphere hζ₀) hs₀
  obtain ⟨D, T, F, R, Z, hD, hF, hZ₁, hZ₀⟩ := (c.isCobordismBetween e₁ e₀).exists_cobordism hζ₁ hζ₀
    hM₁ hM₀ h₁ h₀ N₁ N₀
  obtain ⟨hk₁, hk₀⟩ := c.isReadAt hF h₁' h₀' hZ₁ hZ₀
  have : ConnectedSpace (sliceDatum N₁).Slice := inferInstanceAs (ConnectedSpace (ConeSphere _))
  have : ConnectedSpace (sliceDatum N₀).Slice := inferInstanceAs (ConnectedSpace (ConeSphere _))
  obtain ⟨Q, hQ, -, hQP, hQt, -⟩ := hF.exists_family h₁' h₀' hk₁ hk₀
    (fun t ht x hx => (c.model_ends.1 t ht.le x hx).2)
    (fun t ht x hx => (c.model_ends.2 t ht.le x hx).2) (h₁'.isTermOf hN₁) (h₀'.isTermOf hN₀)
    (h₁'.isTermOf hP₁) (h₀'.isTermOf hP₀)
  obtain ⟨a, ha, hAa, -⟩ := hA.exists_isSolution hD hF h₁' h₀' hk₁ hk₀ (h₁'.isTermOf hN₁)
    (h₀'.isTermOf hN₀) hβ₁ hβ₀
  exact ⟨hA.2, hi.bijOn (hF.isLinearOn_cobordismOperator (hF.isClock hk₁ hk₀) hQ hQP hQt ha hAa) hs
    rfl⟩

end FurtherProofs.Orbifold
