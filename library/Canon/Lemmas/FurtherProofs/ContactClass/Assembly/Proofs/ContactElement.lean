/-
The contact class in the direct limit from the comparison of contact diagrams.
-/
import Canon.Lemmas.FloerTheory.ContactClass.Proofs.GeneratorClass
import Canon.Lemmas.FloerTheory.ContactIsotopy.Supporting
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.Nonempty
import Canon.Lemmas.FloerAnalysis.Diagram.AnalyticAdmissible
import Canon.Lemmas.FurtherProofs.ContactClass.PageAdmissible
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.DiagramAtPoint
import Canon.Lemmas.FurtherProofs.ContactClass.SpinClass.Proofs.PositiveClass
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.CarriedClasses
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FloerAnalysis.SpinClass.GeneratorClasses
import Canon.StatementNotions.ContactElement

/-!
# One contact class in the direct limit

Suppose that moves carry the classes on the distinguished generator of each contact diagram of a
contact structure to the classes on that of every other one.  Then the structure has exactly one
contact class in the direct limit of the Floer groups, and it lies in the summand of the canonical
`Spin^c` structure.

## Main definitions

* `FurtherProofs.ContactClass.HasCarriedDiagrams o w α`: the condition on the diagrams.

## Main results

* `FurtherProofs.ContactClass.exists_isContactElement`: the class exists and is unique.
* `FurtherProofs.ContactClass.isContactElement_iff`: isotopic structures have the same classes.
* `FurtherProofs.ContactClass.isContactSpinClass_or_eq_zero`: over the integers, too, the class
  lies in the summand.
-/

open FloerAnalysis HeegaardFloer Manifold3 StatementNotions Set
open scoped Manifold ContDiff DirectSum Polynomial

noncomputable section

namespace FurtherProofs.ContactClass

/-- Moves carry the classes on the distinguished generator of every contact diagram of `α` with
basepoint `w` to those on the distinguished generator of every other one. -/
def HasCarriedDiagrams {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ConnectedSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (o : Manifold.Orientation (𝓡 3) Y) (w : Y)
    (α : (x : Y) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) : Prop :=
  ∀ s (n n' : FloerVertex (reversedBased o w) Flavour.hat s) (x : n.diagram.Generator)
    (x' : n'.diagram.Generator), IsContactDiagram o α n.diagram x →
      IsContactDiagram o α n'.diagram x' → CarriesClasses n {x} n' {x'}

/-- Generators whose classes are carried to each other have one class in the direct limit. -/
theorem CarriesClasses.floerLimit_of_eq {X : BasedThreeManifold} {s : X.SpinClass}
    {n n' : FloerVertex X Flavour.hat s} {x : n.diagram.spinGenerators s}
    {x' : n'.diagram.spinGenerators s} (h₁ : CarriesClasses n {x.1} n' {x'.1})
    (h₂ : CarriesClasses n' {x'.1} n {x.1}) {h : n.floerGroup} {h' : n'.floerGroup}
    (hh : IsVertexClassOf n x h) (hh' : IsVertexClassOf n' x' h') :
    FloerLimit.of n h = FloerLimit.of n' h' := by
  have hs : ∀ {m : FloerVertex X Flavour.hat s} (y : m.diagram.spinGenerators s),
      {z : m.diagram.spinGenerators s | z.1 ∈ ({y.1} : Set m.diagram.Generator)} ⊆ {y} :=
    fun y z hz => Subtype.ext hz
  obtain ⟨m, hm, hT⟩ := h₁
  rcases (hT h (isClassOn_of_isGeneratorClass hh rfl)).eq_zero_or (hs x') with h0 | h0
  · obtain rfl : h = 0 := m.map_eq_zero_iff.1 h0
    obtain ⟨m', -, hT'⟩ := h₂
    rcases (hT' h' (isClassOn_of_isGeneratorClass hh' rfl)).eq_zero_or (hs x) with h0' | h0'
    · rw [m'.map_eq_zero_iff.1 h0', map_zero, map_zero]
    · rw [m'.map_eq_zero_iff.1 (eq_of_isGeneratorClass h0' hh), map_zero, map_zero]
  · rw [← eq_of_isGeneratorClass h0 hh', hm.floerLimit_of_apply]

section Diagrams

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {w : Y}
  {α : (x : Y) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- A contact diagram with the right basepoint is the diagram of a vertex of every structure. -/
theorem exists_vertex_eq {D : AnalyticDiagram (-o)} {x : D.Generator}
    (hx : IsContactDiagram o α D x) (hw : D.inclusion D.basepoint = w)
    (s : (reversedBased o w).SpinClass) :
    ∃ n : FloerVertex (reversedBased o w) Flavour.hat s, n.diagram = D := by
  obtain ⟨J, hJ⟩ := FloerTheory.GenericPaths.nonempty_genericPaths (D := D)
  exact ⟨⟨D, J, hw, ⟨fun h => absurd h (by simp [Flavour.hat]), fun _ =>
    AnalyticAdmissible.isWeaklyAdmissible_of_isAdmissible (isAdmissible_of_isContactDiagram hx) s⟩,
    hJ⟩, rfl⟩

/-- If some distinguished generator is not one of the structure `s`, the class of every other one
vanishes there. -/
theorem HasCarriedDiagrams.eq_zero (h : HasCarriedDiagrams o w α)
    {s : (reversedBased o w).SpinClass} {n : FloerVertex (reversedBased o w) Flavour.hat s}
    {x : n.diagram.Generator} (hx : IsContactDiagram o α n.diagram x) {D : AnalyticDiagram (-o)}
    {x' : D.Generator} (hx' : IsContactDiagram o α D x') (hw : D.inclusion D.basepoint = w)
    (hs : x' ∉ D.spinGenerators s) {e : n.floerGroup} (he : IsVertexClassOn n {x} e) : e = 0 := by
  obtain ⟨n', rfl⟩ := exists_vertex_eq hx' hw s
  obtain ⟨m, -, hT⟩ := h s n n' x x' hx hx'
  exact m.map_eq_zero_iff.1 ((hT e he).eq_zero (disjoint_singleton_left.2 hs))

/-- **The class over the integers** lies in the summand of the canonical structure. -/
theorem isContactSpinClass_or_eq_zero
    {or : ∀ s (n : FloerVertex (reversedBased o w) Flavour.hat s), n.diagram.Orientations}
    {Ψ : ∀ s (n n' : FloerVertex (reversedBased o w) Flavour.hat s),
      n.diagram.integralHomology (or s n) n.path Flavour.hat (n.diagram.spinGenerators s) ≃ₗ[ℤ[X]]
        n'.diagram.integralHomology (or s n') n'.path Flavour.hat (n'.diagram.spinGenerators s)}
    {c : ∀ s (n : FloerVertex (reversedBased o w) Flavour.hat s),
      n.diagram.integralHomology (or s n) n.path Flavour.hat (n.diagram.spinGenerators s)}
    (hc : IsIntegralContactClass o w α or Ψ c) (s : (reversedBased o w).SpinClass)
    (n : FloerVertex (reversedBased o w) Flavour.hat s) :
    IsContactSpinClass o α s ∨ c s n = 0 := by
  by_contra! h
  obtain ⟨-, hΨ, hcl, hne⟩ := hc
  obtain ⟨-, -, ⟨-, -, -, ⟨-, -, -, ⟨-, -, A, -, hA, hA0, -⟩, -⟩, -⟩, -⟩ := hne s n h.2
  have hα : IsContactForm o α := hA0 ▸ hA 0
  obtain ⟨D, x₀, hw, -, hx₀, hs₀⟩ := exists_isContactDiagram_basepoint hα w
  obtain ⟨v, hv, hαv⟩ := exists_field_pos hα
  have h₀ : IsContactSpinClass o α (Manifold.VectorFieldClass.mk v hv) := ⟨hα, v, hv, hαv, rfl⟩
  obtain ⟨n₀, rfl⟩ := exists_vertex_eq hx₀ hw s
  have h1 : c s n₀ = 0 := (hcl s n₀ x₀ hx₀).2 fun h1 => h.1 <| by
    have := (SpinClass.existsUnique_mem_spinGenerators' n₀.diagram x₀).unique h1 (hs₀ _ h₀)
    exact this ▸ h₀
  have h2 : Ψ s n₀ n (c s n₀) = c s n ∨ Ψ s n₀ n (c s n₀) = -c s n := hΨ s n₀ n
  rw [h1, map_zero] at h2
  exact h.2 (h2.elim Eq.symm fun h3 => neg_eq_zero.1 h3.symm)

end Diagrams

variable {X : BasedThreeManifold} {α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- **The contact class in the direct limit.**  A contact structure whose contact diagrams are
compared by moves has exactly one contact class, in the summand of the canonical structure. -/
theorem exists_isContactElement (hα : IsContactForm X.orientation α)
    (h : HasCarriedDiagrams X.orientation X.basepoint α) :
    ∃ c : ⨁ s, FloerLimit (reversedBased X.orientation X.basepoint) Flavour.hat s,
      (∀ c' : ⨁ s, FloerLimit (reversedBased X.orientation X.basepoint) Flavour.hat s,
        IsContactElement X α c' ↔ c' = c) ∧
        ∀ s, IsContactSpinClass X.orientation α s ∨ c s = 0 := by
  classical
  obtain ⟨D, x₀, hw, -, hx₀, hs⟩ := exists_isContactDiagram_basepoint hα X.basepoint
  obtain ⟨v, hv, hαv⟩ := exists_field_pos hα
  let s₀ := Manifold.VectorFieldClass.mk v hv
  have h₀ : IsContactSpinClass X.orientation α s₀ := ⟨hα, v, hv, hαv, rfl⟩
  obtain ⟨n₀, rfl⟩ := exists_vertex_eq hx₀ hw s₀
  have hs₀ := hs s₀ h₀
  obtain ⟨h₁, hh₁, -⟩ := FloerTheory.ContactClass.existsUnique_isGeneratorClass n₀ x₀ hx₀
    (isAdmissible_of_isContactDiagram hx₀) hs₀
  refine ⟨DirectSum.of _ s₀ (FloerLimit.of n₀ h₁), fun c' => ⟨?_, ?_⟩, fun s => ?_⟩
  · rintro ⟨s, n, x, e, hx, he, rfl⟩
    by_cases hss : s = s₀
    · subst hss
      exact congrArg _ ((h _ _ _ _ _ hx hx₀).floerLimit_of_eq (x' := ⟨x₀, hs₀⟩)
        (h _ _ _ _ _ hx₀ hx) he hh₁)
    · have h1 : ∀ (s : (reversedBased X.orientation X.basepoint).SpinClass)
          (n : FloerVertex (reversedBased X.orientation X.basepoint) Flavour.hat s),
          DirectSum.of (FloerLimit (reversedBased X.orientation X.basepoint) Flavour.hat) s
            (FloerLimit.of n 0) = 0 := fun s n => by rw [map_zero, map_zero]
      obtain rfl : e = 0 := h.eq_zero hx hx₀ hw (fun h2 => hss
        ((SpinClass.existsUnique_mem_spinGenerators' n₀.diagram x₀).unique h2 hs₀))
        (isClassOn_of_isGeneratorClass he rfl)
      obtain rfl : h₁ = 0 := h.eq_zero hx₀ hx n.inclusion_basepoint (fun h2 => hss
        ((SpinClass.existsUnique_mem_spinGenerators' n.diagram x.1).unique x.2 h2))
        (isClassOn_of_isGeneratorClass hh₁ rfl)
      exact (h1 s n).trans (h1 s₀ n₀).symm
  · rintro rfl
    exact ⟨s₀, n₀, ⟨x₀, hs₀⟩, h₁, hx₀, hh₁, by congr⟩
  · by_cases hss : s = s₀
    · exact Or.inl (hss ▸ h₀)
    · exact Or.inr (DirectSum.of_eq_of_ne _ _ _ hss)

/-- Isotopic structures have the same contact classes. -/
theorem isContactElement_iff {α' : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (h : IsContactIsotopic X.orientation α α')
    (c : ⨁ s, FloerLimit (reversedBased X.orientation X.basepoint) Flavour.hat s) :
    IsContactElement X α c ↔ IsContactElement X α' c := by
  simp only [IsContactElement, IsContactElement.model,
    FloerTheory.ContactIsotopy.isContactDiagram_iff h]

end FurtherProofs.ContactClass
