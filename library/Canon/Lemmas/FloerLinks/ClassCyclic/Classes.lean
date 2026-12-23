/-
What cyclic lattices on classes give, and connectedness of the classes.
-/
import Canon.Lemmas.FloerLinks.ClassCyclic.Basic

/-!
# Consequences

A diagonal that carries the lattice of a web whose lattice is cyclic on classes has its values in
the algebra of each class.  The classes connect the colourings when one can go from any colouring
to any other by steps inside classes.

## Main definitions

* `FloerLinks.ClassCyclic.HasConnectedClasses`.

## Main results

* `FloerLinks.ClassCyclic.IsClassCyclicOver.mem_classAlgebra`: diagonals that carry the lattice.
* `FloerLinks.ClassCyclic.HasConnectedClasses.eq`: functions that classes keep are constant.
-/

open GlFoam GlFoam.FoamBetween LinkPoly.FoamEvaluation MvPolynomial

noncomputable section

namespace FloerLinks.ClassCyclic

variable {N : ℕ} {Γ : PlaneWeb}

/-- Any two colourings are joined by colourings, each of one class with the next for some two
pigments. -/
def HasConnectedClasses (N : ℕ) (Γ : PlaneWeb) : Prop :=
  ∀ γ γ', Γ.IsColouring (N := N) γ → Γ.IsColouring (N := N) γ' → Relation.ReflTransGen
    (fun δ δ' => Γ.IsColouring δ' ∧ ∃ a b : Fin N, a ≠ b ∧ SameClass a b δ δ') γ γ'

/-- A function that takes one value on each class is constant on the colourings. -/
theorem HasConnectedClasses.eq (h : HasConnectedClasses N Γ) {α : Type*}
    {f : (Fin Γ.numEdges → Finset (Fin N)) → α}
    (hf : ∀ a b : Fin N, a ≠ b → ∀ γ γ', Γ.IsColouring γ → Γ.IsColouring γ' →
      SameClass a b γ γ' → f γ = f γ')
    {γ γ' : Fin Γ.numEdges → Finset (Fin N)} (hγ : Γ.IsColouring γ) (hγ' : Γ.IsColouring γ') :
    f γ = f γ' := by
  suffices hh : ∀ δ, Relation.ReflTransGen
      (fun δ δ' => Γ.IsColouring δ' ∧ ∃ a b : Fin N, a ≠ b ∧ SameClass a b δ δ') γ δ →
      Γ.IsColouring δ ∧ f γ = f δ from (hh γ' (h γ γ' hγ hγ')).2
  intro δ hδ
  induction hδ with
  | refl => exact ⟨hγ, rfl⟩
  | tail _ hs ih =>
    obtain ⟨hc, a, b, hab, hs⟩ := hs
    exact ⟨hc, ih.2.trans (hf a b hab _ _ ih.1 hc hs)⟩

/-- **A diagonal that carries the lattice lies in the algebra of every class.** -/
theorem IsClassCyclicOver.mem_classAlgebra {𝓡 : Fin N → Fin N → FunctionRing N}
    (h : IsClassCyclicOver 𝓡 Γ) {a b : Fin N} (hab : a ≠ b)
    {γ₀ : Fin Γ.numEdges → Finset (Fin N)} (hγ₀ : Γ.IsColouring γ₀) {g : ColourFunction N Γ}
    (hg : CarriesSpan (𝓡 a b) (Matrix.diagonal g)) :
    (fun γ : classOf a b γ₀ => g γ.1) ∈ classAlgebra (𝓡 a b) a b (classOf a b γ₀) := by
  obtain ⟨ω, hω, hω₀, hωv⟩ := h a b hab γ₀ hγ₀
  convert hωv _ (hg.vecMul_mem hω) using 1
  funext γ
  rw [Matrix.vecMul_diagonal, mul_div_assoc]
  have := hω₀ γ.1 γ.2
  field_simp

end FloerLinks.ClassCyclic
