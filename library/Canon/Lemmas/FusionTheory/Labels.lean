/-
Fusion theories without multiplicities, from their F-symbols in the labels.
-/
import Canon.Anyon.Invariants
import Canon.Lemmas.Anyon.Antiparticle
import Canon.Lemmas.FusionTheory.Examples

/-!
# Fusion theories of F-symbols in the labels

Unitary F-symbols in the labels that satisfy the pentagon equation, the triangle equations and the
duality axiom give a fusion theory in which every space of splittings has at most one basis
vector, with the quantum dimensions `Anyon.quantumDim` of the symbols.
-/

namespace FusionTheory

variable {M : Type*} [Fintype M] [DecidableEq M]

/-- A sum over the at most one basis vector of a space of splittings without multiplicity. -/
theorem sum_plift {P : Prop} [Decidable P] {A : Type*} [AddCommMonoid A] (f : PLift P → A) (z : A)
    (hf : ∀ x, f x = z) : ∑ x : PLift P, f x = if P then z else 0 := by
  by_cases hP : P
  · have : Unique (PLift P) := ⟨⟨⟨hP⟩⟩, fun _ => Subsingleton.elim _ _⟩
    rw [Fintype.sum_unique, hf, if_pos hP]
  · have : IsEmpty (PLift P) := ⟨fun x => hP x.down⟩
    rw [Fintype.sum_empty, if_neg hP]

variable {N : M → M → M → Prop} [∀ a b c, Decidable (N a b c)]
  {F : M → M → M → M → M → M → ℂ} {one : M} {dual : M → M}

/-- The fusion theory of unitary F-symbols in the labels that satisfy the pentagon equation, the
triangle equations and the duality axiom. -/
def ofLabels (hP : Anyon.Pentagon N F) (hU : Anyon.Unitary N F) (hT : Anyon.Triangle N F one)
    (hD : Anyon.Duality N F one dual) : FusionTheory M :=
  ofMultiplicityFree N F one dual (fun a => (hD.2 a).2.2.1) (fun a => (hD.2 a).2.2.2.1)
    (fun a => (hD.2 a).1) (fun a => (hD.2 a).2.1)
    (fun _ _ h => (Anyon.eq_of_fusion_vacuum_right hU hD h).symm)
    (fun _ b h => (hD.1 _ b h).symm)
    (fun a b c u e e' h1 h2 h3 h4 => by
      by_cases he : e = e'
      · subst he
        rw [if_pos rfl]
        exact hU.1 a b c u e h1 h2
      · rw [if_neg he]
        exact hU.2.1 a b c u e e' he h1 h2 h3 h4)
    (fun a b c u f f' h1 h2 h3 h4 => by
      by_cases hf : f = f'
      · subst hf
        rw [if_pos rfl]
        exact hU.2.2.1 a b c u f h1 h2
      · rw [if_neg hf]
        exact hU.2.2.2 a b c u f f' hf h1 h2 h3 h4)
    (fun x w u h => (hT x w u h).1) hP (fun a => (hD.2 a).2.2.2.2)

/-- The quantum dimensions of the fusion theory of F-symbols in the labels are those of the
F-symbols. -/
theorem qdim_ofLabels (hP : Anyon.Pentagon N F) (hU : Anyon.Unitary N F)
    (hT : Anyon.Triangle N F one) (hD : Anyon.Duality N F one dual) (a : M) :
    (ofLabels hP hU hT hD).qdim a = Anyon.quantumDim N F one dual a := by
  rw [Anyon.quantumDim_eq hP hU hD]
  rfl

end FusionTheory
