/-
The pairings of a Morse knot do not depend on the point that names the component.
-/
import Canon.Lemmas.Kontsevich.Pairing.Words

/-!
# The base point of a pairing

A pairing of a Morse knot lives on a connected component of the decreasing sequences of regular
levels, and `Kontsevich.Pairing K τ` names the component by one of its points `τ`. This file
shows that the choice of the point is harmless: the pairings at two points of one component
correspond, with the same pairs at every point of the component and the same class `D_P`.

## Main definitions

* `Kontsevich.Pairing.ofMem`: the pairing at another point of the component with the same
  branches.
* `Kontsevich.Pairing.equivOfMem`: the correspondence between the pairings at two points of one
  component.

## Main results

* `Kontsevich.Pairing.pair_ofMem`, `Kontsevich.Pairing.diagram_ofMem`: the correspondence keeps
  the pairs and the class `D_P`.
-/

open scoped Manifold

open Set ChordDiagram

noncomputable section

namespace Kontsevich

namespace Pairing

variable {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} {m : ℕ}
  {τ σ : Fin m → ℝ}

/-- A height of the component of a point of the component of `τ` is a height of the component of
`τ`. -/
theorem mem_eval_image_of_mem (hσ : σ ∈ connectedComponentIn (integral.levels K m) τ) {j : Fin m}
    {t : ℝ} (ht : t ∈ Function.eval j '' connectedComponentIn (integral.levels K m) σ) :
    t ∈ Function.eval j '' connectedComponentIn (integral.levels K m) τ := by
  rwa [connectedComponentIn_eq hσ]

/-- The pairing at another point `σ` of the component of `τ` that has the same branches as the
pairing `P` at `τ`. -/
def ofMem (P : Pairing K τ) (hσ : σ ∈ connectedComponentIn (integral.levels K m) τ) :
    Pairing K σ where
  isMorse := P.isMorse
  mem_levels := connectedComponentIn_subset _ _ hσ
  branches j := (P.branches j).map fun z t => z ⟨t.1, mem_eval_image_of_mem hσ t.2⟩
  continuous_of_mem j z hz := by
    obtain ⟨f, hf, rfl⟩ := Sym2.mem_map.1 hz
    exact (P.continuous_of_mem j f hf).comp (continuous_subtype_val.subtype_mk _)
  isPoint_of_mem j z hz t := by
    obtain ⟨f, hf, rfl⟩ := Sym2.mem_map.1 hz
    exact P.isPoint_of_mem j f hf ⟨t.1, mem_eval_image_of_mem hσ t.2⟩
  not_isDiag j t := by
    rw [Sym2.map_map]
    exact P.not_isDiag j ⟨t.1, mem_eval_image_of_mem hσ t.2⟩

/-- The pairs of the pairing at another point of the component are the pairs of the pairing. -/
theorem pair_ofMem (P : Pairing K τ) (hσ : σ ∈ connectedComponentIn (integral.levels K m) τ)
    {ρ : Fin m → ℝ} (h : ρ ∈ connectedComponentIn (integral.levels K m) τ)
    (h' : ρ ∈ connectedComponentIn (integral.levels K m) σ) (j : Fin m) :
    (P.ofMem hσ).pair ⟨ρ, h'⟩ j = P.pair ⟨ρ, h⟩ j := by
  unfold pair ofMem
  rw [Sym2.map_map]
  rfl

/-- The class `D_P` of the pairing at another point of the component is the class of the
pairing. -/
theorem diagram_ofMem (P : Pairing K τ) (hσ : σ ∈ connectedComponentIn (integral.levels K m) τ) :
    (P.ofMem hσ).diagram = P.diagram := by
  have hσ' : σ ∈ connectedComponentIn (integral.levels K m) σ :=
    mem_connectedComponentIn (connectedComponentIn_subset _ _ hσ)
  rw [P.diagram_eq ⟨σ, hσ⟩, (P.ofMem hσ).diagram_eq ⟨σ, hσ'⟩]
  unfold diagramAt chord
  simp only [pair_ofMem P hσ hσ hσ']

/-- Going to another point of the component and back gives the pairing again. -/
theorem ofMem_ofMem (P : Pairing K τ) (hσ : σ ∈ connectedComponentIn (integral.levels K m) τ)
    (hτ : τ ∈ connectedComponentIn (integral.levels K m) σ) : (P.ofMem hσ).ofMem hτ = P := by
  refine Pairing.ext (funext fun j => ?_)
  change ((P.branches j).map _).map _ = P.branches j
  rw [Sym2.map_map]
  exact congrFun Sym2.map_id' (P.branches j)

/-- The pairings at two points of one component correspond: a pairing goes to the pairing with
the same branches. -/
def equivOfMem (hσ : σ ∈ connectedComponentIn (integral.levels K m) τ) :
    Pairing K τ ≃ Pairing K σ where
  toFun P := P.ofMem hσ
  invFun Q := Q.ofMem (connectedComponentIn_eq hσ ▸ mem_connectedComponentIn
    (connectedComponentIn_nonempty_iff.1 ⟨σ, hσ⟩))
  left_inv P := ofMem_ofMem P hσ _
  right_inv Q := ofMem_ofMem Q _ hσ

end Pairing

end Kontsevich

end
