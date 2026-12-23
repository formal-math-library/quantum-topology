/-
The integrand of the Kontsevich integral of a Morse knot as a sum over the pairings on a component.
-/
import Canon.Lemmas.Kontsevich.Pairing.Words

/-!
# The sum over the pairings on a component

At a point of the connected component of a decreasing sequence `τ` of regular levels of a Morse
knot, the choices of a horizontal chord at each level are the chords of the pairings at `τ`.
Hence the number of pairings is the number of these choices, it is the same at all points of a
component, and the integrand of the Kontsevich integral at the point is a sum over the pairings.

## Main results

* `Kontsevich.Pairing.card_eq`: the number of pairings on a component.
* `Kontsevich.Pairing.card_eq_of_mem`: the number of pairings is constant on a component.
* `Kontsevich.Pairing.integrand_eq_finsum`: the integrand of the coefficient of a chord diagram
  is the sum of the weights of the pairings on the component with this diagram.
* `Kontsevich.Pairing.finsum_integrand_smul`: the integrand of the Kontsevich integral is the
  sum over the pairings `P` on the component of the weight of `P` times `D_P`.
-/

open scoped Manifold

open Set ChordDiagram

noncomputable section

namespace Kontsevich

open Invariance

namespace Pairing

variable {K : Knot3} {m : ℕ} {τ : Fin m → ℝ}

/-- The pairings on a component correspond to the choices of a horizontal chord at each level of
a point of the component. -/
theorem bijective_chord (hK : K.IsMorse) (hτ : τ ∈ integral.levels K m)
    (σ : connectedComponentIn (integral.levels K m) τ) :
    Function.Bijective fun P : Pairing K τ =>
      (⟨P.chord σ, P.isChord_chord σ⟩ :
        {Q : Fin m → (Fin 1 × ℝ) × (Fin 1 × ℝ) | ∀ j, integral.IsChord K (σ.1 j) (Q j)}) := by
  constructor
  · intro P Q h
    exact chord_injective P Q σ fun j => congrFun (congrArg Subtype.val h) j
  · rintro ⟨Q, hQ⟩
    obtain ⟨P, hP⟩ := exists_chord_eq hK hτ σ hQ
    exact ⟨P, Subtype.ext (funext hP)⟩

/-- **The number of pairings on a component** of a Morse knot is the number of choices of a
horizontal chord at each level of a point of the component. -/
theorem card_eq (hK : K.IsMorse) (hτ : τ ∈ integral.levels K m)
    (σ : connectedComponentIn (integral.levels K m) τ) :
    Nat.card (Pairing K τ) =
      {Q : Fin m → (Fin 1 × ℝ) × (Fin 1 × ℝ) | ∀ j, integral.IsChord K (σ.1 j) (Q j)}.ncard := by
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.ofBijective _ (bijective_chord hK hτ σ))

/-- **The number of pairings is constant on a component** of the decreasing sequences of regular
levels of a Morse knot. -/
theorem card_eq_of_mem (hK : K.IsMorse) (hτ : τ ∈ integral.levels K m) {σ : Fin m → ℝ}
    (hσ : σ ∈ connectedComponentIn (integral.levels K m) τ) :
    Nat.card (Pairing K σ) = Nat.card (Pairing K τ) := by
  have hσl : σ ∈ integral.levels K m := connectedComponentIn_subset _ _ hσ
  rw [card_eq hK hτ ⟨σ, hσ⟩, card_eq hK hσl ⟨σ, mem_connectedComponentIn hσl⟩]

/-- **The integrand is a sum over the pairings.**  At a point of the component of a decreasing
sequence of regular levels of a Morse knot, the integrand of the coefficient of a chord diagram
in the Kontsevich integral is the sum, over the pairings whose chord diagram is this diagram, of
the weights of their chords. -/
theorem integrand_eq_finsum (hK : K.IsMorse) (hτ : τ ∈ integral.levels K m)
    (σ : connectedComponentIn (integral.levels K m) τ) (D : OnCircles 1) :
    integral.integrand K m D σ.1 =
      ∑ᶠ (P : Pairing K τ) (_ : P.diagramAt σ = D), integral.weight K (P.chord σ) := by
  have himg : integral.pairings K D σ.1 =
      (fun P : Pairing K τ => P.chord σ) '' {P | P.diagramAt σ = D} := by
    ext Q
    constructor
    · rintro ⟨hQ, hD⟩
      obtain ⟨P, hP⟩ := exists_chord_eq hK hτ σ hQ
      refine ⟨P, ?_, funext hP⟩
      show P.diagramAt σ = D
      rw [diagramAt, ← hD]
      congr 1
      funext j b
      rw [hP j]
    · rintro ⟨P, hP, rfl⟩
      exact ⟨P.isChord_chord σ, hP⟩
  have hinj : Set.InjOn (fun P : Pairing K τ => P.chord σ) {P | P.diagramAt σ = D} :=
    fun P _ Q _ h => chord_injective P Q σ fun j => congrFun h j
  rw [integral.integrand, himg, finsum_mem_image hinj]
  rfl

/-- **The integrand of the Kontsevich integral on a component.**  At a point of the component
of a decreasing sequence of `m` regular levels of a Morse knot, the sum over the chord diagrams
`D` of the integrand of the coefficient of `D` times the class of `D` is the sum, over the
pairings `P`, of the weight of the chords of `P` times the class `D_P`. -/
theorem finsum_integrand_smul (hK : K.IsMorse) (hτ : τ ∈ integral.levels K m)
    (σ : connectedComponentIn (integral.levels K m) τ) :
    ∑ᶠ D : OnCircles 1, integral.integrand K m D σ.1 • ReducedSpace.of ℂ D =
      ∑ᶠ P : Pairing K τ, integral.weight K (P.chord σ) • P.diagram := by
  classical
  have : Finite (Pairing K τ) := Pairing.finite K τ
  have : Fintype (Pairing K τ) := Fintype.ofFinite _
  have h1 : ∀ D : OnCircles 1, integral.integrand K m D σ.1 • ReducedSpace.of ℂ D =
      ∑ P : Pairing K τ, if P.diagramAt σ = D then
        integral.weight K (P.chord σ) • ReducedSpace.of ℂ (P.diagramAt σ) else 0 := by
    intro D
    rw [integrand_eq_finsum hK hτ σ D, finsum_eq_sum_of_fintype, Finset.sum_smul]
    refine Finset.sum_congr rfl fun P _ => ?_
    by_cases h : P.diagramAt σ = D
    · rw [finsum_eq_if, if_pos h, if_pos h, h]
    · rw [finsum_eq_if, if_neg h, if_neg h, zero_smul]
  rw [finsum_congr h1, finsum_sum_comm, finsum_eq_sum_of_fintype]
  · refine Finset.sum_congr rfl fun P _ => ?_
    rw [finsum_eq_single _ (P.diagramAt σ), if_pos rfl, P.diagram_eq σ]
    intro D hD
    rw [if_neg (Ne.symm hD)]
  · intro P _
    refine (Set.finite_singleton (P.diagramAt σ)).subset fun D hD => ?_
    by_contra hne
    exact hD (if_neg fun h => hne h.symm)

end Pairing

end Kontsevich

end
