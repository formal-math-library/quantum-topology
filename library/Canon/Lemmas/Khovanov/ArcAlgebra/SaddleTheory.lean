/-
The map of a saddle between resolutions is the value of Khovanov's topological field theory.
-/
import Canon.Khovanov.ArcAlgebra.Contraction
import Canon.Lemmas.Khovanov.ArcAlgebra.SurfaceTheory

/-!
# Saddles between resolutions and Khovanov's field theory

The saddle at a crossing is a cobordism between the circles of the closures of two resolutions.  Its
components are spheres with holes, and circles with a common point bound the same one: cylinders
away from the crossing, and a pair of trousers at it.

* `KhovanovArc.saddleMap_eq_khovanovTQFT`: **the map of the saddle is its value under Khovanov's
  field theory**, on each pair of matchings that close the resolutions.
-/

open TangleB BarNatan

namespace KhovanovArc

variable {m n : ℕ}

/-- A labelling is determined by the circles that carry `X`. -/
theorem decide_mem_marked {C : Type} [Fintype C] [DecidableEq C] (ℓ : C → Bool) :
    (fun x => decide (x ∈ marked ℓ)) = ℓ := by
  funext x
  simp [marked]

/-- The components of the surface between two closures have genus zero when at most one saddle
lies on each, since each component meets both closures. -/
theorem genusOfSaddles_piece_eq_zero (D : PD (2 * n) (2 * m)) (f g : D.Dart → D.Dart)
    {σ : Piece D f g → ℕ} (hσ : ∀ P, σ P ≤ 1) :
    genusOfSaddles (pieceOfFirst D f g) (pieceOfSecond D f g) σ = 0 := by
  funext P
  induction P using Quotient.inductionOn with
  | h x =>
    have h₁ : 0 < (Finset.univ.filter fun C => pieceOfFirst D f g C = ⟦x⟧).card :=
      Finset.card_pos.2 ⟨⟦x⟧, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
    have h₂ : 0 < (Finset.univ.filter fun C => pieceOfSecond D f g C = ⟦x⟧).card :=
      Finset.card_pos.2 ⟨⟦x⟧, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
    have := hσ ⟦x⟧
    exact Nat.div_eq_of_lt (by omega)

/-- **The map of a saddle is its value under Khovanov's topological field theory**: on the summand
of the matchings `a` and `c` it is the value of the cobordism between the circles of the two
closures whose components are spheres with holes, circles with a common point on the same one. -/
theorem saddleMap_eq_khovanovTQFT (D : PD (2 * n) (2 * m)) (s t : D.State) (k : D.Crossing)
    (a : Matching n) (c : Matching m) (v : Generator D s → ℤ) (ℓ' : Circle D t a c → Bool) :
    saddleMap D s t k v ⟨(a, c), ℓ'⟩ =
      (khovanovTQFT.map (Cob3l.homMk (surface
        (pieceOfFirst D (closing D s a c) (closing D t a c))
        (pieceOfSecond D (closing D s a c) (closing D t a c)) 0))).hom.hom
          (fun M : Finset (Circle D s a c) => v ⟨(a, c), fun C => decide (C ∈ M)⟩)
          (marked ℓ') := by
  refine Eq.trans ?_ (surfaceMap_eq_khovanovTQFT _ _ _ _ _)
  rw [saddleMap, surfaceMap, Matrix.vecMulLinear_apply, Matrix.vecMulLinear_apply]
  refine (Finset.sum_of_injOn (fun ℓ : Circle D s a c → Bool => (⟨(a, c), ℓ⟩ : Generator D s))
    (fun _ _ _ _ h => eq_of_heq (Sigma.mk.inj h).2) (fun _ _ => Finset.mem_univ _)
    (fun w _ hw => mul_eq_zero_of_right _ ?_) fun ℓ _ => congrArg₂ (· * ·) ?_ ?_).symm
  · obtain ⟨⟨a', c'⟩, ℓ⟩ := w
    refine dif_neg fun h => hw ?_
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨ℓ, Finset.mem_coe.2 (Finset.mem_univ _), rfl⟩
  · exact congrArg (fun ℓ : Circle D s a c → Bool => v ⟨(a, c), ℓ⟩) (decide_mem_marked ℓ)
  · refine Eq.trans ?_ (dif_pos ⟨rfl, rfl⟩).symm
    refine congrArg (surfaceCoeff _ _ · ℓ ℓ') (genusOfSaddles_piece_eq_zero D _ _ fun P => ?_).symm
    split_ifs <;> simp

end KhovanovArc
