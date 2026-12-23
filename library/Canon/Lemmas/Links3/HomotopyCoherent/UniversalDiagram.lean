/-
The universal homotopy coherent diagram of a linear order.
-/
import Canon.Published3.HomotopyCoherent.CoherentFunctor

/-!
# The universal homotopy coherent diagram of a linear order

* `Published3.universalDiagram J`: the diagram of shape `J` in the simplicial thickening of `J`.
* `Published3.exists_universalDiagram_map_ne`: the triangle of `0 < 1 < 2` does not commute.
-/

universe u

namespace Published3

open CategoryTheory SimplicialCategory Simplicial

/-- The universal homotopy coherent diagram of a linear order `J`, in the simplicial thickening. -/
def universalDiagram (J : Type u) [LinearOrder J] : CoherentFunctor J (SimplicialThickening J) :=
  let θ {n : ℕ} (σ : ComposableArrows J n) : ULift.{u} (Fin (n + 1)) →o J :=
    ⟨fun i => σ.obj i.down, fun _ _ h => σ.monotone h⟩
  { obj := .mk
    map := fun σ i j => thickeningPaths.map (θ σ) i j
    map_id := fun σ i => (SimplicialThickening.functor (θ σ)).map_id (.mk i)
    map_comp := fun σ i j k =>
      (SimplicialThickening.functor (θ σ)).map_comp (.mk i) (.mk j) (.mk k)
    map_reindex := fun η σ i j => eq_of_heq (congr_arg_heq (fun E => E.map (.mk i) (.mk j))
      (SimplicialThickening.functor_comp η.uliftMap (θ σ))) }

/-- The universal triangle distinguishes the two paths from `0` to `2`. -/
theorem exists_universalDiagram_map_ne :
    ∃ p q : (thickeningPaths (⟨0⟩ : ULift.{0} (Fin 3)) ⟨2⟩) _⦋0⦌,
      ((universalDiagram (Fin 3)).map (n := 2) (𝟭 (Fin 3)) ⟨0⟩ ⟨2⟩).app _ p ≠
        ((universalDiagram (Fin 3)).map (n := 2) (𝟭 (Fin 3)) ⟨0⟩ ⟨2⟩).app _ q := by
  have h (I : Set (ULift.{0} (Fin 3))) (hI : {⟨0⟩, ⟨2⟩} ⊆ I) :
      ∃ p : SimplicialThickening.mk (⟨0⟩ : ULift (Fin 3)) ⟶ .mk ⟨2⟩, p.I = I :=
    ⟨{ I := I, left := hI (Or.inl rfl), right := hI (Or.inr rfl),
       left_le := fun _ _ => Fin.zero_le _, le_right := fun i _ => Fin.le_last i.down }, rfl⟩
  obtain ⟨p, hp⟩ := h {⟨0⟩, ⟨2⟩} subset_rfl
  obtain ⟨q, hq⟩ := h Set.univ (Set.subset_univ _)
  refine ⟨ComposableArrows.mk₀ p, ComposableArrows.mk₀ q, fun h1 => ?_⟩
  have h2 := congrArg (fun x : ComposableArrows (SimplicialThickening.mk (0 : Fin 3) ⟶ .mk 2) 0 =>
    (x.obj 0).I) h1
  obtain ⟨x, hx, h3⟩ := h2.symm.subset ⟨⟨1⟩, hq.symm.subset trivial, rfl⟩
  obtain hx | hx := hp.subset hx <;> subst hx <;> exact absurd h3 (by decide)

end Published3
