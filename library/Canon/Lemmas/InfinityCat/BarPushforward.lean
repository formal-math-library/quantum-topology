/-
Active pushforwards of the two-sided bar construction.
-/
import Canon.Lemmas.InfinityCat.CoCartesianTransport
import Canon.Lemmas.InfinityCat.TruthValuesBar

/-!
# Active pushforwards of the two-sided bar construction

For a coCartesian fibration `p : C ⟶ N(Δᵒᵖ)`, the two-sided bar construction of a map `B` from
the nerve of the opposite of the cellular objects over `[2]` that lies over the projection to
`N(Δᵒᵖ)` has an active pushforward to the fibre over `[1]`: the bar construction lies over the
simplicial object `[a] ↦ [a + 2]` of the base, the active morphisms `[1] ⟶ [a + 2]` form a
homotopy from it to the constant simplicial object at `[1]`, and a coCartesian fibration lifts
this homotopy to one with coCartesian components.

## Main results

* `InfinityCat.IsCoCartesianFibration.exists_isActivePushforward_bar`: the active pushforward
  of the two-sided bar construction.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {C : SSet.{u}} {p : C ⟶ NDelta.{u} 1}

/-- For a coCartesian fibration `p : C ⟶ N(Δᵒᵖ)` and a map `B` from the nerve of the opposite
of the cellular objects over `[2]` that lies over the projection to `N(Δᵒᵖ)`, the two-sided
bar construction of `B` has an active pushforward: a map `G` from the cylinder on `N(Δᵒᵖ)`
that starts at the bar construction, has `p`-coCartesian edges over active edges, and ends at
a simplicial object `d` of the fibre over `[1]`. -/
theorem IsCoCartesianFibration.exists_isActivePushforward_bar (hp : IsCoCartesianFibration p)
    (B : NDelta.cellOver.{u} DeltaN.two ⟶ C) (hB : B ≫ p = NDelta.cellOverProj DeltaN.two) :
    ∃ (d : NDelta.{u} 1 ⟶ (deltaUnderlying 1 p : SSet.{u})) (G : NDelta.{u} 1 ⊗ Δ[1] ⟶ C),
      IsActivePushforward p G ∧ ι₀ ≫ G = NDelta.bar ≫ B ∧
        ι₁ ≫ G = d ≫ (deltaUnderlying 1 p).ι := by
  have hH : ι₀ ≫ nerveHomotopy PropFam.barEnds.{u} = (NDelta.bar ≫ B) ≫ p :=
    (ι₀_nerveHomotopy PropFam.barEnds.{u}).trans
      ((congrArg (NDelta.bar ≫ ·) hB).symm.trans (Category.assoc _ _ _).symm)
  obtain ⟨G, hG₁, hG₂, hG₃⟩ := hp.exists_coCartesian_homotopy (NDelta.bar ≫ B)
    (nerveHomotopy PropFam.barEnds.{u}) hH
  have h₁ : (ι₁ ≫ G) ≫ p = const (NDelta.corolla 1) :=
    (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) hG₁).trans
      ((ι₁_nerveHomotopy PropFam.barEnds.{u}).trans
        (nerveMap_const (J := (DeltaN.{u} 1)ᵒᵖ) (op (DeltaN.corolla 1)))))
  refine ⟨Subcomplex.lift (ι₁ ≫ G) (range_le_fibre p _ _ h₁), G, fun k => ⟨hG₃ k, ?_⟩, hG₂, rfl⟩
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective k
  have hk : SSet.yonedaEquiv (lift (const (nerveEquiv.symm X)) (𝟙 Δ[1]) ≫ G ≫ p) =
      ComposableArrows.mk₁ (PropFam.barEnds.{u}.app X) := by
    rw [hG₁]
    exact component_nerveHomotopy PropFam.barEnds.{u} X
  exact (congrArg NDelta.IsActiveEdge
    ((component_comp G p (nerveEquiv.symm X)).symm.trans hk)).mpr fun _ => ⟨rfl, rfl⟩

end InfinityCat
