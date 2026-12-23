import Canon.Lemmas.InfinityCat.FreeLinear.LeftTensoredEdges
import Canon.Lemmas.InfinityCat.RelativeColimitOverBase

/-!
# Colimits relative to the monoidal infinity-category of a tensored one

For `r : M ⟶ A` left tensored over `p : A ⟶ N(Δᵒᵖ)`, a cone is a colimit relative to `r` as soon
as the underlying cones of all its transports, at the marked last entries, are colimit cocones
(Lurie, *Higher algebra*, Corollary 4.2.3.5, and *Higher topos theory*, Proposition 4.3.1.10).

## Main definitions and results

* `InfinityCat.relativeCones.IsUnderlyingColimit`.
* `InfinityCat.IsLeftTensored.isInitialOver_toDiagrams`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {A M L : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}

/-- The cone of a vertex becomes a colimit cocone when it is moved to the marked last entry. -/
def relativeCones.IsUnderlyingColimit (p : A ⟶ NDelta.{u} 1)
    (z : (relativeCones r L) _⦋0⦌) : Prop :=
  ∀ (m : ℕ) (F : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋m⦌) : SSet.{u}) ⟶ tensoredUnderlying p r),
    IsAssociatedFunctor (r ≫ p) (NDelta.lastVertexEdge m) F →
      ∀ (h : L ⊗ Δ[1] ⟶ (fibre (r ≫ p) (NDelta.pt fun _ => ⦋m⦌) : SSet.{u}))
        (x : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋m⦌) : SSet.{u}) _⦋0⦌),
        h ≫ (fibre (r ≫ p) _).ι = relativeCones.coneAt z → x.1 = relativeCones.apexAt z →
          IsColimitCocone (h ≫ F) (F.app _ x)

namespace IsLeftTensored

variable (hr : IsLeftTensored p r)

include hr

/-- **A cone is a colimit relative to `r`** when the underlying cones of all its transports are
colimit cocones. -/
theorem isInitialOver_toDiagrams (z : (relativeCones r L) _⦋0⦌)
    (hz : ∀ (z' : (relativeCones r L) _⦋0⦌) (e : Edge z z'),
      relativeCones.IsTransportEdge p e.edge → relativeCones.IsUnderlyingColimit p z') :
    IsInitialOver (relativeCones.toDiagrams r L) z := by
  have := hr.innerFibration
  have := hr.quasicategory_base
  have := hr.isCoCartesianFibration.1
  refine relativeCones.isInitialOver_toDiagrams_of_components hr.isIsofibration
    hr.isDeltaMonoidal.isCoCartesianFibration hr.isCoCartesianFibration hr.isCoCartesianEdge_map z
    fun z' e he s _ => ?_
  obtain ⟨I, rfl⟩ : ∃ I : Fin 1 → SimplexCategory, s = NDelta.pt I :=
    ⟨(nerveEquiv s).unop.shape, (nerveEquiv.symm_apply_apply s).symm⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, I = fun _ => ⦋m⦌ :=
    ⟨(I 0).len, funext fun j => by rw [Subsingleton.elim j 0]⟩
  obtain ⟨F, hF, hE⟩ := hr.segal m
  exact ⟨_, quasicategory_fibre _ _, F, hE, hz z' e he m F hF⟩

end IsLeftTensored

end InfinityCat
