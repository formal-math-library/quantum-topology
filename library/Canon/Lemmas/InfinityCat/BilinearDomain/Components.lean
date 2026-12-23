import Canon.Lemmas.InfinityCat.BilinearDomain.Transformation
import Canon.Lemmas.InfinityCat.EquivalentOver

/-!
# Values and components of maps in the first variable of the bilinear domain

The values of a map of domains given by a map of first modules, and the components of a family of
such maps, in the two variables and the set.  Together with these, values and components of maps
over a base lie in fibres.

See more: Lurie, *Higher algebra*, Section 4.8.4.

## Main results

* `InfinityCat.vertex_mem_fibre_of_comp_eq`, `InfinityCat.component_mem_fibre_of_comp_eq`,
  `InfinityCat.edge_mem_fibre_of_comp_eq`
* `InfinityCat.bilinearDomain.mapFst_app`, `InfinityCat.bilinearDomain.mapFstFamily_component`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

section Fibre

variable {X Y R S : SSet.{u}} {p : Y ⟶ S} {g : X ⟶ R} {r : R ⟶ S} {s₀ : R _⦋0⦌} {s : S _⦋0⦌}
  (hr : r.app _ s₀ = s)

include hr

/-- A value of a map over a base lies in a fibre. -/
theorem vertex_mem_fibre_of_comp_eq {φ : X ⟶ Y} (h : φ ≫ p = g ≫ r) {x : X _⦋0⦌}
    (hx : g.app _ x = s₀) : φ.app _ x ∈ (fibre p s).obj (op ⦋0⦌) := by
  refine (vertex_mem_fibre_iff _ _ _).2 ?_
  rw [← NatTrans.comp_app_apply, h, NatTrans.comp_app_apply, hx, hr]

/-- A component of a transformation that is constant in the base lies in a fibre. -/
theorem component_mem_fibre_of_comp_eq {H : X ⊗ Δ[1] ⟶ Y} (h : H ≫ p = fst _ _ ≫ g ≫ r)
    {x : X _⦋0⦌} (hx : g.app _ x = s₀) :
    SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H) ∈ (fibre p s).obj (op ⦋1⦌) := by
  refine mem_fibre_of_app_eq (SimplexCategory.σ (0 : Fin 1)) ?_
  rw [← SSet.yonedaEquiv_comp, Category.assoc, h, component_fst_comp, NatTrans.comp_app_apply, hx,
    hr]
  rfl

/-- The image of an edge over a degenerate edge lies in a fibre. -/
theorem edge_mem_fibre_of_comp_eq {φ : X ⟶ Y} (h : φ ≫ p = g ≫ r) {e : X _⦋1⦌}
    (he : g.app _ e = R.σ 0 s₀) : φ.app _ e ∈ (fibre p s).obj (op ⦋1⦌) := by
  refine mem_fibre_of_app_eq (SimplexCategory.σ (0 : Fin 1)) ?_
  rw [← NatTrans.comp_app_apply, h, NatTrans.comp_app_apply, he, σ_naturality_apply, hr]
  rfl

end Fibre

namespace bilinearDomain

variable {V N N' M : SSet.{u}} {sN : N ⟶ NMarked.{u} Unit} {rN : N ⟶ V}
  {sN' : N' ⟶ NMarked.{u} Unit} {rN' : N' ⟶ V} (sM : M ⟶ NMarked.{u} Unit) (rM : M ⟶ V)

/-- The values of a map of domains, in the two variables and the set. -/
theorem mapFst_app (F : N ⟶ N') (hs : F ≫ sN' = sN) (hr : F ≫ rN' = rN)
    (l : (modulePairs sN rN sM rM) _⦋0⦌) :
    (fstVar sN' rN' sM rM).app _ ((mapFst sM rM F hs hr).app _ l) =
        F.app _ ((fstVar sN rN sM rM).app _ l) ∧
      (sndVar sN' rN' sM rM).app _ ((mapFst sM rM F hs hr).app _ l) =
        (sndVar sN rN sM rM).app _ l ∧
      (toBase sN' rN' sM rM).app _ ((mapFst sM rM F hs hr).app _ l) =
        (toBase sN rN sM rM).app _ l := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← NatTrans.comp_app_apply, mapFst_fstVar, NatTrans.comp_app_apply]
  · rw [← NatTrans.comp_app_apply, mapFst_sndVar]
  · rw [← NatTrans.comp_app_apply, mapFst_toBase]

/-- The components of a family of maps of domains, in the two variables and the set. -/
theorem mapFstFamily_component (h : N ⊗ Δ[1] ⟶ N') (hs : h ≫ sN' = fst _ _ ≫ sN)
    (hr : h ≫ rN' = fst _ _ ≫ rN) (l : (modulePairs sN rN sM rM) _⦋0⦌) :
    (fstVar sN' rN' sM rM).app _
        (SSet.yonedaEquiv (lift (SSet.const l) (𝟙 Δ[1]) ≫ mapFstFamily sM rM h hs hr)) =
      SSet.yonedaEquiv (lift (SSet.const ((fstVar sN rN sM rM).app _ l)) (𝟙 Δ[1]) ≫ h) ∧
      (sndVar sN' rN' sM rM).app _
          (SSet.yonedaEquiv (lift (SSet.const l) (𝟙 Δ[1]) ≫ mapFstFamily sM rM h hs hr)) =
        M.σ 0 ((sndVar sN rN sM rM).app _ l) ∧
      (toBase sN' rN' sM rM).app _
          (SSet.yonedaEquiv (lift (SSet.const l) (𝟙 Δ[1]) ≫ mapFstFamily sM rM h hs hr)) =
        (NMarked.{u} (Fin 2)).σ 0 ((toBase sN rN sM rM).app _ l) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← SSet.yonedaEquiv_comp, Category.assoc, mapFstFamily_fstVar, lift_whiskerRight_assoc,
      const_comp]
  · rw [← SSet.yonedaEquiv_comp, Category.assoc, mapFstFamily_sndVar, component_fst_comp]
  · rw [← SSet.yonedaEquiv_comp, Category.assoc, mapFstFamily_toBase, component_fst_comp]

end bilinearDomain

end InfinityCat
