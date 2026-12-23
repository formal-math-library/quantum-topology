/-
A lower bound for the dimension of the space of a connected surface with marked points.
-/
import Canon.Homfly.GraphBasis.Proofs.Pairing.ModelPairing
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Spanning.ManifoldVectors

/-!
# The dimension of the space of a connected surface

In every Reshetikhin–Turaev theory of a modular category the space of a connected surface of genus
`g`, with marked points of any colours, has at least the dimension of the sum of the spaces of
morphisms from the unit to the product of the colours of the marked points and of `g` pairs of dual
simple objects.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_sum_finrank_le_finrank_obj`
-/

open CategoryTheory MonoidalCategory DGGPR DefectTQFT Module Set SkeinStructure.GraphBasis
  SkeinStructure.GraphBasis.Pairing
open RibbonDiagramB (signedObj)
open RibbonDiagramB.OtherBridge (nest)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}

/-- **The dimension of the space of a connected surface** is at least that of the morphisms from the
unit to the colours of its marked points and a pair of dual simple objects for each handle. -/
theorem exists_sum_finrank_le_finrank_obj (hθ : TensorCat.IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X) (hr : r ^ 2 = TensorCat.premodularDim k θ)
    (Z : RTTheory k θ r) (S : DecoratedSurface C) [ConnectedSpace S.surface.carrier]
    [Fintype (TensorCat.SimpleClass C)] :
    ∃ (g n : ℕ) (enum : Fin n ↪ MarkedPoint C S.surface), range enum = S.marks ∧
      Nonempty ((Model.surface g).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier) ∧
      ∑ a : Fin g → TensorCat.SimpleClass C, finrank k (𝟙_ C ⟶
        RibbonGraphB.tensorList
            (List.ofFn fun i => signedObj ((enum i).colour, (enum i).positive)) ⊗
          lowerLoops g fun i => (a i).out) ≤ finrank k (Z.obj S) := by
  classical
  obtain ⟨obj, map, μ, u, hT, hloc, -, hfin, hval⟩ := exists_graphTheory (C := C) hθ hS hr
    (hasUniqueInvariant (C := C) hθ) (anomaly_ne_zero hθ hS hr) (exists_spansBeside hθ hS hr)
  obtain ⟨Φ, -⟩ := FieldTheoryResults.Orbifold.exists_iso_theory hθ hS hr Z hT
  obtain ⟨g, n, enum, henum, hmodel⟩ := exists_surfaceIso_markedSurface S
  obtain ⟨l, ⟨e⟩⟩ := hmodel (markSite g n) (injective_markSite g n) markVector
  refine ⟨g, n, enum, henum, ⟨e.toDiffeomorph⟩, ?_⟩
  let row : List (C × Bool) := List.ofFn fun i => ((enum i).colour, (enum i).positive)
  obtain ⟨A, B, c, hc, hglue⟩ := isPaired_pairingSurface hθ hS hr g l row
    (V := fun i : TensorCat.SimpleClass C => i.out)
  have := hfin (pairingSurface g l row)
  choose φ hφ using fun a : Fin g → TensorCat.SimpleClass C =>
    exists_linearIndependent_of_le_finrank (le_refl (finrank k (𝟙_ C ⟶
      RibbonDiagramB.obj (nest row) ⊗ lowerLoops g fun i => (a i).out)))
  have h := (linearIndependent_fillingVector hθ hS (Equiv.refl _)
    (fun i => ⟨Iso.refl _⟩) hloc.functor hval A B hc hglue φ hφ).fintype_card_le_finrank
  simp only [Fintype.card_sigma, Fintype.card_fin] at h
  rw [finrank_obj_eq_of_surfaceIso hloc.functor (show SurfaceIso (pairingSurface g l row) S by
    rw [pairingSurface_ofFn]; exact e), (Φ S).toLinearEquiv.finrank_eq] at h
  obtain ⟨ν⟩ := nonempty_obj_nest_iso (V := fun X : C => X) (dual := fun X => Xᘁ)
    (fun _ => ⟨Iso.refl _⟩) row
  refine le_trans (Finset.sum_le_sum fun a _ => le_of_eq ?_) h
  have hrow : row.map (fun p => (p.1, p.2)) = row := List.map_id row
  have hlist : (row.map fun p => if p.2 then p.1 else p.1ᘁ).map (fun X : C => X) =
      List.ofFn fun i => signedObj ((enum i).colour, (enum i).positive) := by
    rw [List.map_id', List.map_ofFn]
    refine congrArg _ (funext fun i => ?_)
    change (if (enum i).positive then (enum i).colour else (enum i).colourᘁ) = _
    cases (enum i).positive <;> rfl
  rw [hrow, hlist] at ν
  exact (Linear.homCongr k (Iso.refl _) (ν ⊗ᵢ Iso.refl _)).symm.finrank_eq

end FurtherTheorems.GeneralisedOrbifolds

end
