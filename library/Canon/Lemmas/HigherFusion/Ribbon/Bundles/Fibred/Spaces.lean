import Canon.Lemmas.HigherCat.VertexSpaces
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Fibred.Fibres
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.IdentityLinks

/-!
# The simplicial space of constructible bundles in products with given fibres

The constructible bundles over the simplices that lie in products of framed manifolds with walls and
cubes form a simplicial space with a set of objects.

## Main definitions

* `HigherFusion.FibredBundle.spaces`: the spaces of the bundles with given fibres over the vertices.
* `HigherFusion.FibredBundle.point`: the bundle over the point with a given fibre.
-/

open CategoryTheory Set

noncomputable section

namespace HigherFusion.FibredBundle

open ParameterSpace (cube simplex)
open Region (face lower)
open ConstructibleBundle (linkedBundles)

/-- The spaces of the constructible bundles in products of framed manifolds with walls and cubes. -/
def spaces : HigherCat.SpacesWithVertices WalledFibre where
  obj := space
  map θ D :=
    { app := fun L => TypeCat.ofHom fun b => ⟨b.1.reindex θ, by
        have h := linkedBundles.reindex θ b.2
        rwa [← FibredBundle.toConstructible_reindex] at h⟩
      naturality := fun _ _ _ => rfl }
  map_id D := by
    ext L b : 4
    exact Subtype.ext b.1.reindex_id
  map_comp θ φ D := by
    ext L b : 4
    exact Subtype.ext (b.1.reindex_comp θ φ)

variable {P : ParameterSpace}

/-- There is at most one bundle over the point with a given fibre. -/
theorem eq_of_point {D : Fin (0 + 1) → FramedFamily P} (b b' : FibredBundle D) : b = b' := by
  have hU (b : FibredBundle D) (j x) : x ∈ b.U j ↔ x ∈ (D j).cubeSpace j :=
    ⟨b.mem_cubeSpace, fun hx => b.generic j x hx.1 fun k => absurd k.2 (by omega)⟩
  refine ext_of_mem (fun j x => (hU b j x).trans (hU b' j x).symm) fun i j h x hx _ => ?_
  obtain rfl : i = j := Fin.ext (by omega)
  have h₁ := b.refl i x hx
  have h₂ := b'.refl i x ((hU b' i x).2 ((hU b i x).1 hx))
  exact ⟨h₁.1.trans h₂.1.symm, funext fun t => (h₁.2 t).trans (h₂.2 t).symm⟩

/-- The bundle over the point with a given fibre. -/
def point (D : Fin (0 + 1) → FramedFamily P) (hD : ∀ j, (D j).IsManifold univ) :
    FibredBundle D where
  U j := (D j).cubeSpace j
  link
    | 0, 0, _ => ((D 0).cubeSpace 0).indicator Prod.fst
  frame
    | 0, 0, _ => ((D 0).cubeSpace 0).indicator fun _ _ => 1
  exists_isOpen j := ⟨univ, isOpen_univ, (univ_inter _).symm⟩
  generic j x hx hx' := ⟨hx, fun k => Ioc_subset_Icc_self (hx' k)⟩
  isFramedMap
    | 0, 0, _ => by
      let C : Set (P.prod (cube 0)).Point := {b | b.2 ∈ face 0 0}
      have H := FramedFamily.IsFramedMap.id ((D 0).part ((D 0).cubeSpace 0)) C
        fun x hx => ⟨(hD 0).subset hx.1, hx.2⟩
      have e : {x ∈ ((D 0).part ((D 0).cubeSpace 0)).space | x.2 ∈ C} = (D 0).cubeSpace 0 :=
        Set.ext fun x => ⟨fun hx => hx.1.2, fun hx =>
          ⟨⟨hx.1, hx⟩, hx.2, fun h => absurd h (lt_irrefl _)⟩⟩
      rw [e] at H
      exact H
  refl
    | 0, x, hx => ⟨indicator_of_mem hx _, fun t => congrFun (indicator_of_mem hx _) t⟩
  trans
    | 0, 0, 0, _, _, x, hx, _, _ => by
      have e₁ : ((D 0).cubeSpace 0).indicator Prod.fst x = x.1 := indicator_of_mem hx _
      have e₂ : ((D 0).cubeSpace 0).indicator
        (fun _ (_ : unitInterval) => (1 : Matrix (Fin 3) (Fin 3) ℝ)) x = fun _ => 1 :=
          indicator_of_mem hx _
      simp only [e₁, e₂, mul_one]
      exact ⟨e₁, fun t => congrFun e₂ t⟩

/-- There is exactly one bundle over the point with a given framed manifold with walls as fibre. -/
theorem nonempty_unique_space (D : Fin (0 + 1) → WalledFibre) (L : SimplexCategoryᵒᵖ) :
    Nonempty (Unique ((space D).obj L)) := by
  let b : Family D (simplex L.unop.len) := point _ fun j => (D j).isManifold_const _
  refine ⟨⟨⟨b, fun i j h p Z => ?_⟩⟩, fun b => Subtype.ext (eq_of_point _ _)⟩
  obtain rfl : i = j := Fin.ext (by omega)
  exact b.toConstructible.isConstructibleMap_refl i _

end HigherFusion.FibredBundle

end
