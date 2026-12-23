import Canon.Lemmas.InfinityCat.JoinFamiliesMonotone
import Canon.Lemmas.InfinityCat.JoinFamiliesUnit

/-!
# Finite families in a join-semilattice: products relative to pointed finite sets

For a join-semilattice `L` with a least element, a family of `n` elements of `L` is the product,
relative to pointed finite sets, of its one-member families: the morphisms to it are the
families of morphisms to its members over the maps `ρ^i`.

## Main definitions and results

* `InfinityCat.JoinFam.rhoHom x i`: the morphism over `ρ^i` from a family `x` to the one-member
  family of its member `x i`; its edge is coCartesian.
* `InfinityCat.JoinFam.existsUnique_of_rho`: morphisms over `ρ^i` from a family `x` to elements
  `z i ≤ x i` exhibit `x` as a product relative to pointed finite sets.
-/

universe w

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

namespace JoinFam

variable {L : Type w}

section Preorder

variable [Preorder L]

omit [Preorder L] in
/-- A family with one member is the one-member family of an element. -/
theorem exists_eq_point_of_card_eq_one (Y : JoinFam L) (h : Y.card = 1) : ∃ a, Y = point a := by
  obtain ⟨m, y⟩ := Y
  obtain rfl : m = 1 := h
  exact ⟨y 0, congrArg (JoinFam.mk 1) (funext fun i => congrArg y (Subsingleton.elim _ _))⟩

/-- The morphism over the map `ρ^i` from a family to the one-member family of its member of
index `i`. -/
def rhoHom {n : ℕ} (x : Fin n → L) (i : Fin n) : (⟨n, x⟩ : JoinFam L) ⟶ point (x i) :=
  ⟨FinPtd.rho.{w} n i, fun a _ h => by
    by_cases ha : a = i
    · exact le_of_eq (congrArg x ha)
    · rw [FinPtd.rho, if_neg ha] at h
      exact nomatch h⟩

/-- The edge of the morphism from a family to its member of index `i` lies over the edge of the
map `ρ^i`. -/
theorem proj_app_mk₁_rhoHom {n : ℕ} (x : Fin n → L) (i : Fin n) :
    (proj L).app (op ⦋1⦌) (ComposableArrows.mk₁ (rhoHom x i) : (nerve (JoinFam L)) _⦋1⦌) =
      (NFin.rho.{w} n i).edge :=
  nerveMap_app_mk₁ (index L) (rhoHom x i)

/-- A family `x` of `n` elements is the product of elements `z i ≤ x i` relative to pointed
finite sets, along any morphisms to them over the maps `ρ^i`: a morphism to `x` over a pointed
map `β` is the same as a family of morphisms to the `z i` over the maps `β ≫ ρ^i`. -/
theorem existsUnique_of_rho {n : ℕ} (x z : Fin n → L)
    (f : ∀ i, (⟨n, x⟩ : JoinFam L) ⟶ point (z i)) (hf : ∀ i, (f i).1 = FinPtd.rho.{w} n i)
    (hz : ∀ i, z i ≤ x i) (Y : JoinFam L) (β : (index L).obj Y ⟶ (index L).obj ⟨n, x⟩)
    (g : ∀ i, Y ⟶ point (z i)) (hg : ∀ i, (index L).map (g i) = β ≫ (index L).map (f i)) :
    ∃! h : Y ⟶ ⟨n, x⟩, (index L).map h = β ∧ ∀ i, h ≫ f i = g i := by
  refine ⟨⟨β, fun a b hab => ((g b).2 a (0 : Fin 1) ?_).trans (hz b)⟩,
    ⟨rfl, fun i => (index L).map_injective (hg i).symm⟩, ?_⟩
  · have h1 : (g b).1 a = (β a).bind (f b).1 := congrFun (hg b) a
    rw [h1, hab, hf b]
    exact if_pos rfl
  · rintro h ⟨rfl, -⟩
    rfl

end Preorder

variable [SemilatticeSup L] [OrderBot L]

/-- The edge of the morphism from a family to its member of index `i` is coCartesian. -/
theorem isCoCartesianEdge_rhoHom {n : ℕ} (x : Fin n → L) (i : Fin n) :
    IsCoCartesianEdge (proj L) (ComposableArrows.mk₁ (rhoHom x i)) :=
  isCoCartesianEdge_of_le_sup _ fun b => (push_rho i x b).ge

/-- A coCartesian edge over the map `ρ^i` from a family `x` ends at a one-member family of an
element below `x i`. -/
theorem le_of_isCoCartesianEdge_rho {n : ℕ} (x : Fin n → L) (i : Fin n) {z : L}
    (f : (⟨n, x⟩ : JoinFam L) ⟶ point z) (hf : f.1 = FinPtd.rho.{w} n i)
    (he : IsCoCartesianEdge (proj L) (ComposableArrows.mk₁ f)) : z ≤ x i := by
  have h : z ≤ push f.1 x (0 : Fin 1) := le_push_of_isCoCartesianEdge f he (0 : Fin 1)
  have h' : push f.1 x (0 : Fin 1) = push (FinPtd.rho.{w} n i) x 0 :=
    congrArg (fun α : Fin n → Option (Fin 1) => push α x (0 : Fin 1)) hf
  exact h.trans (h'.trans (push_rho i x 0)).le

end JoinFam

end InfinityCat
