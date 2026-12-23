import Canon.InfinityCat.LaxSymmetricMonoidalFunctor
import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.NervePrism
import Canon.Lemmas.SSet.UliftUniverse
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Doubling pointed finite sets

The functor `n ↦ 2n` on pointed finite sets puts two copies of a set next to each other.  Folding
the copies is natural, as are the two inclusions, which folding splits; the doubled map of an
inert map is inert.  On the nerve, and on its lift to a larger universe, these give a map, two
homotopies and the triangles between them (Lurie, *Higher algebra*, 3.2.4).

## Main definitions

* `InfinityCat.FinPtd.double`, `InfinityCat.FinPtd.fold₂`, `InfinityCat.FinPtd.copy`.
* `InfinityCat.NFin.double`, `InfinityCat.NFin.foldHomotopy`, `InfinityCat.NFin.copyHomotopy`,
  `InfinityCat.NFin.copyTriangle`, and their lifts `SSet.Ulift.prismUp`.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace FinPtd

variable {m n : FinPtd.{u}}

/-- The index of `i` in the copy `k` of two copies of `n` points. -/
def block (k : Fin 2) (i : Fin n.card) : Fin (2 * n.card) :=
  finProdFinEquiv (k, i)

/-- The copy `k` is an injection. -/
theorem block_injective {k k' : Fin 2} {i i' : Fin n.card} :
    block k i = block k' i' ↔ k = k' ∧ i = i' :=
  finProdFinEquiv.injective.eq_iff.trans Prod.ext_iff

/-- Every point of two copies lies in one of them. -/
theorem exists_block_eq (j : Fin (2 * n.card)) : ∃ k i, block (n := n) k i = j :=
  ⟨(finProdFinEquiv.symm j).1, (finProdFinEquiv.symm j).2, finProdFinEquiv.apply_symm_apply j⟩

/-- A map on each of two copies. -/
def doubleMap (f : m ⟶ n) : FinPtd.of.{u} (2 * m.card) ⟶ FinPtd.of (2 * n.card) :=
  fun i ↦ (f (finProdFinEquiv.symm i).2).map (block (finProdFinEquiv.symm i).1)

/-- The value of the doubled map. -/
theorem doubleMap_block (f : m ⟶ n) (k : Fin 2) (i : Fin m.card) :
    doubleMap f (block k i) = (f i).map (block k) := by
  simp only [doubleMap, block, Equiv.symm_apply_apply]

/-- Two maps out of two copies are equal if they agree on both. -/
theorem hom_ext_block {c : FinPtd.{u}} {f g : FinPtd.of.{u} (2 * n.card) ⟶ c}
    (h : ∀ k i, f (block k i) = g (block k i)) : f = g :=
  funext fun j ↦ by
    obtain ⟨k, i, rfl⟩ := exists_block_eq j
    exact h k i

/-- Two copies of a pointed finite set. -/
def double : FinPtd.{u} ⥤ FinPtd.{u} where
  obj n := FinPtd.of (2 * n.card)
  map := doubleMap
  map_id n := hom_ext_block fun k i ↦ doubleMap_block _ k i
  map_comp {a b c} f g := hom_ext_block fun k i ↦ by
    change _ = (doubleMap f (block k i)).bind (doubleMap g)
    rw [doubleMap_block, doubleMap_block]
    change ((f i).bind g).map _ = _
    cases f i with
    | none => rfl
    | some j => exact (doubleMap_block g k j).symm

/-- The value of the doubled map of a functor. -/
theorem double_map_block (f : m ⟶ n) (k : Fin 2) (i : Fin m.card) :
    double.map f (block k i) = (f i).map (block k) :=
  doubleMap_block f k i

/-- Folding the two copies. -/
def fold₂ : double.{u} ⟶ 𝟭 FinPtd.{u} where
  app n i := some (finProdFinEquiv.symm i).2
  naturality a b f := hom_ext_block fun k i ↦ by
    change (double.map f (block k i)).bind _ =
      (some (finProdFinEquiv.symm (block k i)).2).bind f
    rw [double_map_block, block, Equiv.symm_apply_apply]
    change _ = f i
    cases f i with
    | none => rfl
    | some j => exact congrArg some (congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (k, j)))

/-- The fold sends both copies of a point to it. -/
theorem fold₂_app_block (k : Fin 2) (i : Fin n.card) : fold₂.app n (block k i) = some i :=
  congrArg some (congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (k, i)))

/-- The inclusion of the copy `k`. -/
def copy (k : Fin 2) : 𝟭 FinPtd.{u} ⟶ double.{u} where
  app n i := some (block k i)
  naturality a b f := funext fun i ↦ by
    change (f i).bind _ = double.map f (block k i)
    rw [double_map_block]
    cases f i <;> rfl

/-- Folding splits the inclusions. -/
theorem copy_comp_fold₂ (k : Fin 2) : copy.{u} k ≫ fold₂ = 𝟙 (𝟭 FinPtd.{u}) :=
  NatTrans.ext (funext fun _ ↦ funext fun i ↦ fold₂_app_block k i)

/-- The doubled map of an inert map is inert. -/
theorem IsInert.double {f : m ⟶ n} (hf : IsInert f) : IsInert (FinPtd.double.map f) := fun j ↦ by
  obtain ⟨k, b, rfl⟩ := exists_block_eq j
  obtain ⟨a, ha, hu⟩ := hf b
  refine ⟨block k a, (double_map_block f k a).trans (congrArg (Option.map (block k)) ha),
    fun x hx ↦ ?_⟩
  obtain ⟨k', a', rfl⟩ := exists_block_eq x
  change FinPtd.double.map f (block k' a') = some (block k b) at hx
  rw [double_map_block] at hx
  obtain ⟨b', hb', hk⟩ := Option.map_eq_some_iff.1 hx
  obtain ⟨rfl, rfl⟩ := block_injective.1 hk
  exact congrArg _ (hu a' hb')

end FinPtd

namespace NFin

/-- Doubling on the nerve. -/
def double : NFin.{u} ⟶ NFin.{u} := nerveMap FinPtd.double

/-- Doubling keeps inert edges inert. -/
theorem isInertEdge_double {e : NFin.{u} _⦋1⦌} (he : NFin.IsInertEdge e) :
    NFin.IsInertEdge (double.app _ e) :=
  FinPtd.IsInert.double he

/-- The homotopy given by folding. -/
def foldHomotopy : NFin.{u} ⊗ Δ[1] ⟶ NFin.{u} :=
  nerveHomotopy FinPtd.fold₂

/-- The homotopy given by the inclusion of a copy. -/
def copyHomotopy (k : Fin 2) : NFin.{u} ⊗ Δ[1] ⟶ NFin.{u} :=
  nerveHomotopy (FinPtd.copy k)

/-- The triangle of an inclusion and the fold. -/
def copyTriangle (k : Fin 2) : NFin.{u} ⊗ Δ[2] ⟶ NFin.{u} :=
  nervePrism (FinPtd.copy k) FinPtd.fold₂

/-- The fold starts at doubling. -/
theorem ι₀_foldHomotopy : ι₀ ≫ foldHomotopy = double.{u} :=
  ι₀_nerveHomotopy _

/-- The fold ends at the identity. -/
theorem ι₁_foldHomotopy : ι₁ ≫ foldHomotopy = 𝟙 NFin.{u} :=
  ι₁_nerveHomotopy _

/-- An inclusion starts at the identity. -/
theorem ι₀_copyHomotopy (k : Fin 2) : ι₀ ≫ copyHomotopy k = 𝟙 NFin.{u} :=
  ι₀_nerveHomotopy _

/-- An inclusion ends at doubling. -/
theorem ι₁_copyHomotopy (k : Fin 2) : ι₁ ≫ copyHomotopy k = double.{u} :=
  ι₁_nerveHomotopy _

/-- The first side of the triangle is the inclusion. -/
theorem δ_two_copyTriangle (k : Fin 2) :
    NFin.{u} ◁ stdSimplex.δ 2 ≫ copyTriangle k = copyHomotopy k :=
  δ_two_nervePrism _ _

/-- The last side of the triangle is the fold. -/
theorem δ_zero_copyTriangle (k : Fin 2) :
    NFin.{u} ◁ stdSimplex.δ 0 ≫ copyTriangle k = foldHomotopy :=
  δ_zero_nervePrism _ _

/-- The long side of the triangle is constant. -/
theorem δ_one_copyTriangle (k : Fin 2) :
    NFin.{u} ◁ stdSimplex.δ 1 ≫ copyTriangle k = fst NFin.{u} Δ[1] := by
  refine (δ_one_nervePrism _ _).trans ?_
  rw [FinPtd.copy_comp_fold₂]
  exact (nerveHomotopy_id (𝟭 FinPtd.{u})).trans (Category.comp_id _)

end NFin

end InfinityCat

namespace SSet.Ulift

variable {K L : SSet.{u}} {a b : ℕ}

/-- A map out of a prism, in a larger universe. -/
def prismUp (f : K ⊗ Δ[a] ⟶ L) :
    uliftFunctor.{v}.obj K ⊗ Δ[a] ⟶ uliftFunctor.{v}.obj L :=
  uliftFunctor.{v}.obj K ◁ (simplexIso.{v} ⦋a⦌).inv ≫ (tensorIso.{v} K Δ[a]).inv ≫
    uliftFunctor.{v}.map f

/-- The sides of a lifted prism are the lifts of its sides. -/
theorem whiskerLeft_map_prismUp (f : K ⊗ Δ[a] ⟶ L) (θ : ⦋b⦌ ⟶ ⦋a⦌) :
    uliftFunctor.{v}.obj K ◁ stdSimplex.map θ ≫ prismUp.{v} f =
      prismUp.{v} (K ◁ stdSimplex.map θ ≫ f) :=
  rfl

/-- The start of a lifted homotopy. -/
theorem ι₀_prismUp (f : K ⊗ Δ[1] ⟶ L) :
    ι₀ ≫ prismUp.{v} f = uliftFunctor.{v}.map (ι₀ ≫ f) :=
  rfl

/-- The end of a lifted homotopy. -/
theorem ι₁_prismUp (f : K ⊗ Δ[1] ⟶ L) :
    ι₁ ≫ prismUp.{v} f = uliftFunctor.{v}.map (ι₁ ≫ f) :=
  rfl

/-- A lifted constant homotopy is constant. -/
theorem prismUp_fst : prismUp.{v} (fst K Δ[a]) = fst _ _ :=
  rfl

end SSet.Ulift
