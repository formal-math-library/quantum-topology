import Canon.HigherCat.Adjoints
import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.TensorCat.TC.Cells

/-!
# Arrows along levelwise weak equivalences

* `eq_of_map_eq`: Arrows with the same end points and the same image are equal.
* `instAbelian`: the abelian structure of a finite tensor category, on its preadditive structure.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open HigherCat

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

namespace HigherCat

section Arrows

variable {X X' : SimplicialObject SSet.{u}} (φ : X ⟶ X')
  (hX : ∀ m, SSet.KanComplex (X.obj m)) (hX' : ∀ m, SSet.KanComplex (X'.obj m))
  (hφ : ∀ m, IsWeakEquivalence (φ.app m))

include hX hX' hφ

/-- A levelwise weak equivalence induces bijections of the classes of arrows between two
points. -/
theorem mapSpace.bijective_mapπ₀_map (x y : (X _⦋0⦌) _⦋0⦌) :
    Function.Bijective (SSet.mapπ₀ (mapSpace.map φ x y)) := by
  have := hX (op ⦋1⦌); have := hX' (op ⦋1⦌); have := hX (op ⦋0⦌); have := hX' (op ⦋0⦌)
  have := kanComplex_tensor (X _⦋0⦌) (X _⦋0⦌)
  have := kanComplex_tensor (X' _⦋0⦌) (X' _⦋0⦌)
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  exact (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (hφ _) (isWeakEquivalence_id _)
    (isWeakEquivalence_tensorHom_of_kanComplex (hφ _) (hφ _)) _ _).bijective_mapπ₀

/-- An arrow between images of two points is the image of an arrow between the points. -/
theorem HoArrow.exists_lift (u : HoArrow X') {x y : (X _⦋0⦌) _⦋0⦌}
    (hs : u.src = (φ.app (op ⦋0⦌)).app (op ⦋0⦌) x)
    (ht : u.tgt = (φ.app (op ⦋0⦌)).app (op ⦋0⦌) y) :
    ∃ v : HoArrow X, v.src = x ∧ v.tgt = y ∧ v.map φ = u := by
  obtain ⟨a, b, c⟩ := u
  change a = _ at hs
  change b = _ at ht
  subst hs ht
  obtain ⟨c', rfl⟩ := (mapSpace.bijective_mapπ₀_map φ hX hX' hφ x y).2 c
  exact ⟨⟨x, y, c'⟩, rfl, rfl, rfl⟩

/-- Arrows with the same end points and the same image are equal. -/
theorem HoArrow.eq_of_map_eq {u v : HoArrow X} (hs : u.src = v.src) (ht : u.tgt = v.tgt)
    (h : u.map φ = v.map φ) : u = v := by
  obtain ⟨x, y, c⟩ := u
  obtain ⟨x', y', c'⟩ := v
  change x = x' at hs
  change y = y' at ht
  subst hs ht
  have h' := eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2
  obtain rfl : c = c' := (mapSpace.bijective_mapπ₀_map φ hX hX' hφ x y).1 h'
  rfl

end Arrows

namespace Bridge

section NUple

variable {N : ℕ}

/-- The map of bisimplicial spaces of cells induced by a map of n-uple simplicial spaces. -/
def cellsMap (j : ℕ) {X X' : NUpleSimplicialSpace.{u} N} (F : X ⟶ X') :
    X.cells j ⟶ X'.cells j :=
  Functor.curry.map (Functor.whiskerLeft _ (Functor.whiskerLeft (cellIndexFunctor j N).op F))

end NUple

end Bridge

end HigherCat

end FurtherTheory.FusionLoops

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open TensorCat
open TensorCat.FinTensorCat
open TensorCat.FinBimodCat

universe w v u

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

section Category

/-- A category whose preadditive structure is that of some abelian category is an abelian
category, with that preadditive structure by definition. -/
@[instance_reducible]
def abelianOfExists (C : Type u) [Category.{v} C] [P : Preadditive C]
    (h : ∃ a : Abelian C, a.toPreadditive = P) : Abelian C :=
  { toPreadditive := P
    toIsNormalMonoCategory := by obtain ⟨a, rfl⟩ := h; infer_instance
    toIsNormalEpiCategory := by obtain ⟨a, rfl⟩ := h; infer_instance
    has_finite_products := by obtain ⟨a, rfl⟩ := h; infer_instance
    has_kernels := by obtain ⟨a, rfl⟩ := h; infer_instance
    has_cokernels := by obtain ⟨a, rfl⟩ := h; infer_instance }

end Category

namespace FinTensorCat

variable {k : Type w} [Field k]

/-- The abelian structure of a finite tensor category, on its preadditive structure. -/
noncomputable instance instAbelian (C : FinTensorCat.{w, v, u} k) : Abelian C.carrier :=
  abelianOfExists C.carrier C.isFiniteAbelian.abelian

end FinTensorCat

namespace FinBimodCat

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k}

/-- The abelian structure of a finite bimodule category, on its preadditive structure. -/
noncomputable instance instAbelian (M : FinBimodCat k C D) : Abelian M.carrier :=
  abelianOfExists M.carrier M.isFiniteAbelian.abelian

end FinBimodCat

end TensorCat

end FurtherTheory.FusionLoops
