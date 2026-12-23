import Canon.Lemmas.FoundationalLemmas.PlanarModules.OrderedElementsOperad
import Canon.Lemmas.InfinityCat.OrderedMonoidBar

/-!
# The category of operators of an ordered monoid over `Δᵒᵖ`

For a monoid `P` with a partial order for which the product is monotone in both arguments, the
category of operators has as objects over `[n]` the tuples `(x₁, …, x_n)` of elements of `P`; a
morphism to `(y₁, …, y_p)` over `φ : [p] → [n]` exists, and is then unique, when the ordered
product of the `x_i` with `φ (j - 1) < i ≤ φ j` is at most `y_j` for every `j`. The product need
not be commutative. Its nerve is a generalized non-symmetric ∞-operad.

## Main definitions and results

* `FoundationalLemmas.PlanarModules.operatorsFunctor`, `operatorsProj`.
* `FoundationalLemmas.PlanarModules.isGeneralizedNonSymmetricOperad_operatorsProj`.
-/

open CategoryTheory Simplicial Opposite SimplexCategory

noncomputable section

namespace FoundationalLemmas.PlanarModules

open InfinityCat (OrderedElements)
open InfinityCat.MonoidBar (segProd segProd_succ barMap barMap_id barMap_comp monotone_barMap)

variable (P : Type) [Monoid P] [PartialOrder P] [MulLeftMono P] [MulRightMono P]

/-- The bar construction of an ordered monoid on `Δᵒᵖ`: `[n]` goes to the `n`-tuples and a map
of `Δ` to the ordered products over its steps. -/
def operatorsFunctor : SimplexCategoryᵒᵖ ⥤ PartOrd.{0} where
  obj X := PartOrd.of (Fin X.unop.len → P)
  map f := PartOrd.ofHom ⟨barMap f.unop.toOrderHom, monotone_barMap _⟩
  map_id X := by
    ext x j
    exact congrFun (barMap_id x) j
  map_comp f g := by
    ext x j
    exact congrFun (barMap_comp g.unop.toOrderHom f.unop.toOrderHom x) j

/-- The projection to `N(Δᵒᵖ)` of the nerve of the category of operators of an ordered
monoid. -/
abbrev operatorsProj :
    liftedNerve (OrderedElements (operatorsFunctor P)) ⟶ SSet.deltaOpNerve.{0} :=
  elementsProj (operatorsFunctor P)

/-- The cell `j` of `[n]` as an object of `G_{[n]/}`. -/
def cellObj {n : ℕ} (j : Fin n) : ElementaryUnder n :=
  StructuredArrow.mk (Y := (⟨⟨op ⦋1⦌⟩, le_rfl⟩ : ElementaryOp))
    ⟨(SimplexCategory.mkOfSucc j).op, ⟨j, fun i => by fin_cases i <;> rfl⟩⟩

variable {P}

/-- The leg at the cell `j` reads the entry `j` of a tuple. -/
theorem map_leg_cellObj {n : ℕ} (j : Fin n) (x : Fin n → P) :
    (operatorsFunctor P).map (leg (cellObj j)) x (0 : Fin 1) = x j :=
  segProd_succ x j j.isLt

variable (P)

/-- The elementary inert maps reflect the order of tuples. -/
theorem reflectsOrder_operatorsFunctor : ReflectsOrder (operatorsFunctor P) := fun _ u v h j =>
  (map_leg_cellObj j u).symm.le.trans
    ((h (cellObj j) (0 : Fin 1)).trans (map_leg_cellObj j v).le)

/-- A compatible family over `G_{[n]/}` is that of the tuple of its entries at the cells. -/
theorem gluesFamilies_operatorsFunctor : GluesFamilies (operatorsFunctor P) := by
  intro n y _
  refine ⟨fun j => y (cellObj j) (0 : Fin 1), fun k => funext fun i => ?_⟩
  obtain ⟨⟨⟨⟩⟩, ⟨⟨⟨b⟩⟩, hb⟩, ⟨w, hw⟩⟩ := k
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, b = ⦋m⦌ := ⟨b.len, rfl⟩
  change Fin m at i
  obtain rfl : m = 1 := by
    have hi := i.isLt
    have hm : m ≤ 1 := hb
    omega
  obtain ⟨c, hc⟩ := hw
  have hcn : c < n := by
    have h1 := hc (Fin.last 1)
    have h2 := (w.unop.toOrderHom (Fin.last 1)).isLt
    change (w.unop.toOrderHom (Fin.last 1) : ℕ) = c + 1 at h1
    change _ < n + 1 at h2
    omega
  obtain rfl : w = (SimplexCategory.mkOfSucc (⟨c, hcn⟩ : Fin n)).op :=
    Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l =>
      Fin.ext ((hc l).trans (by fin_cases l <;> rfl)))))
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact map_leg_cellObj ⟨c, hcn⟩ fun j => y (cellObj j) (0 : Fin 1)

/-- The nerve of the category of operators of an ordered monoid, commutative or not, is a
generalized non-symmetric ∞-operad. -/
theorem isGeneralizedNonSymmetricOperad_operatorsProj :
    SSet.IsGeneralizedNonSymmetricOperad (operatorsProj P) :=
  isGeneralizedNonSymmetricOperad_elementsProj (reflectsOrder_operatorsFunctor P)
    (gluesFamilies_operatorsFunctor P)

end FoundationalLemmas.PlanarModules
