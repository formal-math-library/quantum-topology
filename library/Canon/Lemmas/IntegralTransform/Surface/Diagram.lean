import Canon.Lemmas.IntegralTransform.Surface.Families
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.Topology.Category.TopCat.Basic

/-!
# The diagram of spaces of a cut family of bordisms

An `l`-simplex of the level `k` of the bordism category gives a functor to spaces on the product
of the poset of intervals `[i, j]` of cuts, ordered by inclusion, and the category of simplices of
`Δ[l]`.  The functor is strictly compatible with both kinds of structure maps, so bordisms give
cospans of spaces functorially.

## Main definitions

* `IntegralTransform.Surface.CutInterval k`: pairs `i ≤ j`, ordered by inclusion.
* `IntegralTransform.Surface.piecesFunctor p S`: the diagram of the pieces.

## Main results

* `IntegralTransform.Surface.piecesFunctor_spatial`,
  `IntegralTransform.Surface.piecesFunctor_reindex`, `IntegralTransform.Surface.piecesFunctor_gamma`:
  strict naturality.
-/

open CategoryTheory HigherBord Set
open scoped Simplicial

noncomputable section

namespace IntegralTransform.Surface

variable {n m k k' l : ℕ} {K K' : Fin 1 → ℕ}

/-- The intervals of cuts `i ≤ j` of `0, …, k`, ordered by inclusion. -/
abbrev CutInterval (k : ℕ) : Type :=
  {q : (Fin (k + 1))ᵒᵈ × Fin (k + 1) // OrderDual.ofDual q.1 ≤ q.2}

namespace CutInterval

/-- The first cut of an interval of cuts. -/
def first (q : CutInterval k) : Fin (k + 1) :=
  OrderDual.ofDual q.1.1

/-- The last cut of an interval of cuts. -/
def last (q : CutInterval k) : Fin (k + 1) :=
  q.1.2

/-- Selection of cuts acts on the intervals of cuts. -/
def reindex (g : Fin (k' + 1) →o Fin (k + 1)) : CutInterval k' →o CutInterval k where
  toFun q := ⟨(OrderDual.toDual (g q.first), g q.last), g.monotone q.2⟩
  monotone' _ _ h := ⟨g.monotone h.1, g.monotone h.2⟩

end CutInterval

/-- The functor restricting a diagram of spaces to subsets preserved by its maps. -/
def subspaceFunctor {J : Type*} [Category J] (E : J ⥤ TopCat.{0}) (A : ∀ j, Set (E.obj j))
    (hA : ∀ {a b : J} (f : a ⟶ b), MapsTo (E.map f) (A a) (A b)) : J ⥤ TopCat.{0} where
  obj j := TopCat.of (A j)
  map f := TopCat.ofHom ⟨(hA f).restrict _ _ _,
    ((E.map f).hom.continuous.comp continuous_subtype_val).subtype_mk _⟩
  map_id j := by
    ext x
    exact congrArg (fun φ => φ x.1) (E.map_id j)
  map_comp f g := by
    ext x
    exact congrArg (fun φ => φ x.1) (E.map_comp f g)

/-- Equal families of subsets give equal diagrams. -/
theorem subspaceFunctor_congr {J : Type*} [Category J] {E : J ⥤ TopCat.{0}}
    {A A' : ∀ j, Set (E.obj j)} (h : ∀ j, A j = A' j)
    {hA : ∀ {a b : J} (f : a ⟶ b), MapsTo (E.map f) (A a) (A b)}
    {hA' : ∀ {a b : J} (f : a ⟶ b), MapsTo (E.map f) (A' a) (A' b)} :
    subspaceFunctor E A hA = subspaceFunctor E A' hA' := by
  obtain rfl : A = A' := funext h
  rfl

/-- The total spaces `ℝ^∞ × ℝ × |Δ^l|_e`, functorial in the simplex. -/
def totalFunctor : SimplexCategory ⥤ TopCat.{0} where
  obj a := TopCat.of (TotalInf 1 a.len)
  map f := TopCat.ofHom ⟨TotalInf.map f.toOrderHom,
    continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      ((ExtSimplex.continuous_map _).comp (continuous_snd.comp continuous_snd)))⟩
  map_id a := by
    refine TopCat.hom_ext (ContinuousMap.ext fun (x : TotalInf 1 a.len) => ?_)
    exact Prod.ext rfl (Prod.ext rfl (ExtSimplex.map_id x.2.2))
  map_comp f g := by
    refine TopCat.hom_ext (ContinuousMap.ext fun (x : TotalInf 1 _) => ?_)
    exact Prod.ext rfl (Prod.ext rfl
      (ExtSimplex.map_comp f.toOrderHom g.toOrderHom x.2.2))

/-- The ambient spaces of the diagram of a simplex. -/
abbrev ambientFunctor (k l : ℕ) : CutInterval k × Over (⦋l⦌ : SimplexCategory) ⥤ TopCat.{0} :=
  CategoryTheory.Prod.snd _ _ ⋙ Over.forget _ ⋙ totalFunctor

/-- The subset of the ambient space at an interval of cuts and a simplex `f` of `Δ[l]`: the
preimage of the piece under `f`. -/
def pieceAt (p : StablePBordTuple n 1 m K l) (S : Set (Fin m))
    (a : CutInterval (K 0) × Over (⦋l⦌ : SimplexCategory)) : Set (TotalInf 1 a.2.left.len) :=
  TotalInf.map a.2.hom.toOrderHom ⁻¹' piece p S a.1.first a.1.last

/-- The maps of the ambient spaces preserve the pieces. -/
theorem mapsTo_pieceAt (p : StablePBordTuple n 1 m K l) (S : Set (Fin m))
    {a b : CutInterval (K 0) × Over (⦋l⦌ : SimplexCategory)} (f : a ⟶ b) :
    MapsTo ((ambientFunctor (K 0) l).map f) (pieceAt p S a) (pieceAt p S b) := by
  intro (x : TotalInf 1 a.2.left.len) (hx : TotalInf.map a.2.hom.toOrderHom x ∈ piece p S _ _)
  show TotalInf.map b.2.hom.toOrderHom (TotalInf.map f.2.left.toOrderHom x) ∈
    piece p S b.1.first b.1.last
  have hw : b.2.hom.toOrderHom ∘ f.2.left.toOrderHom = a.2.hom.toOrderHom :=
    congrArg (fun φ : a.2.left ⟶ ⦋l⦌ => ⇑φ.toOrderHom) (Over.w f.2)
  have e : TotalInf.map b.2.hom.toOrderHom (TotalInf.map f.2.left.toOrderHom x) =
      TotalInf.map a.2.hom.toOrderHom x := by
    rw [← hw]
    exact Prod.ext rfl (Prod.ext rfl (ExtSimplex.map_comp _ _ _).symm)
  rw [e]
  exact piece_mono p S (leOfHom f.1).1 (leOfHom f.1).2 hx

/-- **The diagram of spaces of a simplex** of the bordism category: the pieces between the cuts,
over all simplices of `Δ[l]`. -/
def piecesFunctor (p : StablePBordTuple n 1 m K l) (S : Set (Fin m)) :
    CutInterval (K 0) × Over (⦋l⦌ : SimplexCategory) ⥤ TopCat.{0} :=
  subspaceFunctor (ambientFunctor (K 0) l) (pieceAt p S) (mapsTo_pieceAt p S)

/-- The diagram of a pulled back simplex is the diagram restricted along the map of simplices. -/
theorem piecesFunctor_spatial {l' : ℕ} (f : (⦋l'⦌ : SimplexCategory) ⟶ ⦋l⦌)
    (p : StablePBordTuple n 1 m K l) (S : Set (Fin m)) :
    piecesFunctor (p.spatial f.toOrderHom) S =
      Functor.prod (𝟭 (CutInterval (K 0))) (Over.map f) ⋙ piecesFunctor p S := by
  refine subspaceFunctor_congr (E := ambientFunctor (K 0) l')
    (A' := fun a => pieceAt p S (a.1, (Over.map f).obj a.2))
    (hA' := fun {a b} h => mapsTo_pieceAt p S
      ((Functor.prod (𝟭 (CutInterval (K 0))) (Over.map f)).map h)) fun a => ?_
  ext x
  rw [pieceAt, piece_spatial]
  show TotalInf.map f.toOrderHom (TotalInf.map a.2.hom.toOrderHom x) ∈
      piece p S a.1.first a.1.last ↔
    TotalInf.map (a.2.hom ≫ f).toOrderHom x ∈ piece p S a.1.first a.1.last
  rw [show TotalInf.map (a.2.hom ≫ f).toOrderHom x =
    TotalInf.map f.toOrderHom (TotalInf.map a.2.hom.toOrderHom x) from
      Prod.ext rfl (Prod.ext rfl (ExtSimplex.map_comp a.2.hom.toOrderHom f.toOrderHom x.2.2))]

/-- The diagram of a simplex with selected cuts is the diagram restricted to the selected
cuts. -/
theorem piecesFunctor_reindex (g : ∀ i : Fin 1, Fin (K' i + 1) →o Fin (K i + 1))
    (p : StablePBordTuple n 1 m K l) (S : Set (Fin m)) :
    piecesFunctor (p.reindex g) S =
      Functor.prod (CutInterval.reindex (g 0)).monotone.functor
        (𝟭 (Over (⦋l⦌ : SimplexCategory))) ⋙ piecesFunctor p S := by
  refine subspaceFunctor_congr (E := ambientFunctor (K' 0) l)
    (A' := fun a => pieceAt p S (CutInterval.reindex (g 0) a.1, a.2))
    (hA' := fun {a b} h => mapsTo_pieceAt p S
      ((Functor.prod (CutInterval.reindex (g 0)).monotone.functor
        (𝟭 (Over (⦋l⦌ : SimplexCategory)))).map h)) fun a => ?_
  simp only [pieceAt, piece_reindex]
  rfl

/-- Unions of entries do not change the diagram of the entries joined. -/
theorem piecesFunctor_gamma {m' : ℕ} (f : Fin (m + 1) → Fin (m' + 1))
    (p : StablePBordTuple n 1 m K l) (S : Set (Fin m')) :
    piecesFunctor (p.gamma f) S = piecesFunctor p {β | ∃ γ ∈ S, f β.succ = γ.succ} := by
  refine subspaceFunctor_congr (E := ambientFunctor (K 0) l)
    (A' := pieceAt p {β | ∃ γ ∈ S, f β.succ = γ.succ}) fun a => ?_
  simp only [pieceAt, piece_gamma]
  rfl

end IntegralTransform.Surface
