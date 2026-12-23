import Canon.HigherCat.MoritaGamma
import Canon.HigherCat.Truncation
import Canon.Lemmas.HigherCat.AlgGammaNerve
import Canon.Lemmas.HigherCat.AlgGammaTrivial
import Canon.Lemmas.HigherCat.AlgRowsConst
import Canon.Lemmas.HigherCat.ConstantSegal
import Canon.Lemmas.HigherCat.PointCompletion
import Canon.Lemmas.HigherCat.SegalSpaceIso
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.InfinityCat.PointedObjects

/-!
# Morita objects of rows: first examples

Rows present the `Γ`-object of their chains of maps.  The trivial rows, constant at the
identity of `N(Fin_*)`, present the constant `Γ`-object at the point, whose Morita category
and pointed Morita category are again the point.  The rows constant at a partial order with
finite meets, taken with the meet as tensor product, have the point as pointed Morita
`Γ`-object: the unit is the only pointed object.  A Morita `Γ`-object of a symmetric monoidal
infinity-category `q` is a Morita `Γ`-object of the rows constant at `q`.

## Main results

* `HigherCat.isRowPresentation_of_isAlgRows`: rows present their `Γ`-object of chains of maps.
* `HigherCat.isMoritaGamma_iff_isMoritaRows_constRows_zero`: the link with Morita `Γ`-objects.
* `HigherCat.isMoritaRows_id_const_point`, `HigherCat.isEvenHigherMoritaGamma_const_point`,
  `HigherCat.isPointedMoritaGamma_const_point`: the point.
* `HigherCat.isPointedMoritaRows_meet_const_point`: partial orders with finite meets.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace HigherCat

open InfinityCat

variable {n m : ℕ} {V : SSet.{u}}

/-- Rows of symmetric monoidal infinity-categories present the `Γ`-object of their chains of
maps, the composite algebras with no multiplication. -/
theorem isRowPresentation_of_isAlgRows {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
    {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}
    (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l))
    {S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1 + m)} (h : IsAlgRows π 0 S) :
    IsRowPresentation π S :=
  ⟨hπ, S, S, 𝟙 S, 𝟙 S, h, fun _ _ => ⟨isWeakEquivalence_id _, isWeakEquivalence_id _⟩⟩

/-- With no further direction, a Morita `Γ`-object of a symmetric monoidal infinity-category
`q` is a Morita `Γ`-object of the rows constant at `q`. -/
theorem isMoritaRows_constRows_zero_of_isMoritaGamma {q : V ⟶ NFin.{u}} {n : ℕ}
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (h : IsMoritaGamma q n B) :
    IsMoritaRows (constRows 0 q) n B := by
  obtain ⟨-, hg, Y, i, hY, hi⟩ := h
  exact ⟨hg, Y, i, (isAlgRows_constRows_zero_iff q n Y).2 hY, hi⟩

/-- With no further direction, a functor is a Morita `Γ`-object of a symmetric monoidal
infinity-category `q` exactly when it is a Morita `Γ`-object of the rows constant at `q`. -/
theorem isMoritaGamma_iff_isMoritaRows_constRows_zero (q : V ⟶ NFin.{u})
    [hq : InfinityCat.IsSymmetricMonoidal q] (n : ℕ)
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) :
    IsMoritaGamma q n B ↔ IsMoritaRows (constRows 0 q) n B := by
  refine ⟨isMoritaRows_constRows_zero_of_isMoritaGamma, ?_⟩
  rintro ⟨hg, Y, i, hY, hi⟩
  exact ⟨hq, hg, Y, i, (isAlgRows_constRows_zero_iff q n Y).1 hY, hi⟩

/-- The values of a Morita `Γ`-object of rows are complete fold Segal spaces. -/
theorem IsMoritaRows.isCompleteNFoldSegal_obj {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
    {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)} (h : IsMoritaRows π n B)
    (k : SegalGamma) : IsCompleteNFoldSegal (B.obj k) := by
  obtain ⟨-, Y, i, -, hi⟩ := h
  exact (hi k).2.1

/-! ### The trivial rows -/

/-- For the rows constant at the identity of `N(Fin_*)`, the `Γ`-object of composite algebras
is the constant `Γ`-object at the point. -/
theorem isAlgRows_id_const_point (n m : ℕ) :
    IsAlgRows (constRows m (𝟙 NFin.{u})) n ((Functor.const SegalGamma).obj
      (NUpleSimplicialSpace.const (n + 1 + m) (Δ[0] : SSet.{u}))) :=
  isAlgRows_constRows (isAlgGamma_id_const_point.{u} (n := n)) m

/-- The rows constant at the identity of `N(Fin_*)` present the constant `Γ`-object at the
point: the trivial symmetric monoidal higher category. -/
theorem isRowPresentation_id_const_point (m : ℕ) :
    IsRowPresentation (constRows m (𝟙 NFin.{u})) ((Functor.const SegalGamma).obj
      (NUpleSimplicialSpace.const (1 + m) (Δ[0] : SSet.{u}))) :=
  isRowPresentation_of_isAlgRows (fun _ => isSymmetricMonoidal_id) (isAlgRows_id_const_point 0 m)

/-- The constant `Γ`-object at the point is a Morita `Γ`-object of the rows constant at the
identity of `N(Fin_*)`, for every number of multiplications. -/
theorem isMoritaRows_id_const_point (n m : ℕ) :
    IsMoritaRows (constRows m (𝟙 NFin.{u})) n ((Functor.const SegalGamma).obj
      (NUpleSimplicialSpace.const (n + 1 + m) (Δ[0] : SSet.{u}))) :=
  ⟨fun _ r hr => hasGoodRelativeTensorProducts_of_isDeltaOfSymmetric_id r hr, _,
    Functor.whiskerLeft _ (underlyingSegalCounit (n + 1 + m)), isAlgRows_id_const_point n m,
    fun _ => isCompletion_underlyingSegalCounit_const_point (n + 1 + m)⟩

/-- The Morita category of the point, the trivial symmetric monoidal higher category, is the
point, for every number of multiplications. -/
theorem isEvenHigherMoritaGamma_const_point (n m : ℕ) :
    IsEvenHigherMoritaGamma ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const (1 + m) (Δ[0] : SSet.{u}))) n
      ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const (n + 1 + m) (Δ[0] : SSet.{u}))) :=
  ⟨_, constRows m (𝟙 NFin.{u}), isRowPresentation_id_const_point m,
    isMoritaRows_id_const_point n m⟩

/-- The identity of `N(Fin_*)` is its own symmetric monoidal infinity-category of pointed
objects. -/
theorem isPointedObjects_id_id : IsPointedObjects (𝟙 NFin.{u}) (𝟙 NFin.{u}) (𝟙 NFin.{u}) :=
  (isPointedObjects_id_iff _).2 exists_unit_id

/-- The pointed Morita category of the point, the trivial symmetric monoidal higher category,
is the point, for every number of multiplications. -/
theorem isPointedMoritaGamma_const_point (n m : ℕ) :
    IsPointedMoritaGamma ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const (1 + m) (Δ[0] : SSet.{u}))) n
      ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const (n + 1 + m) (Δ[0] : SSet.{u}))) :=
  ⟨_, _, constRows m (𝟙 NFin.{u}), constRows m (𝟙 NFin.{u}), 𝟙 _,
    isRowPresentation_id_const_point m, fun _ => isPointedObjects_id_id,
    isMoritaRows_id_const_point n m⟩

/-! ### Partial orders with finite meets: only the unit is pointed -/

/-- For a partial order `L` with finite meets, taken with the meet as tensor product, the
constant `Γ`-object at the point is a pointed Morita `Γ`-object of the rows constant at `L`,
for every number of multiplications: the rows of pointed objects are the trivial rows, since
the unit, the greatest element, is the only pointed object, and it has only one algebra
structure. -/
theorem isPointedMoritaRows_meet_const_point (L : Type u) [SemilatticeInf L] [OrderTop L]
    (n m : ℕ) :
    IsPointedMoritaRows (constRows m (MeetFam.proj L)) (constRows m (𝟙 NFin.{u}))
      ((Functor.const _).map (nerveMap (MeetFam.unitSection L))) n
      ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const (n + 1 + m) (Δ[0] : SSet.{u}))) :=
  ⟨fun _ => MeetFam.isPointedObjects_unitSection L, isMoritaRows_id_const_point n m⟩

end HigherCat
