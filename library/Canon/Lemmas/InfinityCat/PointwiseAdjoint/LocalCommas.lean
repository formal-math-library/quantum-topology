import Canon.Lemmas.InfinityCat.MarkedDescent.Homotopy
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.CommaSquares
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.TriplesExtends
import Canon.Lemmas.InfinityCat.PresentableAlgebras.OverObjects

/-!
# The comma categories of restriction of sections over the simplices of the base

Let `q : X ⟶ S` be a coCartesian fibration, `v : K ⟶ S`, `z : Z ⟶ K` and `d` a coCartesian
section over `z ≫ v`.  Over a map `σ : L ⟶ K` the arrows out of `L` and the triples with a point
of `Z` over the end give restriction from sections over the arrows to sections over the triples,
and so the comma category over the pullback of `d`: the objects are families, indexed by the
points of `L`, of sections on the slices with an arrow to `d` on the commas, the pointwise data of
a right Kan extension.  It is functorial in `L` and restriction from a simplex to a left horn is
a trivial fibration.

## Main definitions and results

* `InfinityCat.LocalComma.comma`, `InfinityCat.LocalComma.map`.
* `InfinityCat.LocalComma.trivialFibrations_map_horn`: the case of a left horn.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MorphismProperty SSet.ArrowRetraction

noncomputable section

namespace InfinityCat

namespace MarkedPair

variable {X S C K : SSet.{u}} {q : X ⟶ S}

/-- Restrictions along equal maps are equal. -/
theorem restriction_congr {u : C ⟶ S} {v : K ⟶ S} {r r' : C ⟶ K} (h : r ≫ v = u)
    (h' : r' ≫ v = u) (e : r = r') : restriction q r h = restriction q r' h' := by
  subst e
  rfl

/-- A composite of restrictions is the restriction along the composite. -/
theorem restriction_comp_eq {D : SSet.{u}} {u : D ⟶ S} {w : C ⟶ S} {v : K ⟶ S} {r : C ⟶ K}
    {r' : D ⟶ C} (h : r ≫ v = w) (h' : r' ≫ w = u) {r'' : D ⟶ K} (h'' : r'' ≫ v = u)
    (e : r' ≫ r = r'') : restriction q r h ≫ restriction q r' h' = restriction q r'' h'' :=
  (restriction_comp h h').trans (restriction_congr _ _ e)

/-- The value of a composite of restrictions. -/
theorem restriction_app_app {D : SSet.{u}} {u : D ⟶ S} {w : C ⟶ S} {v : K ⟶ S} {r : C ⟶ K}
    {r' : D ⟶ C} (h : r ≫ v = w) (h' : r' ≫ w = u) {r'' : D ⟶ K} (h'' : r'' ≫ v = u)
    (e : r' ≫ r = r'') (x : (sectionsOver q v) _⦋0⦌) :
    (restriction q r' h').app _ ((restriction q r h).app _ x) =
      (restriction q r'' h'').app _ x := by
  rw [← restriction_comp_eq h h' h'' e]
  rfl

end MarkedPair

open MarkedPair

namespace LocalComma

variable {X S K Z L L' L'' : SSet.{u}}

/-- A triple as the arrow out of its point with the image of its end. -/
def toSlice (σ : L ⟶ K) (z : Z ⟶ K) : arrowTriples σ z ⟶ arrowTriples σ (𝟙 K) :=
  triplesLift σ (𝟙 K) (triplePoint σ z) (tripleArrow σ z) (tripleEnd σ z ≫ z)
    (triplePoint_comp σ z) (by rw [Category.comp_id]; exact tripleArrow_comp σ z)

/-- The arrow of a triple ends at the image of its end. -/
theorem toSlice_end (σ : L ⟶ K) (z : Z ⟶ K) :
    toSlice σ z ≫ tripleEnd σ (𝟙 K) = tripleEnd σ z ≫ z :=
  triplesLift_end _ _ _ _ _ _ _

/-- The arrows of triples are natural. -/
theorem toSlice_naturality (k : L' ⟶ L) {σ : L ⟶ K} {σ' : L' ⟶ K} (hk : k ≫ σ = σ')
    (z : Z ⟶ K) :
    arrowTriplesMap k hk z ≫ toSlice σ z = toSlice σ' z ≫ arrowTriplesMap k hk (𝟙 K) := by
  apply triples_ext <;>
    simp only [toSlice, arrowTriplesMap, Category.assoc, triplesLift_point, triplesLift_arrow,
      triplesLift_end, triplesLift_point_assoc, triplesLift_end_assoc]

variable (q : X ⟶ S) (v : K ⟶ S) (z : Z ⟶ K) (d : (sectionsOver q (z ≫ v)) _⦋0⦌)

/-- Restriction from the sections on the arrows out of `L` to those on the triples. -/
@[reducible] def localRestrict (σ : L ⟶ K) :
    sectionsOver q (tripleEnd σ (𝟙 K) ≫ v) ⟶ sectionsOver q (tripleEnd σ z ≫ z ≫ v) :=
  restriction q (toSlice σ z) (by rw [← Category.assoc, toSlice_end, Category.assoc])

/-- The pullback of `d` to the triples. -/
@[reducible] def localValue (σ : L ⟶ K) : (sectionsOver q (tripleEnd σ z ≫ z ≫ v)) _⦋0⦌ :=
  (restriction q (tripleEnd σ z) rfl).app _ d

/-- The sections on the arrows out of `L` with an arrow to `d` on the triples. -/
@[reducible] def comma (σ : L ⟶ K) : SSet.{u} :=
  overObjects (localRestrict q v z σ) (localValue q v z d σ)

/-- Restriction of sections on arrows. -/
@[reducible] def sliceMap (k : L' ⟶ L) {σ : L ⟶ K} {σ' : L' ⟶ K} (hk : k ≫ σ = σ') :
    sectionsOver q (tripleEnd σ (𝟙 K) ≫ v) ⟶ sectionsOver q (tripleEnd σ' (𝟙 K) ≫ v) :=
  restriction q (arrowTriplesMap k hk (𝟙 K)) (by rw [← Category.assoc, arrowTriplesMap_end])

/-- Restriction of sections on triples. -/
@[reducible] def tripleMap (k : L' ⟶ L) {σ : L ⟶ K} {σ' : L' ⟶ K} (hk : k ≫ σ = σ') :
    sectionsOver q (tripleEnd σ z ≫ z ≫ v) ⟶ sectionsOver q (tripleEnd σ' z ≫ z ≫ v) :=
  restriction q (arrowTriplesMap k hk z) (by rw [← Category.assoc, arrowTriplesMap_end])

/-- The comma categories are functorial in the simplicial set over the base. -/
def map (k : L' ⟶ L) {σ : L ⟶ K} {σ' : L' ⟶ K} (hk : k ≫ σ = σ') :
    comma q v z d σ ⟶ comma q v z d σ' :=
  overObjects.mapSquare (sliceMap q v k hk) (tripleMap q v z k hk)
    (((restriction_comp _ _)).trans ((restriction_congr _ _ (toSlice_naturality k hk z)).trans
      (restriction_comp _ _).symm))
    (restriction_app_app _ _ rfl (arrowTriplesMap_end k hk z) d)

variable {q v z d}

/-- The comma categories are functorial. -/
theorem map_comp (k' : L'' ⟶ L') (k : L' ⟶ L) {σ : L ⟶ K} {σ' : L' ⟶ K} {σ'' : L'' ⟶ K}
    (hk' : k' ≫ σ' = σ'') (hk : k ≫ σ = σ') {k'' : L'' ⟶ L} (hk'' : k'' ≫ σ = σ'')
    (e : k' ≫ k = k'') :
    map q v z d k hk ≫ map q v z d k' hk' = map q v z d k'' hk'' := by
  subst e
  exact overObjects.mapSquare_comp _ _ _ _
    (restriction_comp_eq _ _ _ (arrowTriplesMap_comp _ _ _ _ _))
    (restriction_comp_eq _ _ _ (arrowTriplesMap_comp _ _ _ _ _))

/-- The identity acts as the identity. -/
theorem map_eq_id {σ : L ⟶ K} (k : L ⟶ L) (hk : k ≫ σ = σ) (e : k = 𝟙 L) :
    map q v z d k hk = 𝟙 _ :=
  overObjects.mapSquare_eq_id _ _
    ((restriction_congr _ (Category.id_comp _) (arrowTriplesMap_id _ hk e _)).trans
      (restriction_id q _))
    ((restriction_congr _ (Category.id_comp _) (arrowTriplesMap_id _ hk e _)).trans
      (restriction_id q _))

/-- The comma categories are quasicategories. -/
theorem quasicategory_comma (hq : InnerFibration q) (σ : L ⟶ K) :
    Quasicategory (comma q v z d σ) := by
  have := quasicategory_sectionsOver hq (tripleEnd σ (𝟙 K) ≫ v)
  have := quasicategory_sectionsOver hq (tripleEnd σ z ≫ z ≫ v)
  exact quasicategory_overObjects _ _

/-- **Restriction to a left horn is a trivial fibration.** -/
theorem trivialFibrations_map_horn [Quasicategory S] [Quasicategory K]
    (hq : IsCoCartesianFibration q) {n : ℕ} (k : Fin (n + 2)) (hk : k < Fin.last (n + 1))
    {σ : (Δ[n + 1] : SSet.{u}) ⟶ K}
    {σ' : ((Λ[n + 1, k] : (Δ[n + 1] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ K}
    (hσ : (Λ[n + 1, k] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι ≫ σ = σ') :
    trivialFibrations (map q v z d _ hσ) :=
  overObjects.trivialFibrations_mapSquare
    (trivialFibrations_restriction_triples hq k hk σ (𝟙 K) v hσ)
    (trivialFibrations_restriction_triples hq k hk σ z (z ≫ v) hσ)

end LocalComma

end InfinityCat
