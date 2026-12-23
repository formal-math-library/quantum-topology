/-
Maps of strict models.
-/
import Canon.Lemmas.FurtherProofs.BlobAction.Carriers
import Canon.Lemmas.FurtherProofs.BlobAction.Prism

/-!
# Maps of strict models

Functors on regions and on the simplices of simplicial groups that carry them are compared by maps
of the simplicial groups, of the regions and of the values.  Such maps induce equivariant maps of
the strict models.

## Main definitions

* `FurtherProofs.BlobAction.Carriers.Hom`: these maps.
* `FurtherProofs.BlobAction.Carriers.Hom.model`: the induced map of the strict models.
-/

open CategoryTheory Opposite Simplicial

universe u v w

noncomputable section

namespace FurtherProofs.BlobAction.Carriers

variable {k : Type u} [CommRing k] {G G' : SimplicialObject GrpCat.{v}} {K K' : Type v}

/-- Maps of functors on regions and on the simplices that carry them, over a map of simplicial
groups. -/
structure Hom (C : Carriers.{u, v, w} k G K) (C' : Carriers.{u, v, w} k G' K') (θ : G ⟶ G') where
  /-- The map of regions. -/
  region : K → K'
  carries : ∀ {n : SimplexCategoryᵒᵖ} {g : G.obj n} {a b : K},
    C.Carries g a b → C'.Carries (θ.app n g) (region a) (region b)
  /-- The maps of the values. -/
  app : ∀ (i : ℕ) (a : K), C.X i a →ₗ[k] C'.X i (region a)
  push_app : ∀ (i : ℕ) {n : SimplexCategoryᵒᵖ} {g : G.obj n} {a b : K} (h : C.Carries g a b)
    (x : C.X i a), C'.push i (carries h) (app i a x) = app i b (C.push i h x)
  d_app : ∀ (i : ℕ) (a : K) (x : C.X (i + 1) a),
    C'.d i (region a) (app (i + 1) a x) = app i a (C.d i a x)

namespace Hom

variable {C : Carriers.{u, v, w} k G K} {C' : Carriers.{u, v, w} k G' K'} {θ : G ⟶ G'}
  (f : C.Hom C' θ)

/-- The map of moved regions. -/
def place (n : SimplexCategoryᵒᵖ) : C.Place n →o C'.Place n where
  toFun p := ⟨θ.app n p.simplex, f.region p.region⟩
  monotone' p q h := by
    have := f.carries (C.le_def.1 h)
    rwa [map_mul, map_inv] at this

/-- The map of the functors on moved regions. -/
def placeHom (n : SimplexCategoryᵒᵖ) :
    CoefficientsHom (C.coefficients n) (C'.coefficients n) (f.place n) where
  app i p := f.app i p.region
  res_app i p q h x := (C'.push_congr i (by rw [map_mul, map_inv]; rfl) _ _ _).trans
    (f.push_app i (C.le_def.1 h) x)
  d_app i p x := f.d_app i p.region x

variable {U : Set K} {U' : Set K'} (hU : ∀ a ∈ U, f.region a ∈ U') {t : K} {t' : K'}
  (ht : ∀ {n : SimplexCategoryᵒᵖ} (g : G.obj n) (a : K), C.Carries g a t)
  (ht' : ∀ {n : SimplexCategoryᵒᵖ} (g : G'.obj n) (a : K'), C'.Carries g a t')

include hU in
theorem place_mem (n : SimplexCategoryᵒᵖ) : ∀ p ∈ C.places U n, f.place n p ∈ C'.places U' n :=
  fun _ h => hU _ h

/-- The map of the strict models. -/
def model : C.model U ht ⟶ C'.model U' ht' where
  app n := (f.placeHom n).hocolim (f.place_mem hU n) (C'.le_top ht' _)
  naturality m n η := by
    have e (g : G.obj m) : θ.app n (G.map η g) = G'.map η (θ.app m g) :=
      congr($(θ.naturality η) g)
    exact CoefficientsHom.hocolim_comp_congr (C.mapHom η) (f.placeHom n) (f.placeHom m)
      (C'.mapHom η) (C.mapPlace_mem U η) (f.place_mem hU n) (f.place_mem hU m)
      (C'.mapPlace_mem U' η) (fun p => Place.ext (e p.simplex) rfl)
      (fun i p x => C'.push_inv_mul i (e p.simplex) _ _) _ _ _ _

/-- The map of the strict models is equivariant. -/
theorem model_mul {n : SimplexCategoryᵒᵖ} (g : G.obj n) :
    C.modelMul U ht g ≫ (f.model hU ht ht').app n =
      (f.model hU ht ht').app n ≫ C'.modelMul U' ht' (θ.app n g) := by
  exact CoefficientsHom.hocolim_comp_congr (C.mulHom g) (f.placeHom n) (f.placeHom n)
    (C'.mulHom (θ.app n g)) (C.mulPlace_mem U g) (f.place_mem hU n) (f.place_mem hU n)
    (C'.mulPlace_mem U' _) (fun p => Place.ext (map_mul _ g p.simplex) rfl)
    (fun i p x => C'.push_inv_mul i (map_mul _ g p.simplex) _ _) _ _ _ _

end Hom

end FurtherProofs.BlobAction.Carriers

end
