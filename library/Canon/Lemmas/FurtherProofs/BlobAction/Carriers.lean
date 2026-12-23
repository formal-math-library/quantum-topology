/-
Functors on regions that are carried into each other by the simplices of a simplicial group.
-/
import Canon.Lemmas.FurtherProofs.BlobAction.HomotopyColimit
import Canon.Lemmas.FurtherProofs.BlobAction.StrictModule
import Mathlib.Algebra.Category.Grp.Basic

/-!
# Regions carried by a simplicial group

Let `G` be a simplicial group, for example of families of homeomorphisms of a space, and let some
simplices of `G` carry regions of the space into other regions.  A region `v` together with a
simplex `g` of `G` is thought of as the moved region `g v`.  A functor on the regions and on the
simplices that carry them gives a functor on the moved regions over each simplex.  Its homotopy
colimits form a simplicial complex on which `G` acts strictly.

## Main definitions

* `FurtherProofs.BlobAction.Carriers`: functors on regions and simplices that carry them.
* `FurtherProofs.BlobAction.Carriers.Place`: the moved regions.
* `FurtherProofs.BlobAction.Carriers.coefficients`: the functor on the moved regions.
-/

open CategoryTheory Opposite Simplicial

universe u v w

noncomputable section

namespace FurtherProofs.BlobAction

/-- A functor with values in complexes on regions and on the simplices of a simplicial group that
carry them into other regions.  The value on a simplex does not depend on the simplicial
operators. -/
structure Carriers (k : Type u) [CommRing k] (G : SimplicialObject GrpCat.{v}) (K : Type v) where
  /-- A simplex carries a region into another one. -/
  Carries : ∀ {n : SimplexCategoryᵒᵖ}, G.obj n → K → K → Prop
  carries_one : ∀ (n : SimplexCategoryᵒᵖ) (v : K), Carries (1 : G.obj n) v v
  carries_mul : ∀ {n : SimplexCategoryᵒᵖ} {g h : G.obj n} {a b c : K},
    Carries g a b → Carries h b c → Carries (h * g) a c
  carries_map : ∀ {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) {g : G.obj m} {a b : K},
    Carries g a b → Carries (G.map θ g) a b
  /-- The module of a region in each degree. -/
  X : ℕ → K → ModuleCat.{max v w} k
  /-- The differential. -/
  d : ∀ (i : ℕ) (a : K), X (i + 1) a →ₗ[k] X i a
  d_d : ∀ (i : ℕ) (a : K) (x : X (i + 2) a), d i a (d (i + 1) a x) = 0
  /-- The map given by a simplex that carries one region into another. -/
  push : ∀ (i : ℕ) {n : SimplexCategoryᵒᵖ} {g : G.obj n} {a b : K},
    Carries g a b → (X i a →ₗ[k] X i b)
  push_one : ∀ (i : ℕ) {n : SimplexCategoryᵒᵖ} {a : K} (h : Carries (1 : G.obj n) a a) (x : X i a),
    push i h x = x
  push_mul : ∀ (i : ℕ) {n : SimplexCategoryᵒᵖ} {g g' : G.obj n} {a b c : K} (h : Carries g a b)
    (h' : Carries g' b c) (x : X i a), push i h' (push i h x) = push i (carries_mul h h') x
  push_map : ∀ (i : ℕ) {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) {g : G.obj m} {a b : K}
    (h : Carries g a b) (x : X i a), push i (carries_map θ h) x = push i h x
  d_push : ∀ (i : ℕ) {n : SimplexCategoryᵒᵖ} {g : G.obj n} {a b : K} (h : Carries g a b)
    (x : X (i + 1) a), d i b (push (i + 1) h x) = push i h (d i a x)

namespace Carriers

variable {k : Type u} [CommRing k] {G : SimplicialObject GrpCat.{v}} {K : Type v}
  (C : Carriers.{u, v, w} k G K)

/-- A region together with a simplex that moves it. -/
@[ext]
structure Place (C : Carriers.{u, v, w} k G K) (n : SimplexCategoryᵒᵖ) where
  /-- The simplex. -/
  simplex : G.obj n
  /-- The region. -/
  region : K

instance (n : SimplexCategoryᵒᵖ) : Preorder (C.Place n) where
  le p q := C.Carries (q.simplex⁻¹ * p.simplex) p.region q.region
  le_refl p := by
    rw [inv_mul_cancel]
    exact C.carries_one n _
  le_trans p q r h h' := by
    have := C.carries_mul h h'
    rwa [mul_assoc, mul_inv_cancel_left] at this

theorem le_def {n : SimplexCategoryᵒᵖ} {p q : C.Place n} :
    p ≤ q ↔ C.Carries (q.simplex⁻¹ * p.simplex) p.region q.region :=
  Iff.rfl

theorem push_congr (i : ℕ) {n : SimplexCategoryᵒᵖ} {g g' : G.obj n} {a b : K} (e : g = g')
    (h : C.Carries g a b) (h' : C.Carries g' a b) (x : C.X i a) : C.push i h x = C.push i h' x := by
  subst e
  rfl

theorem push_inv_mul (i : ℕ) {n : SimplexCategoryᵒᵖ} {g g' : G.obj n} (e : g = g') {a : K}
    (h : C.Carries (g'⁻¹ * g) a a) (x : C.X i a) : C.push i h x = x := by
  subst e
  exact (C.push_congr i (inv_mul_cancel g) h (C.carries_one n a) x).trans (C.push_one i _ x)

/-- The functor on the moved regions. -/
def coefficients (n : SimplexCategoryᵒᵖ) : Coefficients.{u, v, w} k (C.Place n) where
  X i p := C.X i p.region
  res i _ _ h := C.push i h
  d i p := C.d i p.region
  res_self i _ h x := C.push_inv_mul i rfl h x
  res_res i p q r h h' x := (C.push_mul i h h' x).trans
    (C.push_congr i (by rw [mul_assoc, mul_inv_cancel_left]) _ _ x)
  d_res i _ _ h x := C.d_push i h x
  d_d i p x := C.d_d i p.region x

/-- A simplicial operator on moved regions. -/
def mapPlace {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) : C.Place m →o C.Place n where
  toFun p := ⟨G.map θ p.simplex, p.region⟩
  monotone' p q h := by
    have := C.carries_map θ (C.le_def.1 h)
    rwa [map_mul, map_inv] at this

/-- A simplicial operator, with the identity on the values of the functor. -/
def mapHom {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) :
    CoefficientsHom (C.coefficients m) (C.coefficients n) (C.mapPlace θ) where
  app i p := (LinearMap.id : C.X i p.region →ₗ[k] C.X i p.region)
  res_app i p q h x := (C.push_congr i (by rw [map_mul, map_inv]; rfl) _
    (C.carries_map θ (C.le_def.1 h)) x).trans (C.push_map i θ _ x)
  d_app i p x := rfl

/-- Moving regions by a simplex. -/
def mulPlace {n : SimplexCategoryᵒᵖ} (g : G.obj n) : C.Place n →o C.Place n where
  toFun p := ⟨g * p.simplex, p.region⟩
  monotone' p q h := by
    rw [C.le_def, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    exact h

/-- Moving regions by a simplex, with the identity on the values of the functor. -/
def mulHom {n : SimplexCategoryᵒᵖ} (g : G.obj n) :
    CoefficientsHom (C.coefficients n) (C.coefficients n) (C.mulPlace g) where
  app i p := (LinearMap.id : C.X i p.region →ₗ[k] C.X i p.region)
  res_app i p q h x := C.push_congr i (show (g * q.simplex)⁻¹ * (g * p.simplex) = _ by
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]) _ _ x
  d_app i p x := rfl

section Model

variable (U : Set K) {t : K} (ht : ∀ {n : SimplexCategoryᵒᵖ} (g : G.obj n) (a : K), C.Carries g a t)

/-- The moved regions in `U`. -/
def places (n : SimplexCategoryᵒᵖ) : Set (C.Place n) := {p | p.region ∈ U}

/-- The largest moved region. -/
def top (t : K) (n : SimplexCategoryᵒᵖ) : C.Place n := ⟨1, t⟩

include ht in
theorem le_top {n : SimplexCategoryᵒᵖ} (p : C.Place n) : p ≤ C.top t n := ht _ _

theorem mapPlace_mem {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) :
    ∀ p ∈ C.places U m, C.mapPlace θ p ∈ C.places U n := fun _ h => h

theorem mulPlace_mem {n : SimplexCategoryᵒᵖ} (g : G.obj n) :
    ∀ p ∈ C.places U n, C.mulPlace g p ∈ C.places U n := fun _ h => h

/-- The homotopy colimit over the moved regions in `U`. -/
abbrev modelObj (t : K) (n : SimplexCategoryᵒᵖ) : ChainComplex (ModuleCat.{max v w} k) ℕ :=
  (C.coefficients n).hocolim (C.places U n) (C.top t n)

/-- A simplicial operator on the homotopy colimits. -/
def modelMap {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) : C.modelObj U t m ⟶ C.modelObj U t n :=
  (C.mapHom θ).hocolim (C.mapPlace_mem U θ) (C.le_top ht _)

/-- The action of a simplex on the homotopy colimits. -/
def modelMul {n : SimplexCategoryᵒᵖ} (g : G.obj n) : C.modelObj U t n ⟶ C.modelObj U t n :=
  (C.mulHom g).hocolim (C.mulPlace_mem U g) (C.le_top ht _)

/-- A map of moved regions that does not change them induces the identity. -/
theorem hocolim_eq_id {n : SimplexCategoryᵒᵖ} {f : C.Place n →o C.Place n}
    (φ : CoefficientsHom (C.coefficients n) (C.coefficients n) f)
    (hf : ∀ p ∈ C.places U n, f p ∈ C.places U n) (hV : f (C.top t n) ≤ C.top t n)
    (h : ∀ p, f p = p)
    (hφ : ∀ i p x, (C.coefficients n).res i (h p).le (φ.app i p x) = x) :
    φ.hocolim hf hV = 𝟙 _ :=
  (CoefficientsHom.hocolim_congr φ (CoefficientsHom.id _) hf (fun _ h => h) h hφ hV le_rfl).trans
    (CoefficientsHom.hocolim_id _ _)

theorem modelMap_id (n : SimplexCategoryᵒᵖ) : C.modelMap U ht (𝟙 n) = 𝟙 _ := by
  have e (g : G.obj n) : G.map (𝟙 n) g = g := by rw [G.map_id]; rfl
  exact C.hocolim_eq_id U (C.mapHom (𝟙 n)) _ _ (fun p => Place.ext (e p.simplex) rfl)
    fun i p x => C.push_inv_mul i (e p.simplex) _ x

theorem modelMul_one (n : SimplexCategoryᵒᵖ) : C.modelMul U ht (1 : G.obj n) = 𝟙 _ :=
  C.hocolim_eq_id U (C.mulHom 1) _ _ (fun p => Place.ext (one_mul p.simplex) rfl)
    fun i p x => C.push_inv_mul i (one_mul p.simplex) _ x

/-- Equal maps of moved regions, one of them a composite. -/
theorem hocolim_eq_comp {l m n : SimplexCategoryᵒᵖ} {f : C.Place l →o C.Place m}
    {f' : C.Place m →o C.Place n} {f'' : C.Place l →o C.Place n}
    (φ : CoefficientsHom (C.coefficients l) (C.coefficients m) f)
    (φ' : CoefficientsHom (C.coefficients m) (C.coefficients n) f')
    (φ'' : CoefficientsHom (C.coefficients l) (C.coefficients n) f'')
    (hf : ∀ p ∈ C.places U l, f p ∈ C.places U m) (hf' : ∀ p ∈ C.places U m, f' p ∈ C.places U n)
    (hf'' : ∀ p ∈ C.places U l, f'' p ∈ C.places U n) (h : ∀ p, f'' p = f' (f p))
    (hφ : ∀ i p x, (C.coefficients n).res i (h p).le (φ''.app i p x) =
      φ'.app i (f p) (φ.app i p x)) :
    φ''.hocolim hf'' (C.le_top ht _) = φ.hocolim (V := C.top t l) hf (C.le_top ht _) ≫
      φ'.hocolim (V := C.top t m) (V' := C.top t n) hf' (C.le_top ht _) :=
  (CoefficientsHom.hocolim_congr φ'' (φ.comp φ') hf'' (fun p hp => hf' _ (hf p hp)) h hφ
    (C.le_top ht _) (C.le_top ht _)).trans
      (CoefficientsHom.hocolim_comp φ φ' hf hf' _ (C.le_top ht _) (C.le_top ht _) (C.le_top ht _))

theorem modelMap_comp {l m n : SimplexCategoryᵒᵖ} (θ : l ⟶ m) (θ' : m ⟶ n) :
    C.modelMap U ht (θ ≫ θ') = C.modelMap U ht θ ≫ C.modelMap U ht θ' := by
  have e (g : G.obj l) : G.map (θ ≫ θ') g = G.map θ' (G.map θ g) := by rw [G.map_comp]; rfl
  exact C.hocolim_eq_comp U ht (C.mapHom θ) (C.mapHom θ') (C.mapHom (θ ≫ θ')) _ _ _
    (fun p => Place.ext (e p.simplex) rfl) fun i p x => C.push_inv_mul i (e p.simplex) _ x

theorem modelMul_mul {n : SimplexCategoryᵒᵖ} (g h : G.obj n) :
    C.modelMul U ht (g * h) = C.modelMul U ht h ≫ C.modelMul U ht g :=
  C.hocolim_eq_comp U ht (C.mulHom h) (C.mulHom g) (C.mulHom (g * h)) _ _ _
    (fun p => Place.ext (mul_assoc g h p.simplex) rfl)
    fun i p x => C.push_inv_mul i (mul_assoc g h p.simplex) _ x

theorem modelMul_map {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) (g : G.obj m) :
    C.modelMul U ht g ≫ C.modelMap U ht θ = C.modelMap U ht θ ≫ C.modelMul U ht (G.map θ g) :=
  (CoefficientsHom.hocolim_comp (C.mulHom g) (C.mapHom θ) (C.mulPlace_mem U g) (C.mapPlace_mem U θ)
    (fun p hp => C.mapPlace_mem U θ _ (C.mulPlace_mem U g p hp)) (C.le_top ht _) (C.le_top ht _)
    (C.le_top ht _)).symm.trans
      (C.hocolim_eq_comp U ht (C.mapHom θ) (C.mulHom (G.map θ g)) ((C.mulHom g).comp (C.mapHom θ))
        _ _ _ (fun p => Place.ext (map_mul _ g p.simplex) rfl)
          fun i p x => C.push_inv_mul i (map_mul _ g p.simplex) _ x)

/-- The **strict model**: the homotopy colimits over the moved regions, as a simplicial complex. -/
def model : SimplicialObject (ChainComplex (ModuleCat.{max v w} k) ℕ) where
  obj := C.modelObj U t
  map := C.modelMap U ht
  map_id := C.modelMap_id U ht
  map_comp := C.modelMap_comp U ht

end Model

/-- The simplicial group acts strictly on the strict model. -/
def modelAction {k : Type (max v w)} [CommRing k] {G : SimplicialObject GrpCat.{v}} {K : Type v}
    (C : Carriers.{max v w, v, w} k G K) (U : Set K) {t : K}
    (ht : ∀ {n : SimplexCategoryᵒᵖ} (g : G.obj n) (a : K), C.Carries g a t) :
    StrictAction.{v, w} (G ⋙ forget₂ GrpCat MonCat) (C.model U ht) where
  act n :=
    { toFun g := C.modelMul U ht g
      map_one' := C.modelMul_one U ht n
      map_mul' g h := C.modelMul_mul U ht g h }
  act_map θ g := C.modelMul_map U ht θ g

end Carriers

end FurtherProofs.BlobAction

end
