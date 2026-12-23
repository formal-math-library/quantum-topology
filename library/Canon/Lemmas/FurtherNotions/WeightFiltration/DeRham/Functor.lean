/-
Functorial cochain complexes of smooth projective varieties.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Algebra.Levels
import Canon.Lemmas.FurtherNotions.WeightFiltration.Hypercovering.Basic
import Canon.Lemmas.FurtherNotions.WeightFiltration.Kaehler.ComponentMap

/-!
# Functorial cochain complexes of smooth projective varieties

A contravariant functor from smooth projective varieties to cochain complexes gives a
semi-cosimplicial cochain complex for each truncated semi-simplicial smooth projective variety,
and natural quasi-isomorphisms give quasi-isomorphisms of these.  A functor of the components of
the varieties and the smooth maps between them gives one of the varieties, by products.

## Main definitions

* `FurtherNotions.WeightFiltration.CochainFunctor k`: functorial cochain complexes.
* `FurtherNotions.WeightFiltration.CochainFunctor.levels F D`: the cochains on the levels of `D`.
* `FurtherNotions.WeightFiltration.CochainFunctor.levelsMap F f`: the pull-back along a map of truncated
  semi-simplicial varieties.
* `FurtherNotions.WeightFiltration.CochainFunctor.Hom F G`: natural maps.
-/

open Module Module.Grassmannian Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

universe u v v' v''

/-- Functorial cochain complexes of smooth projective varieties: a contravariant functor from the
regular maps to the cochain complexes, given by its values on commuting squares. -/
structure CochainFunctor (k : Type u) [CommRing k] where
  /-- The cochains of degree `q`. -/
  X : SmoothProjectiveVariety → ℕ → Type v
  /-- The addition of cochains. -/
  [addCommGroup : ∀ S q, AddCommGroup (X S q)]
  /-- The scalar multiplication of cochains. -/
  [module : ∀ S q, Module k (X S q)]
  /-- The differentials. -/
  d : ∀ S q, X S q →ₗ[k] X S (q + 1)
  /-- The pull-back along a regular map. -/
  map : ∀ {S T : SmoothProjectiveVariety} {f : S.points → T.points}, IsRegularPairMap _ _ f →
    ∀ q, X T q →ₗ[k] X S q
  d_d : ∀ S q x, d S (q + 1) (d S q x) = 0
  map_d : ∀ {S T : SmoothProjectiveVariety} {f : S.points → T.points}
    (hf : IsRegularPairMap _ _ f) q x, map hf (q + 1) (d T q x) = d S q (map hf q x)
  map_map : ∀ {S T T' U : SmoothProjectiveVariety} {f : S.points → T.points}
    {g : T.points → U.points} {f' : S.points → T'.points} {g' : T'.points → U.points}
    (hf : IsRegularPairMap _ _ f) (hg : IsRegularPairMap _ _ g) (hf' : IsRegularPairMap _ _ f')
    (hg' : IsRegularPairMap _ _ g'), (∀ x, g (f x) = g' (f' x)) →
      ∀ q x, map hf q (map hg q x) = map hf' q (map hg' q x)

namespace CochainFunctor

variable {k : Type u} [CommRing k]

instance (F : CochainFunctor.{u, v} k) (S : SmoothProjectiveVariety) (q : ℕ) :
    AddCommGroup (F.X S q) := F.addCommGroup S q

instance (F : CochainFunctor.{u, v} k) (S : SmoothProjectiveVariety) (q : ℕ) :
    Module k (F.X S q) := F.module S q

variable {V : Type} [AddCommGroup V] [Module ℂ V] {a b : ℕ}
  {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)} {m r : ℕ}

/-- The cochains on the levels of a truncated semi-simplicial variety. -/
def levels (F : CochainFunctor.{u, v} k) (D : SmoothTruncation Z m) : CochainLevels.{u, v} k m where
  X p := F.X (D.obj p)
  d p := F.d (D.obj p)
  face p hp i := F.map (D.isRegular_face p hp i)
  d_d p := F.d_d (D.obj p)
  face_d p hp i := F.map_d (D.isRegular_face p hp i)
  face_face p hp i j hij := F.map_map _ _ _ _ (D.face_face p hp i j hij)

variable {V' : Type} [AddCommGroup V'] [Module ℂ V'] {a' b' : ℕ}
  {Z' : Set (Grassmannian ℂ V' a' × Grassmannian ℂ V' b')} {g : Z' → Z} {h : r ≤ m}
  {D : SmoothTruncation Z' r} {E : SmoothTruncation Z m}

/-- The pull-back of cochains along a map of truncated semi-simplicial varieties. -/
def levelsMap (F : CochainFunctor.{u, v} k) (f : TruncationHomOver g h D E) :
    CochainLevels.Hom h (F.levels E) (F.levels D) where
  f p hp := F.map (f.isRegular p hp)
  f_d p hp := F.map_d (f.isRegular p hp)
  f_face p hp i := F.map_map _ _ _ _ fun x => f.face_toFun p hp i x

/-- A **natural map** of functorial cochain complexes. -/
structure Hom (F : CochainFunctor.{u, v} k) (G : CochainFunctor.{u, v'} k) where
  /-- The maps of cochains. -/
  f : ∀ S q, F.X S q →ₗ[k] G.X S q
  f_d : ∀ S q x, f S (q + 1) (F.d S q x) = G.d S q (f S q x)
  f_map : ∀ {S T : SmoothProjectiveVariety} {g : S.points → T.points}
    (hg : IsRegularPairMap _ _ g) q x, f S q (F.map hg q x) = G.map hg q (f T q x)

namespace Hom

variable {F : CochainFunctor.{u, v} k} {G : CochainFunctor.{u, v'} k}
  {G' : CochainFunctor.{u, v''} k}

/-- The composite of two natural maps. -/
def comp (ψ : Hom G G') (φ : Hom F G) : Hom F G' where
  f S q := ψ.f S q ∘ₗ φ.f S q
  f_d S q x := by simp only [LinearMap.comp_apply, φ.f_d, ψ.f_d]
  f_map hg q x := by simp only [LinearMap.comp_apply, φ.f_map, ψ.f_map]

/-- The map of the cochains on the levels. -/
def levels (φ : Hom F G) (D : SmoothTruncation Z m) :
    CochainLevels.Hom le_rfl (F.levels D) (G.levels D) where
  f p hp := φ.f (D.obj ⟨p, hp⟩)
  f_d p hp := φ.f_d (D.obj ⟨p, hp⟩)
  f_face p hp i := φ.f_map (D.isRegular_face p hp i)

/-- Natural maps commute with the pull-backs along maps of truncated semi-simplicial varieties. -/
theorem map_levelsMap (φ : Hom F G) (f : TruncationHomOver g h D E) {n : ℕ}
    (c : (F.levels E).doubleComplex.Cohomology n) :
    (φ.levels D).doubleHom.map n ((F.levelsMap f).doubleHom.map n c) =
      (G.levelsMap f).doubleHom.map n ((φ.levels E).doubleHom.map n c) :=
  DoubleComplex.Hom.map_comm (fun _ q _ => funext fun i => φ.f_map (f.isRegular _ i.down) q _) c

/-- Quasi-isomorphisms of the varieties give one of the double complexes. -/
theorem isQuasiIso_doubleHom (φ : Hom F G) (D : SmoothTruncation Z m)
    (h : ∀ S, IsQuasiIso (F.d S) (G.d S) (φ.f S)) : (φ.levels D).doubleHom.IsQuasiIso :=
  (φ.levels D).isQuasiIso_doubleHom fun _ _ => h _

end Hom

end CochainFunctor

end FurtherNotions.WeightFiltration
