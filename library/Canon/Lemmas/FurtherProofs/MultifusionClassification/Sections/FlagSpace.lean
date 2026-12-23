import Canon.HigherFusion.FusionTwo.Classification.Superspace
import Mathlib.Order.NonemptyFiniteChains
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic

/-!
# The space of flags of a category

The flags of faces of a simplex are the vertices of its second barycentric subdivision. The functors
from them to a category `V` are the simplices of a simplicial set, to which the nerve of `V` maps by
the last vertex.

## Main definitions

* `Flags n`: the flags of faces of the `n`-simplex.
* `flagSpace V`: the simplicial set of functors from flags to `V`.
* `flagSuperspace θ`: its action of `Bℤ/2` for an involution `θ`.
* `toFlagSuperspace θ`: the map from the nerve.
-/

universe v w

open CategoryTheory MonoidalCategory Simplicial Opposite HigherFusion
open PartialOrder (NonemptyFiniteChains)

namespace FurtherProofs.MultifusionClassification

/-- The flags of faces of the `n`-simplex: non-empty chains of non-empty sets of vertices. -/
abbrev Flags (n : ℕ) : Type := NonemptyFiniteChains (NonemptyFiniteChains (Fin (n + 1)))

namespace Flags

/-- The image of flags under a monotone map of vertices. -/
noncomputable abbrev map {m n : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) : Flags m →o Flags n :=
  NonemptyFiniteChains.orderHomMap (NonemptyFiniteChains.orderHomMap f)

/-- The last vertex of the faces of a flag. -/
noncomputable def last (n : ℕ) : Flags n →o Fin (n + 1) where
  toFun x := x.finset.sup' x.nonempty fun c => c.finset.max' c.nonempty
  monotone' _ _ h := Finset.sup'_mono _ h _

/-- The last vertex of the image of a flag. -/
theorem last_map {m n : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) (x : Flags m) :
    last n (map f x) = f (last m x) := by
  have h1 (c : NonemptyFiniteChains (Fin (m + 1))) :
      (c.map f).finset.max' (c.map f).nonempty = f (c.finset.max' c.nonempty) := by
    refine le_antisymm (Finset.max'_le _ _ _ fun y hy => ?_) (Finset.le_max' _ _ ?_)
    · obtain ⟨z, hz, rfl⟩ := (c.mem_map_iff f y).1 hy
      exact f.monotone (Finset.le_max' _ _ hz)
    · exact (c.mem_map_iff f _).2 ⟨_, Finset.max'_mem _ _, rfl⟩
  refine le_antisymm (Finset.sup'_le (map f x).nonempty _ fun d hd => ?_) ?_
  · obtain ⟨c, hc, rfl⟩ := (x.mem_map_iff _ d).1 hd
    exact (h1 c).le.trans (f.monotone (Finset.le_sup' (f := fun c =>
      c.finset.max' c.nonempty) hc))
  · obtain ⟨c, hc, h⟩ := Finset.exists_mem_eq_sup' x.nonempty fun c => c.finset.max' c.nonempty
    change f (x.finset.sup' x.nonempty fun c => c.finset.max' c.nonempty) ≤ _
    rw [h, ← h1]
    exact Finset.le_sup' (f := fun c => c.finset.max' c.nonempty)
      ((x.mem_map_iff (NonemptyFiniteChains.orderHomMap f) _).2 ⟨c, hc, rfl⟩)

/-- The image of a chain under the identity. -/
theorem chains_map_id {X : Type*} [PartialOrder X] (x : NonemptyFiniteChains X) :
    x.map OrderHom.id = x := by
  ext
  simp

/-- The image of a chain under a composite. -/
theorem chains_map_comp {X Y Z : Type*} [PartialOrder X] [PartialOrder Y] [PartialOrder Z]
    (x : NonemptyFiniteChains X) (f : X →o Y) (g : Y →o Z) :
    x.map (g.comp f) = (x.map f).map g := by
  ext
  simp

/-- The image of a flag under the identity. -/
theorem map_id {n : ℕ} (x : Flags n) : map OrderHom.id x = x :=
  (congrArg (NonemptyFiniteChains.map x) (OrderHom.ext (NonemptyFiniteChains.orderHomMap _) _
    (funext chains_map_id))).trans (chains_map_id x)

/-- The image of a flag under a composite. -/
theorem map_comp {l m n : ℕ} (f : Fin (l + 1) →o Fin (m + 1)) (g : Fin (m + 1) →o Fin (n + 1))
    (x : Flags l) : map (g.comp f) x = map g (map f x) :=
  (congrArg (NonemptyFiniteChains.map x) (OrderHom.ext (NonemptyFiniteChains.orderHomMap _)
    ((NonemptyFiniteChains.orderHomMap g).comp (NonemptyFiniteChains.orderHomMap f))
    (funext fun c => chains_map_comp c f g))).trans (chains_map_comp x _ _)

/-- Functors to a partial order that agree on objects are equal. -/
theorem functor_ext {C : Type*} [Category C] {E : Type*} [PartialOrder E] {F G : C ⥤ E}
    (h : ∀ x, F.obj x = G.obj x) : F = G :=
  CategoryTheory.Functor.ext h fun _ _ _ => Subsingleton.elim _ _

end Flags

variable (V : Type w) [Category.{v} V]

/-- The simplicial set of functors from the flags of faces to a category. -/
noncomputable def flagSpace : SSet.{max v w} where
  obj n := Flags n.unop.len ⥤ V
  map f := ↾fun F => (Flags.map f.unop.toOrderHom).monotone.functor ⋙ F
  map_id n := by
    ext F
    exact congrArg (· ⋙ F) (Flags.functor_ext (G := 𝟭 _) Flags.map_id)
  map_comp f g := by
    ext F
    exact congrArg (· ⋙ F) (Flags.functor_ext (G := (Flags.map _).monotone.functor ⋙
      (Flags.map _).monotone.functor) (Flags.map_comp g.unop.toOrderHom f.unop.toOrderHom))

variable {V} (θ : IdInvolution V)

/-- `Bℤ/2` acts on the space of flags by twisting with the differences of the last vertices. -/
noncomputable abbrev flagModObj : ModObj (BZTwo.{max w v}.X) (flagSpace V : SSet.{max v w}) where
  smul :=
    { app := fun n => ↾fun x => Functor.prod' ((Flags.last n.unop.len).monotone.functor ⋙ x.1) x.2 ⋙
        θ.actFunctor
      naturality := fun m n f => by
        ext x
        have h : (Flags.last n.unop.len).monotone.functor ⋙ f.unop.toOrderHom.monotone.functor =
            (Flags.map f.unop.toOrderHom).monotone.functor ⋙
              (Flags.last m.unop.len).monotone.functor :=
          Flags.functor_ext fun y => (Flags.last_map f.unop.toOrderHom y).symm
        exact congrArg (fun F => Functor.prod' (F ⋙ x.1)
          ((Flags.map f.unop.toOrderHom).monotone.functor ⋙ x.2) ⋙ θ.actFunctor) h }
  one_smul := by
    ext n x
    exact CategoryTheory.Functor.ext (fun _ => rfl) fun i j f =>
      ((congrArg (_ ≫ ·) (θ.pow_one _)).trans (Category.comp_id _)).trans
        ((Category.id_comp _).trans (Category.comp_id _)).symm
  mul_smul := by
    ext n x
    exact CategoryTheory.Functor.ext (fun _ => rfl) fun i j f =>
      ((congrArg (_ ≫ ·) (θ.pow_mul _ _ _)).trans (Category.assoc _ _ _).symm).trans
        ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The space of flags as a superspace. -/
noncomputable def flagSuperspace : Superspace.{max w v} := { X := flagSpace V, mod := flagModObj θ }

/-- The map from the nerve to the space of flags, by the last vertex. -/
noncomputable def toFlagSuperspace : θ.superspace ⟶ flagSuperspace θ where
  hom :=
    { app := fun n => ↾fun F => (Flags.last n.unop.len).monotone.functor ⋙ F
      naturality := fun m n f => by
        ext F
        exact congrArg (· ⋙ F) (Flags.functor_ext (F := (Flags.last _).monotone.functor ⋙
          f.unop.toOrderHom.monotone.functor) (G := (Flags.map _).monotone.functor ⋙
            (Flags.last _).monotone.functor) fun y => (Flags.last_map f.unop.toOrderHom y).symm) }
  isModHom := ⟨by
    ext n x
    rfl⟩

end FurtherProofs.MultifusionClassification
