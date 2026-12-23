import Canon.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.DeformationAnodyne
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Category.ULift

/-!
# Full simplicial subsets of the nerve of a small thin category

The simplices of the nerve, in any universe, all of whose objects lie in a set of objects.  If
one object of the set maps to all of them, its vertex is left anodyne.

## Main definitions and results

* `InfinityCat.objectSubcomplex`, `InfinityCat.mem_objectSubcomplex_iff`.
* `InfinityCat.leftAnodyne_objectSubcomplex`.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

noncomputable section

namespace InfinityCat

variable {I : Type} [SmallCategory I]

/-- The simplices of the nerve whose objects lie in a given set. -/
def objectSubcomplex (P : Set I) : (nerve (AsSmall.{w} I)).Subcomplex :=
  fullSubcomplex _ {v | AsSmall.down.obj ((v : ComposableArrows (AsSmall.{w} I) 0).obj 0) ∈ P}

/-- A simplex lies in the subset exactly when all its objects do. -/
theorem mem_objectSubcomplex_iff {P : Set I} {d : SimplexCategoryᵒᵖ}
    (x : (nerve (AsSmall.{w} I)).obj d) :
    x ∈ (objectSubcomplex P).obj d ↔
      ∀ i, AsSmall.down.obj ((x : ComposableArrows (AsSmall.{w} I) d.unop.len).obj i) ∈ P :=
  ⟨fun h i => h (SimplexCategory.const ⦋0⦌ d.unop i), fun h v => h (v.toOrderHom 0)⟩

variable [Quiver.IsThin I] {P : Set I} {z : I}

/-- The vertex of an object, in the subset. -/
def objectVertex (hz : z ∈ P) : (objectSubcomplex.{w} P : SSet.{w}) _⦋0⦌ :=
  ⟨ComposableArrows.mk₀ (AsSmall.up.obj z), (mem_objectSubcomplex_iff _).2 fun _ => hz⟩

omit [Quiver.IsThin I] in
/-- The vertex is a monomorphism. -/
theorem mono_objectVertex (hz : z ∈ P) : Mono (SSet.yonedaEquiv.symm (objectVertex.{w} hz)) :=
  stdSimplex.isTerminalObj₀.mono_from _

/-- An object mapping to all of a set gives a left anodyne vertex. -/
theorem leftAnodyne_objectSubcomplex (hz : z ∈ P) (h : ∀ p ∈ P, Nonempty (z ⟶ p)) :
    leftAnodyne (SSet.yonedaEquiv.symm (objectVertex.{w} hz)) := by
  classical
  have hthin : Quiver.IsThin (AsSmall.{w} I) := fun _ _ =>
    ⟨fun _ _ => ULift.ext _ _ (Subsingleton.elim _ _)⟩
  let obj : ∀ {d : SimplexCategoryᵒᵖ}, ((objectSubcomplex.{w} P : SSet.{w}) ⊗ Δ[1]).obj d →
      Fin (d.unop.len + 1) → I := fun p i =>
    if stdSimplex.asOrderHom p.2 i = 0 then z
    else AsSmall.down.obj ((p.1.1 : ComposableArrows (AsSmall.{w} I) _).obj i)
  have hmem : ∀ {d : SimplexCategoryᵒᵖ} (p : ((objectSubcomplex.{w} P : SSet.{w}) ⊗ Δ[1]).obj d)
      (i), obj p i ∈ P := fun p i => by
    simp only [obj]
    split_ifs
    · exact hz
    · exact (mem_objectSubcomplex_iff p.1.1).1 p.1.2 i
  have hmap : ∀ {d : SimplexCategoryᵒᵖ} (p : ((objectSubcomplex.{w} P : SSet.{w}) ⊗ Δ[1]).obj d)
      {i j}, i ≤ j → Nonempty (obj p i ⟶ obj p j) := fun p i j hij => by
    by_cases hi : stdSimplex.asOrderHom p.2 i = 0
    · exact (show obj p i = z from if_pos hi) ▸ h _ (hmem p j)
    · have hj : ¬ stdSimplex.asOrderHom p.2 j = 0 := fun e =>
        hi (le_antisymm (((stdSimplex.asOrderHom p.2).monotone hij).trans e.le) (Fin.zero_le _))
      simp only [obj, if_neg hi, if_neg hj]
      exact ⟨AsSmall.down.map
        ((p.1.1 : ComposableArrows (AsSmall.{w} I) _).map (homOfLE hij))⟩
  let value : ∀ {d : SimplexCategoryᵒᵖ}
      (p : ((objectSubcomplex.{w} P : SSet.{w}) ⊗ Δ[1]).obj d),
      ComposableArrows (AsSmall.{w} I) d.unop.len := fun p =>
    { obj := fun i => AsSmall.up.obj (obj p i)
      map := fun f => AsSmall.up.map (hmap p (leOfHom f)).some
      map_id := fun _ => (hthin _ _).elim _ _
      map_comp := fun _ _ => (hthin _ _).elim _ _ }
  let H : (objectSubcomplex.{w} P : SSet.{w}) ⊗ Δ[1] ⟶ objectSubcomplex P :=
    { app := fun d => ↾fun p => ⟨value p, (mem_objectSubcomplex_iff _).2 (hmem p)⟩
      naturality := fun d d' f => ConcreteCategory.hom_ext _ _ fun p => Subtype.ext
        (nerve.ext_of_isThin (funext fun i => rfl)) }
  have := mono_objectVertex.{w} hz
  refine leftAnodyne_of_deformation _ (stdSimplex.isTerminalObj₀.from _) H (fst _ _) ?_ ?_ ?_
  · exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext
      (nerve.ext_of_isThin (funext fun i => by
        change AsSmall.up.obj (if stdSimplex.asOrderHom
            (((SSet.const (stdSimplex.obj₀Equiv.symm 0) :
              (objectSubcomplex.{w} P : SSet.{w}) ⟶ Δ[1]).app d) x) i = 0 then z
          else AsSmall.down.obj ((x.1 : ComposableArrows _ _).obj i)) = AsSmall.up.obj z
        exact congrArg _ (if_pos rfl)))
  · exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext
      (nerve.ext_of_isThin (funext fun i => by
        change AsSmall.up.obj (if stdSimplex.asOrderHom
            (((SSet.const (stdSimplex.obj₀Equiv.symm 1) :
              (objectSubcomplex.{w} P : SSet.{w}) ⟶ Δ[1]).app d) x) i = 0 then z
          else AsSmall.down.obj ((x.1 : ComposableArrows _ _).obj i)) =
            (x.1 : ComposableArrows _ _).obj i
        exact congrArg AsSmall.up.obj (if_neg (show ¬((1 : Fin 2) = 0) by decide))))
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun p => Subtype.ext
      (nerve.ext_of_isThin (funext fun i => ?_))
    change AsSmall.up.obj z = AsSmall.up.obj (ite _ z z)
    exact congrArg _ (ite_self _).symm

end InfinityCat

end
