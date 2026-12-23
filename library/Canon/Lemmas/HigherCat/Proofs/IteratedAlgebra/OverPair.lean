import Canon.HigherCat.AlgGamma
import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.CutProduct
import Canon.Lemmas.InfinityCat.NerveBijective

/-!
# Objects over a multi-index as pairs

An object of `Δⁿ⁺¹` over `I` is a pair of an object of `Δ` over the first coordinate of `I` and an
object of `Δⁿ` over the others.

## Main definitions and results

* `HigherCat.DeltaN.overCons`: the isomorphism of categories.
* `HigherCat.NDelta.overPair`: the isomorphism of their nerves.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.DeltaN InfinityCat.NDelta

namespace HigherCat

variable {n : ℕ} (I : Fin (n + 1) → SimplexCategory)

namespace DeltaN

/-- A pair of objects over the first coordinate and over the others, as an object over `I`. -/
def overCons : (Over (of.{u} fun _ : Fin 1 => I 0))ᵒᵖ × (Over (of.{u} fun k => I k.succ))ᵒᵖ ⥤
    (Over (of.{u} I))ᵒᵖ where
  obj z := op (Over.mk
    (show of.{u} (Fin.cons (z.1.unop.left.shape 0) z.2.unop.left.shape) ⟶ of I from
      fun i => Fin.cases (z.1.unop.hom 0) z.2.unop.hom i))
  map f := (Over.homMk (fun i => Fin.cases (f.1.unop.left 0) f.2.unop.left i) (funext fun i => by
    refine Fin.cases ?_ (fun k => ?_) i
    · exact congrFun (Over.w f.1.unop) 0
    · exact congrFun (Over.w f.2.unop) k)).op
  map_id z := Quiver.Hom.unop_inj (Over.OverMorphism.ext (funext fun i => by
    refine Fin.cases ?_ (fun k => ?_) i <;> rfl))
  map_comp f g := Quiver.Hom.unop_inj (Over.OverMorphism.ext (funext fun i => by
    refine Fin.cases ?_ (fun k => ?_) i <;> rfl))

instance : (overCons.{u} I).Faithful where
  map_injective {z z'} f f' h := by
    have e (i) : ((overCons.{u} I).map f).unop.left i = ((overCons.{u} I).map f').unop.left i :=
      congrArg (fun t : (overCons.{u} I).obj z ⟶ (overCons.{u} I).obj z' => t.unop.left i) h
    refine Prod.ext (Quiver.Hom.unop_inj (Over.OverMorphism.ext (funext fun k => ?_)))
      (Quiver.Hom.unop_inj (Over.OverMorphism.ext (funext fun k => e k.succ)))
    obtain rfl : k = 0 := Subsingleton.elim _ _
    exact e 0

instance : (overCons.{u} I).Full where
  map_surjective {z z'} g := by
    have e : ∀ i, (g.unop.left ≫ ((overCons.{u} I).obj z).unop.hom) i =
        ((overCons.{u} I).obj z').unop.hom i := congrFun (Over.w g.unop)
    let f₁ : z'.1.unop ⟶ z.1.unop := Over.homMk
      (fun k => Fin.cases (motive := fun k => z'.1.unop.left.shape k ⟶ z.1.unop.left.shape k)
        (g.unop.left 0) (fun k => k.elim0) k) (funext fun k => by
          obtain rfl : k = 0 := Subsingleton.elim _ _
          exact e 0)
    let f₂ : z'.2.unop ⟶ z.2.unop := Over.homMk (fun k => g.unop.left k.succ)
      (funext fun k => e k.succ)
    refine ⟨(f₁.op, f₂.op), Quiver.Hom.unop_inj (Over.OverMorphism.ext (funext fun i => ?_))⟩
    refine Fin.cases ?_ (fun k => ?_) i <;> rfl

/-- Objects over a multi-index with the same coordinates are equal. -/
theorem over_ext {k : ℕ} {J s s' : Fin k → SimplexCategory} {x : of.{u} s ⟶ of J}
    {x' : of.{u} s' ⟶ of J} (h : ∀ i, s i = s' i) (h' : ∀ i, HEq (x i) (x' i)) :
    Over.mk x = Over.mk x' := by
  obtain rfl : s = s' := funext h
  exact congrArg Over.mk (funext fun i => eq_of_heq (h' i))

/-- Every object over `I` is a pair, in one way. -/
theorem bijective_overCons_obj : Function.Bijective (overCons.{u} I).obj := by
  refine ⟨fun ⟨⟨z₁⟩, ⟨z₂⟩⟩ ⟨⟨z₁'⟩, ⟨z₂'⟩⟩ h => ?_, fun ⟨W⟩ => ?_⟩
  · have hs : ∀ i, ((overCons.{u} I).obj (op z₁, op z₂)).unop.left.shape i =
        ((overCons.{u} I).obj (op z₁', op z₂')).unop.left.shape i :=
      fun i => congrArg (fun t : (Over (of.{u} I))ᵒᵖ => t.unop.left.shape i) h
    have hx : ∀ i, HEq (((overCons.{u} I).obj (op z₁, op z₂)).unop.hom i)
        (((overCons.{u} I).obj (op z₁', op z₂')).unop.hom i) :=
      fun i => congr_arg_heq (fun t : (Over (of.{u} I))ᵒᵖ => t.unop.hom i) h
    obtain ⟨⟨s₁⟩, ⟨⟨⟩⟩, x₁⟩ := z₁
    obtain ⟨⟨s₂⟩, ⟨⟨⟩⟩, x₂⟩ := z₂
    obtain ⟨⟨s₁'⟩, ⟨⟨⟩⟩, x₁'⟩ := z₁'
    obtain ⟨⟨s₂'⟩, ⟨⟨⟩⟩, x₂'⟩ := z₂'
    refine Prod.ext (congrArg op (over_ext (fun k => ?_) fun k => ?_))
      (congrArg op (over_ext (fun k => hs k.succ) fun k => hx k.succ))
    · obtain rfl : k = 0 := Subsingleton.elim _ _
      exact hs 0
    · obtain rfl : k = 0 := Subsingleton.elim _ _
      exact hx 0
  · obtain ⟨⟨s⟩, ⟨⟨⟩⟩, w⟩ := W
    refine ⟨(op (Over.mk (show of.{u} (fun _ => s 0) ⟶ of fun _ : Fin 1 => I 0 from fun _ => w 0)),
      op (Over.mk (show of.{u} (fun k => s k.succ) ⟶ of fun k => I k.succ from fun k => w k.succ))),
      congrArg op (over_ext (fun i => ?_) fun i => ?_)⟩
    · refine Fin.cases ?_ (fun k => ?_) i <;> rfl
    · refine Fin.cases ?_ (fun k => ?_) i <;> exact HEq.rfl

/-- The first coordinate of a pair. -/
theorem overCons_head : overCons.{u} I ⋙ (Over.forget (of.{u} I)).op ⋙ (head n).op =
    CategoryTheory.Prod.fst _ _ ⋙ (Over.forget (of.{u} fun _ : Fin 1 => I 0)).op := by
  have h : ∀ z : (Over (of.{u} fun _ : Fin 1 => I 0))ᵒᵖ × (Over (of.{u} fun k => I k.succ))ᵒᵖ,
      (of.{u} fun _ => z.1.unop.left.shape 0) = z.1.unop.left := fun z =>
    ULift.ext _ _ (funext fun k => by rw [Subsingleton.elim k 0])
  refine CategoryTheory.Functor.hext (fun z => congrArg op (h z)) fun z z' f =>
    heq_of_forall (h z) (h z') fun k => ?_
  obtain rfl : k = 0 := Subsingleton.elim _ _
  exact HEq.rfl

/-- Morphisms between objects over a multi-index are equal if their coordinates are. -/
theorem over_hom_heq {k : ℕ} {J : Fin k → SimplexCategory} {W W' Z Z' : (Over (of.{u} J))ᵒᵖ}
    (hW : W = W') (hZ : Z = Z') {g : W ⟶ Z} {g' : W' ⟶ Z'} (h : HEq g.unop.left g'.unop.left) :
    HEq g g' := by
  subst hW hZ
  exact heq_of_eq (Quiver.Hom.unop_inj (Over.OverMorphism.ext (eq_of_heq h)))

variable {I} {J : Fin (n + 1) → SimplexCategory}

/-- The first coordinate of a morphism of multi-indices. -/
def headMap (f : I ⟶ J) : (fun _ : Fin 1 => I 0) ⟶ fun _ => J 0 := fun _ => f 0

/-- The other coordinates of a morphism of multi-indices. -/
def tailMap (f : I ⟶ J) : (fun k => I k.succ) ⟶ fun k : Fin n => J k.succ := fun k => f k.succ

/-- Composition with a morphism of multi-indices, on pairs. -/
theorem overCons_map (f : I ⟶ J) :
    overCons.{u} I ⋙ (Over.map ((DeltaN.lift.{u} (n + 1)).map f)).op =
      ((Over.map ((DeltaN.lift.{u} 1).map (headMap f))).op.prod
        (Over.map ((DeltaN.lift.{u} n).map (tailMap f))).op) ⋙ overCons.{u} J := by
  let F := overCons.{u} I ⋙ (Over.map ((DeltaN.lift.{u} (n + 1)).map f)).op
  let F' := ((Over.map ((DeltaN.lift.{u} 1).map (headMap f))).op.prod
    (Over.map ((DeltaN.lift.{u} n).map (tailMap f))).op) ⋙ overCons.{u} J
  have h : ∀ z, F.obj z = F'.obj z := fun z => congrArg op (over_ext (fun i => rfl) fun i => by
    refine Fin.cases ?_ (fun k => ?_) i <;> exact HEq.rfl)
  exact CategoryTheory.Functor.hext h fun z z' g => over_hom_heq (h z) (h z') HEq.rfl

variable (I)

/-- Every morphism to an interval is cellular. -/
theorem isCellularMap_one {a : SimplexCategory} (f : a ⟶ ⦋1⦌) : IsCellularMap f := fun i =>
  (Nat.le_of_lt_succ (f.toOrderHom i.succ).isLt).trans (Nat.succ_le_succ (Nat.zero_le _))

/-- A pair is cellular over `I` when its two objects are cellular. -/
theorem cellular_overCons_iff (z) : cellular.{u} I ((overCons.{u} I).obj z).unop ↔
    cellular _ z.1.unop ∧ cellular _ z.2.unop := by
  refine Fin.forall_fin_succ.trans (and_congr ⟨fun h k => ?_, fun h => h 0⟩ Iff.rfl)
  obtain rfl : k = 0 := Subsingleton.elim _ _
  exact h

end DeltaN

namespace NDelta

/-- A pair of objects over the first coordinate and over the others, as an object over `I`. -/
def overPair : over.{u} (fun _ : Fin 1 => I 0) ⊗ over.{u} (fun k => I k.succ) ⟶ over.{u} I :=
  nerveProd _ _ ≫ nerveMap (DeltaN.overCons.{u} I)

instance : IsIso (overPair.{u} I) := by
  have : IsIso
      (nerveProd (Over (of.{u} fun _ : Fin 1 => I 0))ᵒᵖ (Over (of.{u} fun k => I k.succ))ᵒᵖ) :=
    ⟨lift (nerveMap (CategoryTheory.Prod.fst _ _)) (nerveMap (CategoryTheory.Prod.snd _ _)),
      rfl, rfl⟩
  have : IsIso (nerveMap (DeltaN.overCons.{u} I)) := isIso_nerveMap_of_bijective _
    (DeltaN.bijective_overCons_obj I) fun _ _ => ⟨Functor.map_injective _, Functor.map_surjective _⟩
  exact IsIso.comp_isIso

/-- The object of `Δⁿ⁺¹` of a pair has the two objects as its coordinates. -/
theorem overPair_comp_overProj : overPair.{u} I ≫ overProj I =
    (overProj _ ⊗ₘ overProj _) ≫ inv (split.{u} n) := by
  rw [IsIso.eq_comp_inv]
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ rfl
  rw [tensorHom_fst]
  exact congrArg (fun F => nerveProd _ _ ≫ nerveMap F) (DeltaN.overCons_head I)

variable {I} {J : Fin (n + 1) → SimplexCategory}

/-- Restriction along a morphism of multi-indices, on pairs. -/
theorem overPair_comp_map (f : I ⟶ J) : overPair.{u} I ≫ (overFunctor.{u} (n + 1)).map f =
    ((overFunctor.{u} 1).map (DeltaN.headMap f) ⊗ₘ (overFunctor.{u} n).map (DeltaN.tailMap f)) ≫
      overPair.{u} J :=
  congrArg (fun F => nerveProd _ _ ≫ nerveMap F) (DeltaN.overCons_map.{u} f)

end NDelta

end HigherCat
