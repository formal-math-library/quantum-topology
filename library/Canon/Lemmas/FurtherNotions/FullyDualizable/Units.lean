import Canon.HigherCat.ModelObject
import Canon.Lemmas.HigherCat.BarGammaMonoidal
import Canon.Lemmas.HigherCat.ZeroLineNerve
import Canon.Lemmas.FurtherNotions.FullyDualizable.DiscreteTargets

/-!
# Functors from categories with duals to a commutative monoid

A commutative monoid is a symmetric monoidal (∞,n)-category with only identity morphisms. A
symmetric monoidal functor to it from a category with duals takes its values in the units. In every
model of (∞,n)-categories the functors to the monoid up to homotopy are the strict ones, so those
from categories with duals are the functors to the group of units.

## Main results

* `HigherCat.isAddUnit_of_hasDuals`: the values at objects are units.
* `HigherCat.InftyNCat.bijective_comp_units`: functors to the monoid are functors to its units.
* `HigherCat.InftyNCat.subsingleton_hom_trivial`: there is one functor to the trivial monoid.
-/

universe u

open CategoryTheory Simplicial Opposite
open CobordismGeneral.Localisation

namespace HigherCat

variable {n : ℕ} {M : Type u} [AddCommMonoid M]

/-- A symmetric monoidal functor from a category with duals to a commutative monoid, seen as a
category with only identity morphisms, has invertible values at objects. -/
theorem isAddUnit_of_hasDuals {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (h : HasDuals A)
    (θ : A ⟶ (gammaConst n).obj (AddCommMonCat.of M)) (x : (A.obj (1 : ℕ)).Obj) :
    IsAddUnit ((show Fin 1 → M from
      ((θ.app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌) x) 0) := by
  let Y := (deloopingSpace A).cells 1
  let I : ℕ → SimplexCategory → (Fin n → SimplexCategory) := fun a b j =>
    (cellIndexFunctor 1 (n + 1)).obj (⦋a⦌, b) j.succ
  -- the values of the simplices of the bar construction are tuples of elements
  let φ : ∀ a : ℕ, Y _⦋a⦌ ⟶ (Functor.const _).obj (Fin a → M) ⋙ discrete := fun a =>
    { app := fun b => (θ.app (a : ℕ)).app (op (I a b.unop))
      naturality := fun b b' f => by
        let g : op (I a b.unop) ⟶ op (I a b'.unop) :=
          (show I a b'.unop ⟶ I a b.unop from fun j =>
            (cellIndexFunctor 1 (n + 1)).map (X := (⦋a⦌, b'.unop)) (Y := (⦋a⦌, b.unop))
              (𝟙 _, f.unop) j.succ).op
        have e : (Y _⦋a⦌).map f = (A.obj (a : ℕ)).map g :=
          (congrArg (fun t : A.obj (a : ℕ) ⟶ A.obj (a : ℕ) =>
            t.app (op (I a b.unop)) ≫ (A.obj (a : ℕ)).map g)
              ((congrArg A.map (SegalGamma.ofSimplex.map_id (op ⦋a⦌))).trans
                (A.map_id _))).trans (Category.id_comp _)
        rw [e]
        exact (θ.app (a : ℕ)).naturality g }
  let val : ∀ {a : ℕ}, ((Y _⦋a⦌) _⦋0⦌) _⦋0⦌ → (Fin a → M) := fun {a} y =>
    ((φ a).app (op ⦋0⦌)).app (op ⦋0⦌) y
  -- a 2-morphism joins 1-morphisms with the same value
  have hend : ∀ {a : ℕ} (u : HoArrow (Y _⦋a⦌)), val u.src = val u.tgt := fun {a} u => by
    obtain ⟨e, he⟩ := HoArrow.exists_arrow_map_discrete u
    obtain ⟨h₁, h₂⟩ := he _ (φ a)
    exact h₁.symm.trans ((edgeSource_map (φ a) e).symm.trans ((edgeTarget_map (φ a) e).trans h₂))
  have hedge : ∀ (ω : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌) (a b : Fin 5), val (edgeOf Y ω a b) 0 =
      ∑ i : Fin 4, if cutIndex (SimplexCategory.mkOfLe a (a ⊔ b) le_sup_left).toOrderHom i.succ =
        (1 : Fin 2) then val ω i else 0 := fun ω a b => by
    let f : ⦋1⦌ ⟶ ⦋4⦌ := SimplexCategory.mkOfLe a (a ⊔ b) le_sup_left
    let γ : @Quiver.Hom SegalGamma _ (4 : ℕ) (1 : ℕ) := SegalGamma.ofSimplex.map f.op
    let g : op (I 4 ⦋0⦌) ⟶ op (I 1 ⦋0⦌) := (show I 1 ⦋0⦌ ⟶ I 4 ⦋0⦌ from fun j =>
      (cellIndexFunctor 1 (n + 1)).map (X := (⦋1⦌, ⦋0⦌)) (Y := (⦋4⦌, ⦋0⦌)) (f, 𝟙 _) j.succ).op
    exact congrFun ((congrArg (fun t => t.app (op ⦋0⦌)
      (((A.map γ).app (op (I 4 ⦋0⦌))).app (op ⦋0⦌) ω)) ((θ.app (1 : ℕ)).naturality g)).trans
        (congrArg (fun t => (t.app (op (I 4 ⦋0⦌))).app (op ⦋0⦌) ω) (θ.naturality γ))) (0 : Fin 1)
  let p : op (zeroIndex n) ⟶ op (I 1 ⦋0⦌) := (show I 1 ⦋0⦌ ⟶ zeroIndex n from fun j =>
    SimplexCategory.const (I 1 ⦋0⦌ j) ⦋0⦌ 0).op
  let f : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌ := ((A.obj (1 : ℕ)).map p).app (op ⦋0⦌) x
  have hf : val f = ((θ.app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌) x :=
    congrArg (fun t => t.app (op ⦋0⦌) x) ((θ.app (1 : ℕ)).naturality p)
  -- the unit of the adjunction joins `0` to the sum of the values of `x` and of its dual
  obtain ⟨r, ω, ⟨-, -, η, -, -, -, -, -, -, -, -, -, -, -, hη₁, hη₃, -⟩, ⟨e, -, he₁, he₂⟩, -⟩ :=
    (h.1 f).2
  have h₁ := congrFun (hend e) 0
  have h₂ := congrFun (hend η) 0
  rw [he₁, he₂, hf, hedge, Fin.sum_univ_four, if_neg (by decide), if_pos (by decide),
    if_neg (by decide), if_neg (by decide), zero_add, add_zero, add_zero] at h₁
  rw [hη₁, hη₃, hedge, hedge, Finset.sum_eq_zero fun i _ => if_neg (by decide +revert),
    Fin.sum_univ_four, if_neg (by decide), if_pos (by decide), if_pos (by decide),
    if_neg (by decide), zero_add, add_zero] at h₂
  exact IsAddUnit.of_add_eq_zero _ ((congrArg (· + val ω 2) h₁).trans h₂.symm)

namespace InftyNCat

/-- A symmetric monoidal functor to a commutative monoid that has invertible values at objects has
invertible values at all simplices. -/
theorem isAddUnit_of_forall_obj {A : SegalGamma ⥤ InftyNCat.{u} n}
    (θ : A ⟶ gammaSet.obj (AddCommMonCat.of M) ⋙ ofSet n)
    (h : ∀ x : (A.obj (1 : ℕ)).obj.Obj, IsAddUnit ((show Fin 1 → M from
      ((θ.app (1 : ℕ)).hom.app (op (zeroIndex n))).app (op ⦋0⦌) x) 0))
    (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) (Δ : SimplexCategoryᵒᵖ)
    (x : ((A.obj m).obj.obj K).obj Δ) (β : Fin m) :
    IsAddUnit ((show Fin m → M from ((θ.app m).hom.app K).app Δ x) β) := by
  let γ : m ⟶ (1 : ℕ) := SegalGamma.segalMorphism m β
  let i : K ⟶ op (zeroIndex n) := (show zeroIndex n ⟶ K.unop from fun j =>
      SimplexCategory.const ⦋0⦌ (K.unop j) 0).op
  let j : Δ ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ Δ.unop 0).op
  let y := ((A.map γ).hom.app K).app Δ x
  let z := ((A.obj (1 : ℕ)).obj.map i).app Δ y
  have h₁ := congrArg (fun φ : A.obj m ⟶ (gammaSet.obj (AddCommMonCat.of M) ⋙ ofSet n).obj
    (1 : ℕ) => (φ.hom.app K).app Δ x) (θ.naturality γ)
  have h₂ := congrArg (fun φ => φ.app Δ y) ((θ.app (1 : ℕ)).hom.naturality i)
  have h₃ := NatTrans.naturality_apply ((θ.app (1 : ℕ)).hom.app (op (zeroIndex n))) j z
  have e := (congrFun (h₃.trans (h₂.trans h₁)) (0 : Fin 1)).trans (gammaPush_segalMorphism m β _ 0)
  exact (congrArg IsAddUnit e).mp (h _)

/-- A symmetric monoidal functor to a commutative monoid with invertible values at objects is a
functor to the group of units. -/
theorem existsUnique_comp_units_eq {A : SegalGamma ⥤ InftyNCat.{u} n}
    (θ : A ⟶ gammaSet.obj (AddCommMonCat.of M) ⋙ ofSet n)
    (h : ∀ x : (A.obj (1 : ℕ)).obj.Obj, IsAddUnit ((show Fin 1 → M from
      ((θ.app (1 : ℕ)).hom.app (op (zeroIndex n))).app (op ⦋0⦌) x) 0)) :
    ∃! θ' : A ⟶ gammaSet.obj (AddCommMonCat.of (AddUnits M)) ⋙ ofSet n,
      θ' ≫ Functor.whiskerRight (gammaSet.map (AddCommMonCat.ofHom (AddUnits.coeHom M)))
        (ofSet n) = θ := by
  have hu := isAddUnit_of_forall_obj θ h
  have inj : ∀ {k : ℕ} {a b : Fin k → AddUnits M},
      (AddUnits.coeHom M ∘ a = AddUnits.coeHom M ∘ b) → a = b := fun e =>
    funext fun j => AddUnits.ext (congrFun e j)
  refine ⟨{ app := fun m => ObjectProperty.homMk
              { app := fun K =>
                  { app := fun Δ => ↾fun x => (fun β => (hu m K Δ x β).addUnit : Fin m → AddUnits M)
                    naturality := fun Δ Δ' f => ?_ }
                naturality := fun K K' f => ?_ }
            naturality := fun m m' f => ?_ }, rfl, fun θ' e => ?_⟩
  · ext x
    exact inj (NatTrans.naturality_apply ((θ.app m).hom.app K) f x)
  · ext Δ x
    exact inj (congrArg (fun φ => φ.app Δ x) ((θ.app m).hom.naturality f))
  · apply ObjectProperty.hom_ext
    ext K Δ x
    exact inj ((congrArg (fun φ : A.obj m ⟶ (gammaSet.obj (AddCommMonCat.of M) ⋙ ofSet n).obj m' =>
      (φ.hom.app K).app Δ x) (θ.naturality f)).trans (gammaPush_map (AddUnits.coeHom M) f.hom.toFun
        fun β => (hu m K Δ x β).addUnit).symm)
  · ext m : 2
    apply ObjectProperty.hom_ext
    ext K Δ x
    exact inj (congrArg (fun φ : A ⟶ gammaSet.obj (AddCommMonCat.of M) ⋙ ofSet n =>
      ((φ.app m).hom.app K).app Δ x) e)

/-! ### In a model -/

section Model

variable {C : SSet.{1}} {L : nerve (InftyNCat.{0} n) ⟶ C}
  (hL : SSet.IsLocalizationAt (fun e => levelwiseWeakEquivalences.{0} n
    (e : ComposableArrows (InftyNCat.{0} n) 1).hom) L) (A : SegalGamma ⥤ InftyNCat.{0} n)

include hL

/-- In a model the symmetric monoidal functors from a category with duals to a commutative monoid
are, up to homotopy, those to its group of units. -/
theorem bijective_comp_units [SSet.Quasicategory C] (hA : HasDuals (A ⋙ ObjectProperty.ι _))
    (M : Type) [AddCommMonoid M] :
    Function.Bijective fun f : (diagramFunctor SegalGamma L).obj A ⟶
        (diagramFunctor SegalGamma L).obj
          (gammaSet.obj (AddCommMonCat.of (AddUnits M)) ⋙ ofSet n) =>
      f ≫ (diagramFunctor SegalGamma L).map (Functor.whiskerRight
        (gammaSet.map (AddCommMonCat.ofHom (AddUnits.coeHom M))) (ofSet n)) := by
  obtain ⟨ψ, hψ⟩ := exists_equiv_diagramFunctor (C := ⟨C, inferInstance⟩)
    (L := ObjectProperty.homMk L) hL A
  let i := gammaSet.map (AddCommMonCat.ofHom (AddUnits.coeHom M))
  have hb : Function.Bijective fun f : A ⟶ gammaSet.obj (AddCommMonCat.of (AddUnits M)) ⋙ ofSet n =>
      f ≫ Functor.whiskerRight i (ofSet n) := (Function.bijective_iff_existsUnique _).2 fun θ =>
    existsUnique_comp_units_eq θ (isAddUnit_of_hasDuals hA (Functor.whiskerRight θ
      (ObjectProperty.ι _)))
  refine ((ψ _).bijective.of_comp_iff' _).1 (Eq.mp (congrArg Function.Bijective ?_)
    (hb.comp (ψ _).bijective))
  exact (funext fun f => hψ i f).symm

/-- In a model every two symmetric monoidal functors to the trivial monoid agree up to homotopy. -/
theorem subsingleton_hom_trivial [SSet.Quasicategory C] :
    Subsingleton ((diagramFunctor SegalGamma L).obj A ⟶ (diagramFunctor SegalGamma L).obj
      (gammaSet.obj (AddCommMonCat.of PUnit.{1}) ⋙ ofSet n)) := by
  obtain ⟨ψ, -⟩ := exists_equiv_diagramFunctor (C := ⟨C, inferInstance⟩)
    (L := ObjectProperty.homMk L) hL A
  refine ⟨fun f f' => (ψ _).injective ?_⟩
  ext m : 2
  apply ObjectProperty.hom_ext
  ext K Δ x
  exact funext fun _ => rfl

end Model

end InftyNCat

end HigherCat
