/-
Evaluation of the powers of a symmetric monoidal infinity-category at the identity.
-/
import Canon.HigherCat.MoritaGamma
import Canon.InfinityCat.DeltaOfSymmetric
import Canon.Lemmas.InfinityCat.CoCartesianSections

/-!
# Evaluation of the powers of a symmetric monoidal infinity-category

The powers of a symmetric monoidal infinity-category are coCartesian sections, so that evaluation
at the identity is a trivial fibration over `N((Δⁿ)ᵒᵖ)` onto the corresponding pullback.  At
`⟨1⟩` this pullback is the infinity-category with `n` tensor products that comes from it.

## Main results

* `InfinityCat.exists_trivialFibration_deltaPower`
* `InfinityCat.exists_trivialFibration_deltaPower_one`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MorphismProperty
open CategoryTheory.Prod

namespace InfinityCat

/-- The restriction of a map of two variables of nerves to a vertex of the first, as the nerve of
a functor. -/
theorem lift_const_nerveProd_comp {A B D : Type u} [Category.{0} A] [Category.{0} B]
    [Category.{0} D] (a : A) (F : A × B ⥤ D) :
    lift (SSet.const (nerveEquiv.symm a)) (𝟙 (nerve B)) ≫ nerveProd A B ≫ nerveMap F =
      nerveMap (Functor.prod' ((Functor.const B).obj a) (𝟭 B) ⋙ F) := by
  rw [← nerveMap_const]
  ext Δ t
  rfl

section Symmetric

variable {n : ℕ} {V : SSet.{u}}

/-- Smashing with `⟨1⟩` on the left changes no pointed map. -/
theorem FinPtd.smash_map_one {a b : FinPtd.{u}} (f : a ⟶ b) :
    FinPtd.smash.map ((𝟙 (FinPtd.of.{u} 1) ×ₘ f) : (FinPtd.of.{u} 1, a) ⟶ (FinPtd.of.{u} 1, b)) =
      eqToHom (show FinPtd.smash.obj (FinPtd.of.{u} 1, a) = a from ULift.ext _ _ (one_mul a.card)) ≫
        f ≫ eqToHom (show b = FinPtd.smash.obj (FinPtd.of.{u} 1, b) from
          (ULift.ext _ _ (one_mul b.card)).symm) := by
  funext i
  have hi : (finProdFinEquiv.symm i).2 = Fin.cast (one_mul a.card) i :=
    Fin.ext (Nat.mod_eq_of_lt (lt_of_lt_of_eq i.2 (one_mul a.card)))
  refine Eq.trans ?_ ((congrArg (Option.bind · _) (FinPtd.eqToHom_apply _ i)).trans
    (Option.bind_some _ _)).symm
  change (some (finProdFinEquiv.symm i).1).bind (fun x =>
      (f (finProdFinEquiv.symm i).2).map fun y => finProdFinEquiv (x, y)) =
    (f (Fin.cast (one_mul a.card) i)).bind _
  rw [Option.bind_some, hi]
  cases f (Fin.cast (one_mul a.card) i) with
  | none => rfl
  | some y =>
    refine Eq.trans ?_ (Eq.trans (Option.bind_some _ _) (FinPtd.eqToHom_apply _ _)).symm
    refine congrArg some (Fin.ext ?_)
    have := (finProdFinEquiv.symm i).1
    simp [finProdFinEquiv, Fin.eq_zero]

/-- Evaluation at the identity of `⟨m⟩` is a trivial fibration from the `m`-th power onto the
pullback. -/
theorem exists_trivialFibration_deltaPower (q : V ⟶ NFin.{u}) (hq : IsCoCartesianFibration q)
    (m : HigherCat.SegalGamma) {Y : SSet.{u}} {t : Y ⟶ V} {π : Y ⟶ NDelta.{u} n}
    (sq : IsPullback t π q
      (lift (SSet.const (nerveEquiv.symm (Under.mk (𝟙 (FinPtd.ofGamma.{u}.obj m)))))
        (𝟙 (NDelta.{u} n)) ≫ gammaBase.{u} n m)) :
    ∃ e : (deltaPower q n m : SSet.{u}) ⟶ Y, e ≫ π = deltaPower.proj q n m ∧
      (monomorphisms SSet.{u}).rlp e := by
  obtain ⟨e, h₁, -, h₂⟩ := hq.exists_evaluation_trivialFibration
    (P := Under (FinPtd.ofGamma.{u}.obj m)) (g := gammaBase.{u} n m) Under.mkIdInitial sq
  exact ⟨e, h₁, h₂⟩

/-- The first power has a trivial fibration onto the infinity-category that comes from the
symmetric monoidal one, over the base. -/
theorem exists_trivialFibration_deltaPower_one (q : V ⟶ NFin.{u})
    (hq : IsCoCartesianFibration q) {C : SSet.{u}} {p : C ⟶ NDelta.{u} n}
    (h : IsDeltaOfSymmetric q p) :
    ∃ e : (deltaPower q n (1 : ℕ) : SSet.{u}) ⟶ C,
      e ≫ p = deltaPower.proj q n (1 : ℕ) ∧ (monomorphisms SSet.{u}).rlp e := by
  obtain ⟨t, sq⟩ := h
  refine exists_trivialFibration_deltaPower q hq _ (t := t) ?_
  have hF : Functor.prod' ((Functor.const (DeltaN.{u} n)ᵒᵖ).obj
        (Under.mk (𝟙 (FinPtd.ofGamma.{u}.obj (1 : ℕ))))) (𝟭 _) ⋙
      (Under.forget (FinPtd.ofGamma.{u}.obj (1 : ℕ))).prod (DeltaN.cut.{u} n) ⋙ FinPtd.smash =
        DeltaN.cut.{u} n :=
    CategoryTheory.Functor.ext (fun I => ULift.ext _ _ (one_mul _)) fun I I' f =>
      FinPtd.smash_map_one ((DeltaN.cut.{u} n).map f)
  have e : lift (SSet.const (nerveEquiv.symm (Under.mk (𝟙 (FinPtd.ofGamma.{u}.obj (1 : ℕ))))))
      (𝟙 (NDelta.{u} n)) ≫ gammaBase.{u} n (1 : ℕ) = NDelta.cut.{u} n :=
    (lift_const_nerveProd_comp (B := (DeltaN.{u} n)ᵒᵖ) _ _).trans (congrArg nerveMap hF)
  exact e ▸ sq

end Symmetric

end InfinityCat
