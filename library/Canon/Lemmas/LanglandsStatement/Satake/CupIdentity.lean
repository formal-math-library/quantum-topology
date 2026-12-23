import Canon.CategoryTheory.StableSystem.Descent
import Canon.Lemmas.LanglandsSatake.Fibre.CupGysin
import Canon.Lemmas.LanglandsSatake.StableSystem.DescendIso
import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# The class one on a system

The cup product with the class one is the identity. Where the transitions are injective so is the
map from a level to the germs, and the Gysin map of a fundamental class is injective. So a multiple
of the identity at all levels is seen on a germ that is not zero.

## Main results

* `LanglandsStatement.CupIdentity.pointPushforwardCup_id`.
* `LanglandsStatement.CupIdentity.exists_app_eq_smul`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry
open DerivedGeometry ClassicalLanglands

namespace LanglandsStatement.CupIdentity

attribute [local instance] SheafOfModules.hasExt

section Germs

variable {R : Type*} [CommRing R] {C : ℕ → Type*} [∀ n, Category (C n)]
  [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)] {F : ∀ n, C n ⥤ C (n + 1)}
  [∀ n, (F n).Additive] [∀ n, (F n).Linear R] {D : Type*} [Category D]
  {k : Type u} [CommRing k] {H : ∀ n, C n ⥤ ModuleCat.{u} k}
  {τ : ∀ n, H n ⟶ F n ⋙ H (n + 1)}

/-- Along injective transitions an element of a level is determined by its germ. -/
theorem spreadGerm_injective (hτ : ∀ n M, Function.Injective ((τ n).app M)) (A : StableSystem F)
    {n : ℕ} (hn : A.start ≤ n) : Function.Injective (StableSystemCat.spreadGerm H τ A hn) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨m, hm⟩ := StableSystemCat.germ_eq_zero_iff.1 hx
  have key : ∀ i, n ≤ i → StableSystemCat.spread H τ A n x i = 0 → x = 0 := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact fun h0 => (StableSystemCat.spread_self H τ A n x).symm.trans h0
    | succ i hi ih =>
      intro h0
      refine ih (hτ i _ (Eq.trans ?_ (map_zero _).symm))
      let φ := ((H (i + 1)).mapIso (A.iso i (hn.trans hi))).toLinearEquiv
      exact φ.injective (((StableSystemCat.spread_succ H τ A x hi
        (hn.trans hi)).symm.trans h0).trans (map_zero φ).symm)
  exact key (max m n) (le_max_right _ _) (hm _ (le_max_left _ _))

/-- Natural maps that are `s` times the identity at each level multiply a germ that is not zero by
`s`, on every functor equal to the descended one. -/
theorem exists_app_eq_smul (G : D ⥤ StableSystemCat R F)
    (hτ : ∀ n M, Function.Injective ((τ n).app M)) {η : ∀ n, H n ⟶ H n} {s : k}
    (h : ∀ n, η n = s • 𝟙 (H n))
    (hη : ∀ n, η n ≫ τ n = τ n ≫ Functor.whiskerLeft (F n) (η (n + 1))) {K : D ⥤ ModuleCat.{u} k}
    (hK : K = G ⋙ StableSystemCat.descend (R := R) H τ) {θ : K ⟶ K}
    (hθ : HEq θ (Functor.whiskerLeft G (StableSystemCat.descendMap (R := R) η hη))) (A : D) {n : ℕ}
    (hn : StableSystem.start (G.obj A) ≤ n) {x : (H n).obj (StableSystem.obj (G.obj A) n)}
    (hx : x ≠ 0) : ∃ z, z ≠ 0 ∧ (θ.app A).hom z = s • z := by
  subst hK
  obtain rfl := eq_of_heq hθ
  obtain rfl : η = fun n => s • 𝟙 (H n) := funext h
  exact ⟨StableSystemCat.spreadGerm H τ (G.obj A) hn x, fun h0 =>
    hx (spreadGerm_injective hτ (G.obj A) hn (h0.trans (map_zero _).symm)), rfl⟩

/-- Natural maps that are `s` times others at each level act so on the classes from a level, on every
functor equal to the descended one. -/
theorem app_apply_eq_smul (G : D ⥤ StableSystemCat R F) {η ζ : ∀ n, H n ⟶ H n} {s : k}
    (h : ∀ n M x, ((η n).app M).hom x = s • ((ζ n).app M).hom x)
    (hη : ∀ n, η n ≫ τ n = τ n ≫ Functor.whiskerLeft (F n) (η (n + 1))) {K : D ⥤ ModuleCat.{u} k}
    (hK : K = G ⋙ StableSystemCat.descend (R := R) H τ) {θ : K ⟶ K}
    (hθ : HEq θ (Functor.whiskerLeft G (StableSystemCat.descendMap (R := R) η hη))) {A : D} {n : ℕ}
    (hn : StableSystem.start (G.obj A) ≤ n)
    {l : (H n).obj (StableSystem.obj (G.obj A) n) →ₗ[k] K.obj A}
    (hl : HEq l (LanglandsSatake.levelPrecomp (R := R) H τ G A hn))
    (x : (H n).obj (StableSystem.obj (G.obj A) n)) :
    (θ.app A).hom (l x) = s • l (((ζ n).app _).hom x) := by
  subst hK
  obtain rfl := eq_of_heq hθ
  obtain rfl := eq_of_heq hl
  rw [← map_smul, ← h]
  exact LanglandsSatake.descendMap_spreadGerm (R := R) η hη (G.obj A) hn x

end Germs

variable {k : Type u} [Field k] [CharZero k]

/-- The cup product with the class one is the identity. -/
theorem pointPushforwardCup_id (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom] :
    pointPushforwardCup X (Ext.mk₀ (𝟙 (structureModule X))) = 𝟙 (totalPointPushforward X) := by
  ext M : 2
  refine ModuleCat.hom_ext (DirectSum.linearMap_ext k fun e => LinearMap.ext fun x => ?_)
  refine (LanglandsSatake.pointPushforwardCup_lof _ e M x).trans ?_
  have key : ∀ (n : ℕ) (j : ℤ) (hj : (n : ℤ) + e + ((0 : ℕ) : ℤ) = j) (m : {m : ℕ // (m : ℤ) = j}),
      cupInDegree X (classOfDim X (Ext.mk₀ (𝟙 (structureModule X))) n) ((n : ℤ) + e) j hj M
        (x n) m = (x n) ⟨m.1, by have := m.2; omega⟩ := by
    intro n j hj m
    simp only [cupInDegree, dif_pos (Nat.zero_le _), Nat.sub_zero, classOfDim, Ext.mk₀_comp_mk₀,
      Category.id_comp, LanglandsSatake.sectionsSupportedInι_retraction_self]
    exact Ext.mk₀_id_comp _
  have h : ∀ (e' : ℤ) (he : e' = e) (y : (pointPushforward X e').obj M),
      (∀ (n : ℕ) (m : {m : ℕ // (m : ℤ) = (n : ℤ) + e'}),
        (y n) m = (x n) ⟨m.1, by rw [m.2, he]⟩) →
      DirectSum.lof k ℤ (fun e => ((pointPushforward X e).obj M : Type u)) e' y =
        DirectSum.lof k ℤ (fun e => ((pointPushforward X e).obj M : Type u)) e x := by
    rintro e' rfl y hy
    exact congrArg _ (funext fun n => funext fun m => hy n m)
  exact h _ (by simp) _ fun n m => key n _ _ m

/-- The Gysin map of a fundamental class is injective. -/
theorem totalGysinMap_injective {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    [Smooth Y.hom] {i : X ⟶ Y} [PreservesFiniteLimits (pushforwardDModule i)]
    [PreservesFiniteColimits (pushforwardDModule i)] {c : ℕ}
    {g : Ext (structureModule Y) ((pushforwardDModule i).obj (structureModule X)) c}
    (hg : IsFundamentalClass g) (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    Function.Injective ((totalGysinMap g).app M) :=
  (DirectSum.lmap_injective _).2 fun e => (hg e M).1

end LanglandsStatement.CupIdentity

end
