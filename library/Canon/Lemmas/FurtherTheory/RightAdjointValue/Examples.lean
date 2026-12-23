import Canon.Lemmas.FurtherTheory.RightAdjointValue.Nerve
import Canon.Lemmas.FoundationalLemmas.InfinityOperad.FourCocycles
import Canon.Lemmas.InfinityCat.Limits.StronglyFinalOp
import Canon.Lemmas.Quasicategory.InitialVertex
import Mathlib.CategoryTheory.FintypeCat
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Examples for values of right adjoints

* The diagonal of finite sets and their maps, and an arrow out of one of its values to a pair of
  two-element sets through which every arrow factors.
* A space `K(ZMod 2, 4)` as an infinity-category: every mapping space is connected and none of
  its objects is terminal.
* Along a map to a terminal simplicial set the objects over the point are those of the source.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace FurtherTheory.RightAdjointValue

noncomputable section

/-- The diagonal of finite sets. -/
def diag : FintypeCat.Skeleton.{0} ⥤ FintypeCat.Skeleton.{0} × FintypeCat.Skeleton.{0} :=
  Functor.prod' (𝟭 _) (𝟭 _)

/-- The pair of two sets with two elements. -/
def twoTwo : FintypeCat.Skeleton.{0} × FintypeCat.Skeleton.{0} :=
  (FintypeCat.Skeleton.mk 2, FintypeCat.Skeleton.mk 2)

/-- The two binary digits, from the numbers below `n` to the pair of two-element sets. -/
def digits (n : ℕ) : diag.obj (FintypeCat.Skeleton.mk n) ⟶ twoTwo :=
  Prod.mkHom (fun x => ⟨⟨x.down.val % 2, Nat.mod_lt _ two_pos⟩⟩)
    (fun x => ⟨⟨x.down.val / 2 % 2, Nat.mod_lt _ two_pos⟩⟩)

/-- For at least four numbers every arrow factors through the digits. -/
theorem exists_factorisation {n : ℕ} (hn : 4 ≤ n) {a : FintypeCat.Skeleton.{0}}
    (f : diag.obj a ⟶ twoTwo) :
    ∃ g : a ⟶ FintypeCat.Skeleton.mk n, diag.map g ≫ digits n = f := by
  refine ⟨fun x => ⟨⟨(f.1 x).down.val + 2 * (f.2 x).down.val, ?_⟩⟩, Prod.ext ?_ ?_⟩
  · have h₁ : (f.1 x).down.val < 2 := (f.1 x).down.isLt
    have h₂ : (f.2 x).down.val < 2 := (f.2 x).down.isLt
    change _ < n
    omega
  · funext x
    refine ULift.ext _ _ (Fin.ext ?_)
    have h₁ : (f.1 x).down.val < 2 := (f.1 x).down.isLt
    change ((f.1 x).down.val + 2 * (f.2 x).down.val) % 2 = (f.1 x).down.val
    omega
  · funext x
    refine ULift.ext _ _ (Fin.ext ?_)
    have h₁ : (f.1 x).down.val < 2 := (f.1 x).down.isLt
    have h₂ : (f.2 x).down.val < 2 := (f.2 x).down.isLt
    change ((f.1 x).down.val + 2 * (f.2 x).down.val) / 2 % 2 = (f.2 x).down.val
    omega

section

open FoundationalLemmas.InfinityOperad

/-- In dimension at most three there is only the zero cocycle of degree four. -/
theorem subsingleton_fourCocycles_obj {k : ℕ} (hk : k ≤ 3) :
    Subsingleton (fourCocycles _⦋k⦌) :=
  ⟨fun x y => Subtype.ext (funext fun e => by
    have he : ¬ Function.Injective e.toOrderHom := fun hi => by
      have := Fintype.card_le_of_injective _ hi
      simp at this
      omega
    rw [x.2.1 e he, y.2.1 e he])⟩

/-- The only vertex of the space of cocycles. -/
def point : fourCocycles _⦋0⦌ := (0 : cocyclesOn ⦋0⦌)

/-- The only vertex is the given one. -/
theorem eq_point (x : fourCocycles _⦋0⦌) : x = point :=
  (subsingleton_fourCocycles_obj (Nat.zero_le 3)).elim _ _

/-- No vertex is terminal: a sphere of dimension four does not bound. -/
theorem not_isHomTerminal_fourCocycles (x : fourCocycles _⦋0⦌) :
    ¬ SSet.IsHomTerminal fourCocycles x := fun h => by
  have := kanComplex_fourCocycles
  obtain ⟨τ, hτ⟩ := (isStronglyFinal_iff_isHomTerminal x).2 h 4 markedSphere
    ((eq_point _).trans (eq_point x).symm)
  exact markedSphere_not_extends τ hτ

/-- Any two edges of the space agree. -/
theorem hom_ext_interval {f g : (Δ[1] : SSet.{0}) ⊗ Δ[0] ⟶ fourCocycles} : f = g := by
  have : Subsingleton (fourCocycles _⦋1⦌) := subsingleton_fourCocycles_obj (by norm_num)
  let r : (Δ[1] : SSet.{0}) ⟶ Δ[1] ⊗ Δ[0] :=
    lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _)
  have hr : fst _ _ ≫ r = 𝟙 ((Δ[1] : SSet.{0}) ⊗ Δ[0]) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp [r])
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [← Category.id_comp f, ← Category.id_comp g, ← hr, Category.assoc, Category.assoc]
  exact congrArg (fst _ _ ≫ ·) (SSet.yonedaEquiv.injective (Subsingleton.elim _ _))

/-- Every mapping space of the space has exactly one vertex, so it is connected. -/
theorem nonempty_unique_homSpace_fourCocycles (x y : fourCocycles _⦋0⦌) :
    Nonempty (Unique ((homSpace fourCocycles x y) _⦋0⦌)) := by
  have hsub : ∀ f g : (Δ[0] : SSet.{0}) ⟶ homSpace fourCocycles x y, f = g := fun f g =>
    SSet.homSpacePaths_hom_ext (MonoidalClosed.uncurry_injective hom_ext_interval)
  obtain rfl := eq_point x
  obtain rfl := eq_point y
  let p : (Δ[0] : SSet.{0}) ⟶ homSpace fourCocycles point point :=
    SSet.InitialVertex.homSpaceLift (SSet.const point) (comp_const _ _) (comp_const _ _)
  exact ⟨⟨⟨SSet.yonedaEquiv p⟩, fun z =>
    (Equiv.apply_symm_apply _ z).symm.trans (congrArg SSet.yonedaEquiv (hsub _ _))⟩⟩

end

/-- Along a map to a terminal simplicial set the objects over the point are those of the
source. -/
theorem isIso_base_of_isTerminal {C D : SSet.{u}} (hD : Limits.IsTerminal D) (F : C ⟶ D)
    (d : D _⦋0⦌) : IsIso (overObjects.base F d) :=
  ⟨⟨overObjects.mk (𝟙 C) (fst C Δ[1] ≫ hD.from C) (hD.hom_ext _ _) (hD.hom_ext _ _),
    overObjects.hom_ext (by rw [Category.assoc, overObjects.mk_base, Category.comp_id,
      Category.id_comp]) (hD.hom_ext _ _),
    overObjects.mk_base _ _ _ _⟩⟩

end

end FurtherTheory.RightAdjointValue
