import Canon.AlgebraicTopology.Quasicategory.Enriched.Lurie.Module
import Canon.Lemmas.FoundationalLemmas.PlanarModules.OrderedMonoidOperators
import Canon.Lemmas.InfinityCat.OrderedMonoidAlgebra
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Right modules in an ordered monoid that need not be commutative

An element `a` of an ordered monoid `P` with `1 ≤ a` and `a * a ≤ a` is an algebra in `P`, and
an element `m` with `m * a ≤ m` is a right module over it. These are exactly the morphisms of
generalized non-symmetric ∞-operads from `RM` to the category of operators of `P`: such a
morphism sends `(0, 1, …, 1)` to `(m, a, …, a)` and `(1, …, 1)` to `(a, …, a)`. In subsets of the
permutations of three letters there are such `a` and `m` with `a * m ≤ m` but not `m * a ≤ m`, and
then no right module has these values.

## Main results

* `FoundationalLemmas.PlanarModules.isGeneralizedOperadMap_rightModuleMap`
* `FoundationalLemmas.PlanarModules.exists_eq_rightModuleMap`
* `FoundationalLemmas.PlanarModules.exists_act_left_not_rightModule`
-/

open CategoryTheory Simplicial Opposite SimplexCategory

noncomputable section

namespace FoundationalLemmas.PlanarModules

open InfinityCat (OrderedElements)
open InfinityCat.MonoidBar (segProd segProd_succ segProd_mul segProd_self barMap stepFam
  barMap_stepFam_le barMap_stepFam_of_inert)

/-- The places in `Δ¹` of an object of `Simp(Δ¹)`. -/
abbrev places (X : Functor.Elements (Δ[1] : SSet.{0})) : Fin (X.1.unop.len + 1) →o Fin 2 :=
  (SSet.stdSimplex.objEquiv X.2).toOrderHom

/-- A morphism of `Simp(Δ¹)` carries places to places. -/
theorem places_comp {X Y : Functor.Elements (Δ[1] : SSet.{0})} (f : X ⟶ Y) :
    (places X).comp f.1.unop.toOrderHom = places Y :=
  congrArg (fun z => (SSet.stdSimplex.objEquiv z).toOrderHom) f.2

/-- The projection of `RM` to `Δᵒᵖ`, as a functor. -/
abbrev rmForget : SSet.PlanarRM ⥤ SimplexCategoryᵒᵖ :=
  SSet.IsPlanarRMObject.ι ⋙ CategoryOfElements.π _

/-- Every morphism of `RM` is coCartesian over `Δᵒᵖ`. -/
theorem isCocartesianEdge_edge_planarRM {X Y : SSet.PlanarRM} (f : X ⟶ Y) :
    SSet.IsCocartesianEdge SSet.planarRMProj.{0} (edge f) :=
  SSet.isCocartesianEdge_uliftFunctor_nerveMap rmForget f fun Z g w hw => by
    have hg : g.hom.1 = f.hom.1 ≫ w := hw.symm
    refine ⟨ObjectProperty.homMk (CategoryOfElements.homMk _ _ w ?_), ⟨rfl, ?_⟩,
      fun k hk => ?_⟩
    · have h1 := g.hom.2
      rw [hg] at h1
      exact ((congrArg (ConcreteCategory.hom ((Δ[1] : SSet.{0}).map w)) f.hom.2.symm).trans
        (ConcreteCategory.congr_hom ((Δ[1] : SSet.{0}).map_comp f.hom.1 w) X.obj.2).symm).trans
          h1
    · exact ObjectProperty.hom_ext _ (Subtype.ext hg.symm)
    · exact ObjectProperty.hom_ext _ (Subtype.ext hk.1)

/-- The module object `(0, 1)` of `RM`. -/
def moduleObj : SSet.PlanarRM :=
  ⟨Functor.elementsMk (Δ[1] : SSet.{0}) (op ⦋1⦌) (SSet.stdSimplex.objMk OrderHom.id), by
    unfold SSet.IsPlanarRMObject; decide⟩

/-- The algebra object `(1, 1)` of `RM`. -/
abbrev algebraObj : SSet.PlanarRM := SSet.planarRMAlgebraInclusion.obj (op ⦋1⦌)

variable {P : Type} [Monoid P] [PartialOrder P] [MulLeftMono P] [MulRightMono P]

/-- The entries of a right module between two places of `Δ¹`: `1` from `0` to `0`, `m` from `0`
to `1` and `a` from `1` to `1`. -/
def chain (a m : P) (i j : Fin 2) : P := if i = 1 then a else if j = 1 then m else 1

omit [MulLeftMono P] [MulRightMono P] in
/-- An algebra is above the unit. -/
theorem one_le_chain {a m : P} (ha : 1 ≤ a) (i : Fin 2) : 1 ≤ chain a m i i := by
  fin_cases i
  · exact le_rfl
  · exact ha

omit [MulLeftMono P] [MulRightMono P] in
/-- The entries of a right module form a lax chain. -/
theorem chain_mul_le {a m : P} (haa : a * a ≤ a) (hma : m * a ≤ m) (i j l : Fin 2)
    (hij : i ≤ j) (hjl : j ≤ l) : chain a m i j * chain a m j l ≤ chain a m i l := by
  revert hij hjl
  fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [chain, haa, hma]

variable (a m : P)

/-- The functor from `RM` to the category of operators of a right module: it sends
`(0, 1, …, 1)` to `(m, a, …, a)` and `(1, …, 1)` to `(a, …, a)`. -/
def rightModuleFunctor (ha : 1 ≤ a) (haa : a * a ≤ a) (hma : m * a ≤ m) :
    SSet.PlanarRM ⥤ OrderedElements (operatorsFunctor P) where
  obj X := ⟨X.obj.1, stepFam (chain a m) (places X.obj)⟩
  map {X _} f := ⟨f.hom.1,
    (barMap_stepFam_le (one_le_chain ha) (chain_mul_le haa hma) _ (places X.obj)).trans
      (le_of_eq (congrArg (stepFam (chain a m)) (places_comp f.hom)))⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The map of nerves of a right module. -/
abbrev rightModuleMap (ha : 1 ≤ a) (haa : a * a ≤ a) (hma : m * a ≤ m) :
    liftedNerve SSet.PlanarRM ⟶ liftedNerve (OrderedElements (operatorsFunctor P)) :=
  liftedNerveMap (rightModuleFunctor a m ha haa hma)

variable {a m}

/-- An element `m` with `m * a ≤ m` over an algebra `a` gives a morphism of generalized
non-symmetric ∞-operads from `RM`, that is, a right module. -/
theorem isGeneralizedOperadMap_rightModuleMap (ha : 1 ≤ a) (haa : a * a ≤ a)
    (hma : m * a ≤ m) :
    SSet.IsGeneralizedOperadMap SSet.planarRMProj.{0} (operatorsProj P)
      (rightModuleMap a m ha haa hma) := by
  refine ⟨rfl, fun e he => ?_⟩
  obtain ⟨X, Y, f, rfl⟩ := exists_eq_edge e
  rw [liftedNerveMap_app_edge]
  refine isCocartesianEdge_edge ?_
  obtain ⟨c, hc, hf⟩ := he.1
  refine (barMap_stepFam_of_inert (W := chain a m) _ (fun i => ?_) (places X.obj)).trans
    (congrArg (stepFam (chain a m)) (places_comp f.hom))
  have h1 : f.hom.1.unop = SimplexCategory.subinterval c _ hc := hf
  change (f.hom.1.unop.toOrderHom i : ℕ) = (f.hom.1.unop.toOrderHom 0 : ℕ) + i
  rw [h1]
  change (i : ℕ) + c = (0 + c) + i
  omega

/-- The values of a right module at the module object `(0, 1)` and at the algebra object
`(1, 1)` are `(m)` and `(a)`. -/
theorem rightModuleMap_values (ha : 1 ≤ a) (haa : a * a ≤ a) (hma : m * a ≤ m) :
    (rightModuleMap a m ha haa hma).app _ (vertex moduleObj) =
        vertex ⟨op ⦋1⦌, fun _ : Fin 1 => m⟩ ∧
      (rightModuleMap a m ha haa hma).app _ (vertex algebraObj) =
        vertex ⟨op ⦋1⦌, fun _ : Fin 1 => a⟩ := by
  refine ⟨ULift.ext _ _ (ComposableArrows.ext₀ ?_), ULift.ext _ _ (ComposableArrows.ext₀ ?_)⟩ <;>
    exact congrArg (OrderedElements.mk (op ⦋1⦌)) (funext fun j => by fin_cases j; rfl)

/-- Every morphism of generalized non-symmetric ∞-operads from `RM` to the category of operators
of an ordered monoid is the right module of an element `m` with `m * a ≤ m` over an algebra
`a`. -/
theorem exists_eq_rightModuleMap
    (φ : liftedNerve SSet.PlanarRM ⟶ liftedNerve (OrderedElements (operatorsFunctor P)))
    (hφ : SSet.IsGeneralizedOperadMap SSet.planarRMProj.{0} (operatorsProj P) φ) :
    ∃ (a m : P) (ha : 1 ≤ a) (haa : a * a ≤ a) (hma : m * a ≤ m),
      φ = rightModuleMap a m ha haa hma := by
  obtain ⟨Φ, rfl⟩ := exists_functor φ
  have hΦ : Φ ⋙ OrderedElements.π (operatorsFunctor P) = rmForget :=
    functor_eq_of_liftedNerveMap_eq hφ.1
  have hb : ∀ X, (Φ.obj X).base = X.obj.1 := fun X => Functor.congr_obj hΦ X
  let y : ∀ X : SSet.PlanarRM, Fin X.obj.1.unop.len → P := fun X => valOver (Φ.obj X) (hb X)
  have hle : ∀ {X Y : SSet.PlanarRM} (f : X ⟶ Y), barMap f.hom.1.unop.toOrderHom (y X) ≤ y Y :=
    fun f => map_valOver_le (Φ.map f) _ _ _ (Functor.congr_hom hΦ f)
  let a : P := y algebraObj (0 : Fin 1)
  let m : P := y moduleObj (0 : Fin 1)
  have hobj : ∀ (s : (Δ[1] : SSet.{0}) _⦋1⦌)
      (hY : SSet.IsPlanarRMObject (Functor.elementsMk (Δ[1] : SSet.{0}) (op ⦋1⦌) s)),
      y ⟨_, hY⟩ (0 : Fin 1) = chain a m ((SSet.stdSimplex.objEquiv s).toOrderHom 0)
        ((SSet.stdSimplex.objEquiv s).toOrderHom 1) := by
    intro s hY
    have h1 : (SSet.stdSimplex.objEquiv s).toOrderHom (1 : Fin 2) = 1 :=
      hY (1 : Fin 2) Fin.zero_ne_one.symm
    have hfin : ∀ t : Fin 2, t = 0 ∨ t = 1 := by decide
    rcases hfin ((SSet.stdSimplex.objEquiv s).toOrderHom 0) with h | h
    · obtain rfl : s = SSet.stdSimplex.objMk OrderHom.id :=
        SSet.stdSimplex.ext _ _ fun i => by
          fin_cases i
          · exact h
          · exact h1
      rfl
    · obtain rfl : s = SSet.stdSimplex.const 1 1 (op ⦋1⦌) :=
        SSet.stdSimplex.ext _ _ fun i => by
          fin_cases i
          · exact h
          · exact h1
      rfl
  have hcell : ∀ (X : SSet.PlanarRM) (j : Fin X.obj.1.unop.len),
      y X j = stepFam (chain a m) (places X.obj) j := by
    intro X j
    let s := (Δ[1] : SSet.{0}).map (SimplexCategory.mkOfSucc j).op X.obj.2
    have hs0 : (SSet.stdSimplex.objEquiv s).toOrderHom 0 = places X.obj j.castSucc := rfl
    have hs1 : (SSet.stdSimplex.objEquiv s).toOrderHom 1 = 1 :=
      X.property j.succ (Fin.succ_ne_zero j)
    have hY : SSet.IsPlanarRMObject (Functor.elementsMk (Δ[1] : SSet.{0}) (op ⦋1⦌) s) := by
      intro i hi
      obtain rfl : i = 1 := (Fin.eq_one_of_ne_zero i hi)
      exact hs1
    let f : X ⟶ ⟨_, hY⟩ :=
      ObjectProperty.homMk (CategoryOfElements.homMk _ _ (SimplexCategory.mkOfSucc j).op rfl)
    have hinert : SSet.IsPlanarInertEdge SSet.planarRMProj.{0} (edge f) := by
      refine ⟨⟨j, j.isLt, SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun i => Fin.ext ?_))⟩, isCocartesianEdge_edge_planarRM f⟩
      change ((SimplexCategory.mkOfSucc j).toOrderHom i : ℕ) = (i : ℕ) + j
      fin_cases i
      · exact (Nat.zero_add _).symm
      · exact Nat.add_comm _ _
    have heq : barMap (SimplexCategory.mkOfSucc j).toOrderHom (y X) = y ⟨_, hY⟩ :=
      map_valOver_eq (Φ.map f) _ _ _ (Functor.congr_hom hΦ f)
        (map_eq_of_isCocartesianEdge (liftedNerveMap_app_edge Φ f ▸ hφ.2 _ hinert))
    have h0 := congrFun heq (0 : Fin 1)
    refine (((segProd_succ (y X) j j.isLt).symm.trans h0).trans (hobj s hY)).trans ?_
    rw [hs0, hs1]
    exact congrArg (chain a m _) (X.property j.succ (Fin.succ_ne_zero j)).symm
  have hineq : ∀ {n : ℕ} (s : (Δ[1] : SSet.{0}) _⦋n⦌)
      (hs : SSet.IsPlanarRMObject (Functor.elementsMk (Δ[1] : SSet.{0}) (op ⦋n⦌) s))
      (θ : ⦋1⦌ ⟶ ⦋n⦌) (s' : (Δ[1] : SSet.{0}) _⦋1⦌)
      (hs' : SSet.IsPlanarRMObject (Functor.elementsMk (Δ[1] : SSet.{0}) (op ⦋1⦌) s')),
      (Δ[1] : SSet.{0}).map θ.op s = s' →
        segProd (stepFam (chain a m) (SSet.stdSimplex.objEquiv s).toOrderHom)
            (θ.toOrderHom 0) (θ.toOrderHom 1) ≤
          chain a m ((SSet.stdSimplex.objEquiv s').toOrderHom 0)
            ((SSet.stdSimplex.objEquiv s').toOrderHom 1) := by
    intro n s hs θ s' hs' hθ
    let f : (⟨_, hs⟩ : SSet.PlanarRM) ⟶ ⟨_, hs'⟩ :=
      ObjectProperty.homMk (CategoryOfElements.homMk _ _ θ.op hθ)
    have h := hle f (0 : Fin 1)
    rw [show y (⟨_, hs⟩ : SSet.PlanarRM) =
      stepFam (chain a m) (SSet.stdSimplex.objEquiv s).toOrderHom from funext (hcell _)] at h
    exact h.trans (hobj s' hs').le
  have ha : 1 ≤ a := by
    have h := hineq (SSet.stdSimplex.const 1 1 (op ⦋0⦌)) (fun _ _ => rfl) (SimplexCategory.σ 0)
      (SSet.stdSimplex.const 1 1 (op ⦋1⦌)) (fun _ _ => rfl) rfl
    exact (segProd_self _ 0).symm.le.trans h
  have htwo : ∀ x : Fin 2 → P, segProd x 0 2 = x 0 * x 1 := fun x => by
    rw [← segProd_mul x (show 0 ≤ 1 by omega) (show 1 ≤ 2 by omega),
      segProd_succ x 0 (by omega), segProd_succ x 1 (by omega)]
    rfl
  have haa : a * a ≤ a := by
    have h := hineq (SSet.stdSimplex.const 1 1 (op ⦋2⦌)) (fun _ _ => rfl) (SimplexCategory.δ 1)
      (SSet.stdSimplex.const 1 1 (op ⦋1⦌)) (fun _ _ => rfl) rfl
    exact (htwo _).symm.le.trans h
  have hma : m * a ≤ m := by
    have h := hineq (SSet.stdSimplex.objMk ⟨(![0, 1, 1] : Fin 3 → Fin 2), by decide⟩)
      (by unfold SSet.IsPlanarRMObject; decide) (SimplexCategory.δ 1)
      (SSet.stdSimplex.objMk OrderHom.id) moduleObj.property
      (SSet.stdSimplex.ext _ _ (by decide))
    exact (htwo _).symm.le.trans h
  refine ⟨a, m, ha, haa, hma, hom_ext_of_faithful (OrderedElements.π (operatorsFunctor P))
    (hφ.1.trans rfl) fun v => ?_⟩
  obtain ⟨X, hX⟩ := ComposableArrows.mk₀_surjective v.down
  obtain rfl : v = vertex X := ULift.ext _ _ hX
  exact ULift.ext _ _ (ComposableArrows.ext₀ ((OrderedElements.mk_map_eqToHom
    (operatorsFunctor P) (Φ.obj X) (hb X)).symm.trans
      (congrArg (OrderedElements.mk X.obj.1) (funext (hcell X)))))

/-- A morphism of generalized non-symmetric ∞-operads from `RM` with the value `(m)` at `(0, 1)`
and `(a)` at `(1, 1)` has `m * a ≤ m`. -/
theorem mul_le_of_isGeneralizedOperadMap {a m : P}
    (φ : liftedNerve SSet.PlanarRM ⟶ liftedNerve (OrderedElements (operatorsFunctor P)))
    (hφ : SSet.IsGeneralizedOperadMap SSet.planarRMProj.{0} (operatorsProj P) φ)
    (hm : φ.app _ (vertex moduleObj) = vertex ⟨op ⦋1⦌, fun _ : Fin 1 => m⟩)
    (ha : φ.app _ (vertex algebraObj) = vertex ⟨op ⦋1⦌, fun _ : Fin 1 => a⟩) : m * a ≤ m := by
  obtain ⟨a', m', ha', haa', hma', rfl⟩ := exists_eq_rightModuleMap φ hφ
  rw [(rightModuleMap_values ha' haa' hma').1] at hm
  rw [(rightModuleMap_values ha' haa' hma').2] at ha
  have hv : ∀ u v : P, vertex (⟨op ⦋1⦌, fun _ : Fin 1 => u⟩ :
      OrderedElements (operatorsFunctor P)) = vertex ⟨op ⦋1⦌, fun _ : Fin 1 => v⟩ → u = v := by
    intro u v h
    have h1 := congrArg (fun z : (liftedNerve (OrderedElements (operatorsFunctor P))) _⦋0⦌ =>
      z.down.obj 0) h
    injection h1 with _ h2
    exact congrFun h2 (0 : Fin 1)
  rw [← hv _ _ hm, ← hv _ _ ha]
  exact hma'

section Example

open scoped Pointwise

/-- Products of subsets of the permutations of three letters are monotone in the right
factor. -/
local instance : MulLeftMono (Set (Equiv.Perm (Fin 3))) :=
  ⟨fun _ _ _ h => Set.mul_subset_mul_left h⟩

/-- Products of subsets of the permutations of three letters are monotone in the left factor. -/
local instance : MulRightMono (Set (Equiv.Perm (Fin 3))) :=
  ⟨fun _ _ _ h => Set.mul_subset_mul_right h⟩

/-- The algebra `{1, (0 1)}` among the subsets of the permutations of three letters. -/
def swapAlgebra : Set (Equiv.Perm (Fin 3)) := {1, Equiv.swap 0 1}

/-- The left coset `{(1 2), (0 1)(1 2)}` of `{1, (0 1)}` acted on from the left by it. -/
def swapCoset : Set (Equiv.Perm (Fin 3)) := {Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 2}

/-- In the subsets of the permutations of three letters, with their product and inclusion, the
algebra `a = {1, (0 1)}` satisfies `a * m ≤ m` for `m = {(1 2), (0 1)(1 2)}` but not `m * a ≤ m`,
and no right module has the values `m` and `a`. -/
theorem exists_act_left_not_rightModule :
    1 ≤ swapAlgebra ∧ swapAlgebra * swapAlgebra ≤ swapAlgebra ∧
      swapAlgebra * swapCoset ≤ swapCoset ∧ ¬ swapCoset * swapAlgebra ≤ swapCoset ∧
      ∀ φ, SSet.IsGeneralizedOperadMap SSet.planarRMProj.{0}
          (operatorsProj (Set (Equiv.Perm (Fin 3)))) φ →
        φ.app _ (vertex algebraObj) = vertex ⟨op ⦋1⦌, fun _ : Fin 1 => swapAlgebra⟩ →
        φ.app _ (vertex moduleObj) ≠ vertex ⟨op ⦋1⦌, fun _ : Fin 1 => swapCoset⟩ := by
  have hnot : ¬ swapCoset * swapAlgebra ≤ swapCoset := fun h => by
    have h1 := h (Set.mul_mem_mul (Set.mem_insert (Equiv.swap (1 : Fin 3) 2) _)
      (Or.inr rfl : Equiv.swap (0 : Fin 3) 1 ∈ swapAlgebra))
    simp only [swapCoset, Set.mem_insert_iff, Set.mem_singleton_iff] at h1
    revert h1
    decide
  refine ⟨?_, ?_, ?_, hnot, fun φ hφ ha hm => hnot (mul_le_of_isGeneralizedOperadMap φ hφ hm ha)⟩
  · intro x hx
    obtain rfl : x = 1 := hx
    exact Set.mem_insert _ _
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    simp only [swapAlgebra, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy ⊢
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    simp only [swapAlgebra, swapCoset, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy ⊢
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

end Example

end FoundationalLemmas.PlanarModules
