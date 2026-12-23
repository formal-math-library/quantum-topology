/-
Iterated monoids in complete Segal spaces are hybrid and connected.
-/
import Canon.HigherCat.EnMonoidal
import Canon.HigherCat.KMonoidal
import Canon.HigherCat.NCategory
import Canon.Lemmas.HigherCat.BarSpace
import Canon.Lemmas.HigherCat.Contractible
import Canon.Lemmas.HigherCat.HoPullbackComplete
import Canon.Lemmas.HigherCat.HybridDiscrete
import Canon.Lemmas.HigherCat.PathArrow
import Canon.Lemmas.HigherCat.PrependIndex
import Canon.Lemmas.HigherCat.ToComponents

/-!
# Iterated monoids and connectivity

* `Published2.Links.HigherCat.isWeakEquivalence_toUnit_of_isJConnected`: connectivity at a later
  place gives it at the earlier ones.
* `Published2.Links.HigherCat.isHybrid_and_isJConnected_of_isIteratedMonoid`: a monoid in each of
  `k` directions is a k-hybrid Segal space that is connected in these directions.
* `Published2.Links.HigherCat.isNCategory_of_iso`: being an n-category is invariant under
  isomorphism.
-/

universe u

open CategoryTheory Simplicial Opposite CartesianMonoidalCategory

namespace Published2.Links.HigherCat

open _root_.HigherCat _root_.HigherCat.NUpleSimplicialSpace

variable {n k : ℕ}

/-- An n-uple simplicial space isomorphic to an n-category is an n-category. -/
theorem isNCategory_of_iso {X Y : NUpleSimplicialSpace.{u} n} (e : X ≅ Y) (h : IsNCategory X) :
    IsNCategory Y := by
  induction n with
  | zero => exact ⟨h.1.of_iso e, (isWeakEquivalence_toComponents_iff_of_iso (e.app _)).1 h.2⟩
  | succ n ih =>
    refine ⟨h.1.of_iso e, fun x y => ?_⟩
    have hz : ∀ z : Y.Obj, objMap e.hom (objMap e.inv z) = z := fun z =>
      congrArg (fun t : Y ⟶ Y => objMap t z) e.inv_hom_id
    have := isIso_homSpaceMap e.hom (objMap e.inv x) (objMap e.inv y)
    have key := ih (asIso (homSpaceMap e.hom (objMap e.inv x) (objMap e.inv y))) (h.2 _ _)
    rwa [hz, hz] at key

/-- A multi-index with a `0` at place `i` and `1` before it is unchanged by freezing these
entries. -/
theorem freezeFunctor_one_obj_eq {i : Fin n} {m : Fin n → SimplexCategory} (h₀ : m i = ⦋0⦌)
    (h₁ : ∀ a, a < i → m a = ⦋1⦌) : (freezeFunctor i fun _ => ⦋1⦌).obj m = m := by
  funext a
  rw [freezeFunctor_obj_apply]
  split_ifs with h h'
  · exact (h₁ a h).symm
  · rw [h', h₀]
  · rfl

/-- In an n-fold Segal space that is `j`-connected, a level with a `0` at place `i ≤ j` and `1` at
every earlier place is weakly contractible. -/
theorem isWeakEquivalence_toUnit_of_isJConnected {X : NUpleSimplicialSpace.{u} n}
    (hX : IsNFoldSegal X) {j : ℕ} (h : IsJConnected j X) (hj : j < n) {i : Fin n} (hij : i.1 ≤ j)
    {m : Fin n → SimplexCategory} (h₀ : m i = ⦋0⦌) (h₁ : ∀ a, a < i → m a = ⦋1⦌) :
    IsWeakEquivalence (toUnit (X.obj (op m))) := by
  rw [← freezeFunctor_one_obj_eq h₀ h₁]
  refine (isWeakEquivalence_toUnit_iff (hX.2 i (fun _ => ⦋1⦌) m)).1
    (isWeakEquivalence_toUnit_of_index_retract X (fun a => ?_) (h ⟨j, hj⟩ rfl (zeroIndex n)))
  rw [freezeFunctor_obj_apply, freezeFunctor_obj_apply]
  by_cases ha : a < i
  · have ha' : a < (⟨j, hj⟩ : Fin n) := lt_of_lt_of_le (Fin.lt_def.1 ha) hij
    exact Or.inl (by rw [if_pos ha, if_pos ha'])
  · exact Or.inr (by rw [if_neg ha]; split <;> rfl)

/-- A monoid in complete n-fold Segal spaces in each of `k` directions is a k-hybrid Segal space
that is connected in these directions. -/
theorem isHybrid_and_isJConnected_of_isIteratedMonoid {X : NUpleSimplicialSpace.{u} (k + n)}
    (h : IsIteratedMonoid k X) : IsHybrid (0 + k) X ∧ ∀ j : ℕ, j + 1 = k → IsJConnected j X := by
  obtain ⟨hA, hB, hC⟩ := h
  have e : ∀ x : Fin (k + n) → SimplexCategory,
      (prependIndexFunctor (fun i => x (Fin.castAdd n i)) n).obj (fun j => x (Fin.natAdd k j)) =
        x := prependIndexFunctor_obj_comp
  have hF : ∀ (i : Fin k) (x y : Fin (k + n) → SimplexCategory),
      IsWeakEquivalence (toUnit (X.obj (op ((freezeFunctor (Fin.castAdd n i) x).obj y)))) :=
    fun i x y => hB i _ (by rw [freezeFunctor_obj_apply, if_neg (lt_irrefl _), if_pos rfl])
  have hW : ∀ (i : Fin k) (x : Fin (k + n) → SimplexCategory),
      IsEssentiallyConstant ((freezeFunctor (Fin.castAdd n i) x).op ⋙ X) := fun i x y =>
    (hF i x y).of_comp_right ((toUnit_unique (toUnit _) _).subst (hF i x (zeroIndex _)))
  refine ⟨⟨⟨fun i x => ?_, fun i x => ?_⟩, fun x => ?_, fun i hi => ?_, fun i hi => ?_⟩,
    fun j hj i hi x => ?_⟩
  · induction i using Fin.addCases with
    | left i => exact hC i x
    | right j =>
      have := (hA fun i => x (Fin.castAdd n i)).1.1 j fun j => x (Fin.natAdd k j)
      rwa [slice_prependIndexFunctor_comp, e] at this
  · induction i using Fin.addCases with
    | left i => exact hW i x
    | right j =>
      have := isEssentiallyConstant_freezeFunctor_natAdd (Y := X) _ j _
        ((hA fun i => x (Fin.castAdd n i)).1.2 j fun j => x (Fin.natAdd k j))
      rwa [e] at this
  · have := (hA fun i => x (Fin.castAdd n i)).2.1 fun j => x (Fin.natAdd k j)
    rw [← e x]
    exact this
  · induction i using Fin.addCases with
    | left i => exact absurd hi (by simp)
    | right j =>
      intro x
      have := (hA fun i => x (Fin.castAdd n i)).2.2 j fun j => x (Fin.natAdd k j)
      rwa [slice_prependIndexFunctor_comp, ← zeroAfter_natAdd_prependIndexFunctor, e] at this
  · induction i using Fin.addCases with
    | left i =>
      refine (satisfiesSC_iff_isWeakEquivalence X _).2 fun x =>
        ⟨⟨PUnit.{u + 1}, discreteHomEquiv.symm fun _ => PUnit.unit, ?_⟩, hW i _⟩
      refine IsWeakEquivalence.of_comp_right
        ((isWeakEquivalence_toUnit_discrete_iff PUnit.{u + 1}).2 ⟨inferInstance⟩) ?_
      rw [toUnit_unique (_ ≫ toUnit _) (toUnit _)]
      exact hF i x _
    | right j => exact absurd hi (by simp)
  · induction i using Fin.addCases with
    | left i => exact hF i _ x
    | right i => exact absurd hi (by simp; omega)

end Published2.Links.HigherCat
