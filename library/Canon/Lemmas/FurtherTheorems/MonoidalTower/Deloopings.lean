import Canon.HigherCat.GammaComplete
import Canon.Lemmas.HigherCat.DeloopingMonoidal
import Canon.Lemmas.HigherCat.DeloopingSpaceKMonoidal
import Canon.Lemmas.HigherCat.LoopDelooping
import Canon.FurtherTheorems.MonoidalTower

/-!
# The deloopings of a symmetric monoidal higher category

Let `A` be a symmetric monoidal complete n-fold Segal space, a functor out of Segal's category `Γ`.
The levels of its `k`-fold delooping with an index `0` in one of the `k` new directions are levels
of `A⟨0⟩`, so they are weakly contractible, and the other directions are complete. So the
deloopings are connected and hybrid, each the looping of the next, and form a symmetric monoidal
structure on `A⟨1⟩`.

## Main results

* `FurtherTheorems.MonoidalTower.isHybrid_iteratedDelooping`,
  `FurtherTheorems.MonoidalTower.isJConnected_iteratedDelooping`: the deloopings are hybrid and
  connected.
* `FurtherTheorems.MonoidalTower.isSymmetricMonoidalTower_iteratedDelooping`: the tower of deloopings.
-/

universe u

open CategoryTheory Simplicial Opposite CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

namespace FurtherTheorems.MonoidalTower

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- A diagram whose levels with index `0` at the place `j` are weakly contractible is discrete
there. -/
theorem satisfiesSC_of_isWeakEquivalence_toUnit {X : NUpleSimplicialSpace.{u} n} {j : Fin n}
    (h : ∀ L : Fin n → SimplexCategory, L j = ⦋0⦌ → IsWeakEquivalence (toUnit (X.obj (op L)))) :
    SatisfiesSC X j := by
  have hz : ∀ k x, IsWeakEquivalence (toUnit (X.obj (op ((freezeFunctor j k).obj x)))) :=
    fun k x => h _ (by rw [freezeFunctor_obj_apply, if_neg (lt_irrefl _), if_pos rfl])
  refine (satisfiesSC_iff_isWeakEquivalence X j).2 fun k => ⟨⟨PUnit,
    discreteHomEquiv.symm fun _ => PUnit.unit, IsWeakEquivalence.of_comp_right
      ((isWeakEquivalence_toUnit_discrete_iff PUnit.{u + 1}).2 ⟨inferInstance⟩) ?_⟩, fun x =>
    IsWeakEquivalence.of_comp_right (hz k x) ?_⟩
  · rw [toUnit_unique (_ ≫ toUnit _) (toUnit _)]
    exact hz k _
  · rw [toUnit_unique (_ ≫ toUnit _) (toUnit _)]
    exact hz k _

/-- The levels of the `k`-fold delooping with an index `0` in one of the new directions are weakly
contractible. -/
theorem isWeakEquivalence_toUnit_iteratedDelooping (hA : IsSymmetricMonoidal A)
    (kA : ∀ (m : SegalGamma) K, SSet.KanComplex ((A.obj m).obj K)) :
    ∀ (k : ℕ) (m : SegalGamma) (L : Fin (n + k) → SimplexCategory) (i : Fin (n + k)),
      (i : ℕ) < k → L i = ⦋0⦌ →
        IsWeakEquivalence (toUnit (((iteratedDelooping k A).obj m).obj (op L)))
  | 0, _, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | k + 1, m, L, i, hi, hL => by
    induction i using Fin.cases with
    | zero =>
      have h : ∀ j : ℕ, j = 0 → IsWeakEquivalence
          (toUnit (((iteratedDelooping k A).obj (j : SegalGamma)).obj (op fun i => L i.succ))) := by
        rintro j rfl
        exact (hA.iteratedDelooping k kA).isWeakEquivalence_toUnit_obj_zero _
      refine h (Nat.mul (L 0).len m) ?_
      rw [hL]
      exact Nat.zero_mul _
    | succ i =>
      exact isWeakEquivalence_toUnit_iteratedDelooping hA kA k _ (fun j => L j.succ) i
        (Nat.lt_of_succ_lt_succ hi) hL

/-- The directions of `A` are complete in the `k`-fold delooping. -/
theorem satisfiesCSS_iteratedDelooping (hA : ∀ m : SegalGamma, IsCompleteNFoldSegal (A.obj m)) :
    ∀ (k : ℕ) (m : SegalGamma) (i : Fin (n + k)), k ≤ (i : ℕ) →
      SatisfiesCSS ((iteratedDelooping k A).obj m) i
  | 0, m, i, _ => (hA m).2.2 i
  | k + 1, m, i, hi => fun K => by
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 (fun h : i = 0 => by subst h; simp at hi)
    have e : (fun j : Fin (n + k) => zeroAfter i.succ K j.succ) =
        zeroAfter i fun j => K j.succ := by
      funext j
      simp only [zeroAfter, Fin.succ_lt_succ_iff]
    refine isCompleteSegalSpace_slice_succ_joinFirst
      (SegalGamma.ofSimplex ⋙ SegalGamma.smashRight.obj m ⋙ iteratedDelooping k A) i _ ?_
    rw [e]
    exact satisfiesCSS_iteratedDelooping hA k _ i (Nat.le_of_succ_le_succ hi) _

/-- The `k`-fold delooping of a symmetric monoidal complete n-fold Segal space is k-hybrid. -/
theorem isHybrid_iteratedDelooping (hA : IsSymmetricMonoidalComplete A) (k : ℕ) (m : SegalGamma) :
    IsHybrid k ((iteratedDelooping k A).obj m) :=
  have kA : ∀ (m : SegalGamma) K, SSet.KanComplex ((A.obj m).obj K) := fun m K =>
    (hA.2 m).2.1 K.unop
  ⟨(hA.1.iteratedDelooping k kA).1 m, fun K => kanComplex_iteratedDelooping_obj_obj k kA m (op K),
    satisfiesCSS_iteratedDelooping hA.2 k m, fun j hj => satisfiesSC_of_isWeakEquivalence_toUnit
      fun L => isWeakEquivalence_toUnit_iteratedDelooping hA.1 kA k m L j hj⟩

/-- The `k`-fold delooping of a symmetric monoidal complete n-fold Segal space is connected in its
first `k` directions. -/
theorem isJConnected_iteratedDelooping (hA : IsSymmetricMonoidalComplete A) {k j : ℕ} (hj : j < k)
    (m : SegalGamma) : IsJConnected j ((iteratedDelooping k A).obj m) := fun i hi K =>
  isWeakEquivalence_toUnit_iteratedDelooping hA.1 (fun m K => (hA.2 m).2.1 K.unop) k m _ i
    (hi.trans_lt hj) (by rw [freezeFunctor_obj_apply, if_neg (lt_irrefl _), if_pos rfl])

/-- The arrows of the delooping of `A` are `A`. -/
theorem nonempty_arrows_delooping_iso (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (m : SegalGamma) : Nonempty (((delooping A).obj m).curry.obj (op ⦋1⦌) ≅ A.obj m) :=
  ⟨(deloopingArrowsIso A ≪≫ Functor.isoWhiskerRight SegalGamma.oneSmashRightIso A ≪≫
    A.leftUnitor).app m⟩

/-- The looping of the delooping of a symmetric monoidal n-fold Segal space `A` at any object is
weakly equivalent to `A`. -/
theorem areWeaklyEquivalent_looping_delooping (hA : IsSymmetricMonoidal A)
    (kA : ∀ (m : SegalGamma) K, SSet.KanComplex ((A.obj m).obj K)) (m : SegalGamma)
    (x : ((delooping A).obj m).Obj) :
    CobordismProgram.AreWeaklyEquivalent (A.obj m) (((delooping A).obj m).looping x) := by
  obtain ⟨e⟩ := nonempty_arrows_delooping_iso A m
  refine .symm _ _ (.rel _ _ ⟨(hoPullbackFunctor.fst _ _ :
    ((delooping A).obj m).homSpace x x ⟶ _) ≫ e.hom, fun K => ?_⟩)
  exact (isWeakEquivalence_homSpace_fst (kanComplex_delooping_obj_obj kA m) x x K.unop
    (hA.isWeakEquivalence_toUnit_delooping_obj_obj m _ rfl)).comp
      (isWeakEquivalence_of_isIso (e.app K).hom)

/-- The deloopings of a symmetric monoidal complete n-fold Segal space `A` form a symmetric monoidal
structure on `A⟨1⟩`. -/
theorem isSymmetricMonoidalTower_iteratedDelooping (hA : IsSymmetricMonoidalComplete A) :
    IsSymmetricMonoidalTower fun k => (iteratedDelooping k A).obj (1 : ℕ) := by
  have kA : ∀ (m : SegalGamma) K, SSet.KanComplex ((A.obj m).obj K) := fun m K =>
    (hA.2 m).2.1 K.unop
  exact ⟨hA.2 (1 : ℕ), fun k => ⟨⟨isHybrid_iteratedDelooping hA (k + 1) (1 : ℕ), fun j hj =>
    isJConnected_iteratedDelooping hA (by omega) (1 : ℕ)⟩,
    areWeaklyEquivalent_looping_delooping (hA.1.iteratedDelooping k kA)
      (kanComplex_iteratedDelooping_obj_obj k kA) (1 : ℕ)⟩⟩

end FurtherTheorems.MonoidalTower
