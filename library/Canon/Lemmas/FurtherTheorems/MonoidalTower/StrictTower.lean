import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.DwyerKan
import Canon.Lemmas.HigherCat.StrictModel
import Canon.Lemmas.FurtherTheorems.MonoidalTower.Deloopings

/-!
# The tower of a symmetric monoidal higher category

The deloopings of a symmetric monoidal complete n-fold Segal space `A` have one object, one
1-morphism and so on only up to weak equivalence.  Their strict models form a tower.

## Main result

* `FurtherTheorems.MonoidalTower.exists_isSymmetricMonoidalTower`
-/

universe u

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace

namespace FurtherTheorems.MonoidalTower

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- A symmetric monoidal complete n-fold Segal space `A` gives a symmetric monoidal structure on
`A⟨1⟩`, a tower of k-monoidal Segal spaces that are weakly equivalent to the deloopings of `A`. -/
theorem exists_isSymmetricMonoidalTower (hA : IsSymmetricMonoidalComplete A) :
    ∃ X : ∀ k : ℕ, NUpleSimplicialSpace.{u} (n + k), X 0 = A.obj (1 : ℕ) ∧
      IsSymmetricMonoidalTower X ∧ (∀ k, IsKMonoidal k 0 (X k)) ∧
        ∀ k, ∃ φ : (iteratedDelooping k A).obj (1 : ℕ) ⟶ X k,
          ∀ K, IsWeakEquivalence (φ.app K) := by
  have kA : ∀ (m : SegalGamma) K, SSet.KanComplex ((A.obj m).obj K) := fun m K =>
    (hA.2 m).2.1 K.unop
  have hD : ∀ k, IsHybrid (0 + k) ((iteratedDelooping k A).obj (1 : ℕ)) := fun k =>
    (Nat.zero_add k).symm ▸ isHybrid_iteratedDelooping hA k (1 : ℕ)
  choose Y φ hφ hY using fun k => exists_isKMonoidal_of_isHybrid (hD k) fun j hj =>
    isJConnected_iteratedDelooping hA (by omega) (1 : ℕ)
  let X : ∀ k : ℕ, NUpleSimplicialSpace.{u} (n + k) :=
    Nat.rec (A.obj (1 : ℕ)) fun k _ => Y (k + 1)
  have hX : ∀ k, ∃ ψ : (iteratedDelooping k A).obj (1 : ℕ) ⟶ X k,
      ∀ K, IsWeakEquivalence (ψ.app K) :=
    Nat.rec ⟨𝟙 _, fun _ => isWeakEquivalence_id _⟩ fun k _ => ⟨φ (k + 1), hφ (k + 1)⟩
  refine ⟨X, rfl, ⟨hA.2 (1 : ℕ), fun k => ⟨⟨?_, fun j hj => ?_⟩, fun x => ?_⟩⟩,
    Nat.rec ⟨hD 0, fun j hj => absurd hj j.succ_ne_zero⟩ fun k _ => hY (k + 1), hX⟩
  · simpa only [Nat.zero_add] using (hY (k + 1)).1
  · exact (isJConnected_iff_of_levelwise (φ (k + 1)) (hφ (k + 1))).1
      (isJConnected_iteratedDelooping hA (by omega) (1 : ℕ))
  · obtain ⟨ψ, hψ⟩ := hX k
    obtain ⟨e⟩ := nonempty_arrows_delooping_iso (iteratedDelooping k A) (1 : ℕ)
    have kY : ∀ K, SSet.KanComplex ((Y (k + 1)).obj K) := fun K =>
      (hY (k + 1)).1.2.1 K.unop
    refine (Relation.EqvGen.symm _ _ (.rel _ _ ⟨ψ, hψ⟩)).trans _ _ _
      (.trans _ ((Y (k + 1)).curry.obj (op ⦋1⦌)) _ (.rel _ _ ⟨e.inv ≫
        (curryMap (φ (k + 1))).app (op ⦋1⦌), fun K => ?_⟩)
        (.symm _ _ (.rel _ _ ⟨hoPullbackFunctor.fst _ _, fun K =>
          isWeakEquivalence_homSpace_fst kY x x K.unop ?_⟩)))
    · exact (isWeakEquivalence_of_isIso (e.app K).inv).comp (hφ (k + 1) _)
    · exact (isWeakEquivalence_toUnit_iff (hφ (k + 1) _)).1
        (isWeakEquivalence_toUnit_iteratedDelooping hA.1 kA (k + 1) (1 : ℕ) _ 0
          (Nat.succ_pos k) rfl)

end FurtherTheorems.MonoidalTower
