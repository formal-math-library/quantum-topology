import Canon.Lemmas.HigherCat.HomSpaceSegal
import Canon.Lemmas.HigherCat.LoopingPath
import Canon.Lemmas.HigherCat.LoopingPi

/-!
# Loopings of symmetric monoidal fold Segal spaces

The looping of a symmetric monoidal fold Segal space at its unit is again symmetric monoidal:
its values are fold Segal spaces, because spaces of arrows of fold Segal spaces are, and its
Segal maps are levelwise weak homotopy equivalences, because homotopy fibres commute with
products.

## Main results

* `HigherCat.IsSymmetricMonoidal.loopGamma`: the `k`-fold looping of a symmetric monoidal
  (n+k)-fold Segal space is a symmetric monoidal n-fold Segal space.
* `HigherCat.IsSymmetricMonoidal.exists_loopGamma_span`: the loopings at two objects of the
  value at `⟨0⟩` are joined by a span of levelwise weak homotopy equivalences.
-/

universe u

open CategoryTheory Simplicial Opposite Limits

namespace HigherCat

open NUpleSimplicialSpace

variable {n : ℕ}

/-- The `k`-fold looping of a symmetric monoidal (n+k)-fold Segal space `A`, at the images of
any object `e` of `A⟨0⟩`, is a symmetric monoidal n-fold Segal space. -/
theorem IsSymmetricMonoidal.loopGamma {k : ℕ}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)} (hA : IsSymmetricMonoidal A)
    (e : (A.obj (0 : ℕ)).Obj) : IsSymmetricMonoidal (loopGamma k A e) := by
  refine ⟨fun m => IsNFoldSegal.iteratedLooping k (hA.1 m) _, fun m K => ?_⟩
  cases k with
  | zero => exact hA.2 m K
  | succ k =>
    have kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M) := fun m M =>
      (hA.1 m).1.kanComplex_obj (Fin.last _) M.unop
    exact isWeakEquivalence_pi_lift_iteratedLoopingMap_app (k + 1)
      (fun β => A.map (SegalGamma.segalMorphism m β))
      (fun β => objMap_map_gammaBase A e _) (kA _) (fun _ => kA _) (hA.2 m) K

/-- Different choices of the unit give equivalent loopings. Let `A` be a symmetric monoidal
(n+k)-fold Segal space. For any two objects `e`, `e'` of `A⟨0⟩`, the `k`-fold loopings of `A`
at `e` and at `e'` are joined by a span of maps of functors out of `Γ` that are weak homotopy
equivalences in every level of every value. -/
theorem IsSymmetricMonoidal.exists_loopGamma_span {k : ℕ}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)} (hA : IsSymmetricMonoidal A)
    (e e' : (A.obj (0 : ℕ)).Obj) :
    ∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (p : B ⟶ HigherCat.loopGamma k A e)
      (q : B ⟶ HigherCat.loopGamma k A e'),
      (∀ m K, IsWeakEquivalence ((p.app m).app K)) ∧
        ∀ m K, IsWeakEquivalence ((q.app m).app K) := by
  cases k with
  | zero =>
    exact ⟨A, 𝟙 A, 𝟙 A, fun _ _ => isWeakEquivalence_id _, fun _ _ => isWeakEquivalence_id _⟩
  | succ k =>
    exact HigherCat.exists_loopGamma_span (k + 1) A
      (fun m M => (hA.1 m).1.kanComplex_obj (Fin.last _) M.unop) (hA.π₀_mk_obj_zero_eq e e')

end HigherCat
