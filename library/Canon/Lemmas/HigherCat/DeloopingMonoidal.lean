import Canon.Lemmas.HigherCat.DeloopingSegal
import Canon.Lemmas.HigherCat.GammaSmashSegal

/-!
# The delooping of a symmetric monoidal fold Segal space is symmetric monoidal

Let `A` be a symmetric monoidal n-fold Segal space, a functor out of Segal's category `Γ`,
whose levels are Kan complexes. Its delooping `HigherCat.delooping A`, the functor out of `Γ`
whose value at `⟨m⟩` is the bar construction of `⟨j⟩ ↦ A(⟨j⟩ ∧ ⟨m⟩)`, is a symmetric monoidal
(n+1)-fold Segal space: each value is an (n+1)-fold Segal space, because `⟨j⟩ ↦ A(⟨j⟩ ∧ ⟨m⟩)` is
again symmetric monoidal, and the Segal maps of the delooping are, level by level, the maps
from `A(⟨l⟩ ∧ ⟨m⟩)` to the `m`-fold power of `A(⟨l⟩ ∧ ⟨1⟩)`. Hence all the iterated deloopings
are symmetric monoidal.

## Main results

* `HigherCat.IsSymmetricMonoidal.delooping`: the delooping is symmetric monoidal.
* `HigherCat.IsSymmetricMonoidal.iteratedDelooping`: the iterated deloopings are symmetric
  monoidal.
-/

universe u

open CategoryTheory Simplicial Opposite Limits

namespace HigherCat

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- The levels of the values of the delooping of a functor out of `Γ` are levels of its values:
they are Kan complexes if those are. -/
theorem kanComplex_delooping_obj_obj
    (kA : ∀ (m : SegalGamma) K, SSet.KanComplex ((A.obj m).obj K)) (m : SegalGamma)
    (L : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex (((delooping A).obj m).obj L) :=
  kA _ _

/-- The delooping of a symmetric monoidal n-fold Segal space whose levels are Kan complexes is a
symmetric monoidal (n+1)-fold Segal space. -/
theorem IsSymmetricMonoidal.delooping (hA : IsSymmetricMonoidal A)
    (kA : ∀ (m : SegalGamma) K, SSet.KanComplex ((A.obj m).obj K)) :
    IsSymmetricMonoidal (delooping A) :=
  ⟨fun m => (hA.smashRight_obj_comp kA m).isNFoldSegal_deloopingSpace fun _ K => kA _ K,
    fun m L => hA.isWeakEquivalence_pi_lift_smashRight_map_app kA m (L.unop 0).len
      (op fun j => L.unop j.succ)⟩

/-- The levels of the values of the iterated deloopings of a functor out of `Γ` are levels of
its values: they are Kan complexes if those are. -/
theorem kanComplex_iteratedDelooping_obj_obj :
    ∀ (k : ℕ) {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n},
      (∀ (m : SegalGamma) K, SSet.KanComplex ((A.obj m).obj K)) →
      ∀ (m : SegalGamma) (L : (Fin (n + k) → SimplexCategory)ᵒᵖ),
        SSet.KanComplex (((iteratedDelooping k A).obj m).obj L)
  | 0, _, _, kA => kA
  | k + 1, _, _, kA =>
    kanComplex_delooping_obj_obj (kanComplex_iteratedDelooping_obj_obj k kA)

/-- The `k`-fold delooping of a symmetric monoidal n-fold Segal space whose levels are Kan
complexes is a symmetric monoidal (n+k)-fold Segal space. -/
theorem IsSymmetricMonoidal.iteratedDelooping :
    ∀ (k : ℕ) {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n},
      IsSymmetricMonoidal A → (∀ (m : SegalGamma) K, SSet.KanComplex ((A.obj m).obj K)) →
      IsSymmetricMonoidal (iteratedDelooping k A)
  | 0, _, _, hA, _ => hA
  | k + 1, _, _, hA, kA =>
    (IsSymmetricMonoidal.iteratedDelooping k hA kA).delooping
      (kanComplex_iteratedDelooping_obj_obj k kA)

end HigherCat
