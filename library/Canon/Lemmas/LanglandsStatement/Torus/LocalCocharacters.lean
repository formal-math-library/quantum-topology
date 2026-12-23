/-
The locally constant cocharacter of a point of the affine Grassmannian of a torus.
-/
import Canon.Lemmas.ClassicalLanglands.TorusGrassmannian.SheafCocharacter
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Locally constant cocharacters and basic opens

Over a reduced algebra a point of `LT/L⁺T` is `t^λ` on a basic open exactly when its locally
constant function is `λ` there.

## Main results

* `LanglandsStatement.loopQuotient_map_tPow`: the image of the rational point `t^λ`.
* `LanglandsStatement.map_away_eq_tPow_iff`: being `t^λ` on a basic open.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace LanglandsStatement

variable (k : Type u) [CommRing k] {M : Type u} [AddCommGroup M]

/-- The rational point `t^λ` goes to the point `t^λ` over every algebra. -/
theorem loopQuotient_map_tPow (R : CommAlgCat.{u} k) (lam : M →+ ℤ) :
    (loopQuotient k (AddMonoidAlgebra k M)).map (CommAlgCat.ofHom (Algebra.ofId k R))
        (loopQuotientPoint k (AddMonoidAlgebra k M) (CommAlgCat.of k k)
          (AffineGrassmannian.tPow k (AddMonoidAlgebra k M)
            (AddMonoidAlgebra.mapDomainBialgHom k lam))) =
      loopQuotientPoint k (AddMonoidAlgebra k M) R (tPowLoop k R lam) :=
  torusCosetPoint_map k M (R := CommAlgCat.of k k) (R' := R) _
    (AffineGrassmannian.ofLoop k _ (CommAlgCat.of k k) _)

variable [Module.Free ℤ M] [Module.Finite ℤ M]

/-- A point over a reduced algebra is `t^λ` on the basic open of `f` exactly when its function is
`λ` there. -/
theorem map_away_eq_tPow_iff {R : CommAlgCat.{u} k} [_root_.IsReduced R]
    (y : (loopQuotient k (AddMonoidAlgebra k M)).obj R) (f : R) (lam : M →+ ℤ) :
    (loopQuotient k (AddMonoidAlgebra k M)).map
        (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Localization.Away f))) y =
      (loopQuotient k (AddMonoidAlgebra k M)).map
        (CommAlgCat.ofHom (Algebra.ofId k (Localization.Away f)))
        (loopQuotientPoint k (AddMonoidAlgebra k M) (CommAlgCat.of k k)
          (AffineGrassmannian.tPow k (AddMonoidAlgebra k M)
            (AddMonoidAlgebra.mapDomainBialgHom k lam))) ↔
      ∀ p : PrimeSpectrum R, f ∉ p.asIdeal → torusQuotientEquiv k M R y p = lam := by
  rw [loopQuotient_map_tPow k (CommAlgCat.of k (Localization.Away f)) lam,
    ← (torusQuotientEquiv k M (CommAlgCat.of k (Localization.Away f))).injective.eq_iff,
    torusQuotientEquiv_map, torusQuotientEquiv_tPow]
  refine ⟨fun h p hp => ?_, fun h => LocallyConstant.ext fun q => ?_⟩
  · obtain ⟨q, rfl⟩ := (PrimeSpectrum.localization_away_comap_range (Localization.Away f) f).symm ▸
      (show p ∈ (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum R)) from hp)
    exact DFunLike.congr_fun h q
  · refine h _ ?_
    change PrimeSpectrum.comap (algebraMap R (Localization.Away f)) q ∈
      (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum R))
    rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away f) f]
    exact ⟨q, rfl⟩

/-- A locally constant function that is `λ` near a prime is `λ` on a basic open around it. -/
theorem exists_basicOpen_eq {R : Type u} [CommRing R] {A : Type*}
    (l : LocallyConstant (PrimeSpectrum R) A) (p : PrimeSpectrum R) :
    ∃ f : R, f ∉ p.asIdeal ∧ ∀ q : PrimeSpectrum R, f ∉ q.asIdeal → l q = l p := by
  obtain ⟨_, ⟨f, rfl⟩, hp, hle⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (show p ∈ {q | l q = l p} from rfl) (l.isLocallyConstant.isOpen_fiber (l p))
  exact ⟨f, hp, fun q hq => hle hq⟩

end LanglandsStatement

end
