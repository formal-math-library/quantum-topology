/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.WeightLevelClasses
import Canon.Lemmas.LanglandsSatake.Fibre.WeightMonoidal

/-!
# Weights of cohomology from the classes of one level

A class of cohomology of degree `⟨2ρ, l⟩` has weight `l` when, at one level past which the members
are Satake modules, the classes of its preimage out of the functions die against those out of the
restrictions to the closures of the other semi-infinite orbits of that degree.

## Main results

* `LanglandsSatake.mem_closureWeightPart_of_levelClasses`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation
open scoped DirectSum

namespace LanglandsSatake

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n))

include hG hγ in
/-- **The weight of a class from its classes at a level.** -/
theorem mem_closureWeightPart_of_levelClasses (A : ρ.SatakeCategory P) {l : X →+ ℤ} {N : ℕ}
    (hN : StableSystem.start ((ρ.IsSatakeSystem P).ι.obj A) ≤ N)
    (hsat : ∀ n, N ≤ n →
      ρ.IsSatakeModule P n (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) n))
    {y : (totalPointPushforward (ρ.latticeAmbient N k)).obj
      (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) N)}
    (hy : cohomologyLevel γ A hN y ∈ (ρ.cohomologyGrading P γ).part A (l P.twoRho))
    (hkill : ∀ q : X →+ ℤ, q ≠ l → q P.twoRho = l P.twoRho →
      ∀ (r n i : ℕ) (hni : n + i = r) (N₁ : ℕ)
        (ψ : Ext ((extendByZero (ρ.isClosed_semiInfiniteClosure P N q).isLocallyClosed).obj
          (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) N))
          (structureModuleOfDim (ρ.latticeAmbient N k) N₁) i),
        (levelClasses (k := k) (ρ.latticeAmbient N k) y n).comp
          ((Ext.mk₀ (restrictToClosed (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) N)
            (ρ.isClosed_semiInfiniteClosure P N q))).comp ψ (zero_add i)) hni = 0) :
    cohomologyLevel γ A hN y ∈ ρ.closureWeightPart P γ A l := by
  have hmem : y ∈ (totalPointPushforwardGrading (ρ.latticeAmbient N k)).part
      (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) N) (l P.twoRho) :=
    mem_part_of_map_mem (j := cohomologyLevel γ A hN)
      (bijective_cohomologyLevel P ρ γ hγ A hN).1
      ((totalPointPushforwardGrading (ρ.latticeAmbient N k)).iSup_eq_top _)
      ((ρ.cohomologyGrading P γ).independent _)
      (fun e u hu => cohomologyLevel_mem_cohomologyGrading ρ γ A hN e hu) hy
  obtain ⟨v, rfl⟩ := hmem
  exact mem_closureWeightPart_of_level ρ P γ hG hγ A l hN hsat v fun q hq hd =>
    deRhamRestriction_eq_zero_of_levelClasses (ρ.latticeAmbient N k)
      (ρ.isClosed_semiInfiniteClosure P N q) v
      fun n m i hmi ψ => hkill q hq hd (2 * n) m.1 i hmi n ψ

end LanglandsSatake

end
